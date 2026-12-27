import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2470525 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 811059) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 1187973) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588751548574) (lf 120960977551514)) (node (node (lf 927837191354318982) (lf 9482770506747171569856) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 10201735192) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412634141899923931268) (lf 53332690051153)) (node (node (lf 10330428900450345582600) (lf 3506473) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959840787) (lf 139650057355316) (lf 3959840787) (lf 3959840787)) (lf 7315497035) (lf 1071984270166769830)) (node (node (lf 6375612447) (lf 3473751) (lf 6375612447) (lf 6375612447)) (node (lf 11584834534455803985946) (lf 131956697071716) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 5704933443) (lf 16980484301))) (node (node (node (lf 565253) (lf 141303956185305) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 14630821978) (lf 100617059377319) (lf 100617059377319)) (lf 141300197728433) (lf 68725718556701)) (node (node (lf 5570224147) (lf 3547567) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 15302008932) (lf 12684992677) (lf 12684992677)) (lf 127007486189767) (lf 123709622460577)) (node (node (lf 7969822190145161560200) (lf 3211577) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 119859250413626) (lf 103915996881045) (lf 103915996881045)) (lf 15906611405) (lf 136905372803303)) (node (node (lf 14966841503) (lf 3195235) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 1531274456545656852) (lf 69826438291503))) (node (node (node (lf 79791760533807327459983364) (lf 1153060608667254972) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728186064937) (lf 1105937) (lf 57728186064937) (lf 57728186064937)) (lf 6644359235) (lf 139103322218653)) (node (node (lf 86321931657363) (lf 3326223) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 123155503644696) (lf 11879702695) (lf 11879702695)) (lf 128107132035271) (lf 59930162520101)) (node (node (lf 120409073901723) (lf 3178821) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 16913006716) (lf 1515577) (lf 1515577)) (lf 14966989007) (lf 9150666052579048063144)) (node (node (lf 8264866511433774596240) (lf 3408241) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472885) (lf 1540282755110715414) (lf 62129856913489))) (node (node (node (lf 918828892453732484) (lf 141304359002305) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 14228185172) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042054213) (lf 6376087631)) (node (node (lf 2080579607) (lf 3277083) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783085) (lf 131952670539816) (lf 106114751783085) (lf 106114751783085)) (lf 1486230763086635074) (lf 129757741613220)) (node (node (lf 85837127663781805736280084) (lf 3260747) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136901614280873) (lf 16644735060) (lf 136901614280873) (lf 136901614280873)) (lf 101553310987325458780586000) (lf 62129722662989)) (node (node (lf 29139809902627) (lf 3416479) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405495) (lf 1794139) (lf 141303419347177)))) (node (node (node (node (lf 9518817198302440767492) (lf 2040039) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 11275378728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421881) (lf 53332555817037)) (node (node (lf 663569) (lf 3187075) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 12080783412) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 12986944728738600452128)) (node (node (lf 119307280507017) (lf 3260715) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339638579221) (lf 14228570196) (lf 31339638579221) (lf 31339638579221)) (lf 6241755205) (lf 57731273498665)) (node (node (lf 4228112407) (lf 3440987) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559963) (lf 131956831289446) (lf 105016045559963) (lf 105016045559963)) (lf 679955) (lf 132507057823917))) (node (node (node (lf 1613957) (lf 2072701) (lf 1613957) (lf 1613957)) (node (lf 6715398561535624495238) (lf 15301910628) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7121298999747529801888) (lf 123709890978005)) (node (node (lf 10403094675) (lf 3227913) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 2031761) (lf 1433647) (lf 1433647)) (lf 1646665) (lf 9445746397716005126304)) (node (node (lf 50031738740763) (lf 3359035) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366241058964) (lf 131953878499386) (lf 103366241058964) (lf 103366241058964)) (lf 5436465223) (lf 128108608430249)) (node (node (lf 53328528777241) (lf 3424613) (lf 53328528777241) (lf 53328528777241)) (lf 11658617006051033448476) (lf 120960776315076) (lf 16175194287))) (node (node (node (lf 7379382255801213173892) (lf 210015244632126) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678582280) (lf 11274616839) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13624713411) (lf 8265136760400524181660)) (node (node (lf 117108525670547) (lf 3277077) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 16644243480) (lf 12819226795) (lf 12819226795)) (lf 128107668906181) (lf 13134568226422340206660)) (node (node (lf 981886983952629915) (lf 3162439) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101717107974313) (lf 123158724870216) (lf 101717107974313) (lf 101717107974313)) (lf 14966972615) (lf 9150666052578913616040)) (node (node (lf 2885984291) (lf 3359091) (lf 2885984291) (lf 2885984291)) (lf 139100905971869) (lf 136903762026697) (lf 13577312605488510992432))) (node (node (node (lf 647199) (lf 141304224751857) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 15301927012) (lf 1400875) (lf 1400875)) (lf 97926681115943859833552900) (lf 8523604047)) (node (node (lf 100615985504407) (lf 3277089) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751766697) (lf 12215287860) (lf 106114751766697) (lf 106114751766697)) (lf 13893214411) (lf 61029942616135)) (node (node (lf 14832345243) (lf 3178833) (lf 14832345243) (lf 14832345243)) (node (lf 136902151184537) (lf 126458467762266) (lf 136902151184537) (lf 136902151184537)) (lf 123709085573321) (lf 68726792429645)) (node (node (lf 55528357437477) (lf 3539325) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372719) (lf 12765570287955625001034) (lf 141303419347121)))) (node (node (node (node (lf 1335443) (lf 1892535) (lf 1335443) (lf 1335443)) (node (lf 25841275035683) (lf 1491077) (lf 25841275035683) (lf 25841275035683)) (lf 106115691389089) (lf 68725718605901)) (node (node (lf 1712273) (lf 3260675) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 1572881) (lf 7315365933) (lf 7315365933)) (lf 5302198343) (lf 123710025212065)) (node (node (lf 119307817394325) (lf 3309873) (lf 119307817394325) (lf 119307817394325)) (node (lf 33538930286613) (lf 15436529766) (lf 33538930286613) (lf 33538930286613)) (lf 13758980293) (lf 62129454227529)) (node (node (lf 10805829783) (lf 3342685) (lf 10805829783) (lf 10805829783)) (node (lf 104466222637210) (lf 16644964464) (lf 104466222637210) (lf 104466222637210)) (lf 51132995625029) (lf 139104127590573))) (node (node (node (lf 581639) (lf 208915598639164) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 16107217008) (lf 1384489) (lf 1384489)) (lf 9445602264933327044768) (lf 121510733455565)) (node (node (lf 29138736029715) (lf 3260685) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 92369177608216) (lf 7449485359) (lf 7449485359)) (lf 99135754491495030974873608) (lf 6778806339)) (node (node (lf 87421711769747) (lf 3522875) (lf 87421711769747) (lf 87421711769747)) (node (lf 101717107859607) (lf 13423345736) (lf 101717107859607) (lf 101717107859607)) (lf 6375989323) (lf 136904835899593)) (node (node (lf 106113677910169) (lf 3408231) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472891) (lf 120960574849172) (lf 16040911055))) (node (node (node (lf 630813) (lf 17249067247) (lf 630813) (lf 630813)) (node (lf 128104984289447) (lf 1490951) (lf 128104984289447) (lf 128104984289447)) (lf 42336097181763) (lf 1826911)) (node (node (lf 117110136316053) (lf 3277079) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 12215189544) (lf 16040583343) (lf 16040583343)) (lf 7969930299079227113608) (lf 13134568226422339960868)) (node (node (lf 4093878299) (lf 3375433) (lf 4093878299) (lf 4093878299)) (node (lf 106115288719513) (lf 16644636744) (lf 106115288719513) (lf 106115288719513)) (lf 1712209) (lf 16040681643)) (node (node (lf 6644097059) (lf 3506547) (lf 6644097059) (lf 6644097059)) (lf 9298023808194401632412) (lf 123709622395033) (lf 132507192107241))) (node (node (node (lf 1433745) (lf 141304224686273) (lf 1433745) (lf 1433745)) (node (lf 11745468587) (lf 16107233392) (lf 11745468587) (lf 11745468587)) (lf 117111747289283) (lf 123710025195679)) (node (node (lf 819742003734659206) (lf 3227941) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7084346957107568115856) (lf 116560312827956) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416439491) (lf 13208364209916567371814)) (node (node (lf 12684861589) (lf 3391829) (lf 12684861589) (lf 12684861589)) (node (lf 9150449853405433495704) (lf 139652607492186) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132506252353741) (lf 13429788191944442740780)) (node (node (lf 88255274378863047984037892) (lf 3441023) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309487) (lf 12765570287405265141786) (lf 132506789224625)))) (node (node (node (node (lf 1089541) (lf 17249018041) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 13422362629) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 106115557171377) (lf 53332555767837)) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 15906218155) (lf 14630920282) (lf 15906218155) (lf 15906218155)) (lf 6912860231) (lf 141302345490641)) (node (node (lf 7969714099905612644488) (lf 3473717) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363446580124630417428) (lf 17047142526) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832771277) (lf 132506789404901)) (node (node (lf 12819095707) (lf 3440993) (lf 12819095707) (lf 12819095707)) (node (lf 1548349) (lf 17047683198) (lf 1548349) (lf 1548349)) (lf 1531274456545771588) (lf 62129856897071))) (node (node (node (lf 1630343) (lf 140754468831452) (lf 1630343) (lf 1630343)) (node (lf 31339370061861) (lf 16912523388) (lf 31339370061861) (lf 31339370061861)) (lf 5033730115) (lf 139103053766813)) (node (node (lf 46732801155093) (lf 3211535) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 12886147096) (lf 4228243495) (lf 4228243495)) (lf 114912455614661) (lf 13060754226330580041762)) (node (node (lf 120407060603027) (lf 3350935) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292327) (lf 15302393956) (lf 12819292327) (lf 12819292327)) (lf 7449862223) (lf 136905372803241)) (node (node (lf 123705863938201) (lf 3309933) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021037) (lf 188022797254726) (lf 9372026984762097385646))) (node (node (node (lf 1417361) (lf 17114718399) (lf 1417361) (lf 1417361)) (node (lf 101716705222793) (lf 1572999) (lf 101716705222793) (lf 101716705222793)) (lf 55530505150531) (lf 8523620447)) (node (node (lf 7822230218758660702340) (lf 3490073) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695672361) (lf 116559507521576) (lf 62125695672361) (lf 62125695672361)) (lf 8560262142083443753096) (lf 130307497435301)) (node (node (lf 6241394717) (lf 3490121) (lf 6241394717) (lf 6241394717)) (node (lf 106115288703145) (lf 123159530176596) (lf 106115288703145) (lf 106115288703145)) (lf 53331750395977) (lf 15839346858)) (node (node (lf 11476967587) (lf 3187075) (lf 11476967587) (lf 11476967587)) (lf 69823216705583) (lf 1008925627771322520) (lf 141303419363561))) (node (node (node (lf 1695879) (lf 141303956119745) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 16912539772) (lf 102816082649251) (lf 102816082649251)) (lf 125907840344261) (lf 1144037465621479582)) (node (node (lf 31337759301653) (lf 3375401) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959857203) (lf 126455917625396) (lf 3959857203) (lf 3959857203)) (lf 981897982156300482) (lf 16040927463)) (node (node (lf 1302559) (lf 3539285) (lf 1302559) (lf 1302559)) (node (lf 33539064487963) (lf 16644833376) (lf 33539064487963) (lf 33539064487963)) (lf 8855446076609906966672) (lf 16175177901)) (node (node (lf 99517413499043) (lf 57349) (lf 99517413499043) (lf 99517413499043)) (lf 140200551833775) (lf 122610245001371) (lf 9445818464107209818288))))) (node (node (node (node (node (lf 548871) (lf 679987) (lf 548871) (lf 548871)) (node (lf 125906229469349) (lf 10200743941) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588751483038) (lf 122060489179290)) (node (node (lf 139273) (lf 9482770504547611443392) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 11274616849) (lf 1417261) (lf 1417261)) (lf 8412670170696942895236) (lf 53332690051105)) (node (node (lf 88520954929301) (lf 3162411) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 12483739706) (lf 1482805) (lf 1482805)) (lf 5436448837) (lf 1908841)) (node (node (lf 2080595991) (lf 3490135) (lf 2080595991) (lf 2080595991)) (node (lf 11584825526706189451290) (lf 16644866148) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5704933395) (lf 16980484269))) (node (node (node (lf 1122437) (lf 141303956185273) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 15033171973) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728417) (lf 105180088500219139439820828)) (node (node (lf 3422773267) (lf 3383707) (lf 3422773267) (lf 3422773267)) (node (lf 15906218149) (lf 15435874321) (lf 15906218149) (lf 15906218149)) (lf 1035937878814244998) (lf 9445746397716005191888)) (node (node (lf 1269787) (lf 3227961) (lf 1269787) (lf 1269787)) (node (lf 103366442524836) (lf 123157785346106) (lf 103366442524836) (lf 103366442524836)) (lf 8707854109071898132676) (lf 132506789404873)) (node (node (lf 8191210140627843104918) (lf 3228003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 121510599237829) (lf 16175194343))) (node (node (node (lf 79791760605864921497911300) (lf 2089087) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678582308) (lf 1187975) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 6644392003) (lf 139103053717709)) (node (node (lf 99516071190675) (lf 3178773) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 125354526933016) (lf 12819243183) (lf 12819243183)) (lf 128107668906183) (lf 59930430971941)) (node (node (lf 120409073868947) (lf 3195205) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339638497305) (lf 17047224446) (lf 31339638497305) (lf 31339638497305)) (lf 16040730831) (lf 8855486620552901755048)) (node (node (lf 8265006124671624773776) (lf 3441009) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472877) (lf 123709622493385) (lf 62129722695761))) (node (node (node (lf 253969) (lf 141304358904033) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 15033171975) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 8523604059)) (node (node (lf 10256524826167014998022) (lf 3490077) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106114751783081) (lf 16644374568) (lf 106114751783081) (lf 106114751783081)) (lf 1486237360290627659) (lf 1062977070777794724)) (node (node (lf 10805813403) (lf 3342667) (lf 10805813403) (lf 10805813403)) (node (lf 136901614280857) (lf 138552693194836) (lf 136901614280857) (lf 136901614280857)) (lf 101553901283135817486237712) (lf 62129722662957)) (node (node (lf 55528088969251) (lf 3441021) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405487) (lf 52233044189211) (lf 132507057856721)))) (node (node (node (node (lf 1204359) (lf 2039991) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 12080021509) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691421873) (lf 68725987057755)) (node (node (lf 1187977) (lf 3195139) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 1490961) (lf 7315267629) (lf 7315267629)) (lf 43435608825923) (lf 1585320401457250336)) (node (node (lf 119309428007063) (lf 3309867) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661834789) (lf 14631223386) (lf 33538661834789) (lf 33538661834789)) (lf 7315497029) (lf 62129454243913)) (node (node (lf 6375596055) (lf 3490139) (lf 6375596055) (lf 6375596055)) (node (lf 103916399583387) (lf 16644882534) (lf 103916399583387) (lf 103916399583387)) (lf 6107586627) (lf 139104396091597))) (node (node (node (lf 73735) (lf 68726792364093) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 15435874309) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933595545776) (lf 123709890977997)) (node (node (lf 10403111059) (lf 3178765) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 16912449553) (lf 3288719403) (lf 3288719403)) (lf 44535120453701) (lf 9445746397715736690848)) (node (node (lf 50031738707987) (lf 3391803) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 16644522042) (lf 846777897163456660) (lf 846777897163456660)) (lf 6376005711) (lf 136905372803301)) (node (node (lf 10625473221738958618640) (lf 3457381) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115557187765) (lf 990910679573102740) (lf 132507192058063))) (node (node (node (lf 7379454313395251101828) (lf 210015244501054) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678565896) (lf 11275395112) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13624729795) (lf 9298167940976811344028)) (node (node (lf 117110136283283) (lf 3162391) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 138548666662936) (lf 16040452267) (lf 16040452267)) (lf 128106595131529) (lf 13134568226422340206628)) (node (node (lf 1286173) (lf 3211591) (lf 1286173) (lf 1286173)) (node (lf 101717107974297) (lf 125357748158536) (lf 101717107974297) (lf 101717107974297)) (lf 16040714439) (lf 16040960203)) (node (node (lf 6644080675) (lf 3391859) (lf 6644080675) (lf 6644080675)) (lf 7084401006900703232156) (lf 119311307448473) (lf 13577312605488510795824))) (node (node (node (lf 647215) (lf 141304224751841) (lf 647215) (lf 647215)) (node (lf 32438613270563) (lf 15435874311) (lf 32438613270563) (lf 32438613270563)) (lf 112713432342723) (lf 8523603999)) (node (node (lf 100615985488019) (lf 3293473) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030833321) (lf 102266661453876) (lf 132503030833321) (lf 132503030833321)) (lf 120410282221763) (lf 61029808365639)) (node (node (lf 10805813397) (lf 3211601) (lf 10805813397) (lf 10805813397)) (node (lf 136901614182553) (lf 131956025983066) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353743) (lf 68726792429613)) (node (node (lf 55528894308389) (lf 3359103) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372703) (lf 12765570287955625000986) (lf 132507057660081)))) (node (node (node (node (lf 1597587) (lf 139654621610166) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 12482723845) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744825) (lf 68725718605853)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 13422362641) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 123710025179345)) (node (node (lf 119309428007061) (lf 3375413) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339638464533) (lf 16107618416) (lf 31339638464533) (lf 31339638464533)) (lf 14832738507) (lf 62129454227497)) (node (node (lf 12819112095) (lf 3318163) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844155546) (lf 138554572243056) (lf 855787295844155546) (lf 855787295844155546)) (lf 51132995624981) (lf 9298240007367613317292))) (node (node (node (lf 1122439) (lf 1711436585126035516) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 2031621) (lf 26940786663461) (lf 26940786663461)) (lf 9445602263833815416992) (lf 139103053766869)) (node (node (lf 46732801122323) (lf 3293453) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 98966247473176) (lf 3154468903) (lf 3154468903)) (lf 12101532526851584983048) (lf 6778806307)) (node (node (lf 102815008792731) (lf 3277117) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639143) (lf 14228652116) (lf 12416639143) (lf 12416639143)) (lf 7449731147) (lf 136904835899561)) (node (node (lf 123705863954585) (lf 3424615) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665325) (lf 990910679573102740) (lf 16040911023))) (node (node (node (lf 630829) (lf 17249067231) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 1491079) (lf 128105521160359) (lf 128105521160359)) (lf 46734143692867) (lf 6510338139)) (node (node (lf 117110136348821) (lf 3375385) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 102265856147496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560226109437932765320) (lf 130307766132933)) (node (node (lf 6241361947) (lf 3408201) (lf 6241361947) (lf 6241361947)) (node (lf 136902151184567) (lf 138551887888456) (lf 136902151184567) (lf 136902151184567)) (lf 53331750412361) (lf 15973843146)) (node (node (lf 3422904355) (lf 3539315) (lf 3422904355) (lf 3422904355)) (lf 9298010295745849426076) (lf 136904298930329) (lf 141303419363565))) (node (node (node (lf 1695889) (lf 141304224555201) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 2031623) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 140202699612367)) (node (node (lf 1253401) (lf 3309861) (lf 1253401) (lf 1253401)) (node (lf 8855234388183685070992) (lf 119858847760436) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13893198019) (lf 13208337187768711561254)) (node (node (lf 14832345237) (lf 3424597) (lf 14832345237) (lf 14832345237)) (node (lf 1531963) (lf 125359358771296) (lf 1531963) (lf 1531963)) (lf 132506252353737) (lf 16175177957)) (node (node (lf 95119098552483) (lf 3473791) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309471) (lf 122610379350219) (lf 9445818464107210014928)))) (node (node (node (node (lf 73733) (lf 16712016089) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 13422862408) (lf 96218610196643) (lf 96218610196643)) (lf 106115557171361) (lf 68725987057741)) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 11879686309) (lf 15033171985) (lf 11879686309) (lf 11879686309)) (lf 98531217785703672605851654) (lf 123710025113761)) (node (node (lf 7969822190145161576596) (lf 3506485) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464594523139899412) (lf 12886425658) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906513101) (lf 136904835916005)) (node (node (lf 14966579355) (lf 3490145) (lf 14966579355) (lf 14966579355)) (node (lf 33539064504365) (lf 139654889193596) (lf 33539064504365) (lf 33539064504365)) (lf 1531274456545771540) (lf 69826572574799))) (node (node (node (lf 1122313) (lf 140754468831420) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 17046683653) (lf 57727649128485) (lf 57727649128485)) (lf 6644342851) (lf 123709890928845)) (node (node (lf 46732801187861) (lf 3244303) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 109961363914776) (lf 7449468967) (lf 7449468967)) (lf 119310502125765) (lf 1876069)) (node (node (lf 120409073885339) (lf 3547567) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292311) (lf 15436611686) (lf 12819292311) (lf 12819292311)) (lf 100949364644900102929465414) (lf 132506789159081)) (node (node (lf 123708011454621) (lf 3342701) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021021) (lf 188022797254678) (lf 1974385))) (node (node (node (lf 1417373) (lf 17114587327) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 13422362631) (lf 128105521225897) (lf 128105521225897)) (lf 55531042021443) (lf 6510338079)) (node (node (lf 7822230220957683957892) (lf 3162395) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11215841098488869093392) (lf 123156577386536) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1663051) (lf 129757943210180)) (node (node (lf 4093878293) (lf 3162443) (lf 4093878293) (lf 4093878293)) (node (lf 106115288703129) (lf 125358553464916) (lf 106115288703129) (lf 106115288703129)) (lf 62127843418185) (lf 15973564586)) (node (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 1117015867454554264) (lf 132507192074449))) (node (node (node (lf 1433759) (lf 141303419248833) (lf 1433759) (lf 1433759)) (node (lf 11745452195) (lf 17046683655) (lf 11745452195) (lf 11745452195)) (lf 125908377215173) (lf 1144037465621381278)) (node (node (lf 10330320810210796666888) (lf 3408169) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3557187619) (lf 131953475846196) (lf 3557187619) (lf 3557187619)) (lf 1679437) (lf 16040911047)) (node (node (lf 2214846491) (lf 3359063) (lf 2214846491) (lf 2214846491)) (node (lf 34638576115739) (lf 138553498501216) (lf 34638576115739) (lf 34638576115739)) (lf 8855446076609772716176) (lf 16980484325)) (node (node (lf 125905692565667) (lf 1105925) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833759) (lf 122060556427466) (lf 9445818464106941382832))))) (node (node (node (node (node (lf 286739) (lf 203416228479026) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 10201636888) (lf 125906229502117) (lf 125906229502117)) (lf 9371810785588483047582) (lf 1810525)) (node (node (lf 270353) (lf 9482761497348356702400) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 11275477032) (lf 3020251173) (lf 3020251173)) (lf 8412670172895966150788) (lf 1585320401457348688)) (node (node (lf 119307280507029) (lf 3195179) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538930286643) (lf 1573046) (lf 33538930286643) (lf 33538930286643)) (lf 6241787981) (lf 62129454243941)) (node (node (lf 4228112411) (lf 3359067) (lf 4228112411) (lf 4228112411)) (node (lf 11584834533905444192282) (lf 138553766936676) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 745555) (lf 139104396091621))) (node (node (node (lf 1220741) (lf 136904835801273) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 15033475168) (lf 127005338427555) (lf 127005338427555)) (lf 106115288670369) (lf 105181121531399715726917660)) (node (node (lf 5570256915) (lf 3178761) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 16107044881) (lf 15906349229) (lf 15906349229)) (lf 1035941177416278150) (lf 8302034753247350751392)) (node (node (lf 32437673631771) (lf 3277113) (lf 32437673631771) (lf 32437673631771)) (node (lf 103366442524820) (lf 125356808634426) (lf 103366442524820) (lf 103366442524820)) (lf 1695823) (lf 132506789404841)) (node (node (lf 1318945) (lf 3375461) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 119311307415701) (lf 17114734831))) (node (node (node (lf 110512261243017) (lf 69826438225983) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347790445215167578120) (lf 10200743943) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 97322144410151951708749891) (lf 139103053717661)) (node (node (lf 117108257235091) (lf 3195157) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 126454038577176) (lf 16040468655) (lf 16040468655)) (lf 119311039013061) (lf 57731139018789)) (node (node (lf 837756402579759250) (lf 3227973) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 171527639466008) (lf 116561655005256) (lf 171527639466008) (lf 171527639466008)) (lf 14966972619) (lf 9150634525732254580904)) (node (node (lf 1335331) (lf 3457393) (lf 1335331) (lf 1335331)) (lf 139101174472861) (lf 136904298930389) (lf 62129722499121))) (node (node (node (lf 253959) (lf 141304358904001) (lf 253959) (lf 253959)) (node (lf 8560118009301034123400) (lf 15033491552) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926090784102505085681668) (lf 69825364451407)) (node (node (lf 87421443301523) (lf 3178785) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849705) (lf 138549740404776) (lf 132503030849705) (lf 132503030849705)) (lf 113813212455107) (lf 1892455)) (node (node (lf 10537361557) (lf 3359055) (lf 10537361557) (lf 10537361557)) (node (lf 106115288604825) (lf 139652204838996) (lf 106115288604825) (lf 106115288604825)) (lf 101553901350691461298487312) (lf 68727060930637)) (node (node (lf 55528894275619) (lf 3473789) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405471) (lf 51133398278171) (lf 132507057856689)))) (node (node (node (node (lf 1335431) (lf 2089191) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 12080685108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744829) (lf 53332555816989)) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 1491089) (lf 4094009381) (lf 4094009381)) (lf 4899528771) (lf 1585320401323032608)) (node (node (lf 88520954912905) (lf 3178801) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538661834773) (lf 15033876576) (lf 33538661834773) (lf 33538661834773)) (lf 7315628109) (lf 62129454243881)) (node (node (lf 6375858207) (lf 3178845) (lf 6375858207) (lf 6375858207)) (node (lf 105015911211163) (lf 138553901154406) (lf 105015911211163) (lf 105015911211163)) (lf 6107586579) (lf 139104396091565))) (node (node (node (lf 188423) (lf 208915598770268) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 15436128358) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9445602264933595545760) (lf 139103322218715)) (node (node (lf 84672462880915) (lf 3195149) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719399) (lf 17046683665) (lf 3288719399) (lf 3288719399)) (lf 12101532530700077023300) (lf 9445746396616225063072)) (node (node (lf 10404224882845128286226) (lf 3440955) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015777091735) (lf 138550948364346) (lf 105015777091735) (lf 105015777091735)) (lf 7449747535) (lf 132506789388489)) (node (node (lf 10625756950164884652048) (lf 3539301) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115557187757) (lf 120960776315028) (lf 132507192058031))) (node (node (node (lf 368645) (lf 1720444884026638398) (lf 368645) (lf 368645)) (node (lf 97318121824421) (lf 12080021511) (lf 97318121824421) (lf 97318121824421)) (lf 111063963566275) (lf 9298154428528259072156)) (node (node (lf 99516339658901) (lf 3211543) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 139648178307096) (lf 12819226791) (lf 12819226791)) (lf 128107668971721) (lf 13134550210374361710628)) (node (node (lf 2214830107) (lf 3227975) (lf 2214830107) (lf 2214830107)) (node (lf 136901614297269) (lf 126457259802696) (lf 136901614297269) (lf 136901614297269)) (lf 16040845519) (lf 16040960171)) (node (node (lf 2886000675) (lf 3424627) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401697964) (lf 136903762026649) (lf 13577312605488242360368))) (node (node (node (lf 9961593105864873607174) (lf 141304224751809) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438747488291) (lf 15436144742) (lf 32438747488291) (lf 32438747488291)) (lf 117111478853827) (lf 123710025195727)) (node (node (lf 711652314142883974) (lf 3326241) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132504104607917) (lf 12886376500) (lf 132504104607917) (lf 132504104607917)) (lf 13758980291) (lf 61029808365607)) (node (node (lf 12684894365) (lf 3342673) (lf 12684894365) (lf 12684894365)) (node (lf 7084382990303170461848) (lf 16644784218) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 123709085556937) (lf 13429734148748914294828)) (node (node (lf 55528894341157) (lf 3383707) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 12765570287955624935450) (lf 141303419314385)))) (node (node (node (node (lf 1597603) (lf 17249018089) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 12483338298) (lf 56628003282983) (lf 56628003282983)) (lf 106115691323553) (lf 53332555767885)) (node (node (lf 1543675923) (lf 3326211) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 14227767313) (lf 11611234469) (lf 11611234469)) (lf 6912811079) (lf 141302345490649)) (node (node (lf 101715631349897) (lf 3391797) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464596172608782372) (lf 2031798) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906480331) (lf 57731139051561)) (node (node (lf 14966595743) (lf 3375457) (lf 14966595743) (lf 14966595743)) (node (lf 103366643761306) (lf 139654083887216) (lf 103366643761306) (lf 103366643761306)) (lf 46734814781461) (lf 1957999))) (node (node (node (lf 1237127) (lf 141304224522429) (lf 1237127) (lf 1237127)) (node (lf 31338833174565) (lf 2031749) (lf 31338833174565) (lf 31338833174565)) (lf 1597507) (lf 121510733455517)) (node (node (lf 29139004497941) (lf 3326221) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 12215058456) (lf 4228243499) (lf 4228243499)) (lf 12101532530700077023240) (lf 6913024067)) (node (node (lf 120407194837147) (lf 3277119) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639127) (lf 14631305306) (lf 12416639127) (lf 12416639127)) (lf 6375989319) (lf 128108474212521)) (node (node (lf 123708011454623) (lf 3457383) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665309) (lf 6376022087) (lf 17114718415))) (node (node (node (lf 9887797121271134814212) (lf 141304358756543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222821) (lf 12482723847) (lf 101716705222821) (lf 101716705222821)) (lf 55530236715075) (lf 69825498701915)) (node (node (lf 6641530511650192507012) (lf 3408153) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 12886278184) (lf 1450033) (lf 1450033)) (lf 8560262138234951729288) (lf 130307766132901)) (node (node (lf 2214830101) (lf 3424585) (lf 2214830101) (lf 2214830101)) (node (lf 101717107875993) (lf 139651399532616) (lf 101717107875993) (lf 101717107875993)) (lf 62127843434569) (lf 15973843114)) (node (node (lf 6644129827) (lf 3252619) (lf 6644129827) (lf 6644129827)) (lf 9298023808193998979228) (lf 136903761928345) (lf 132507192107217))) (node (node (node (lf 1302663) (lf 141303956250849) (lf 1302663) (lf 1302663)) (node (lf 11611234467) (lf 2031751) (lf 11611234467) (lf 11611234467)) (lf 125908377182403) (lf 140202699612319)) (node (node (lf 18143619768341) (lf 3211559) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497320592) (lf 123157382692916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14698537163) (lf 13208364209916567142438)) (node (node (lf 14832607389) (lf 3473749) (lf 14832607389) (lf 14832607389)) (node (lf 34638710399027) (lf 126458870415456) (lf 34638710399027) (lf 34638710399027)) (lf 8265082710607389065360) (lf 16980517101)) (node (node (lf 99517145063587) (lf 3506559) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866543) (lf 122610379350171) (lf 9445818464107210014896)))) (node (node (node (node (lf 172037) (lf 16712016057) (lf 172037) (lf 172037)) (node (lf 100616656707747) (lf 14227767301) (lf 100616656707747) (lf 100616656707747)) (lf 141300197728441) (lf 68725987057693)) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 15033573472) (lf 12685025453) (lf 12685025453)) (lf 113812943986883) (lf 141302345490593)) (node (node (lf 7969822186296669536392) (lf 3522869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464596172608667668) (lf 109963645616186) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738501) (lf 128108608659657)) (node (node (lf 12819095703) (lf 3514795) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 1531270608053633044) (lf 69826572574767))) (node (node (node (lf 40134926082057) (lf 140754468700348) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 17046741118) (lf 31338833158153) (lf 31338833158153)) (lf 5033746499) (lf 123709890928797)) (node (node (lf 83417800140907063963435012) (lf 3260687) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 116558433779736) (lf 7449600047) (lf 7449600047)) (lf 128106595147973) (lf 59930430972003)) (node (node (lf 102815008776339) (lf 3359043) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282290327) (lf 16107700336) (lf 12282290327) (lf 12282290327)) (lf 14027448523) (lf 136904835670185)) (node (node (lf 123708011454617) (lf 3285391) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138605) (lf 188021991850006) (lf 62129856946281))) (node (node (node (lf 1679517) (lf 140203773386943) (lf 1679517) (lf 1679517)) (node (lf 128104984289417) (lf 13422878792) (lf 128104984289417) (lf 128104984289417)) (lf 46734412161093) (lf 69825498701903)) (node (node (lf 1237015) (lf 3195163) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 125355600674856) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 50032947060803) (lf 129757943210148)) (node (node (lf 6241361941) (lf 3195211) (lf 6241361941) (lf 6241361941)) (node (lf 136902151184565) (lf 126458065109076) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192781) (lf 1941613)) (node (node (lf 93469629776035) (lf 3375485) (lf 93469629776035) (lf 93469629776035)) (lf 1432179320012783646) (lf 1117012018828214424) (lf 132507192074417))) (node (node (node (lf 1695903) (lf 9482770506747171700960) (lf 1695903) (lf 1695903)) (node (lf 12550791339) (lf 17046757502) (lf 12550791339) (lf 12550791339)) (lf 125908377247941) (lf 1144036915530023070)) (node (node (lf 10330428896601853558792) (lf 3424553) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187603) (lf 16644472884) (lf 3557187603) (lf 3557187603)) (lf 5436448843) (lf 16040911015)) (node (node (lf 2214846487) (lf 3408215) (lf 2214846487) (lf 2214846487)) (node (lf 11584834534455804051498) (lf 139653010145376) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 696403) (lf 15906676941)) (node (node (lf 125906229436579) (lf 1089543) (lf 125906229436579) (lf 125906229436579)) (lf 7084410014100092207262) (lf 122060556427418) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 548883) (lf 2089209) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 11274616837) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9371806279240076607646) (lf 53332555817045)) (node (node (lf 401425) (lf 3162371) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 12080021521) (lf 7315234859) (lf 7315234859)) (lf 8412670172896167501956) (lf 1585320401457348640)) (node (node (lf 119307817394327) (lf 3244331) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339638579237) (lf 13423263816) (lf 31339638579237) (lf 31339638579237)) (lf 7315529805) (lf 57731273498697)) (node (node (lf 6375596059) (lf 3391835) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559979) (lf 139653278580836) (lf 105016045559979) (lf 105016045559979)) (lf 680003) (lf 132507057823949))) (node (node (node (lf 1351813) (lf 1153058409375531192) (lf 1351813) (lf 1351813)) (node (lf 127005875298467) (lf 15301640197) (lf 127005875298467) (lf 127005875298467)) (lf 141300197630113) (lf 105181121517887267174711324)) (node (node (lf 10134659219) (lf 3211529) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 2031633) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1035941177349128326) (lf 9445746397716005191840)) (node (node (lf 50031738724379) (lf 3309881) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167217803412) (lf 126456320278586) (lf 101167217803412) (lf 101167217803412)) (lf 5436465227) (lf 136904835915977)) (node (node (lf 53328528793625) (lf 3391845) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810909) (lf 121510330671253) (lf 16175194319))) (node (node (node (lf 6198790635083801870468) (lf 210015244632158) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826474012186542088) (lf 10201653272) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13356277955) (lf 9298167940976811344076)) (node (node (lf 99516339626131) (lf 3227925) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 131951596797976) (lf 11745452199) (lf 11745452199)) (lf 128107132035269) (lf 59930162274341)) (node (node (lf 981871590655615122) (lf 3342661) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288719541) (lf 119860189937736) (lf 106115288719541) (lf 106115288719541)) (lf 16040714443) (lf 9150666052579047833768)) (node (node (lf 2617548835) (lf 3482023) (lf 2617548835) (lf 2617548835)) (lf 139100905971885) (lf 123709622493337) (lf 13577312605488510992464))) (node (node (node (lf 385055) (lf 141304358772929) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 15301640199) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926681079912863791333380) (lf 69825364451359)) (node (node (lf 100615582834835) (lf 3211553) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607919) (lf 139649252048936) (lf 132504104607919) (lf 132504104607919)) (lf 120410416455883) (lf 61029942616163)) (node (node (lf 12684861595) (lf 3457359) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184553) (lf 123159932829786) (lf 136902151184553) (lf 136902151184553)) (lf 114912858317001) (lf 68727060930605)) (node (node (lf 29140078370853) (lf 3506557) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117051) (lf 52232909905947) (lf 141303419347153)))) (node (node (node (node (lf 1597575) (lf 2089143) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1490949) (lf 1368103) (lf 1368103)) (lf 106115691389105) (lf 68725718605909)) (node (node (lf 1450129) (lf 3227907) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 12482723857) (lf 7315234853) (lf 7315234853)) (lf 56629748359235) (lf 141302345490653)) (node (node (lf 101715631349909) (lf 3211569) (lf 101715631349909) (lf 101715631349909)) (node (lf 29140480991253) (lf 15302312036) (lf 29140480991253) (lf 29140480991253)) (lf 14027432139) (lf 57731273269289)) (node (node (lf 10805829787) (lf 3277149) (lf 10805829787) (lf 10805829787)) (node (lf 104466222637226) (lf 139653412798566) (lf 104466222637226) (lf 104466222637226)) (lf 1744981) (lf 139104127590605))) (node (node (node (lf 319495) (lf 208915598770236) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 16107044869) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602264933595480224) (lf 123709890977949)) (node (node (lf 1220629) (lf 3244301) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 17046839422) (lf 4228259887) (lf 4228259887)) (lf 12101424440460528091144) (lf 6913040483)) (node (node (lf 10404368998033204142098) (lf 3506491) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819308727) (lf 139650460008506) (lf 12819308727) (lf 12819308727)) (lf 5302214727) (lf 132506789388457)) (node (node (lf 106113677910173) (lf 3359079) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187741) (lf 118761551593620) (lf 140203907735727))) (node (node (node (lf 368669) (lf 1720444884026638398) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 12080701492) (lf 92919941079177) (lf 92919941079177)) (lf 1613893) (lf 9298167940976408625308)) (node (node (lf 117108525703317) (lf 3227927) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 98967321215016) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443769540) (lf 13134568224772871192612)) (node (node (lf 1946378261) (lf 3342663) (lf 1946378261) (lf 1946378261)) (node (lf 106115288719529) (lf 131954818023496) (lf 106115288719529) (lf 106115288719529)) (lf 8781650092566125297862) (lf 15906463915)) (node (node (lf 3422871587) (lf 3473779) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401697948) (lf 136904298930377) (lf 13577312604388730732592))) (node (node (node (lf 1302673) (lf 141304224686305) (lf 1302673) (lf 1302673)) (node (lf 1342097980676988962) (lf 16107044871) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125907571876035) (lf 140202833862875)) (node (node (lf 819742003801809030) (lf 3178789) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 132504104607913) (lf 109963242962996) (lf 132504104607913) (lf 132504104607913)) (lf 14698520779) (lf 13208364209916567371846)) (node (node (lf 14832378013) (lf 3375445) (lf 14832378013) (lf 14832378013)) (node (lf 9150449853405433594024) (lf 138553095848026) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 132505178579145) (lf 13429788193594314162220)) (node (node (lf 88253503491431971867082756) (lf 3408255) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117023) (lf 12765561280206010400794) (lf 141303419314353)))) (node (node (node (node (lf 873787397950718084) (lf 17249018073) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10846892702916925472774) (lf 1572997) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 141300197744801) (lf 68725987057749)) (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 14228267092) (lf 12684992683) (lf 12684992683)) (lf 6912794691) (lf 123710025179297)) (node (node (lf 6789122479188201341064) (lf 3424565) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608782356) (lf 16912924796) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027432133) (lf 62129453998121)) (node (node (lf 10671579287) (lf 3408225) (lf 10671579287) (lf 10671579287)) (node (lf 104466155389082) (lf 16913465468) (lf 104466155389082) (lf 104466155389082)) (lf 51132995510293) (lf 69826572574823))) (node (node (node (lf 1368199) (lf 139104127525053) (lf 1368199) (lf 1368199)) (node (lf 31339370061863) (lf 16912449541) (lf 31339370061863) (lf 31339370061863)) (lf 4765294659) (lf 139103053766861)) (node (node (lf 46731190542357) (lf 3162383) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 102264782405656) (lf 7449468971) (lf 7449468971)) (lf 12101532530700077006856) (lf 6913024035)) (node (node (lf 102814874558611) (lf 3309887) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642742935) (lf 15033958496) (lf 105015642742935) (lf 105015642742935)) (lf 7449731143) (lf 136905372803273)) (node (node (lf 106113677893785) (lf 3506535) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021045) (lf 6375923735) (lf 17114718383))) (node (node (node (lf 1286289) (lf 17114718431) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 12483354682) (lf 128104984289445) (lf 128104984289445)) (lf 46734412128323) (lf 6510338127)) (node (node (lf 7822122132367603810436) (lf 3424537) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695688745) (lf 109962437656616) (lf 62125695688745) (lf 62125695688745)) (lf 8560262142083443769480) (lf 128108474179749)) (node (node (lf 4093911069) (lf 3457353) (lf 4093911069) (lf 4093911069)) (node (lf 136901614297241) (lf 119860995244116) (lf 136901614297241) (lf 136901614297241)) (lf 62128917192783) (lf 130857723052202)) (node (node (lf 11208532131) (lf 3449251) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 1117015867454554312) (lf 132507192107185))) (node (node (node (lf 1433735) (lf 141303956250817) (lf 1433735) (lf 1433735)) (node (lf 12550774955) (lf 16912449543) (lf 12550774955) (lf 12550774955)) (lf 117111747322053) (lf 1144037465621479630)) (node (node (lf 13745439023113) (lf 3227943) (lf 13745439023113) (lf 13745439023113)) (node (lf 8855301943827497287824) (lf 125356405981236) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14698504387) (lf 13208364209366475784230)) (node (node (lf 8117414157133615939732) (lf 3490133) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638710399003) (lf 131956428636256) (lf 34638710399003) (lf 34638710399003)) (lf 8855378520966094717072) (lf 16175177933)) (node (node (lf 125905424130211) (lf 3539327) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866527) (lf 121510733373595) (lf 8892402629997261095088)))) (node (node (node (node (lf 303109) (lf 16711884985) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 14228168788) (lf 127004935774371) (lf 127004935774371)) (lf 106115557105825) (lf 68725718556749)) (node (node (lf 3422740499) (lf 3514795) (lf 3422740499) (lf 3422740499)) (node (lf 15906250925) (lf 15301640209) (lf 15906250925) (lf 15906250925)) (lf 127007083520195) (lf 123709890896033)) (node (node (lf 7969822190145161576584) (lf 3178809) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447589) (lf 116560715481146) (lf 103916265447589) (lf 103916265447589)) (lf 15906480325) (lf 128108608659625)) (node (node (lf 14966579351) (lf 3162467) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 12544200348022960848916) (lf 69826438291535))) (node (node (node (lf 79790579942186610048679940) (lf 139104060407996) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 139271) (lf 57728185999397) (lf 57728185999397)) (lf 5570617411) (lf 139103322218701)) (node (node (lf 83418980732527781374738436) (lf 3293455) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 119856968712216) (lf 11879702699) (lf 11879702699)) (lf 119311039013063) (lf 59930162520133)) (node (node (lf 120407194820755) (lf 3391811) (lf 120407194820755) (lf 120407194820755)) (node (lf 855785096552431766) (lf 2031808) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448519) (lf 9150666052579048063176)) (node (node (lf 7084274890716363292816) (lf 3375473) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138589) (lf 188022797156374) (lf 62129856946225))) (node (node (node (lf 1679533) (lf 1153061708313116862) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 14227767303) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505183301) (lf 69825498701855)) (node (node (lf 1677910035) (lf 3244315) (lf 1677910035) (lf 1677910035)) (node (lf 97318524526761) (lf 126455112319016) (lf 97318524526761) (lf 97318524526761)) (lf 50033081278531) (lf 127558718357668)) (node (node (lf 6241624093) (lf 3244363) (lf 6241624093) (lf 6241624093)) (node (lf 101716973658265) (lf 131955623329876) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192777) (lf 68727060930661)) (node (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (lf 1432213954964602910) (lf 1117015867454455960) (lf 132507191877809))) (node (node (node (lf 1695919) (lf 9482770506747171700928) (lf 1695919) (lf 1695919)) (node (lf 12550758563) (lf 10200743953) (lf 12550758563) (lf 12550758563)) (lf 7822338331541218279556) (lf 1843297)) (node (node (lf 10330428900450345598984) (lf 3457321) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840803) (lf 138550545711156) (lf 3959840803) (lf 3959840803)) (lf 5167996997) (lf 15503777959)) (node (node (lf 4228128799) (lf 3424599) (lf 4228128799) (lf 4228128799)) (node (lf 11584834534455804051482) (lf 126459138850916) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6107603027) (lf 15906676909)) (node (node (lf 99517413531813) (lf 1089553) (lf 99517413531813) (lf 99517413531813)) (lf 9371810785588751548590) (lf 999920078253801626) (lf 811091))))))
set_option maxRecDepth 524288 in
private def p2470525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211a6a5c72d0ff9352638f86da917722ec036495b8f4a217a455c055115627644ad84e09a8f01b445e89bd11d206aa4cdc99d1335351613f83969a871d7436e4d41873e20c269fc8570ea534f664d8994976700245d988e49a771e5c4234d3997e2277269bc8a1062927ae4f589bf93da26fa69ac7b90ea534ce65488309a6320b465488469a5f1a1c4188d2d93be265a683c4891a0d34ae065832886df0dbc06883709a5307ac5f54d2783d61b32692c795108d348e11987c89a431c6c3dc4d1f8eba1b224a6c94d00d934762af86849a3727c44d9c9d7136534663ba883a9a2f0554343497b892a228e2af85b912f6228c4ca86848217044c08580ac92e325f44f089ca913322644b84d158afa125423085b917aa166267eccfd1551344e1cc88309a230c6448d889f913e25dc6814c9d993a340a687c1eb063930260f58c089a1b25ec45189950d0d342e3ca87f69a1315f42cc4d078f2a1bba682c3531519340e2be859a9a03069c3454cff8c5a20f267ec80b151933ee32c884699f326ac3674cf798da20ca038c08f011a01c403784311016201c203489b913626a267ac55f0f8d33ce1a3843299e3117c3644cef8eba20fa676c5810b062eda675c0af064d222e4ed888a97832f040364c8b991612b2674c0b5062d23fe05c88fe99cf22ac02a4ce58afa338e05c859a99c31184364488993561b22443c889110d337e24a85b899bb279c612859a99b702e418b4cd993b2256a1e7c4490a2212121e6c3cf00b60f32618c87119b2309c3c58c3099b320f441d864518e5335e35787a31715335618c831b06820e642194c758ae231d2613c3c5184d334e28d85170db53346668863f0f1e20e2668cc35107220ec3208c26999f2f8c27c4ccd8a3a11fa664c51d090933066608cc915ae1c4c5a54cc98e2e1c4456e4cc199822e02662ccc50f1e1e446644ccb8dbe28a23c6ccc50f1a1e2c664cbc900c2331e1e2883c998b20e441d83c31791330e1a1803d020133065a7871515c132fe65e8b4d0e2a2b7a65ec7070e122b5a65dc65516d92f2631c8bc89973151c29e87fa996f0d940de811e996b17443554ca787820c9248acca71229313e0b78521189d32ce3fe82c50fe5226644c89970d0d255e4e3895699631d7436d4caf88f616ca656c2a100c132ae4168ca998222772653c9e111f5329632c8c6319472fec2dc4ca193ae25fa64fc20304c532765ea85b8993727b44bd4c9997e2269249ac7030e421cac49a8a2a992f069408f4c9598e228ca49acc79144d0f7603683dd117a26f449a4c938eea20e2648c4950ddd31563b986dc9197232c4ec88e48a5714ac62a4c2d86b230b2619c021003a30ca647c3ab064523061ac82ef0851225e0368897118132361cf837e991726bc4f689509913161432985ea990f0edc41f4c8582860e5a641c78700c132063cf884691fb275c47e4c7f98de20c263ec9ab17d931ee1e0832298f3008400f8c0898ef11ec36d4c758f0e1ff2639c78b189d31c64058a0e98df226c48b4c6d913625ca635c79718d31abc3774c678d5e1bca632c6af0f2e1c143784c638cb2212a630c84718bf30444ca4c5d98a6235262dc52709c131661668080979b2f344f54c578d163156296884698a7278448a4c5192a6269e4f089a6989f1e3403048d9933a2362626c63b189711dc2d448db93b2236a624c84b0a72212245cc06d025e22e446ec9db11b9311e3af870517d531163cd884698870bbc2184c41876e0e4261fc021003a23fa61ec2030e6a1b7261dc47d00c123fe2be859c913b227447f4c39900a244c4f689c8986f0ec41c84c358f220182619c6170b4130c6321883893bf27844ef4909804200744844c2f8ca2212a616c2ef086530ae27b8602923b18a42fe48a191422472614c8a313d62122613c3c300c1309644f8976984722644d386cc98431b344d5c59d12eb26ac4e38974983f0c6460ec9771837267448d4c1992a6305e4f08970982b30444a84c1397b22462608c9ed13d5303e10183229127224c0974c0d8c1620c2605c4930ddd302635786cc980f2224481826e91ef275447b4c0586fa24a645189289807007c00e831898031cb423d84d892b3227c4ac4bff8ef620ea5fec4990b7214e43774bfb92fe2fe64eb89f0929b22ec4ea894c911b01b444688b88cc3161433084990b712236446890504dd2fde30285e8921315fc2ce489391c2224c484826e97eb0f0441d4bf385f20e7c18a4bf193da26ba5f7c51d00c12fb623086cc97d71abc3654be9877a01825f1c51317c52f9e36f86dd0a3e1e240304be58dbe1b7428f847e97c7145441c49b5938e26d25f0c0af0b352f7e0ef86e097bb0e440d085fc97b7050c2fe4bd9913a26aa5ebc4610b312f565e6897a97a714843a94bd1911a02cc4458008979f02cc2cd4bcd914625ba5e5c6e10db61ccc1034bb5801207b45da4bc98c6e01825e3c3bb17612f163aa875b054a14540304bc3859a07725e0c8b9177f0154456c88d11592ef644480b3110f221c0044bbb89ee1d625dcc0bb176f00245dac055110e27644554bb393b2221a5d8c7830f0201825d7c4f50ce617ea5d6c3ab07212eae004806d1116276c45c4ba9917201b244dc89b13c52e9e2248752974b0d5408f4ba381a216ba5d0c2030dbd2e7e5c18b8b0e0a2e425cec025015205940a2806f00c1) (ReplayFast.packedGroup 6 0x268651489a2933f28244d0499d942a267a4c9c3e1186d24e6500899c806727fc4c94023804600ca047c0191271020615f808e8097008c02540478046011a024c023009101060418040807f020c01f40438106010a020c02b008100fe015803e808700ac021400f801e0202006c00d0101002e0058080802f29c400b49d994c2005a4ebca59002d2756529801693a729e400b49d194ca005a4e7ca75002d273653e80169397297400b49c9949e005a4e3ca47002d26f65368016934729a400b49a19496005a4cfca57002d267652180169327290400b407780ee005a03ac075002d00e601c8016806f00dc00b40338066005a49cc9fb002d01e603c8016806b00d400b405592720152004c939001123b649c88ec80db264c03648eb932623aa458c9bd116122564de8894912326f44484961937a258245fc9d5117d223e4ea888e9247275449148f193aa23c2467c9d5119d231e4ea88c69153275445446b993b61ae24aec9db12b924164ed8904918b276c46248e393b2238a481c9d9120525964eb8964930f27844e5444593c211124c2c9e1130d24ae4f0892a927f27b449f48bd93da22f245ac9ed116924ee4f68984926324ec4984161933a05824c5c99d1315260e4ce89828a77271c29d480593a620124b3c9d1100925964e68804927f2724402493d939e201235cc9a10d71238e4cf86b8917f268c35c453b92ce14ea45ec9650a75111649f8444916b24f4222416191c60582036c8bf00d922c645e806c80ab22d402a48af915e015244ac8b100a9002644a800891232244004488f911e002264cc7051a71313e3578c98811b02346274ce18e1633823c6c8710f1936ee1b58dc29b470dac6dd4d298e1234a216ec08705b906ae04281aa835b02140d640bf803a02fa16dc08705b507be00f81ee83e3007c0f840e3805a038a10bc02f042d08660178218893700c424d44678042119a232c02108c911a601084688ac302242b040418036010201fc01b007d159604485648ac702242b140438036010a05ec01d017936464368dc485eb0d74647408f811e0bd2666c3591b4502460488d90999300a4666457b80523322253c039094d128e01c84a2894b00e425244838052120a025c033009515e6048857a8aeb02442ba4577812215e206ac0910aed009601280d481b3009406c40d7804a035a06dc02501b50bce04782f285e3023c17842f7811e0bda0dfc08d037d011e0198046809300cc02441c1811a0702076c03501d903be01a80ee845b00dc1164229806e08a2078c03501e111fe014847e838702340e1422f806e08ba115c037045512160148484890300a424044878052121a106c0270419082601382088417009c1054207804e081a6d5c08d1b5536fe0128dbe879f00a41e742f585260bd2707c1750c9e017c1ea4e0d808a047a705c4f50bf5382627a87589c0f0ec467f4e058d521a8c0de85dc9c0727ac4244e018a9a15043fd4dff8fea150c3fe4dfd89ea1ec43a94dfb89ea153a6fcc045024137de3a78600922f275c48b4df584021b726f9c163085937c60cd8390989f20ec627883c9bdf1ddc3bc80609bdb2ec441d4deb84ee0e3a45bc8b700d937a624a89be9bcf14743704de58c3a378e1d388309bc3197c4254ddf816a0e9c18b4ddd8402376e13b82a69bb3057418b48b380aa264c4594dd78b0a16e26eac60b16ad374e35087fc9ba31fd428d87fa9b9f06542184dcd93be25f2445c88b0011372e16d88ad80aa22b4487494593aa25126e4c27d071d36b66d68b089b8f02bc18b494393b6250a6e2c3b11075370e39e8dc18baa209a4bfc9d712fe16ea6dfc0a902ca036a6dec045022d36ee02285d5023d36e6305882c9b6f077c10782609b6b011426c4db3852a0e3a6d8c27f071d36be23786da9b5b202c5b04dab831e058c0e04da782c60e424dfcda70ddd26be4df89ae9b5316145ab4da78ffe16f26d2c87b0ae61fea6d1c3ab181d36863e4882f1b3f277c4e04d9d88f21b6a6cdc397071e059c5e24c838f12320a4a4c9d912911006319883d0bfa17ec152816717c601821ffc40100f60ffa6b5c9e3133218746b588309b33191432180609b2f18fc32080609b2b195c34585290b71364e193832302e2035a5f2cbe500521b7a6c8c51b0ae9272e4e588049b1f12ac3424d8d83ee1b72628cc510965316601b8c588f5f0b943d787fa9b172c7c58e8b210afe2f5a6c4c72b0dc5361e52c80809b0b0be45814c1383d6304c6944d8394ea02026c0c1670c0122de4ec88b69827304c18a4c998dde32643644971900a25c42dc4d7f804a00a42d84d7d80da038c45e89bd11a135ee17c83149af316644bac9750d9935de3828461183312b460c859893531b244d489d713c620b244fc0b9113e279a6bac75f08c220b46b9cc6d0b3125ce4eb89729ae316dc25a4d6f93ae26a246bc9d711ad35a66b489f29a4f1abc3848d269a731d7c6358d39105935b64f1895593ae25526b5c1570d0d35a64da86ee99c31abc3af8ce09acf1e543aa4d6588c216826b1c365085135860f583189abf12546aec5b90dde356e4da89809a0b023c04683d71a0a10c25fcc6af0f2e20144238bf91399356627c87529aaf27cc3e689c5938e27126aac4950abe12b26a9c72d18ed306e101871f0dbd25de4bb8c1b062d354622785989a9f1e5c24a8d4d9946)) (q (ReplayFast.packedGroup 6 0x22c445b88c911d2397c2f58687024e396272fc2f90c1a1824673839b063635ec04a8343017d39763578e4d1cb720245c64e4d901639345824e5986ee06ac1a18d7a9caf28f4557895d168539365088a8d12b9253601883d9108e14dc4a6849a9c830224042868a9c732dec5128a9d166e257672886450c86232e5d88c27107510f64ae83d7087a232c4038b2a9197232c4038b6d0ca62de2465c80711962e0a71bc99b0b72362e484868491972d845bc8afd16da232c5714a0b88ce2526004894692131104294859b0b3202cc2558503129110f670d8d8b14162e6442589f113de25cc6508b7916da2e0c2c285b90b762d844c289090c0e166c2f48599012a10f427f84610062395a714c2f9130d362e70d8b23163e2cbc5098a55164a2bac5908607109639642bf89f1182e26146508d8b1a12340c2f585e90952116c05d80b31c71282e70d8a0b152e2d9450f8b5b15b2287452f8b5715e22d8c42581eb0b0a0be44f889ef166635bc6508965130a1abc35886b31ca218142f585e90256223c4af8e530b71282e70d8e330afa282c5138a6716e62bdc5c3860705f2212c4f889ef13ea25cc6508965130a266c2cc8d030b7211042f4868509fe12ac0598e4c941715f47148b0115ea282c526884b0c0e27c44f78973194226142cc8d030b7216ec2f4846108c6116c04a8e569c5338a44258b7d11962b9a714c2f90afa27c44f78973194225944c289090b7238a430385e90a5e38da4aec95d100e386c7208b23163e2cbc5098a55151e2c945758b210c0e15fc72c8c17130a362c2cc8d030bd617a4254845b017602cc71c8983193627d44ca884b108e1a1c0bf8533057a3886710812c9c7316e42dd8e390306261c09682fb111e237a72ccb1f16462c842bf8607151e29544be899713de16e42dd86850d0e212c423852902fa0af444b88b1129e25b44708e5b0bd626244b98d8b0b32396425484630f2e158a72dc17d013a05340964e59963e2c842bf8b230c0e362c2cc84a908b6126a720ce411ca9395e2978e39130e0bfc7134e398d5e1acc71c4e5590162ba2720ce411c9d394e2978e3909c21c5422f85010da1394641c883d078a2ec2727c80b161139067208e469c9b14bc4a4c4671282252444386b70935392e2dc85bb0a5e12ac34289951822212c724c3d91af9391e4058b0e9c8338cc7208e4590162b42721c98713dd390670d88cb1c77202c5864e2985f2261c357880916e9232e2bf82f90c0e38ec4be89970b7216ec34286870a5232540be8e290686232c2f5898912e638dc4b248cb82fa049c09581ab1196038a714c0890a5200c40f5857f1c821ac43598e3712de25e449d88a10bd617a46bd8127025613f47144e378d661ac435780310b32340c23080b31c6d390604481eb0afe0be44b28967100a262461288a10bd617a46818d7b024e13f405c839b1c7f06ac71ec89511d138ee303857f05f2305c4c289871212166468185eb0bd21abc35886b308c2118c05d80b9016604a471c85b91936265434286870a4e25860d584e112c223a271cc0310a5e38de24d8009129d38d630288389c67202c5854e3185f2305c6298987063235ec35886b3017602cc1cd888719ce38be30a8e2d88c616624aec95d1c57203c58a4e2789c23446447895e92bb386c5cc8b6114662de45718a7317062db45958b9715fa181c2bf82f912ba27c44f789f512e625944c2899b1c4e340a4aecb2b167e0be430381eb154e29cc5548a3514662c544ae834106a22b2405c8d109c530e6c5db4e278d621acc2f58687012e053c05c88870252389647281aa92bb0be42bf860703d6212c42383db07b225741a18e231332265c4b98ca112ca26142cd85b90d621acc2f580970a6e2eaa711c57f0c0e1a14343852b116223a40d5814d02aa17ac2cd8e1d92e626224aec84b12ba26644cb8917130a38746bd495d90960f641ed82f90d0a1a1c29581a5175210b44ae8399184e35ec27d8913127624fc2f486b109c1388646e8ba89c3f16142dd4e1d86ee17aa70dce1b0cb2198c5b34e1b96fa194c5b84e1984e21d5a70bcb790c162db270ac5410a92135a709c27f1b3538465198b7914e62a9c5c88ac90d0e1a140d481a70aaf15742ab8bc09b8b131426487f69b87034c1df83249ab3169c22486009a73320c030847d0dc1334616582cf03b931ae6f78752986f01fc2a2875b14020a02609c19f01dd2e762a484a680e7066c0a2406f80e601bc33d4a7d8a9a1ee433cc07b0cf519de33c807d0ced29e603c80750cf529d63ec87e10ea529c623b84d094db1c4c5c1408b8116012a534ca3515520182532c47509ee16c43a98a010c021df45ce4a6195c62cac57e8a4f1705016600882c7050201640054a5d961e29045744a598b5e05cc2d44a3999fa18c451c4a5785e60a7c529c2930ea9293e1cf875f148231bc4174a4b80ba0512523c75314021e4a521c7550dc227ee0ec89fa948307ac5f94a398be618d4500806094370c9c19282a10411285627b84ef0be612042d44a0589ee1132500c75305321d6a4fdc295040d27b65d3847d1ab107a60f48bea93c31c2460949db90e633424ecc70518d5005e518801693af287c4ec49d5942e275a4e9ca1113a9274651c89d2939f28944e849cd946a273a4e5ca3d1399272650d89ca938f28344e449bd940a271a4d1ca2d1379) (q (ReplayFast.packedGroup 6 0x647508e5080333a3c5188cc110960f5c17c8605106e15f47398a17085a10ac0d2829f0d0e2f244cb801913fa27fc73f4cc18eba019417c89f113de27d46b789171336300c74f86cb0ffe390471889fd176128c641d8839078633f47514a2d8ef62ce2514c1df03d6332c50f883b10720f0c67e8bc9005228a43718d890e3628c43cb8a2c980f1e5c59d4a1f9d4e287c60340638cb2018a603c0651761285e1b483531569019631c8cc680c73a3c17c884713e227bc6b78917180638dc660806300ca301c6bd8399107a20ec3028cfd0eba285c5ab8e9f0d961ffc7184c0787b6211c033806500c627c448b8e3711960be460189f5133627bc49581e11a0a20f41cc837f06fa05ec3438615180e339a682c1eb05f2211c4f88917180618145ab4cc19d1e211c4f8891711960be46018cc11996341474e8d7b06320e6441e883b0c0a18e474c8e9f1d353a9e3bd8a289d4b20ec41c83c31d472f24750c80b1421332e4058b0484771f1c11d87ca99831784747884713e227bc495891711960be46018cc1073235ec18b837f016602e409788e111b623940d58ccb19fa3a726e0c77b1071332e4fa899b1522225430a868699833a3c42389f1122e232c17c8c03107a20ec3028cfd0c72285c74e831901723a643818e9f1982009c0148cca99831c0c6398cc519822b0c1b48dc09d3f1c4c3848e9f0f1a20245164e9f90122e2274cc0b90eba27d44cd89f11ade3a6436884631c8238fc3434e9d83d63a6e4058b0f1422331274cc9f3138a3a644fe8b569d331d746398cc514ce2a7c5c08e978f921f1c16b8556942f18e450b8bb09d2b09d43aa4e938afa16ea748c57d12c93a3e5048a8508022b52465c2f9073a02ec18b4057887a015c4658b969d1b003c00580369d170c5c0a7837e9d132374482826f0706025c0974e878ee638e2742c77f0dc13a0e01e84b69c731c6436e4aa18ef62e1a465ce3911952a5e3b0855d0f8d287e3bd8aa08c4f07ac3684057887a015c734406f80aa2644313405786e6015c557806f16c9015e02b88ca91730adc45c48cb943e2a5c59984019ca218dc31c88ca80af0be41b9805700df18cc41c877b0801015e319883d10720a941cc837300ae01bc1e585fd1a0a048c740cc631b033a041bf44018c6620f441c82a51afe10046c0817100c22f8c30080a900e5360615286331afe16b42d885c90a3e120403084491b013a0649889f69cff07ac7184e7d8c0e15fc17c8c1f19c607840f3896f182e24ec49f89970bd617a434281270256110c27e8bb69cf7186430a8bbe9c6f0be471b4e7986321ffc2ca86cc9cef10ec2334e7583c2079c6764e738686307e05c8c1f19c5316e22186b311160024473896303561a2427e8c5a9ce316042c1888697672ecc0d5458d8b1a223a3b7c76f00aa26ea737c58b130d39b60d5868c9cd708541098baa8ab315643424e4d8dbe1b6c151820699a7334c2ba4e378736079c18a4e35849609240e3821891571dec4558d991071333e2c6858b02522eaa455c79110760a8414b86e10eaa1d6423a8547199d228e4b285e90bd61ad427e8527024e22aa21ec43d1c9a228c711cb1710162e5a5abc57d13e227d44b98ca11c6e2592451c8a31732228c70d8b569b17266c3424b5795fa2db45bc82f90d762d5c2c289f113ea25cc6508965133616e40188c9516c2181c6c54b57908e1e543bd8753107220ec5f18b569147386c4518b7d16ca15f471a8e2298c31e5c6308d1c9147386c4518e229ccb113c0ef86de9c471dec41c883b0db614745abc1750c91228e395873116ae2bc457a8af31cca2bec577857d0c0e228a5abc7310e361cac7118b57168e2dac5b4857d1a9d39665fd88469c471cc438d872b0b0a388c5bb8b751c97353c5a44e238b0a0be4398872b0d76392c71185b9192a3962711c97d1306305c4fa88470f2e388c5af8e638172181c2cd4e598b0a00c424a8b45169e181c3cb884713e227d44b989651336362a711c983193627d44ca884b108e39041ed83d90f2e2d7c5378e229c97161438d872b16ba398c5c48aa314d6181c68e8999132e25cc65089850b3616642f585e9017202cc0948e4a9c9b39647268e6990162c5a733cd4f16a538d6395871b0e622e545c78b55092a16e464d89951a3a1dec71a4e658e361cc457c849515dd398e38d87311699397e1b488269cb727bc4234a218ef61b6a4a7c009110e253c461849b1a3a18343048e5f03ce339a21ec373087a28845c28a291542257459c4a2186e610f45108e599c722e5a72bc3db07b22f0271ccb3f1a2328d4554895c9443386c5104a9981ea1a1a510cd1114422a645b7895d166922b645682dc9a2338e46888aff151228344ae8aec9ca704ac5db4d119a222b945048a8512ba2b52688c2f90b0a07ac72c8e5b1ca62e6c63189f11a222592729c2f90b0a395c4c389ef1ca5395e0f58d111ca7212c72b4d118d661ac4357858513e227bc6b78ca1130a16e42f585e9006232540958d111ca5396e17c85851cb6261c4f7884b1cc1396e30286af1cb6395c35986b103d60be42c28c6313e227bc48b8ca1125616e42dd8031192a20f41cc831b1af60dfc04a83430252397644588cd01c539660f582f90b0a163c72e893f12ce261c4b889951226260c4c589ef0b76325472c8e6190162c6272cc1891c8200c41ec88470a6e) (ReplayFast.packedGroup 6 0x24a4608899b1d520f641ed82f9073e186c75f46ed873e0be448b8ddf148238dc6bd8c0307b20f6c6a0882f0c362ab467388b3116e26e432e86ed070624c44fb88470f361db2376c9171806377c30d8ce712061af60f0826e8003245c1cf82f9062e178400089e713363adc761800113ce266c4ee8c111252245c71b82f918060f641ed86bd0dcf1974031852b0c3638fc34546bd873e245c6bd81e105f20c5c71b8ebc80030e7c48b8d7b03c20be418b8e3718060f641ed8d411bca186c5568ce7177e225448188e7119206ac05f8001116e19741378383125e24c44cd89f718ad1a0e2f0892d13c627c46a086bd1232244c48d889d1936236437686e7006200b401580ff0d0616fa373cc950cb2211c2f086e719023b26405880916211b9e1ec83db11622ea447086e68ddb1bb475bc80b14a11bb62f086bd1232227448989e31bca27c449683d907b6115c32c83df108e31c4373cd410c360e7c4178de507b60be45df81e7050e1dac1458383025e02940028007127e1ae437386ed04851af64f182f918063ada257caa70d7a278c48b89e7133627746088929194225542574ec788f61b8a762c3d907b60be41cf865d1d7912be1cf82f9062e12bc761c61d02aa3b0632c8686895f0e7c6bd81e105f20c5c71b85e11d82181430d84ae9d8329cc1ec83db05f20e7c75fc0631d7b3a245d446bd9a823794302861b154e1af448b8955194212ba75dc5ad16c112be55382f9180638dc44a88c9073e0c5c0578bbf14820f641ed8b6114e62e0c5d4865d0b62113c23d8b510aa63ae4058803d1d66122c2574eb9817e026c04a85ba8d7b325435e4eaf9236236407e46bd94e61af2754caad1d511af675789f1073e20bc3ae8d410c3637942f08eb71232244c44e865919f61e5435e81e70ed61d9c1458b8317221d544fd86dd0e061cb4125803d16a11af64f888470f2a24b43ae83d907b6178417c889511c21d541348383025e1af4052893e9d6f24b46a0861b1bca0f641ed82f9073e35ec71b8aad03c23aa64598ea907053abe5398a331a82186c1cf882f1bca17847574eb588f616a2759cd7b1c6e3ac60f08bb69d5f196449683d907b60be422b83df177e38dc14389130706326c0978e9d8b1202742dd4dc788ea16a235ecbbf1166225447a890f175226e44708c810f3604bc16e876d000a07ac35e821904852ab617c8e37062e225404b893791c204ba475cdc70b590f7e4f8899911ce0f7c5d4445793e2266447088db1162239432e83df8a5606ac345417b8bc20be400c839f08ae2df451d8a7b155a2b9c30b8d4113c627744f38973194224a44cd8e9d068615f46848d031506259421d80bb07be0dfc1be81d5111e237c097865b02f61a1a1efc3df119f06340bf868687bf340c05d8d0908762a0c2be82f907be0ad41c1812f11be236c467888f11ca038c35981ab0b7a242434643df87be24dc475806d1d5b06ac6ca4e9d8c2e35044f1891712e62ab453d8a3b05f20e7c6bd88cb1c6e0c5c5208b9903be07840598b870afa34244b2844f08761b7c443873119ce11745aa44578032115c74e8eab9c762de2754c90b04dd3a9617c89e313ba245c4b2892906fe0df40ea826f009e079c0978ea381660c6a739c2f9073e3a7c62489f113de245c4ef892b119638dc6a0837f0c3e39cc46d8ce69d3f0be41cf88b1116e238474f8d41105e187c3108ce7180b38dc1438c0512253a7e17c89e313ba245c4948e7306fd359e1348d669d3b185c6a08e9b93ba30446314e9981760c6a747c65d0cbe2b8c718c5e11c6139ce17c88cb062e3926059812e9c63185c6a089e3122e25cc17c839f186629cc5538ba911ba2a0c0978d058176330618d859b179f07845144a838b062f3a22bc0191982115c71d4a49936a24f2503c6691946320222bc3d907b60e7c30b8d4113c627744f38973122e3284608899b1a0a115c5248a8300c622dc48f8ce50689115e5248a0715060f641ed82f91af6232c18b80b3182238c40f281ed08ad341668283430c2e35044f18973073e30cc4ee8c1113ce266c03189e31942245c4b982f91c6207ac18d80b30cb215f42dd8e41005a015a718c6590afa16ec34285b9127e00b44844d058c2e35044f3899b13ba30444f18ca1122e25cc1ec83db05f20e7c6018d7b119638dc18b81e1016634126c4c80b1569341632c857d0b763904016845699832b8c6608b78998f09bc1c14cc187b20f6c1eb882906e6185c6a089dd13ce30444cd8a0d06820d0c5398aa7167e1964296c687108e1a140d2852d085a10c445b829d11ca0f4c0a581aa941b185c6a089e71336277460889e3122e25cc1ec83db05f20e7c6bd88cb1c6e300c18b81e1016629cc5538457887a018e32e8062887b22dc22b8ba8803310f400c8a0c955f2bec3cb8af88f2320f441d87911791283657f8a0d15d9115e6738457111528f6143838294631acc358888a941b2a245068400944b19647494019887a00645bd8b37153a289420040198032388a514c5810b06222a4ffc1db0501015e1ed8e488033015c21e801913fd287e3bd86dc93ff2d0c5578a3d0801006600c8b3f155228d420049fd84d21d5222bc58108ae1662038c599089e1b82031c52b0d09006600c8ccb06820dcc03880631d490196059859c80c701947508bb080333a3c0318a29199619645188a1f19fa)))) (q (q (ReplayFast.packedGroup 6 0xe84417828706f93be61ed83d917513bd634386850356141c71e40018002395477a45378a5614dc25a4ef78ed607a277ac00115f93bce42583d907b620c4416868500c60e842838bc09ddf172c75a4e9b8a1e15d2544ce5515f92586544800b001e00344e3400180023b7a296c4dd0bd100662f485eb024e04a422186850a4e2582000cec3000200642968eab1dce37567198b6c8a5b3aac74d83430682000400c86591baa3adc719860b1a82279c4cd89dd18220f641ed83d710520dcc720880b0a5a2c126eace9b06820d0c00c80010cb20f641ed83d706e620a470b8a73154e2cfc6a089dd13ce30444cd852c92c3166434386850a062582299c6171ba913f61ec83db05f22d845b68e1714e62a9c2bf86551a82278c4ee89e712ca24ec608899b0bd217ac42385330886049c44b88b112c623a427081ab09fa1a2274dcec31d363aaa774c92b1db13a6e00080191dd23a6c7738ed09dd33ba477788a113d23bc66a0860b1c653bbe77483d907b60be41cf8c031af638dc18b81e11c66182c32a8d4113ba279c49d8c1113363bbc76680b10caa390475b8eea9ddf35044f3899b13ba304475b8e259c82018c34388b702aa3892774c3d907b60f5c17c839f10520dcc5b6860b1a82278c4ee89e7122e24ec608899b180635ec71b831703c229cc5538ee91ddb3b340588eeb8caa018c3428ba9177e222c27e858b0bd13ba659f8b15154e29cc32a8ac906a214b2773c60b0caa3504654884a9dcb185c6a089dd182232ec4254ee389c2258c02a8a3f00113b8627e8684941b28345b0409d83060274097400180023b7e7308b989dbb1abc38486cc9db706145564ed9812e0e0c602c2b504dd00060008eaa931f0be41cf8d41105e1434602889302a605741bf8317122e24b248ac2f9073e3504417850d02f6224c0ac815d1bbe317408048938c4622544c7417b83ce38dc1458915049500060bd80190002224c7614d59801a267a449c2f9073e36b444983430cb2212c4f889ef13ea245c650892b13360dfc1be89df04d2048c2f082f9073e35046f2882f0c0a186c1438ed71d6e10fc40585ad0b5220246ac8ab5015e03142fe86010636274c2a281df0cf6077403d822c887f17347208a03087d3b5e2f08a3314e62a9c21f4ed58636025c05f4ed3801a2732449c5e105f20e7c74588931da33a2c17c839f1a8220bc30d8c050cb2212c4f889ef13ea245c495899b180635ec1bf837d03c23904767c8b31d9d3a2e17c839f1d153b2e2f082f9073e224c2f082f9073e3504417861b180a2a9c7658ed09d9f2ab44858ece9d9728cc765489393c6277448b8929182235ec71b831706fe0df4424884b03c2025c15b865f11253b4642589f113de245c4958c031af60dfc1be8ce703c22ab44818ecf80ce09ba765ca731d9510fe6738895115e236c4648e9d017e04bc18d818303c216fc2dd843f111d3a2e6f289e313ba245c4948e8a9d9b37946378dde9173197432f82f9073e3b2c4f189dd122e24a4608831706fe0df442480b111713b2e32e865f05f20e7c6a0882f0c3630145df88b3175226e4765884913e227bc48b892b155a0dfa765c2f9073e0adc3ce837d0eda24b448b8a40980b0be4602400180023b0e568880b15c536564f3899b0d0d156630d8558850b0724142826e8ddb23344738ba9035636521efc8cd07be2ea46508537014316fc2dc80a101c500060bd801900021bb472783431d6e0d041ec83db07ae0be41cf882906e6202c5078b0515162ad42e68827101219645888ec313c627744f389171822266c640852d1752181430d861d177e16b40f380af06353b0e381865906862ad42e68a8b141e0f641ed82f9073e35046f2882f0c0a186c3ae85a90b5a02bc761884713e2245c4d9831b03ce08d45df86f509322ea2761c7950f2e2c4c3a98ba70e561cdc27784809d7f226c4174d958d163654294858901c616fa75ecc8118af20445c546ed80320dcc0bd800116c20d0c5648659167e2a9c5398a3306820f641ed83d705f20e7c41481db122e2554650809513ba279c608899b0a5a181430d861d18ae2d8437681eb0636299605785ac812b0d041a18b6103b632844aa89170cb20f641ed82f9073e35046f2882f0c0a186c5328997132a24ac6088095108d29961a18ac9154e29cc5198b6114ca315e2e58b5118ae3ae64628bbf1d7238fe0f3831a98af239c5d481ab0aa61a2a532c343154e29cc51986ed03d61dac18d8bbf112a239c5d488c9035602fc2c48d948ddb2d845538a7314662e0c75d8eb5015e16a45a8831b089e08fc0f3823d177e12dc2a98ba8812b0dcc1cf882f0eba350430d86051bca2d840ed8ca1122e2b2432c8b3f154e29cc51983d907b60be43ca80951706115c2e587550ea6022c13489fb09ea0e0c37081230b4a17f433d819f0362045a04ac1eb0ed60c6c5df88951752232429b80bf012a16fa22bcb61155228d45c18ebb14ca033c06285a90eaa273423e827500c1076e58a8ac90cb22a9c5398aa914660f641ed83d70bc20be41cf8373125a278c4f88d6b07be3504417884708ae181430d875d0f2a2efc143876b07062e0c091812f14ca17f430080930eaa15144e681db04f60cfc074800c800312bc000868390162a2a000c5e10d06000475b839f05f2245c18b8ddf1af6078471b8c0307b20f6c37689dd13ce) (ReplayFast.packedGroup 6 0x228e4058b128ee3211c425880b1626283c5458a510f36228c48b877091470d0c5f981e11c6e0e7c17c831707b20f6c7668ef90aae12bc744861b1b1624ba3b8c3d907b60be41a18ecd073e26644f18e411a8220bc45b861b0ece3254673468b8afa16e227ec55f0f2e1f1a257c34319d238dc5df439b85f20e6c71f43df8002006473481db90da332a038c5c91d6901be78985fa803300645718b7900de0d0c0388b6103b62db427e8ee683b72de430b8d4113ce266c4ee8c111252278c48b8973073e0be40ed884b10920dfc1be8c490cbe0adc71841db954e29cc5198b7905f20f6c1ec86591c4a018c18d859b179e3be2038cae3003201bc1a18b79073e19640388e171a82278c4ee89e7122e24a460881da812b1dcc36d407195c600640378b79068619642c7839f05f201c44f889ef122e32844ef892b1a82379430d80951df63b5c1bf409580322b8c037807113de277c5bc858f012901c6571801900de2de41a18659073e01c46a089e313ba279c48b892903b7266c42583d907b62a9c53982f91c4a018c343831b1df222dc0f081e7120a23940d5814d198d01c600c8ae300de0d0c1a08b790c3a186c32c884b07b20f6c423858f154e29cc519839f05f2076c1ef891719423ae2037cb7915c60e7c17c806f141a2d8477286171a8227744948c1106fe0df44248071109501be5538a7314662de4571839f05f201bc5b68e170caa3b9c6a083db07b2278c4ee89e7122e24ec608899b17e60c5c71b81e11dda3892108c88b1df101c615b8e8e80df163c2578e8b0b1e12bc765401996f23bfc000806f15c62e5c038834106862cfc438865917222d841088b3f13ea266c4f7898513e225cc17c868b16da15fc3038019130d1a2e5c58a73155228d451989f1194227bc2be85b9130e12543578b5117062d5c3bd86051e16309c23c84ef0c131b842ebc9fb0eb108465b08a73146627d44cd89ef130a0be41088b6d0afe181c4c38d170bd217ac68e84db025604a45a88c5b17061dec3ac871d093727ec36e42118dca17845b089f112e6084430c80bb1a0508465648b61154e29cc5198ae313ea266c4f7892b13e2328448b82f90afa16e4749898708820374108849b11ba02742eb839b03ce0e0c18d826b17a1175e73d8236842312a42af808b0bae325c345407180de3bfc5b08aa714e628cc5cb8ae313ea266c4f7898513e2245c4b982f91196084465d8b6d0afe181c73e89870bd217ac26d812b0252316c5c1877b0eb227ec038421180023bfc0378b970cb22b8c5b085e1167e21c45c88f1b17160be44f889171196084471b8aa714e628cc4fa899b13de24ac650857d0b723a4c73f8499046e2e0c30286151cf63c2c6738ef90732236c04e837e84232a9c5398a3313ea266c4f8891712e602e418b8319073207ac1088b830c123c3467146099cea16442ae86848937239c4a5894f093508462d0859d0c2a39d2037c6591dfe27cc4e289f1122e0be4000806f15c62e5c51a8aa916da08445648f1b17162cfc4388b910c121c343cb82830736079c16c8d9906361f343e480af0abe1d8c5a88b830b9632ba304caa714e628cc5cb89f3138a27bc4c2892b17221c343cb8585130e345c45186af0d6e1ad430286091706339c4598f0b110e26e43b8839902563a5c1ed837e914727d44cd89ef130a27c44c38d170bd6228c35b86b5025604a45d986889a2f183478b4a21977e339c5d488870f36137c29d494f93ea266c4f88ca100d23ab211bc6870d0a05f40d5855d1c7908465b68ae300022cfc438821117160be44f88917068633a471b8b910f2e2e443868aa714e628cc4f989c513e232844f785850b76261c06f80e10d6e1ad4510888705ae339c2ae87cc84232e445718b6d0b1e1b9411b8b9113e2245c1a18e3719d22a9c5398a3313ea266c65088fd13de0be42c285bb130e16e406f80e10882288403582d7129e0784108824294432e441a180f3154e29cc51989f5133627c448b8e110aae18243458ce701ea3c1444342378e061c5c5368b5108f62882037cb97162a000477f8ae3167e21c45c88d7f159218cc4f989c513e226cc6b7881117161c343cb806f1a2e2d442af84950f9a08dc37a4d178b9630262d48eb5089e30245c1406f8e1a2b245538a73146617842c789f1122e0be46b08b510abe12544f889171c6e27d44cd89f3138a328468b806f0d1605f42df4d618b9616b475a80af1ac22e0a037ce971dea14340374d1793ea266c4f8891705f20e746ec8d17062d35fe0008eff0b1e17845718343167e21c44f889171c6e33a407986331afe27d44cd89f3138a27bc4958d6f1e323c0c78ecb8b1e37204458a4f03972238dc5538a73155228cc17c870d0f2e3c0c74b875d107e0e64613837f09f62ab278ccb9101e62a9c5198067034e3844345855d00dd3c0e5538aa91466163c1ec8e1100de13ec284850d184e189c781883e9dff3bfc5bc4f17824e17aa77fc0010cb2211c5cb8eff16293c5601e84b29e27066c3004f1182ca02a40124f0f90960f641ed82f9073a376471283169bb30be46ec46bd8d7a0e0a786c6051e171dec41f4dd9873a3762784c1ab0aae1a2a783ce7b17513c160f0831899d30be41ce8ce89e071dec5c14f0181120214041868d0202235c4cc4eff967e21c45c88efd8f2e315a4fec9fd070539b62ab8e6c9df7)) (q (ReplayFast.packedGroup 6 0x365c3e785510d593a6617c839d1d313ae617c8e3711960c645decbbd19cd3ab623187610c4d126e6c581bd154e29cc51982f91096211c58a83d707b60f643ca87970f360d445d48b8b085a126c1cc86ed1705276e5ff83c513b53aa61a182f91d4a211c4f889171a222d8405c826b06320e640f58bff17053a9677e8b149ae3171c31485fb0d4a13d427780d481ff33a401e8e370cd619a475288490f3a22c45d488e9095e06b42ad8d7101fd3a964228e570ab61f1c2858e829cff39fc6c54ea3839a09ba747c5c31d1718a475a4e7f972e21cc59f4e7d892a39de37787ff0b71355e3ce82d71aad38c630e83a31061362e6c58e551c6139d61d08e6d8ece20ba722cca112e63a4c07a8d029a4731943af8d2317d52a664f889f512e632844cd8d0315323a4a158c2b105760922145c2dd051638fe1d0882e9aaf355c4244e3d81c616ea718cd8b15f9389635b82130de1126e3bd871d09361d52708c4491bcf14442404d8b80023b7a6bfcd951a8135864cd868899b718142d648a9915222ba4a7c94f095932ee6f38cba998f157428587c68d1b1a340c081aa99771b8436e87d90e5a2e9c23f4c6f8afe1662548c48d17a128a631985ac944307541374a1d8176117472b494b87b60f6445b89690c3e188472b8a3f0ece0b6438b85610f951bb60f58ea314611af617c839f04d6187c3108e57073602cc02b8e9288d322cc485839f05f21af200cc39f1226228460889e9108e3504417879b0c3e18843b38e56800300640008e3a87bf0f641ed8d68847b0f641ed839f05f20d0c2578ddf17e60c5c77c8893115e07840588555111e122c51040038a221802000c0191c8a0f7c1cf801905f20004001823d1dce11a443b8b330c2e35044ee892918220dfc4258c491092061c75b8a91056d11a623486590dd90ade17c89dd12520df415b837f13c6245c4fc806d11622ea448588e11d4a160c514812f03c23a62376c39f05f2212c4f889ef13ea245c4ef892b133627e46a08de5105e0dfc1be8efb0dda186c30b85330eba09a44578b5f118e1d7c5ad8bbb0eb213bc29b81df1da914de36e86e10e6211fa234cee7073e0be4234884b0a6e185c13588b998de350229bc3430a6e0be47668ee7143a297c45c4469868614dc17c8ecd073e27c44f7891713be24ac4fc8bf31c6e35041bf837d03c2186c767423d847a332a135c34319b508f643b823d08d2252c72786831d6e195445182f9073e35044f1891713f2277449489730cba0f641ed8ef91176237465d80b3017604bc1c18cc704d628a444789651a5b10ec2cc4cc785f235041cf83db017619741ec88b111d2278c48b89f913ce266c7364cbb93f233024a5c6171c9d11a61cf82f9068614dc2348a5f0c2e02e46a086e798de0c5a29bca950c2e02e4780446985f20d0c7668655073e14dc6a089e313ba245c4948bf3062e38dc234453785f20d0c76688450cba186c30b8681143a252c5af423d9976358475b8cc713ce266c4ee8c11108e278c48b83d907b608f41cd8e250c2e2c245af879710222d7211eccc713ce266c37689dd1822211c17c839f13c6245c4fc895512e634b472786e700a202ec18d823f047a07840f585371afe018c77c4d7f92e6250c51489651cee167a29bc5370b3628a477c46e785f20e7c48b89f907b20f6c3738d470d0d34b630e8d2c9ac3331c4f3899b0dda277460889e3122e38dc75b8d608ddb2a5430b86ec9ad33a2477c4d61873e0be448b831713f23c3c42383d907b63894696c61b0c2e395c3cd8b5e998f0f641ed839f1a823794417861b0c2e287454a8a5f16be1d9c72b88950f3623a442389f513363c2265dc3d907b60e7c17c83431d9a32ec4f189dd13ce245c494893b1822266c4fc8bf3062e38dc42381e1017202c454a8a5f16be1e6c77c8e571d1218447754cbb85f20d0c76683d9073e3504417861b0c2e182c50e8a9514be2d7c3b38e5711661e6c485884713e227bc48b892b0d7b2fcc76d86bc800700640018cca992f1e7c2498d691901316e23d85ae97a3161c2dc40038cb2000a5e7c005012e0e6c1374bb384721f3251fc2d90ece1f224fcc01d003e0c6a4a6c70d1d91252e77c8e57095e0b643b38919138a1f2a234c1e11d89000e1ef8019000611a44f789df1de11dc665085c088d311a442387971d920062376c089010a1a222abc84b07b6253402b85c088d3000400c8877114510fe6a08d2d0d09000e00c800110ee163c1ef839f0ee2252c4f889ef13e627d448b8955194226cc4ef892b138a266c6a08de5105e181430d8bb30ece1d7c21f803113f228fc001802b148a299c45785cd1d6a251452d84690abe1c5c258443f873e20bc3b38d410c3618146f285e10b1e0be42ab8ed106fe10fc2d680af0636007c11f82350472078476487970de21f3435a8089115e3a744474557873e20bc3b38d410c0a186c6f283d907b60e7c17c86ed0b5a02bc18b831b003e08e42ab823f02aa1f322abc0890aad1bb62e68e410dda280c5df4bb385f228bc5528ac70b9a16b4057839b0636283645981eb137326e43b6494f993625424a5c84710ee228c0aac7971d91053602782f902aa053435e831a8ee317841ef839f05f20d0c766877113e227bc4fa891713be24ac4cd8bf3180638dc6a08ed103c2186c1ed83d91c823aa23b8c01907be000443b85e10ee1) (q (ReplayFast.packedGroup 6 0x78411e89dd0cc624a417c8317015e38dc1ec83db154e29cc5b68a1116c2232c3348d68847b38dc5538a7314660e7c6a0882f1bb21d943348e5681c70df46b3884880af0b641cf82f91b1619fc59f823d172228cc5398aa700ae212c4f889ef11fa245c65089df125635044178e7506fa0dfc3ae876502a62efc67388cd11b6115c1a18ac90b8e2d84071809d1d25015e5538a73146613741a18ac90ba2171c5a88b610afa015c4f889ef1942277c2dc84911d9d015e00c857d108e1e5c3cd839b1d9e02cc4f1805712fd13761cf82f90b662fcc18b81e109ba170c2e38b5115921c5c01e84af0f3615542488847182a12d2257c3d907b62a9c5398ef908a322ec5538a7314660e7c2e185c716a22b2438b80b1095e223c3b2855b08a220bc6b68e82937314342abc8b31371115e0a982f9073e27e41b98bf3062e077c0f08aa714c22efc673889512d6240c46486dd04de1c0c033806b05ae355c1598aad0ac20924307803d1da1110e47b802b1c6908f66c582d917220e7c17c867f047a0d0c5198a73154e2b240de8443109627c44f78ca113be24ac6a0882f1cea0df41bf875d0eca1d7c1348153177e339c46688db1206038c449809d0eaa15f42e087590a8e259422081d511c609bc37282a90f71038e6508585025204ac4b280e303aa17042208886888708f41a18ac9154e29cc519839f06e6110c48988a1003230444f488471a8220bc73a87950f3618143ae875f1806115c5b6444387b20f6c11e834315922a9c5398aa914660d041cf82f908862d842be855713e227bc4f98ca113be24ac4e28d411cea3b3c310861f0f36225445988e111a2242c71e860f1daa0c6a71ec57d016638f276ac2f9047e078411c826f0f9a0e0c294809d0b81155e2be82f9108e1e5c3cd839b015e02cc0908057009612a476789e3194225942e084410aad3b3e6a08e750d790e6e77c839f05f20e6c18d81e103d61af46a089e312e625942cf843b0d711af6310861f1cad110e11e834315922a9c5398a3306820e7c17c83730b1e1af45b6844313de27cc4ef892b138a35044178e750c22184c3ae875f1806339c44a8b830f36240c4648ecf063602fc0028ed89d9f077c11f82390dc21f3423d855516a1110e2c288470f2e1e6c22180af023603742dd897d13be350473a8c0288873be41cf82f907360c6c0f081eb180635044f189dd12ca24ec35c84430bd1300e30886131cad1af62c78b1506862b245088629015e033c2d4831b03be07ac5c18e8b08fa29a435e89ef13be20bc3ae86dd10221d1a35ecb83108e1e543bf8456847b0e7c17c85b318060c5c71b823d09ba212c4f889ef1942277c4958d4106fe2a9c5b086210c3e164c3078ce70b76236c04e44dd94e61af42c28aa709ba27bc4ef8d4119b7183c5b044dd908e1e6c5f981e11c6e0be41cf831718063be45b088cb0166183c72b888b1a821374527c9dd127617a235ec3d91c6e0be460186bd13de277c4958d41154e2d84310892f8c3e11a235eca73154e211c3cd83d907b62fcc0f08e3705f20e7c18b8c031df224bc4be8b6111961af47448d4113fb24c44f4492f85f20e7c18b89df125635046ec8e888b670e7c17c8913114224a460889e91096211c6a0882f1cea1e543cd875d0eca28cc5398aa71cae054c4fe423d873e0be433f8317015e284411e884b13de277c66d423d85f20e7c18b80af17e6078471b8c030b1e0dcc49789ef13e6277c6a08a73154e29845b686051bb218442d98ce7112a11ec48188c916a23ba411e80be925f0f645f981e11c6e0be41cf83170b1e293c42387970f363b3c5b68585125e2a9c5398ef8925f2314482826f1da20e0c496892f12ca262c35c84430be13b460958127017d3b3e423879b07b20f6c5f981e11c6e0be41cf83171806377c0588b6d0b0a3b3c4ee893b14e62a9c45d8e57111e18442964ecf85f20e7c766c317015e336e66d8d409d971674762cc2512cd3ae60de86a695b315f456c4ea98cc62cd2753c4bd088e120273fcba91df2355a508c6290b590b6616c8a111995394635386ad0a82035256ac9b3194239f2508c2d91b1628447344a85983a1672013ccfd004d284643c8a0999fa202c508862685b30b6456a82d915ca362c4398a09150a189e72886411d510b6659f82d91cfe2e445cb8d8b1d4e189a756cbd912793a9e5548a350cc62db43168e509d4b27143e340878112021c3e64d1187b21e744244c358f1e30d25dec1bd06a210b24edc16b0d59189e6c58b511d8a2e0c0f58717154e29cc51982f91a222d842be846113b627c46b78973122e259475686270b3a3a6435886b30ec62ef24edcea5108d00a622e84ac804f1aec4ed802700523a9c37042d9967e39fc16c8eb9172d3b165548a3513b53ae65548a350cc610045b64ea99ca237b41e18d9699ab00c401685bc8937140c72b42d99cfe2e445cb8d8b1d522b240de849b05b227ba24dcaa9146a212c4238b1507ae1e541a8842d08620f145e282bf14ad0b666c582f91a222d842be8ac90ba22aa451a84a9134e314c4c3849b13e227cc47e89c513b60b623e7c05512d90b6656481bd154e29cc5548a3514660be433f8b8314da07ac35886af0d663ab475c83411d320b645df8ce7114e23d44b58887008202cc66a831b05aa0e64122842d04320f5c03585611aad0b6614182d90ec6) (ReplayFast.packedGroup 6 0x198c38b803d122a278c4f289dd11ae245c4aa89c5182203fa07bc019114603dc17c839f047e278c48b89f913ba304449489e5138a279c11d834307b219fc75b86831b1208e43b28767047a09043328ef91cae241405d814d024e0582120c67f047608fc4f189e5138a27744948c111d6e1a0c11c87670eca0be41cf891713f2211433482430f9508f6328823c84730be41cf891713f225cc42283d907b609042958ef9129622dc4b482430afe09b42b087171b4228fc11c8e99177d09b6281859884870f6c1ec82f9073e245c4fc884512963be44b9857d12ca090c1ec83db116e25a417c839f13f2252c2b08717147e167a121c0530ab508ee42283d9073e0be46388eb70d0608fc4f189e513ba245c4e289291822232c5f983171c6e0784059824304da08ec3b28e570cca11a2136c97307b20f6c295843c8487245c71b88cb0c1e24ba11fc6831d6e31c433340f79146006407b8343108a19441cf82f91b12393c4a6823f13c6279448b89c50cc638cc5088629015e0c6c11c87cd0aa2332c43c86a2847f19446a0823d8c0a332c43c8eb881ef0064451839f05f2393c07b89e3122e0c5c0578a110cc638ca07bc6831d6e31c442283d9073e0be433f8d41105e39d43b280f71bb2054c48c8913136a24a41c186691df2241413781d5039a24fc2da86f71d9103de44986651cad01ae0428a7f152a15545494019873e0be433f88a30032212c4f889ef12e6245c4d989df125627e46a0882f1cea0df41bf87650ebe054c341889511662efc67388e1121625ac75b80f70c1e01ac10c826f1ce2019c3ce82b312ca04bc00380b311c61c3437a8e7f0ac212ac2ce4219922e07840ea831b0b262592035c06900d62f3c09740f79d6e054c3418ce713660be433f8ec911261c343cb8e2501ed0066451801913ba30440aa884680330f641cf82f91a8220bc73a87651d6e31c434180190c26300c4598ce70f36242c423894d1d9227c44f789b312563894137838301ef04ac2f288870d6a259200cc39f105e1a0c6388eb70eca39d46a080f707b20f6c10c86210d7a006444a88b311c2242c3cd884713e627144f7892b13e226cc17c894d1d9238941378383025e02cc18d823504721bd429487cc84331a0c6388eb705f219fc449815d02a625347648797108e27c44f78917136624ac18d8e250706223411c8235047e1e6c42389f113e626cc4e287cd0a521bd476440f787b20f6c1cf82f91d6e31c434180f713c6277448b8929127630445f983171c6e211c0f0879b175224141378383029e025c5df8e8911161844667852c81ef0e7c41787651a8239d46388eb707b20be411e8e57112a22bc459879b119223dc485884713e227bc4f988fd122e32844958bf3062e11a40f08ee90c1e223c05f858b09be259422086b50a7608643e187c5049203dc2de423d87b20f6c17c8dd902a62464489889d125230441c188470f2e1e6c3df87bd047a09bc4858907088601b211ec1e1039a090a02bc2d9073e362c02b8b91146629cc553823d0736198c2288343159217442e38b5116c219ac334826d13ba0adc614426d8afa0e7c17c8d41105e39d4310861f0ebe22544578bbf11c22ea468889f113de32844b2892b06fa0dfc136812f013a001c2de8495117d11461cd8aa714e628cc1cf82f9095e278c4ee89171252304422b8bf3062e0dfc6888c4916c207840c38451175112be26e839b954e29cc519867f108a198c1cd8343159217442e38b5116c21c5c3348ecf13c627944b989c5147e252c6848a1d1a050f7e05d8e5687372a9c539839f05f20e6c4f189dd122e24a45f983171c6e07842578b61119619a41ef44af8cd212ba1cdcaa714e628cc1cd86678cd23b3a2aac0b904d63174661439b954e28cc33f8b610b86171c5a88ac90e2e00f448a423d847a15543318b91154e29cc328839f05f22db43358669073627744948c1106fe212409182b7123a2d821cdcb6d167e0d0c56481bd154e29cc519839f05f235044178e750c0a1d943af86a5170615441cd8621112a2efc4708ba91cfe344411f89f113de245c495831b1c920dfa2aac23d17222a9c5398a33073e0be42aa86650cce16cc4f189dd122e24a46088bf31c6e0df468881e1111916ce3338665073e0be46a08e750bc61844309837f177e24c45d489f71a2115565c88aa714e628cc1cf82f916da15544f189dd122e115c18b8b61015e28422aacb9109bb2a9c5398a33073e19fc6a0882f131e1d943108457122619ac1cf82f91ce62ab46c08d1088af0e7c17c892918220dfc6888c49030e3a7a11ecb91047a115c4f189170cc62e441a18ac908ae277449489e5138a278c59f81bd108a2a9c5398a330ca20e7c17c8b6d0cd2155426e857d127e16cc12087650ece1f2e72b8e99047e2eca2d9c57d14e62a9c77c8b6d12e60f641ed8a330aa21a94317862b14d20a0c2ad859f9df20be46828e568ab7237417c80510a06167c0598e89025e07541c142418f8e09043e544dd96c218a426e4555967e2a9c5398a330cfe18144a584dd8d4a15441cd8b8314da1d7c3e34457954e29cc519839f1a8220bc73a875f09ba115c5c1423d97222a9c5398a3306e6298411e88a113d2350473a845709bb2db43328c0288af181459f8aa714e628cc328839b0cd21af21cdcb611d7617f47458f11037a35c211ec39f17e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2e0c1cf83d905f20d0c1458a41114208fc123409d86e620a41e6887b07ae28d45548b15013a2b242e885c7037a0d440458b6108620a7417383d302ea05c408b80dd01d2039c07e89dd1a82183c5b681550ad619b47024155801a003c01a40fd96c215f45a88c9b0b7a125462b409d954e28cc1cf83db05f219fc1a1823d017209ac489891b114224a461288d913d23504417860f0c3e18843ae82d916a200f466180fd035a239447388db177e027451e404b81ee362c1b9823b105205341e6887b07ae33f458a804b02aa0dcc11d8829029a0f3407b8d8b05ae090a0aac0f71b160dcc11d8829029a0f3443d8cfd07ae055458a804b80962b220acc1bd0241055607b8d8b06e608ec414814d079a21ec67e839f07b20f6c17c867f01e6011c0aa80b904d629cc55389131236228464d88d913d235040ac86050c422d4466181a5035a1a9c4728651116e1244345415581ee362c11d8cfd01e6011c1a1839f05f22d840aa8b51007a05ec4f1891712aa2fcc18b81df03c202bc0588aa714e628d451985ad0b5e18f42278c831c722e2c38784b30926123c108417b96c209044898c9b073e20bc67e80f3008e2d840aa8b51007a2c545538a7314660d0c33f881117161c3c0bd826c848335041cf860506860ada0acc39f01ee362c6a0882f0c0a1d74120414d84760e7c1ec80f70f760be46c5814d056609ac0ac8b3f17062284123887b047f27a42b9882f0eba08fa159c3d7056505661cf83db05f219fc05c826b1226246c4508c2513d23504417861f0eba056416ccc11167e21ec5538a730d7612a42b9872d0fe615f43ca859d127e211c21d84670cd2250c77c42d7873e0f643dd82f904d628cc5398aa7162a2cfc5c189131142091c43d8c1113d215cc6a0882f0c0a187c310876b0d46395c3288ebc85672cfc43d82b282b305645a8414d847603dc3dd8d8b029a0b5c1458ac90b8e2d82145c3d906862d842e1828a85af2cfc1eb887b056608f65b08343073e19fc2e18b1516a200f411e88a113d220bc16b817b0e1e315a16bc8a113d2244c64d8aa714e628cc78e826d9a8200f41a1870f04da245211ec03d154e29cc5198343073e0be46748bf31c6e0c5c0ef80b105ae08f46a042d7873e2fcc0ef8e37154e29cc519867f05ae20bc11ec9e313ba255460887731c722e2c387849504790b5e71b8aa714e628cc3ae850d1c72224c7598e57171616142458a06829b2cfc07b8d8b10f60f5c0a682b30487362c07b823b07b21eec1a18b6104860a2e16b824786860e7c17c89191226228444e892913d23504417850d14662a9c5a88b83007a07ac38a876b048e092c145890d121e240c5df81531d460e0a121c24305b218144f18d4085b30d0c48b82d794822e0a121c57310f60e7c35186510486246448988a117b230444f48847105e1e543ae87f30e061c8c6048b8a84870d0c12142b785f223aa0a6c0f71b1621ec1eb814d05672c545de8ac884870be41cf88ea829b28d45b08d8b01ee33f407980470476053445089e91a8218141cf882f0eba09045a8839f114227a441782431a8109b63308c02848718141ed867f14ca056655383431236236464a803d0a1a330c78d8159035a2e2c473870f02f62efa120c87b19fa15cc39684d70d5a1ff43f986dd0a9606d417382ed001a081a0a6cd8b01ee0d0c11d839f07ae0be45f989f9062e077c0f080af016209045b08a110486053471c85ad0c0a35044ee82f9193624fc1368b6d0cc616e40188495091a1244551821084db2d1c5498a5b169a1ad43308210829b33f4641863d0299090e43d8cfd073e0be450885ad0c0a18f431d8d41190601844ee82ed1252304421782a70d3e09a43fc83830f2a211c2f38b6c84831cb462a423b81ee362c11d8e69199621d4504423b81ee362c11d8b96847f09ac05c8913123630942be893f0b3a1abc66b846117161fcc3918b50847b12d4259852b093508ee59f886f155228d4313404b837a0d44218829d07a605d40b886ad024215cc02542398ae21ab210cc1bd06a204820a6c87b190606ec0a641d58afe17aa0e5c2ed0ff105562b98c00829b10bc3f586ac81ef0064761406b8f3612446a64057863639241c1402b839607c200cc2d91b16015c00c88a3005631c4341806b073e0be407b81eb0e261d7c41789e313ba35bc48b8ca11252304436886cb06360dfc6888c490b2a061c66a80ff8dda2ea207bc06b073e0be475b80f713c627744b9892918220df41bf8d11109231240c38797056e2ea42f1857f12ca075469686b881ef3adc035839f05f219fc6a08e750b66187c310889500aa2efc67388e112da19ac334857d17521e7416b8d1113e227bc4f989b312ca24ac4e2837d06fe0864159812f000e238c38687cd0dea12542b0406b98e201ac75b867f01ee27bc0aa884881ef0e7c17c89df125635044178e750b660dfc3b28153112501ae0358809154501ae38687971c06021a015c8a300320e7c17c867f108a03dc2e985c50b9e01ac0158343157a29145018abb0cd23b3c77c871713c627944ee8973122e27144948c11129628fc11c8cc10eca0f7a015c2f9073e01ac64a80ff0cd2053448d88a111b227a4767802d005629140b0c0b901f905361ec83db073e0be413588cb17e60c5c71b8a4503c202cc35e8ecf18da10f207fc2f9073e01ac55e8a5f168a) (ReplayFast.packedGroup 6 0x2eb26c4c3470649360617787f49ae30f145d84d6d974e379a6b4c27f0eb13536193832302e235326b3c3231ab70ecc1da80609aaf0c9c19186dd0dbe05c428f8d4d854a018269cc2470db92f0e3a582a3178630c2691cd230bf617f427a8141151a34b613e838f05a21d52691cd2304fa34b42fc84f5072206845464d2d8ea618042a681411519348e1ca85f90eb1346641688310eca0e8c6734d0587220e5c0ba829700c116565f88c9b19e216e42df879f0ffe161c2c4859499e32fc464d8e7699d30d841b1804699ab176402384d2999f262c4fa4cc58a4205d4030458d8b161632661ccc30c8230ec60a83b91075330e41e883907763052660cbb1079220f2656c5b10db20ca2159cd6f122e0acc3664c998ae6170c3514c8f8ed233c22a9c5590d0a1a1c2a9815717812a36546800d0016003c4e94c8390e20bbc3fe4a818ae621ec35646d18042007c368452d8a5a17f24deca81001a003c00589bc8abb157430a8a6497a305c4012497789923322444c461111110de21b8bd088d325dc234409d92ee0272245c977091505564bb8154986b25dc61a44df92ee137a63cc9771bd925764bb895c848f25dc123445792ee115a07ec97701f91e464bb8790880325dc2004c7392ee3a32638c9771a7122ae4bb88aa98d725dc709407792ee01da53cc97714f131764bb8c6a947325dc51c407592ee01d201ac977006901e64bb8078806f25dc01b403992ee00e2046c9770119315e4bb8d98989325dc6414c3b92ee365a618c9771b35309e4bb8dee983b25dc6c94c1592ee31ca604c9771861300e4bb8cc4980325dc613478d92ee1e325e4c97717912f9e4bb8be6979725dc5e5406192ee01825e2c97717892ec64bb8bb0978f25dc5e34bef82ea05a41c94be98a3e12025e7c663108d2ef62e58118976b144427c4bb3852e1d6249cc93910da273255ec29505012ab614a8328955305ac2174939878224e441d4a9d82de07020a3c169028d2a560b98a85864a0ca41b08208927325dc49c8bb113aa0f244e6835d10da20f4534c1730649189e4bb862694cb19643424a6188c6116c0c641e997d607a4530462790e6189a530c1e3176d29161a7833e947b02e435c4a358e72209a45cc8b917e528763d9879a9357065c07647158faa1aa235cc71508c226ac35c4a15892a161432985b894131c2424a84611e29280e1d380b5063927e63348c8093ef021c00b47ef885a10a43f7887c93d316144f446b983d61ae44008bec8d63115435886cc93d3198c2dd49c38cc6212a4e0c5850ca616ea4d7c54b10bd263e2fd897b8a9a1d4a0c0c17f0302212a48dc22b059e246a4bbcea1146925361a483268a5314a42b2494b8c1e20c2499c57f0c1e166a497c6171a8114d629a86ee92370b1c3aa491585a21012486c1e71d6123f605c897719c923be30b8d0891d721dc39b88268d7307ac38a86b891c71b9c41748d9874a39b246bc8711a31233632a884b0bd60f5c09183909197187c41641598ba6056245fc32708120ca2446c1a51afd208620886a68753225449983a88fd719d42fd47cd828217f23e5c3b1071d1f161d5838e8f870b1417947bf87b637823dec5030a0a3422035c66900d51e7611083e9067d1e6e13e87548d7f277c4168c17130e1afc2cc47138342066c1c946ed9ce223bc0f746bd8d621acc44346b988c22fb418c87ff15091a0e4bb85a08d031e5c6d04667892a00f438180b90afa2464489891b12ae326c61288d9096a337c2cd8cc30aa2194430281a50bcf1aa441086a48bc73abc18c45b38afa25ea2cfc99713be20b22cac6f301c239aa2b0c4630ab7116c5db4555927e277229dc1a50d0d14b62a2860089bf1dfc3be806089bb0d8c257c0d10649126e6ad86f289231cdc26c448d892e12645d5448b878e0f240304469907620e41e383c917dd115e41d88390dba05d465644518afe398a221c13b0c01110622384a6887715cc356439b87220e5c14b83d485b30e4414b839685af063c35242b79ade245c36582b390020c52157ca110c523c442fe8a150c010a360ca81be851713fc232426d9d5a1b22123c2030efe1df4191832702e2018211eca9d001a002c4e7423b8d660bec4b2418d83ca2ed20afc3a50ed620ba0a6c6b305f6261a043c75f0d5e1c143cb823d1092211c0c6823b029a1bbc6278c99136226cc0108509134e277c4e18beb105e021c3e3815f051a339c2958243916e08fe75b8a72829b1e5c11e88490476211c38286af0ebe08fc4e189c11ade277c5f586c918f220b4417850902be0a340a682418d062a9a0a6c031029908fe3cb823d108e14d424a8031109208ec0c687050d5e1d7c04387c7116e25a411f86c917b2279441685050d02158211fc5350a0619642b0423d8f2e1c14357875f13e227bc4f98d6f1366277c4e28beb0d9231e46328d23105a20bc04387c9051a1424156815f1b9505365df814c84771e5c382875f05720abc63289af0f91084618b8c1d0b3505ee1ad8c8e829b14d40c68ba881ff02c417e831681fb16b42d78175187502766e18be8809708ec1cf882907b20f6c1eb80f705f2362c1b9814d079a21ec025809d146628d45548a73154e2c545c181eb02f62b242e885c7037a0d440458b5116c210c42308715053a0b9c1e98171022e037407480e701fa05544d289130a4a03fc366417b8f76)) (q (ReplayFast.packedGroup 6 0x3f2614c838e97df148414f806117de0afc3ba82f28f7b0d9c215842d05d205bc03040298f7a00a27e3c0cd06493f161df83bd00c13f0e2fe85fb02763f0627780609f7f0ee46f5428d8d5a0a343514fbd870a0e0417f830107460e845db4fbb83ee1b7a7dcc63d184d3ede0fa83229f6b21b44ae4fb384f600327d8c86112b9089e113821d0e8d1fb63f686a69f5f0ebc1d680609f5b0eec1dc806086df0c8c1b78328998721bc6614fab84fe07727d4c273071d3e9e5d8883e9f4b1e9c3d4800a9ae32de43038b6c99fb33f46b84bc399fa2f0a662ccfd198933a667e8ce89a0b33f46824d4d99fa35326b3ccfd1acd335667e8cd4998733f46614d5799fa355a313ccfd0c4d11a667e8468813b33f404e448b99fa122a61accfd1869137e67e84de98f333f463c495d99fa2572123ccfd048d115e67e845681fb33f407e479199fa1e42200ccfd080131c667e8c70915733f44554c6b99fa31aa62eccfd18b9003667e800c801733f4005400f99fa003a62bccfd18ad312667e8c48987733f461d4c3199fa30c2613ccfd184d305667e8c14981333f46044c0399fa300a600ccfd18011e3667e878c979333f45e44be799fa2f9a023ccfd008d012667e804880c333f40304bc599fa2f125d8ccfd17612f1e67e8bc69f470a441d44147872a0e3c0cc81469f4333f431a863100c10496457812511753e7e150820c9f3b33f4245883b05460ca2769ccfd001e3b4a6c1ccfd0ce619d46c14d3999fa080c69c4f9b8d4e1aac28c80d49ab733f46ad4f99854a0a8c1954f97819a0d6c1924f9599fa2ec43aa4d9f99fa0eec1dc838900c22f2427785fe8e2b1f4c38a4d5999fa003c6ac47c79b3e1f1a7c9c1691e6d37c60d08df09f2316b42d885c309013e3e67e863b0c7a01827c6c6310c013e2e3ac875305960a027c4ccfd001a002c007899c9f0f21643a94f8585920a027c1ccfd0c6e18e42458c78998333f466088389f0333f443684008f0b33f43c28d9d08ad3dfe67e847b1d6a1b6c36f8a590a420a8c0304f7d936a27cc3cb8cfa946b0d9c43b8a349ef733f427780610c5e3de609a85fc9eef07dc6684f37832e3cda3f3c6a70fce1a927bac38d0eb13dce0b581be9ee30b4416487549edf183c4164f6d82c61aa27b5c13b07293c7e39d8f1e9ed3143c28d87529ecf06f435545db808a176a7b2c73b0ff93d8e0ce80ac9ec31d742a887f28f9f185c32c8d150afa27c44f789f512e632844ef899b1a12340c2dc882d10622994231815b09321dac3e7459f8ff61fd42a8875d0b3e1a1275bceb71ebf33f412c80469ebb0dac6fc4e9b8a7a3a6a6bac57d1ae93d6e06a86a29eb3362c5754f57810e2bea7aac29305e13d4e67e869b0376309c3fc4f51814604b27a7ce450d0d087e10f82629e9b261c4f7884e9e970a841c741d383a609ba2e0c66b109606242e04f4999fa13dc277813b028601845e180769e8f33f439b85730b9e23ac351836906ce011c24884d7088e15ea7a2c461092a1c1c6274f438ca61a127a0c57d1e7f15544164f3d964a07ac5694a5d94ba2b4279dc19d07f93ce602d864e9e6f02ac0a24f358e0e1c145a74f33963e02e455b415599fa002c0aa45338a662d643078b66977316040f28bb89e633cb430185fb02d23cbe28c864e9e5b14f428785769e570f3c30185fb02d214743274f2982e20f524a7c57d0e0a1254230855f129e337a793ccfd001a003c00589d09e4b129c791c4d509ae145c2424f21808a099a78fc04504c93b5e1678c7399fa31ca735c533105924263ff890880970c0c025401984620062701c7071c0503de42180f680030c0c000464b99fa059403046478c8e017432542379c8208da025c2310095006642180188e231c4476b4a61803e2982246c031091903de18180f699771dcc65d4001908600026cbc02f1cd5351e2728d96810b02146a34c378a9a30da77bc7091ded1e761a7879c851710e41454f1d900e3982510c287144127fe16389fe957b076455e453f89aa14fc26c4f1999fa0034005800f1345361e67e8d86935702ac4d54f17818a02b262cccfd18b131ce0068c729e270ec441e4f0f83be113c3714f0d88f616c2784c3d71091307600881fd18393c1e4cd8d1c99e3196424a84ad19e22542782cc171a113c0e4fd838e9e031be43aa4eff8f323c1a77ec01302893bd64fd875491c70e7c4714ef18cba3202776c39f105d3bae101835906453ba643b8e5e9c071abc7014ee783b20822772c27f0ea93b6e1af85cb01a237e276cc9850bd13b5e230861713511ace35981c70d953b561ad84ae9da3346c4264ecf9a66212275ec61710593ade248844109ad3ace35786f09d630aec5d44eaf8b0a198c66f4ead85021ee43aa4ea380220512750c84b031216ea74fc62110613a362f4882d09b61d743a94e8b8d7e119a744c0e10cd616ea73fc9f1108d39de4f889ef12e6277c65885989ce731b44994e6d81ae0ca2731c4f70bf539260d386869c87050c1ca47cf8f9e158a71ec96b0ac526a63af89a89c6f26d44f98cfa9c6b15f46af4e138e1633d2702c1430c01380e30b8461135137be4d3897c9bdb0be41a189e09bcf161472189c29bc330446224da18242047c05380f09963113c658882c9b3703442d643198d9a200418c4d9989ae110426c4d978efa11cc3a9854b0899364e1f08d8902ca) (q (ReplayFast.packedGroup 6 0x217433981cb07f20ff21c4c57b002a30dc00740178006147475383890992132c26390870c5218d42d386331f4211b400b840d14363e841f6905294370fb44058a1a87db01f403d83ed20163a5250dc87d14360b442018e09139a002c6fe84f50e82180c174834f1e6e04746d58bb30865382613a8e090019286e7b88f3a881b3e8431986290e6e1c8c39d8813081a1ea43d38fdf07d63e240068a1b1b153f7e7ef83ed04ea40b40fc88599b162c6a206cdfb1d2a0fb47ef83e9039640bc7c4840d064a362a1f6c19d2101005e0018389210e11b47d086330b4e131c28e8ea70c0a113c381908310b20fbc1f6908b0e4e42243da800d002d422e79d87b520fb003483f4f3b9bf63a5483f4859901e3e8442c8f3a9f0f0e7c5764f3b9d2a3e1c7b885f707fa3cec83e50899bf63a5400bcf2700163c6400b89a113531abc4d45087879e15ec009885aa107000c1c484c70a3a3a9c3d28ba7090a169c7d08dfb1d2a420c842c8650395420e1fc8f7107fa3cec840c19920fb02b403a43898a3a121c70884810c6a180c0098388a0a73dc420350519f8a0c927efc403110234861688fde93b721dc0e5485b90b6180a4cecd0916c1216e0b4838983320512001d053133a000c36b8f711a4211d482b847b08fa216c1c4907300f241fc395871b01aa1ee43aa827700c2205440d867b13b616b21c4c85b1ee22f6c7e185fd00f209dc1c48755054e1f74805c6f90f71216e42d8fc31eeb09dc42c87549a43000c7b8899d20a6402c0d090731a421cc423789cc9a43402c0d080031ee23dd4829906f0ea615340078d2120fd402e0018f710dae26748298e6317b617ec828807909de14dc7694f7590b641f2525cd5b0651000e4ce8a4b107e0ee41dd838900060182525d0831496415c4ce90811ee241cc8298f7508da268403c89cb13a2402c39b8727002e021c78c4f759c223dd43005083a0ae26748408f7107ce19cc6c35081a0ae26748298e6317b63f0c2fd82771c2241f43aa807700f241c4769507da0a626745ed8e6307ce2752525c99d20a60f3c8228e050bf6292c3a9885d0a9a003c2418079139a41c639b87270f71292e1688ba700ed2676525907d08ea414c82b8f710dae11f44ce8c3720e2101c405907f80162732838d07d20ae292c82986d708ea11f442d899d9ee20f5c2fe85fb1c16048c0a284f5133a016c0b38f85107e1d544e8879510b2100c20389cb20e2258481e892b13de2122690c72b1a4141f65258f7120a641f40d08c37001e41d439881a10016003c4e6507d94963dc48298e6320ea1cc482889cd1c17382c0055075a0de41d423f507b9cc61b5c2fd84ef0a6e2732525cf7120a6292c82b907920f6002c296854d20c241dc6b6507b9ee2414c525905720f6101c83e846d00f2202c769507d9c2218040a2805b1f1541ee8298a4b20ae216c83c4d6d9ada1d4a83cc5fb0bfa38448309077899216b282fcb8317322e5c82f8b8a94970f3c8229049149630dc2fd4a4b879e292c300507580be3e2a839c00b0a8a3812695cfc51a5541c61a3809d06450426084825ea0972cac5cc904b15c520862098820a0df1444224847e95cb2cb45cd8ae500322bfa836cfc506513b167628d08a0d72cac57e82f906fd3cf679e8aea989f12546274a1b868e286a834c6930d2a1fe2833c35f0649419626385170ae9292e007800b14961212831c8710ff14186054903ea0bf021c5c8505d898e145c243505b9ade1b2282cc1f9054d415e0d09050a0ab06ec030427984f20772829c98f1ee200340d08f71001a41460cc85fca09f362c595504d909621248128797204d412e00c8afca0930b443a9504790f61fe2822c1a1033217fa821d0431b162cb2821cd8b165e2c9459380871651410681a80d303f2018281fc165028925ee2a2897aa07b0be4646503b83ba203c116498f89ea263a81cc57d16bd40de600883ea06b3f14819c347064540c62be8b1ea02b40545ad502f8826103c3fc502d83ba0ce4409502b86c23eda814cb9b0cb22dea813c65916e940965ca865916ed408e5be8b5516ca2e3c30b85b2a0432e2424a8b4ea03f08b40ee501d96fa23bc5b2501b8cb22de280cc83f10720ec444150178cb22dca80ac61716e5404e191832906be035a808c5111ad1403e262900d8a2e11fa805c0791da540260058ed293ef27dc4d0500780c213bc62e50058eaa1ddc6138f6b9ab63daa055c197015603c2801c4950afa12b44ac8966a003017402f83d29fff080c1ac832a9fbb00347ee423990f608e27fec3e908613fee177872504c92ee65f68a830b422ee42cc4dc18c6637027fcc7f90fe60afc149872f05e13fde62e8c271ad93fd623584d30a1e11327e3c0611f8a3f1a10fc1f5043d32d62b98cb487f7170c1fd4ff383fe0caa746c9df130a3a32729c1271ca53fc616682289fdf0f3c26943fb8e3a3dfa1fcc3f907f6361a4fec39f1dda27f41bf4fed99ce236c0964feb86a20cfa7f4c04904bd3f9e171825e9fcb13dc3a94fe387c20e427f0c0d50d593f7e16187f89fbb002c00789ca91e323c44574fdb89ee3e2a677c43509c114a63028cee896f12cc29484b69fb3011c26b4fd780c211f42d44fd593be36e27e9c29b05e53f461028d4d0dc13dee3388f7a9f9f0d940de811a9f9b15f44b84fcb85820bca5f7c52110da2fbc217816f00c2) (ReplayFast.packedGroup 6 0x3862851c21b03b942863db908500ed38262bd8485079e017402f8e08977b2d8c57f88ff1595094654e8aad2122094482f41c3977a04741b281c2a13f01ec3dc9052a13b17ec27a85ad20f237ec84dc07b0f71094654e8aad2122113c38182510c0a424a84ccb291a822bea84bc7b704e21d5284ac13f00e9424e5c18b97171626a45c842538ebe3bb2128c5fd0bf62ab48488a9d0e7e13247958477000616b483c8dfb0c9602a40c7875100ea07cc42881dd04a609442188b3ea1231ca46fe908f1c22120451c87531f1a01743d9819b07e92ab654e8741211e42442d38fa1101a1d0482586f90eaa0a5c5565091953a1d243a084c9211e11dc848880d209616b406580d30df229e474a8060a1232a743a487410992423c23b85ad0df237ea847cdfd0af612141e7805f0eb201bc7d98f8aa11b07fc191508b90fe1aa40c781bea0b32c3c0438b12a05b2cec59c8b411bb7021c59e4d6d9dda2bd242cc48b10b12a760018d6d167e376c28e857b1f42005c240897705da1c8c8278fc5153a40b43ec842b068e204a816d04f1d2a01d469582950ea92a7628e8fc50af63e841768017000640b43ec842f08560d6c54e502d8a3a15ec7d085a70eaa0a548364ddb967e35b4816806f09de0f3c70889770992376c3ee87512112413c82c85aca11306d4540505981a6032c7e2806120b201d26edd02d00de384426484ef12ee0f3c6b690530bfa16b4338904f01a6032c6ed502da05a25dc39d805d00be14447048a38a10f0e7c1c1502da05a1ea47d287a720ff00344e6502d9d4e132481684770eaa16b478084f5210a3d54138907ea10b3ecc3aa5083833e02b2840c2750eb1414e09a813f1bb7376c030502d879e1d4a7c1cb4319f62cda7bac7a91b0d3d560308281019201da780c5fb1a421802753ce110e8a1e8c3a94e0f890a0f3c02e805f0bf63826300807300223e2a6b6c7a51ada14742bd8fa10902131c8428b3e9adb1e940018baf1ada131c704886510be072c3fc867505ce1d5400682809c1335b439d84c709921e943a9875509de0f3c2d68dfb10a61fe415f8f549bf717f483c864b0152376e74a80749adb1e946b64d9f9b0a2ba2690c19b20c128e67088481117f14742fd48818c6615ea1fbc2e70ff10fd60058144802f18a42bd4003802e0e2400142f786ba0c92001c2f7002e000c28e838d07ea1b5c38d85371f42201c42e43f58006147417b838d002e3a9c24284811f42131c393885d07ea0f9c1fb88be871b1cac39b848085ef005c17b838988921d647b88ba7071a180c0d08388867309dc3ac42f7802e000c28e82f71f420ce4440897714721c7c42e4a3980060bdc19c851d110225dc00b84810e5221747d049778e5e1cec24048819102000c17b8fa1002e28e423d89770e8d28e6001801705ee3e84440874112ef09dc780488180060bdc7d0801714721b5c44083ad05da376a440c00305ee18cc00b8a390e3218a419c8fa1110225dc03f90651a4128e60018339002e1474240872314720f844094a39800614742408723098e0ce417b8fa10c6618a400b88811a4225de40983f304ee1d6427a8d868673000c17b8629002e14741fa83e707ee25dc23d83390e3e1cbc2bc84a3117d0ce617b897708f60ce440687468673000c17b801706723e824bbc003002e0f9c1fb83f50a3a3a9c24084c7117f361c3dac6730f6a37ea19cc2770f4a1d5217bc003002e14742bd8cc90dae1c7439a872d06720bdc317806110bb3dc413b87550eb2104e27a87b885ef14742098f7108060bdc40944cb833a055217bc3e105ee0cec265864f1c1e04ec0b98395015a09fc4e644138a3a286c6b3864f08d2104c441479197920ee43c84339800615ec664872d0e6a1b5c00b851d067218bc7ba806086730fd41f382f710ba0ce4265cbc91b3e376a19cc3f707ea193c09d902c802f000c28e80170dae3dc482484cb06721ccc29b86290b4e202c1ff88bf0b47362c58144cb802a216c61b81a1001d0ce60019049099618a419c81a11472153433d44cb80060fb482480171ee21b5c28e8cc9098e1c7439a872d08063e0c317862d00c2204c82590350996414a201c5f30ea615343dc43ed8b4625da19cd049002e1b5c001851d089e3e0c23d85a71f422c547b8870320a6413c38f872f0af20fb47048403069e0ba4251833904be008c0058dfb0f2a2e645a88b8b17222de42af8cf0a0a70cbc1934f838dae1474664871d0e6a1cb4409904b206a286c4418f82a093201c715485d8be621743a9502f9656350457e502d8c0613d48044f839f06193a42dc01309ee216a601c86d1805402e5738b0104d62b327ffcd8b165d3f7e31780609f1301dc8044f67963e2d9407b8af08d072cac57e839f0d053cee19483230696035a341cb6116562b8c5648afd01720d0c17c86829e6f2ecc4188b969767277460888491731286e0b98175065121567e28ffe8823104420986aa899721fc35581931ee6100c16682c905860a9c1e680c3081b077403b43fd90c2300a1fcc8671ecd0cb61a58326802f000c00b81a10be641241968ba707131534007432d8006005c2f9904903420e247d08e090c66169c31485f50a3a120426584c707f20ff433d8407080629e46fe854d0eae02b455e8293065a0cdc695825f20850ff642e8a3887f3068470483f9186e19ea1fcc1a110aa)))) (q (q (ReplayFast.packedGroup 6 0x181436b844f0c9e2e5c5b08d0912e6278c50d902e844f01641f6851d04a21b5c2278629199212f426387350c522e5c31780610cde181459f886707f21aac0da86831f8a0ca484b87b50016035a02cc25100b2089c41f88590e3e2cac59f86270782362a437c6f90ea521661288059044e20fc60288590e5e1d2423e8c01167d216641c883f180a1d1c3c6886f14ea144442c4c058e6a11e4396848b18022ebe5a18b1b01ee2bb23f8c7f1086122162e38d9a90a33bb457c47db873202bc19447b7965203dc57d469b965a2c8c30b8b1e86df067c1b74693a0362e621b7c1970bfd09c62be8b6484bb428c423422784ba094402c82270e32204a12ec25104ba263c23e8059044e1b5c00187b706de1a4c3aa908504e219ec2fe436f931e0dbc43d86930eaa421413885fd0fb6072c14b82ed0d3610ba3edc2811eaa0b9c83485ac8d271ea47d2907e86df263c7ba8755210a09c42fe836f0b5a1ecc6c3436f8d2a1a4c1b74271a0f631c413883f48f6f094412e847d00b2089c39786d705be2cfc81a904e86df3fe43aa42df8ce217f4829818f0fb21f6c354425d84a2089c396906f20ea1d4c3ac87a700de3eca113c05904a21b5c12e822705be1c7438f8dfd10a211f43db8dfd06de1be4842904b1a5627323dbc2510dae016412e822705be1c7c6fe80030e3a214423e836f110a21f437c807b20a61eda442c6710bfa1be4829436f86de412a3f5c27105c20a9a3dbca57085e06542fe42df844e1faa085cfb30215089e12e805904a21b5c00187b710221d1c3a482df069e11f4113887d0fde10ac17182e900c237cc0d7852d1c11089e3a3840d10ae22145d782271f6607725d7c035006e291216fc2df0f6e0164227870316a22de45c58b991722157c3cb8cf0953b211c43fcc0716791a5e84f906085bf204402c887f0f6e097412886d700061d1c3a4847d081a215c06a8a9d0b4a171c5d786971b0e0b2c2fc817700c209c416f82a6975f21fc2fe86a902c6422a54ec5ad0d5a3dcc08780c502060cfc113803692b70d2419147b780b2094436b873508f22cfc81a904a84bb01641288b3f04ba1c7438f8dfd10a211f43db4853853a0f4a428d06f00de37ea12ec25d0fd701644094749a0de11fc83a87530eb20b2c02e80110e9201f43dc425d90222cfc02c82510dae000c42887eb0e8e0d3c429900112b6097427a875314fa17ea4adc07d00f6427c3dc85fd0eaa067c14b89ff067d214659f805904a21b5c428874710a64004206885704bb0974442c34f001608843ce82e301ce3fa242bc40d0ce2427c2fe48539f8a25342888f0090a3016459f82510fd71cd423c87b79f8a412a206c4f50cda17ea12ec10b1f660a5c7c4410b8eaa3b5c20687b880b3016441c8853021504fe1be8185025d042e02c883f107217f42fd81670a22018414b88511f2904265ac8af511fe2b02040c383180a0dfa02cc0590cea0944040880d00f601f436b844f0e061fac2fe8511031e04fc82980750f2a1d4442881dd2076083c39a80d50d522d445bc8b8b1722157c24a8c8b0de9020633a87eb0bfa14443d2905280b309440018a9d08fa11ec02c866f0bfa02045d780d5021242440a288671ed904260058139212e0182040c66f10c6256a02cc251153a11ec23e86d700062ebc707880d1a7e1d1c040810b00161edc84b87b305c61d5403085ad00b204e4084410b8006094436b8a9d08f6383c4078d3f101a1d1c0408baf01e2042c2fe8857210a2732085d061028a16b40b3816304ba177a040cbaf110a424400587b7212e1ecc3aa885f13fe16b404085f90213177c0858109015942468508d869c1f2a745d7906504a21b5c3d290850eaa383c2fe88530ff23fe417682e70501383e3d28755210a41ec8488c709be7059c6f9425d86ca045c12e842897ab2c1c66f8b10953b2a743378e0f04a12a761288003089e2ebc6fd84791a7e383c42988570bf242143aa8a9d0016425c15f8061167e2aa40568b9701ba19445bc8b6111de2f547494aa982e22aa2707cbaf1bf611e42fe8e0f10a242143aa907b00c2424684b83f4a0f7016c09c8f8980ee0a02707cbaf0006217c3db800b001a41ea69fcd3f0bf537ee83790750596003254ec6731f110b5e215842f06ca36aa0f7c8f103dd09461288881153a383c03784ef1c2220fc60084c9098e20e46fd88830ce20b5c2fe4dfb84a22204707806f079e38442648a29107213bc33a88511bf5383e1288e0f211f189c59f4e0f84a2220454e908f0e7e383c23b883920f240dc4298882814f029c01a4e0f9102383a847c251110237f48479079101a19ea556c61716e91d260a28fb30a9a17fa128c251002e1d243388a390bfa132426382d68e932a741288aad0e92417a83ec33f10251ece16584ef210a1d541388f5485971d4c16587588e930944853866d153a005c84790910e92132423b907d0f6642143aa82711eaa16b2853c251002e17ec83c83ce955b005c3378a390bf617f426484c7079e1a940c7907884a32a74556909104a2417a851cb110f2e2c4a4fbc00b1e4e3c6400689f71fb93ab613890a300ed38260068eac9b071d5c03f828084a32ab48488a9d0e7e132425e8251098e1ed422787031c1219d45958b831b062e5c5c58b9121261edc357875f0c0a421436485ad139a2f6406589e5214b3bb457e4e198f6e) (q (ReplayFast.packedGroup 6 0x267652580fd0be6113c5d3897b05961e540078d25133936ce53a883a933b19d432886051732211c4f889731339349652580fd0be60b2c4bd800f0cea2e9c69286f91b05349652580fd0be60b2c4bd800f0cea18cc5dd8fa1052a0a4c14b827708da11d42d38195174e1e543288605000629d4753842f14f2301e4a68b0494f32d0434189dd1822211c5cc4a4b81fa147400185f51a0a01624e3c5c50fd9268e3368671001d267e58686171611263e1d5835d071e0afc215488585ce10ba3f6c7ed0d4903f607e8449071516962be8cde8a2307ac571439b8a8215343fc438b80de263c112c2cb001d042e405901e81fb169402c888501fa2f6c2fd85fd1f8605041c582a1100e14441c684f500b20e6c112810a873714441c684f500ee267c3aa40fd8b4a301c4428059149603f4001805900e614442fc83cf1c223ebc26485ad02e20e6a07ec00300b216940398731149641bc28885f9072e3ebc13b881b073605c407e488580b2000c41f88851bd63f0a4cfc7b920e21c6c70848858b4a201c442800300b236c42d2899f14f238144048d3e933f221400180590b4a1c6c53c8c8a910b000c02c8db10b4a1cac02c87371c2238144d08739133e1c844d1844f00e6271c0f58edd134a304403c807714721944037838d00be017469245a580b2000c4428db3000601644428e0f0b4a000c02c8a791109383e6b485f91a89349670790071a4a3f726d9ca4b0a2234ae52585f91a8a0e5c13b827d00c205c44e6908320e533266c18a798bf20e42525cd2b0c01221602c8fc304ee17f40a085fb09ea000c1c78bdb054227346358cd100190b4e10d82d2910305041cb486f97b627322d2ce051399089613c82250019120e1f68b5e851b09cc030407380b2000c039828d0a3a169c7d08d5b1b66292a146c5a5103601cc2d680cb051a01642d28881000621bc51c8807090629e2146c5a5101201cc2d285c51422032c0698003100e221402c8881190e3324708848100be145c6b48d3f0e7221d410482f50519332623b87371ab601847d48d3e91031b5c23e881d1acd169602c8073110213242d28cc91c2239b2769c3ab1da9332636b847d1495220603985ad01962734241c05900e6000c2d680d32022120a437c0d308ee120e6ad817b9bd60182039c059000605ec2bd80731991044e1948113064505ee02c8003110205ec2418ed30e6e1c9c7028c87100e21ba769c05900062204736ce051ad22732437cd691a7d1ed60a086710bfd05ee02c8003110205ec395871b1c0a201c704417b80b2000c440886f02f509e613c800c82f71b5c02c8003110238143da872d08fe01740bd8e051ad227520bdc3ab02f639b2707c7a5200d1ed602c8003110238143da8e099ad201e46c14dfb8cda360e3a982cb0f711ed602c800311023814039847f0a2e128c3da82cb1ad201d47694d2b87161d62039c6d708f2356c03948818a220f3c6ad86d700e70e3c1c88a4b04ee192a02cc059004a01cc4408c07902a20e2039c059101234ac02c8025180a301c39b838d1c22017402f851d0bf6180403780730cf6004403f87a71bf519e603f8678980f34ac0128c05180e3844240805d00be14742fd860100de29f4039867b0022360a6fdc2810ead34fe03b807900ea27da603c0590e7a30146958025208601646038d3f0b4e1a5e7d0881d0d2e0a841924d55810e2c9269fcc0708ee13242d680d300c2032c6958025180a427453c8a7d1d2934ae02c8c070b8a284401280171a561cdc69f4d2b80b2301c2e28a11004a005c6958d3f9c223c02695c059180a1cf4695880b1a6b33c458c4d2b980e11dc02c85c51422000c06980611a560d747e2887908560a6c1914d2b80b2301c2e28a1101a6009400b8d9b098e20541464cf18f662c0a603c059004a120c39387370af630141e78c8a8e9329f43a9402580b200943a488151b81009602c87330dae30143a480250b4e18a434b88579016168a3d9c0f715d11a5e40e8326804b1d2423e80590e621ccc38d872b180a1c0c6038cf1101634ac40585ad0b46263c34b85fd0ca2035443c88570d5a06ec0de802500161ecc3ca8b19108e27c469a80f7160534d65778ad515f133c660380590e661cac6028cf09a5717142d14cf190162bb458180f71685301e3a4847d00b21b5c603835d1f8a0c8a603c0590e361cac6028c0719170b2c4c78d34980f016460286d70e561c6c398874908fa13d406a881b102a20742d68d9b0646034c34b83d1051a17f414b8a7d0ea91d2602c87310e361cac6028cc90e9130164038058955b226c364446984a22d721f6cb930c2e2dda128caad1719089e194832306c6035a02cc2510dae0164113863319921cd43968c05209618b428e846907da220a602c251044e0ff459f422780b2147412886d7044e1c7438f8cc90b4e18a4603880d044f089c02c851d04a21b5c602872d0e5e33242d38629180f2cac6c5906d167d301611380590a3a0944227870317162e645c88797180a33245a8862916f2157c5bc8cf116a1301636b873520962cfc1f6d0351629089e001805904a2089c1f6847b1f42169c28e8605089e301c6028b3e980f2e2c5a8849516f22e5c38187471722157c256895313be40bc42a8b3e980b1e9443281cb10be150483246838d0620c242ccb8d17262dec6aa8b528d073e1c58d43ed8a3a) (ReplayFast.packedGroup 6 0x3e2c27784f700c2273409c80c7015a204c19a8bdf864a0efc59f4a4381a632ea4dcc1390bf908d64f287730e5a1cbc3dd8e0f0e062e5c11a8b50912f225c4b68ea4846b2bf459582f9073e2b8c5c586bb0096038c48b89b3092a2f7c5218afd16560be41cf8aa71466212437a89ef046a277c495831b205e3bec417815d13712f7e48b8bdf17e5038e49689f101c53a9e1cf82f906f9290e3ca8a429d4b12cc25a85030ac93a5e335884e9c1f1b4c0014a3f9f5e3f8a4f2c31f09be04ec0a5877f0efa383c3ae87031d4a1cd45198a73154e2e2c5c88b99172e2b8c3cb8b3f1cda18144bb882d1a622de44f2865f138a28fc74b4e6d9f5e39b2752c13b0eba1c0c5c58b9117322e5c5a887971d4a2cfc7d78fc30c021d3c27a86750e260f8c8044ea58c0a25dc4168b7913ca157c7524e6d8c021d3c1ca4e19875a3f22707c773063d34ae7d085fc999326745a94c8799be268e2be8b08933b2d1430b8b488f2341cc5ed431f804a0c7c37089a30f22321c6fd899d17923c2c1dd806109de3814704499d854221744ce8f0a990f1cbc3ec8ef48f231e4441c49a3990e08145e4431f804a0c7c69589a312f633247b881a1201134ae6b4827f1bd613bc27a875503f601843dc813b1ee235124d1cdfb13462732664c97b1b0613dc2f984ef1a5633224d1c143180e2f6c301885d1ee213bc27a80611346002a6fdc4f7089a1d4c2a58d829bd735a413f81dd09ea1d5416787b89b6732ac4244cbb9f4216c260cc5fd0bf604ec2758060980f050c5ed82d90722180c7d0897702ea144c3274c0592ee29d635484cd0d4d0c7e3cd88670e5e009453a9009028206840cf8d45045630141c8831f0dc130160d086e100e727ec0398206863f0c7c83e4a7986b63f1a53ac79b10ce1cbc0129009028229d4370820503fa17f43018f7b1f4213bc27b8d050c9e27344d1c19d134529d6433879b20121b840a089fb0eb229d42778fc313f629d40308175072929d61508394934705cc056479b8f521e6a4bbc62b1fbd22167a5820690cf13d43d387528fbb0f847f5473f87c6221238dc6290b511be62d485b101a2177a242c7a1116d0f5602f8f38871b072c030422585420f5207ec143175901ce150839280b3003c0a08602804b000c1c680590df22e9a001c003100e0892001c073000603f428e8485004a2f241128bbb052e20ec4308b3e844b01cc00183cf01fa14742428225004a180c31c80130e36051403e8d8300e6000c1e780fd0a3a12140128bc917760a5c6d9471b80e6000c1e780fd004a0ce45e444c997162b8c5c18d2715f90096264880700491326039800301fa14742428013090e132482e83cf044a181422787031e56180c317802512ee05140c786ab10c6424a012c0fd0a3a01cc0018485044a3cac31783cf0c06004c24384c920ba25dc0a2807d031e1aac53a8d828007000c40380fd0a3a0894039838d004a1124001871b0026180c0b4873e8daf206c40a8f9a80070e34012846f00e603f4302844f0e06000c31686d713462e445c58b6116a22de424a855f0afa3062001c38d004a11240098073044a03f428e80030c0605a40a280610c9e063c36b8bbb052e0a4c59f8867085d1b5e1c6802508920894301801301fa05a40a2807d1b060e340128449044a180c00980fd02d205140c780730a3a018436b800319762e9c5dd87dd052e10bc59f497780e603f428e800314f225dc3274a798c5e26740304a4b9ab6089a1c6c0fd0a3a000c1c6806112ef04ec682438d81fa000c4ce407380e6201c1c6472783fe0c9a1c6c22501fa0e3431a872700b2004c22486030e7f051403e8d828e4f03f40018726871b01cc39587371c22089430180fd0a3a0e343148fa100061c0c5d38bbb05961e543d387dd052e003c0c78d251f0627c44d98b3116762ce416bc6af192101ce07e851d0006292c039873f08da25da039c07305ae268e3d28ba692ef01644bb8fa080e703f4001807314961cfc23689a2933b267419c4977867217dc682407381fa18cc52586291f42169c302807305ae11b43a28449174e2eec19c8795052a301c3498a7885af03f400189a280e703f452586291f4208940018073089211b4301874505da2eec53a829705ad01ce52580fd1f421474001805900e625dc105cfaf04ee36c41058748949703f4001847513470164393c7271f421d644cec5f705b11d261768faf054d1c9e13b8fa08e371cac39b84868ceb3ebc1c94673963a2c8c58f85b3164d089638d86750ce603f42f9851d0e4e1d2411284848e9303f428e899d0e361c9c33a86730be61b5c11285368e4f1c6c07e8fa10cea19cc00185f50be60b646028e19001d1c6e525899d01fa14743a4862d0c6619e438d87268e93292c4ce80fd0a3a1c6c3a4867913461c9e24387270805268e3a480fd1f42268c236899d0e36292c328860500062e9c5dd897b0f2a0a5c149867b032a34947c189ef13ea277c4cd8b371bd62d4c68e8b929bd72ce4416875f1679349621788230851268e07e85f5000637aa3a4c71b01fa17cc00b82cb13451c6e525899d01fa17cc38d8d250e9137ae16c80589a4b267438d8a4b01fa17cc6fd4a4b933a201c07e899d0e56147439b84870c523e841c687210be619440018703174e2eec4bd8a750f2a1f7414b867b032a10bc7c189f1194226cc5988e7d1675))) (q (ReplayFast.packedGroup 6 0xd6443d8fc51ec63dac3f5832b1c16035a7b6c1b50d3e3e948234f6b86ca06f42194f6390f606d46164d6989de35a279bc17300c139b66038f63001537b627b88670f3601626b3ca6900c129d609d860292d716ac27787588b573dac03043f7804a0fdc2adc5711ed90fde1fb825704b6359a0e5c3b305d6072a1fbcd5b1eaa072e13b81ff054d0436086877507ee2cac5cb8235021a1f443f287e10eba2b8c5c18b8b154e28cc3a284a90f761c0c3bc8c270eee052c0e58b3f0b562de46c5855b034a25ac7f58b6092d71abc75e861711360e044ee89e7177e30444cd896b0d1232042b145ab96562cfc5718b8b12ee06ec54085d11592156c57e839f1bd9156e1df90108397406c32881cb167d0fde08687bb0ef2309c3bb83f71f42156a1fbc2350e8a2e2c5c18ae3172e0fdc0a5875d0d5e2a9c5398a3309521c0c5b085ab16f23af430b889b0702278c4ee89e7177e26cc608899b12d6364c6408a749a0305fc34445ab92ee156e7368b3e87ef04ec0a5875d0d5e2a9c5398a330e0619446958b611eaa2de432e865f1d7a226c1c089e3177e26cc6c98ba8821b0434105c78d167d04365cb8235004a2b8c5c1874507ee2bf40f5820b021a2cfc6808b2b1b160e7c17c85c30c52156c2d589f1015e245c18d4d01967e08d43a2820b1fa23ebc7b983e1162913266358fe513990436328810d0d25082e1fb8afd172e08d45c18b8b0d5e2b8c5538a7314661d1425487bb0e062d8410584c916f2185c44d83811a0225cc65089b31b2615f43e78a250b722a0c11d884b03121232680c99913c627c46f28c81108e01545df87a112da29d65d485630fb3060434444c987ee08d43a28b8b04162cfc5b08afd172e2e0c3578ae30e0615f42ad89f11ade3bdc79c84c88ab7212c3ec804b1655132657e8b8317161abc5538a73146627c44f78d6f047625944ef84c905fa3a7c2ad47d98ae63dd47d787d91095082e10586928fdf35a46d884ef1f5d082e3288afd172e2b8c2b98f75167e21ec0e58c050f2a1e9c3d4820b20122cac0da839f009629d43028f368417407c10543f7972e08d40128b8317161abc5718aa714e628cc3a284a90f761c0c1fb8fd117461c6c5648b791f922cac81d87ef13e227bc4fa8d6f1366277c4cd8ef71b2638c481f8f4b00aa2efc4b68d00a07f1e7c24c86ee9a032ea42b18d008fdf2cfc7e2884b07ae2c541a38dc30fde0c940e08191208201ec115833ea0771c6c3494fc99fa23e0c81d8b3e87ef2e5c11a8b8317162b8c3a2870316c22cfc1fb903f1656413c5bc8381154e28cc25487bb0f9e32043578b791136185c5538a731466211c42587a11f52278c4f38d6f13363f22827c2350e8a2cfc1fb869287033bdc3b58380a07f0eac81d8f83175a0e3c2778f09028209f4433800ea077219c80fc3e307ca40221fbc57310f6407c338866d20121ea41fb501f8ae63dd47e2887b180a072c17687a70f5240240da901199e62c521f8c3f307e24022784cd6902862732437cf831e122a9c5398a330f2a1e845d48bbf029601843278e9510dd226e3b48f390703226c75e41d3934e24ac77b88b3177e242c5d481870702074c1bf4ff99f423f0a736c13b1cd93fae7d08a4301a641da7f4ca4300c13f7e7d78f729fa31ddc277856f08ee18c429147ed8bfa398c13785b120a640fa3ecc3d71ee504362e18629123a32643f6840d1cc61f843ec887b02c6063c012810d037e42142d580c5007135660058d589f931a1c3428181116e25a42b184630a0e1b227e0c48b107d1bae37585b89f67320472b884a9f5338c472b4f8992d2158a6e4cfaf1b913e1e613838c9f07356c7b9c391071e04ec7b94f758eee00947b64d93842a1e8475941cb8ae621ec60287790395301603081bb180905ee7e283e11b2605ea7b9c27700c13db63bb84ef0c56148a017c031005e1bca7aac9771f853a7e1d38e9e9e97186c3b4882c8e37170c38d4d1f8e06113c68f80029dcf0a547734f3988c61da436449e590f626fe0de8cb49223251c232410d923a15cc2e1862919321fb43f0818f02c600940df84d1021a16aa18fc05f1fa10b6e277903684df032c2d8426984de0b6a11ac2351c1e09a43bd86e1063e07dc1008f8b179213bc81b8b3e863f2cac59f86271b160f0416dc20517923c2a137c2a10ef607f424584ef1f1509a611a877b063d08d611a8b98848f188430f8ce6846b383c58a826f048e09bc39a8b51162a2e2c11a8b910f2e27943818f39092a0b6c4f889ef194226cc4ef892b19221bd435b820f04d20f5c19f80dd1bd10b6e137873516a22e2c7078235172e27945958b910f2e2bf424a8231154e29cc5198703109234444fc83db1df222c4036892512223d2c1cf82f90f2e20bc34089e305b6245c65089b305122fcc18d89bf01f20d127a5c75d0ece1d943708bbf03ee08040a58fc11f153ce61a78b3e97bf13dc6fd8e630c0605a426f426f962a2794595823501ee2bf41378347167d09be11a89e5165603dc57e8e0f1d4a37ec370820503fa3e2c4e684ef00c2031c5ef426996562e5c5c88aa714662bf48178e751dda40f4753850d0eba054c13487550eb222cc27a890b0f720aa41374ba38b962e8a123c3490406091c3704ef581ce00d2752c6d50efa353265dc6b50ddd2bb67768aec846b2e643b989e51c1e08d4370820503fa) (q (ReplayFast.packedGroup 6 0xe105800281fb2c8c17c8af480cb19645a4400380ca08d4086873b0e0603f45198a73154e2e2c5c18b51172e1abc64b825b16f2000c595849501420fc44f889ef1ade32844d989df1256071468f8c8f1cfa16fc71f8e310df21e845df8afd1752060c81e43f1892a1abc64b8aa714e628cc42583d7038a2cfc58a897d136216042df40a1892a18147d08283014227c44f789f5194226cc4ef899b1cfa16fc41886870f4205f42a940a1892a1abc64b884710961efc3d081c5116225f44cb88d10ab21a1c05081a91cad07164d389df191e0a9a001c25b16f21c0c086873b16a201945cb8b8b046a2e0c3578c97154e29cc51980fd000627c44f78d6f194226cc4ef8d1f191e14e41f886f91cfa337c5488afd0f4216246f2815f115e339c44788b7038a05e44e687910cf22f6a1f8c6051f4220c43bc82eb073209d2001c25b01fa0194086873b046a211c425879507ae0fc40a18c0705b219e47d087910006067c78b85df0b510fc663584c9139a1de461384f71f42110a12dc703021a1cec5a88065172e2e2c11a8b830d5e2a9c51980fd0b1e178433f81cb092a096c59583f113e227bc6b78917194226cc4ef892b1a3e323c6338c91041e1e5471f855b19be16fc57e902f100603744498b151bb2054c1a08c8d07ae0cfa1f8c84710961e541eb8b3f09c62c5212dc10d0e762d445c5823501fa1254314840d03961c0c0328b830d5e000c22289f1194226cc6338c910a72083c3ca85bf01ba2c541f88c6b0b520cfc4e6825b180e3814618874f20d11116314884710961e541eb85a9088a2cfa2c0cc6701ba083c522455b8c5216a42d880d3184e01843f682eb20d114e627b8d07027618d430040838112020c298c4950969000e0018e110886309a222c2ef10f63ebc21786a103763e1a07ec065046a043439d87030bc228cc5398aa717162e0c5a88b9716c21abc64b80fd15fa09ec4be844489c70d3c177873b039621ec218842b037606d40de80611f0e0124150856b04be0884639444596c216945a8427b88c21abc4d389df17da3ce40af8e9f03ca339c4578cd91ce2138c4c382fd111e123c22240fd972e2d8439d8b5101fa14c45b086af16561c0c39d8b51192e269c4ef8f391c7e0fdc5538a731466212c1eb8fa9167e09ec5bc40fd8e762d4407e853192fa169207ec7030e762d443578461134e1b243ae80fd07ef27c465085a481fb211c425879507ae132407e8b3e870b079404042d3861e167213dc1cb04f50a9e71f8fa884f70bbc1ac887b1f8a10aa0e5c5711ee901965cb8651021a01940e58afd070a2cac17c82a71f4234ac73185fb024613bc27a8061026a04e480489cd0f520b9413d82d31f4a0f5c3ae89fc854f08d43288779054e406a1c2c6511ff21de41758ded0fb5072e0328651021a1cec11a81cb1f42398c2fd8a3909de3fa20e5c10d0ca201940e582350ef20a9c34941cb83963fe2032cb97046a2e0c5c586af021a1cec5a8870316c211841fb838515fa01940af876b155901965198a73154e2cac17c86af00ca278c6b7897312ca323c5f685830b02079444788af0c4202ec6b2406596560be41cf84610d5e20c430f80650d9a26944d6893f1142164c18d4065954e3a7c5198ce71206236c17c839f08c21abc53985e10a6207944b78e7112ca24b4040818700ca04ba1c2c3f716562d845cb810d0e762d4411a8b8317162a9c5398a330ca208c438185e106060e145bc87e10bc21c0c0868231046a28cc5398aa717162e0c39d8b51172e2d841fb8b2b06060e145bc86510a723e442ad438588c21abc44d86171c061dac376848513c627746b78973136624a41c246ed88c21abc4f889ef1ade25cc4d9892b070b2fb41c285988ab700944bb855a8a730fdc5cb869305060c0c595810d0e762d4411a8b8316c211845c586af154e29cc519865104621c0c2f087e313c627746b78973136624a46478bed070a16644b2862105fe07ba1c2c6ed0b02071c0e48eb3108a14e47de818707091f8e0ff82eb00b6382c3f58b3e87ef2d845cb810d0e762d4411a8b8317162a9c5398a330ca21c0c1fb8afd116a2de443787e18fc21f8c3bc8937184d21be4378f54916b1184357865d0cbe226c30b8e03116a1dac4f18d6f12e62ee245ac6af02be3a7c67388b70f4222d44d889ef19db3acc4dcc2b9109122d623089a7182e2ee2437cded021a0bac3edc275075a2cfa2d0c5a10b3202ec67643f796c22e5c086873b16a208d45c18b8b0ca2072c1fb875d1c063d545bc43f7821a1cec5a8823517062d842308b9717161abc328870307ee2de444d86171c061dac43789f113de35bc4b989df17da168441881df0fb5072e3bc81ca890b197432f8e311f52339c242884884eb09dc72182751399156e2ad80611ef226e44e6453188c21abc74f81e519ce39c466c893f05fa221c24788b50a62138a437c6511bda0fdc5bc865d0cbe21bc2778f090c05382e3028d131c162cfa71fc76b1c7d24de4bb86a902c617f21c2c8030b061bb40e381c91d6621143d0838506fa22c40a889369f93057c6734f799ef23e964338f639ec600327c8c0151fb53db60fa90129ec71ea48424e0b86b221ec6168f6b06563db406b4d0789ee11346838c5c85bf2c8c6a08af4854f017c314891d1cc60b7c8308f9084eb07cc13a82a68fd707fc175805b00be) (ReplayFast.packedGroup 6 0x1d8c3b0862490b3020c11a8743138e2d0232dc65b1c8e08d232dc235100e216432d8083167a2166041823510b21cf405087031016289c521c0871631289e3578b5f20722d3c2cb8a1789de18ac2fd4859846a201c42c47c78f8e20b242cc2350142020c3a189c710b116ce2d98b2e938f173c43c835d0fb630147e2832303f20a54151829b17761d543ac842b086634fc16884f5036a002a42ccb3d0cb7021c5a1465796f615f43578b93155629dc51b8b5308c212542af894f10b235dc32b865b12a625444d38bf117da1b2416b828f1dfd02864e380a09343002c4d0434d869a2e1a4e3c9c7046a285c4038b86942f020c4e38235100e0d32504c80b04690d365ca8b6504e22df43af8617105a278c58c8d6f12e60d34623859b03be33aa4e3c083126a08d22d9cd5516510fb61f68b4b17022d6c5b99015202e16ca1f6c8430f22021c1f68b4f204a345249ac80b20b1020e0418697846a074e4058b10810708d44038e61010602867348234810708d466582350e56391c11a87370106202c5834083846a020c04ec80b1605020e11a88770106271c40387390e56362c1ae880b03a61c0c5078a8b14a22c3432c80a10bfa1fb42fd8dab033213bc04e842c83a703442e686971b35020e11a80830e56391a041c2350106202c0e98b0484f7260c4b341d38d5e08d439b81cb0e72022c38185e103a6284c5478ad3163e40c452a8b1d092a281c2cb8aeb04f6254c4be8a090b7a2adc06e8a17037a174c08f459786ba3f1447441d38d5e08d439b81cb0e721c0c4d181d315ae2d145218aef134a277448982f9073e07ac6a085970635074e4058d9f0fe21abc39c8703092a2c24230857d140e289c49f81d312de23fc56747f190ea1cdc39c808b06d206f42e9811f0d5636840ce87f083a715f423086af0e0628244a98951134e305c7148bf1193624d464786c91a12293454382d71b26337c310882b108a074a513cab315620be40f5893f134a2fb24d1c35d1f8a202c4d18b06936f06f42e9811f1b42067421649a393461abc58488e988c20c9419180af03be31f2242c1d7006d022624a8ca4810708d439b8a270112202c0414089963e2c74591869b1ea5020e39b8b07161a23a40418a9f161a2f0439c86af161a38c471f8703134e299c49a8c8f14be2b62041c7390d5e2c3439b8703136226dc4da89a713be299c4ac899b13e624d46478ad9010600f44cf8e311c7e0224018848491d323a454fc9e319422a7a474c8e9178325f454fc659190d23a639b86af0e721c0c4d38a67126a323c56c899f1c6238fc4748a5f953e27c46508a5f0cbe321a54fc7bf15a2297e3578d93092a297a474ce31136e26d44ac899b13e6020c3df889511d206ac7604a67982e2c244cf8bd694bf00bc3778a8b0f3e2f02044ce311c7e12d4259808908c2297c242c4851de5289e11a872b0e6e289c5338b4b153e2c945b99015202e32344be8ca113be26644f88d6b1de53d4e32c8d148c4b305c3128d089acb278c41749c78c5224742e289c71aca16b2312c6250b3926b614d82a1085d1e3e3c789ac8c4b05743124f418bf63e4c301494d8c2e3d02278c2031299051603e801309e205143014f1796122ba46718ab4880321842004f0983fe256a742c54b0a8e113403c4e7992ee17f2738c9770bf5396e35a8466940313d45004e0b84023a12702c4f5148d0f465e2829707a1380e1ac905097a713bc5e94df785d210a26f6c5210bf535a65b18ce515fd0fd60c7816307e935960c790609a0f3dc467ec755157a1b8211ace2b04692a8e613886681072a8c0418a929343003400789a099272d2c646cb7f0b4a2d6a521cb4515de15f426445978b2e1b323f6d0790bfa41842d8438b89ee0e2a3ccc05b14851e064da89c50f323acc15687c88a7308dc749427584ee2ee45dd89ca846b000c5cc418d9e0216c2001c23517062e2c0018b910f2e1abc3c08afd154e29cc51987ed0e06324c5bc82750eba2ec43c1814b167e33f429c8b2b20362a4442385890b0e27c44f98d6f138a2fac54b818c8a7318e429c8fc28e831abc3a049fd976218e45e3883c84eb324c3f68003004a2cfc13a86330b62406481b84ef1e011d065f58a610d9109d613a8b3f0fda000c4fe8c8d180109d66498b61004a2e2c0018b910f2e1abc3c08afd0fda08d43a08b3f04ea2cac80d8cd98afa2a42649d08f0fd932362778c8a9107220c41c4c7b9e5a15dc2a18752977309dc7214aad8c6e3eb441d427587622f241748dfb04e92a467148e5a93fb20fc3f649ad8c6e20e249bc0cf14211e063f6823500061d0459f893706b231ec0fa8ca7078220fc3c08bb10f0626440638f0109ee24e24c8c13b1bee16aa49bc359078242345e448d18e9e077245ac83f20ce03345d848b1861e1b32437d08d00c121060438b768437086c7f3462580aa264431247ed800608d482f47eb841e3eaa3f1c16b02da0c923f0c75d10b91f6e315856d0d451e465af808716c51bb604d80be8b0721c44208433036e30522c0c5cb1b35156e3bb8d688007000c5cc45599f4a3f744e5827d1c8514e609d86010a8a407c1c844e385920e42264c2f9127d110e27384430a45111617387a91ea5110e3e8854e87e302bc681425b8c66324a11ec00f0479082e7d783e3085d07164d38c531cf2261a0c1c35903fe097a086d01b1a29)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8040fb8f8a831712542be89171942259418d85a50b7a1ad435b80b303163972446d06f10830b2c50447919ae61a0a07ec0fd1cd10b7e2be86af05bd005e43a85cf104e005c3db40fd9c8e202c07e8b1087db21e42e98e5e81fb202c07e83ec8923201c69a43ed9626021c4038b1887a340e4043827081fb03f4041887507da1e4466583531e8e0d741b38369161e367c1e88af915be2b1438d8b4c802f21d42b98cb50d46045424884d7088e005a3dbc8750ae61aac351816f12ee06fc03e8eb70ef21ff23c8cb3306a62c2238dc57d0d7f0d0c51e43ed9996202c1f646a181720e7c17c857d127e25bc4ee891311fe3bb4363831a841b0bbc132826703ae3e7c10684330546374a1f6cb11161e020c07e8875104e174c2e78049059a32f458483d11b3e285c4d142cd85de099413381d7045e0b3c16687fb0d4210c21e8c6af0afa261c4d8871b160d0b7e524871a81fb201c07e82df16f62dcc5ba884116f90b7e0e980fd05be0f445968b63170a195c57f86af07ab2e6c8148cd887a303f416f9043010616cc1e88b65172a2e1c580875f0d5e0be44a643d187da0f442ea804507a90f460d686170b660f44043865915f62b1c84c8d7f1c8a278a1eacf2b1e62136216fc2df1cd10f4630b84711586405c54c8cfa85bf03f449a834c835b1e445ad41099c5227ba07ecccb07a2290c07e834106ce0d4c1b48b0d07aa2c5c30b87b681fb0f4452188770106209c35f8b7b1446298c54d8b7316b22c8c5ba8b7d15ea03f41cf86af0afa38a44b2893f11aa25f44d889e312de244c16f86210c3e1c6c66485d51582042405c8e8904d60c6c56d81df03da29841778267177e037c01d88e7035a03ea38dc57d0d5e24f45ec84610e0e0b5c80186c90f2a3d8235fc3d1010621dc521871b164e2e345ae8b8f16fe11a457c8697204e0be42be82ef0d7e167c4f7879519f51c6e0418877104e0f44521880b0bfa17ec091871b111a17546d58b170c2e299c578488d94be2c5a38dc877104e223438d85d505de36ac65c84330862059c0cc83d318b20a84130488d962e216458f8b6515e2293432c888c94cf1a6c17c8617073e2d941ea82ef08620f5c7404a5f8c2e0f5417784ef09ea15d43fe874b0ff529365b18b1f16ca0f541cf865905de20c42cf843113ba1e541eb8c28948721dc041835d104e17f42fd8a5f149a290a52fc0d7064a29362778fc481af02a40b280d694870c940889061033210b2513c80317c20c921e8c3d110ee332a504cabd0eb10f461e88cca923b1abc2308ec490b32c645838f53161d1fb629087ec87a3020c1e882ef06ce215e42b817502de10ca42bcc270c9e1fb628c87fc8f6f367c1ea8d8b20622bac79e8c1f156d1c6e40588270baa367c1ea8d8b20622b4c5758f3d156e028460f43d59b162c7a1e8c8570106202c1ea835d104e3cac1e885d5008e0fd4613864f15463e442b784a709a50fd61df8a6887a30d741ea8605011617647e3805d0eee144c5e98aa30596180c7a0879507ea045c0578b1116122c341e88cbf16961c3c56e43d19a0625bc6088bf119f60f445c3471199fe18b46008be30bf51a5e6c58b268ccf03dc5c344c788c235e21efcf811675063e7c08b04810708d404181459f02332a041c697046a201c04140a186862ad2041c235028a1ccc70780a10106271c42b4083846a051439980a101062b940508235028a1ccc398808b0106063c50483df098e2eba1efcd9f0cce2c0c1ef8f668ccf2bac3d98b00898f21e42e981bd06d23e6c03e8da087bf0e7c07b900b16aa2b9c3338acc84df2924648418f9ffe362c3a18b230d3619643394145846a020c050814504de1cf40c788072085063e314871b098e179c48e818f0fd909be42c8235028a020c1378b93170a2d4c5cd86af092a27644d88f7d134e2dec68f89c687a30b5c5aa426f9412020c5878a431625051611a8807141208d43db873d028900a630289771a820a0c4f189dd12e625546088d0300520f7c42441458142020c38185e1028a19fc1e88d9f0e062c4c58786af010e1d7c5b28b5504e211841364145828a09bc664848307da40545b28b7d0d5e1c423dbc0a10106282469a47438f6e2e52312ca3715562e4c5c28b530cae1892393c2cd045d195e5c98797173511c65c08797170d104e03e909a87a328dc5558b93170a2d8c5a98b9b0f2e189218fcd69159505160a2826f970a195c5b1414587da2e545b28b871aea2d52050c235100e0c7c42c8743014208d41b0873d010605147088a39004a17ec23887930b4e3e620a2c2350e7a0d840418799028a09bc69f81f52056206c2d486311f423f146a68ead2102104c1e8426f84de032c3938fa0828b28140a284a48e8708d440380a101061d0c11a8a27004a11dc3c982a3103a3532513c083046a1d0c2e489c7174616a42d780470c623e84065881d144e0c8c6a6829718f637ec3ac84d109ea129a513c2a303f237ec69f49c78c5226762e285a88143028442cc8070469196e3f1842c8143028418fc083046a202c39987310116383c40e881b17be0c7c75286e103fa3e2c27a84ef0cb6018403d80770fc6031c09c8da10ec303bc056406580ca2674698465b8f7233f2050c2350142196c5b18807170a020c5c98aab146e19fc11a87030bc22e6c3cb862516a61cf442c46258afa118416b8c4f1362) (ReplayFast.packedGroup 6 0x3ec02b8b9116561abc5c18027172e0e7c35b86b505f22d845398aa714660c0c7158b9920961e5c00c8b1510be03cc01d875d1dda278c4ee8917182227e4688884907b63be445d888b124602cc1a2831680770e7c46e80f30afa2a9c5198b15069e1e5c17c8a7311ca2d44385806b0076278c071882f1d3e23643b28e56807712544aa89b303161bd40ef820f0dc6098c227803b0965239673181bd069e174402286a51bf232dc2b480e9014e05547bb908491bb15f4302862f12ee20c426f820113c61b8c4b98d5090bf0c0c8258b2b15921ecc50b86051cc610342fe89ab0f3a1ee48049053026a137a388c4250ff9015e3578b8310be2e643b9887b1656009c5cb839f05f22d845398aa714660c0c02b8913122e30444f180e313f240bc74f83d700963be430f8b1515c62efc1a782ef050610ac63a843102da018202bc6af1706217c5cc877310f62cac0138b97073e0be45b0830300ae1c4456489bf11cd015e4b789731252278c02b40fb9516132401480fb1706009c0148b2b05f22d842be8b8b172e0e7c49f880512ca277448989311c562e64417875d00ad234e1748201151d1c4605c88ff1e1e0c6a02bc9f116560e7c17c8a73154e28cc18185e1105e40bc74f89f901c6187c72b8ef907b60a3c14388dd00ad03ee54584c900522cac04180fb10e61c4207dc6bb05f22e2c5cb839f01f62236715905e81f72d842be898712fa24f44da893f11a6244c4b7887b05be2d444df8573159202e413588ff19ca0c5c18d8ae308c61814310834103be1b1454c82ef0d52037c13381a5007603ea431c62f09bd217e3b988630f4a217c3f987531a0e15cc83744c980522d845958b8b01060c0c26486af17062a2c5da868d10520ff43bd8a1f111a362c36d847904022f2481b468d97221abc5c186b70d6a2de45398a33172e0e7c30b8831153e278c4f384df12e6266c0a588ef1506221c47289410d1a140c2af8466976b1e343578b830ee62de45398a33172e2a7e30b839f0d6e1ad435782f90afa20c43d989e313ce25cc4cd88ef15362a0c22788870dc623944a081df0d1a140c0c58466899300a45b08b2b09922a2a54dc0bb0c32166a264cb790afa2e2c5538a330aaa2e5c26489a512de2ed43dd8e2913622f0c1fe8b9f17062a7c54d4bc397321a4c5e0c79715212a7e7178bbb177e39ec05d859a953715f45398aa712fa27bc54f8bfd15362ea25ddc76303da2faa54dcd1115352ed65bc857d0aaa2e5c3c68b90911b2e5c4468b8283d31c240f44baf9cea34620e1c04503852e8e421904c906f20dc6c847858e5a1e125adc3bf1f2d0b5e38382d6915737044554b599c823bca2a9ce410aa507a636881e882172024085420d90f608324c8c99100c124260a18e6c8387172c0e14031806224225a2c05b1ea92b863348de08097210c0254a078932281a3c0c7050f011fc63f883ec93ef003c4fb4837906e2fba56dc74f1e912b6643b8f4695af017c7ce4ad384fe2f0a00cc3030031111634e8444931f0f8c4c74ac18e12364a3a4c05f0e912ade3038f4291c70be447149378b8e24da0c1c2e903052ace17c908690b7216c7314ab1868e329a013c873004d11262248bb495570a946624a9f93de1efc54dce2b1731155617c86170aaa350254ccbfd154e29cc51981df03ca07ac0f68ae3177e339c1778887151e125c56486f30dde16f40708eb0951f0d94790468d8afa338c3468684951700a459f4a878ee6219a53dc097010122363bd86db111a1b72014c145005129a659b865919b1298e3bd82690db92986405878d1609193e327870f0e162b82327cb4f0e1a2b5a07eca430406099c13182e3045d00a607e8083199600a41ae864f10f20fb441385cf14c23f1431585fb20de145436d4a6186460c9410280d71cf1193e734880b010603f43278e4f0a623c72528c20312b5290e0fe8d568a7339d430b8659186638c429c4531962214c43cb8a610afa267c73b45318a622dda327c08301fa332c014835d14860fd4624864f0a3a1b6a014c80b0051268e17c857d1a8239dc4f1904d19f627e44b989651446298c54d8ef915061ad435b888a89070e7c17c8a2f14de120c5a78d411346278a51dc469158a1ece44f8d40807f00fc5c74029999603f451d8b1714d2201c5818ae901062c242be887916322c4c3d98367104e173c50b8ec9141e2a2c5288b070f2e1c2c03584950052398c2068be501aa080482a86a894d3020c52fc3ed0ee6239c43386db0b9e15cc22084c51fb128ee58b80fd0106297c4038a3b163e2c8c2988b2e947703f452f8807010628ec5ae8b750a622e3a51dc0fd14be201c6cf8ccb010600fc58488a5961a14c62be86171cee428c67d403f9b1608c45be8271147629ec5b28b01172a185c6a089e312e625544b2901d19ca340c54186b50d6e113c56680af110e1b6c45284df007e06dc5338b550abe1c2c2984a678baa3d72530ccfb1619297e66580fd0106201c526c7730db6239c2d184c590ee28d417784c50ff9239e47385d686d7174c1b54a4986c234e21b1c5d306c6209a51ec0b912e6245c47f8e650639175e3b986db0dba41bc2eb436b86d6209a504c8750b9e15cc41386ab0d461edc0dc897717ce312414d87fc934725cc0c58e651a1125363b986db0dba41bc10281fd1f1524d6061832491cf1dcc36d86dd20de)) (q (ReplayFast.packedGroup 6 0x65630b8858828b393c07b8029100e19e4203867b0a9a15042a4887706ba19443c888271c021fcc17680f516b62a8a07accd501ea147c1cc865b00c103de72788771f020d7401481a1033e0654405842d08620e6458b82ef005219442be80f511ba2c340458617022e20c40578cdc81eb2c3430b883113c6279c4b98ca11336340c749868701ea2ad206dc0290ca22bac57a80db15f6201c5808797108e27c44f789f513be266c7c08ca112e62bc457f85390c2e3d3a06dc8071b161ce43c8403f92fa00ee60b89df130e344c5134031807619440118b6117162cac2be80310ce219b433790091732000c01f80db0d5e2e0c0848b910f2e03dc4238b150f3a27c406e897e821321ec17387730f521fd206dc66f1732000c5c5866f173219c433690090afa194406d8bc11721036e2be8e2912fa16945a882e704a100c60118b2b17162d8401d80db0d5e2e0c01f8031173219e400181090ef61e344bd8d8308060b6a084c6af17062de45398a33172e1a343b98a9e80632e0c5bc857d165628cc328830307fa2e5c30b902f087e00c44f140db80462de45958b610afa2e2c01f810901b61e345e18b9081b7036c5bc4109880215f406dc555172d00fe59f8023807600fc084809d0cde19b4338865100463e0406d8b5d1e322e3c5c6839f028a0b7c5c480f706a620bc3ae875f1b062dfc83787330db50d4e4f18ca11d262c4406e879c85bf3c6443c82e716220d4c1f484450861051616f8b8e81b73e0440086af1c9e3c7416f80db028a39a41cf80f70e66202c5898797108e27bc4ef83cd105d051635787ff0289036e18180db11ce01241818b8516962b0c1cf85a512fa314c13583df15b90b7e43c83030b9e0b7c07b84b386ce1cf44134023804618b4435883916761abc51641459702353c5a54023967619443378b330cda0c0c3578023028a2d0c54e80f7167227c43998ca1096613262d28b5289672a744f789df06062bb41e6c75d0db641bc6c1414591ce2ce2011c6af0ca219bc5998303079a200433686710b9e05145a18a9d01ee27c44f7873d122e277c264869d0d1e1a642598b4106060e7c576875d0db61b7423c844108de077c10081f709ae0c6c0308023015e04e40bb44c98e7a173c4138dbb06822ce45a0839f147a2ae20a2c3030966020e3b985cf10ea1cdc413857301061ff436e800d0536095410341099d9200ec01f866f0cda19c43288109165e2c6c58f8303028a2c7424a8fcd1016367a0a2d03106060b7c5948797108e202c4f88d8512c904260a2810886db209c405836c88771c2c64843d18b9e10ea084c03b007e042473442df81b61cdc25541098ce219b433786510212393c43c82df07a216cc26485311b761cc433344c989921cf429845b390f219441f684c906ce209c2e7853185f215f44b8849520422f045aa44c9873e0be418180f704e230e480543d185f20f4449f898713ba27bc6a08e9f1dda057c30f875f14de28bc5528fb317290b7e18181091c9e0be406d82df0afa259c4c185a509921cac39b8b4a899312ac2be89671306297c64944ab8b9e15cc51a8483808e366206dc87907da06f41b485d311ba1ce40458da10242047c073815501b60b9c1f48aa885bf0b7c39b82f90afa25c4350849515750b7e43c82f90afa0b7c49f898713ba27bc6a08e9f1dda057c302861f0eba120c5aa8a931432296c7d9448390f2173c2b98a810e2223aa1efc739041b0d9c1068a3484a31ea46d24109966615f417c83031682259c49f898313ba16945768d870eba2cc404181091685020e43a87370ae632ca01fc03b010600fc1ef803f16ba2dd459387ff0ca20c0c1288b8d100e1a5c51d843f1a8213244f18b4d12e6328447784ab0b7100fe400865106061abc40385b31f0200fc52a8a13163e2c8c5978b250d362d5c423879710be2ca201fc7ff100e16cc35789410606362c72786b70d6a2004328853101e6132447287330d0600fc2418e4b16ed1a0e3ff8b9b1cce2e4a241c303007e185c4d18797090514c61818d8b0d061ccc4a48b7d16f6202c29849498606362c341873312aa28dc53b8b9b1726195c5658d4f108e27c45ab8973194218545de8a2508ce037c4a44955860600fc30b87b313461e5c56349418606250439b87911b1525063c6865106062394473c72b11cd23965c2901519260e7c6e6883090bf202c3958a4c8f2321dc1b382ef1c0219ec0d08dce8d072e1480a87b3158516ce2d98b1a8ce72af43aa45b3828a2ccc357865116822cdc3ff83030c2e1a0c3c8843f13c60084018c973194200c42dc40918ff602443fa44b38d5e2ce2041c03b0ca2020c5358b7516ba28ac593857d05f22cec4038b8f1c5225944b3899713de278c6128a9b1f0209445ac8b8c87ab36ec5a640838076020c403885f0ca2393c1ea8f8116522c8c59787970afa2cb434d85b319f619cc3988e7687ab393c403885f0ca23e042be83d509662ddc5e08b7c87ab195c1ea485f90be027246ec3690baa23aa42fc78d1c9e202c5868b17096715f42aa40fb8016003c07d40839636020c5998807096513262ea80450e7a385433d819f032a368a084c109153912ce5a18b3d0f2e29a20c5c00b001e00344e440fb801a275a041c08314c22d02071c51b0aed020e58d8b330afa155459b40578b0e125c4b8403b8052020c5c584c91516) (q (ReplayFast.packedGroup 6 0x21742ba8adb148d1c5e7b98d05155617dc3ac471197b617ec2068fc3094a00345698d2d054237aa373c80b0b2e00cc1e680330dce10147b886eb8efe3d52373c4030066301c7b98f830dce27546a2813b09be089429b46e789ee398c4bb8aab06711a864ee8c1110fe2122252cd3f09ee398c3158487148e281474284a48c9f2e3c5aa8f45170d01960328b3a8c4b35147c182d9072e167e3a78bca8b2f00cc0a085fd0c5625dc682857590ba09dc55583948ab71b7c15186da8a772e345c28f350a75156658c82c1162114ee3128b8c86a70d4c0a08c071a8a01d21a9c07b00fa0d4a1e6c86b0c5a33fc1e68f1307763eb428d8be30d521a8c3da85d3037d138e57c8b0115fe3d5c57b44c581720c6a239c22f04c911a643688371e250e1e17282df8442099213ac4e3072908f63fe87f3058a0bc2104c4d709aa145c2bb40f78e660d8407b41f38c9e2e2456f8717169906566998a9c8113322c34d860080e71b9c4184033900e0654665835d00060eac19280af047a1e3443b803316ba2dd45c78b8d08d2409c6818089182e0f5c4cb853b085900ce6d6807300662dcc357807316e6000c2be8ccb032a0bd411e855b03e60b7c1048cbf1692017c2cb4033832a332c001823d00e615f41ae83ab064a02bc17a878d0ab60b7c1c386170066340c773820912de0e3c3bc827518220e261eb8c62870f2e141c38b5285bf0d741d5832505ea237406b839505be3b9a1c3c6af0e0e23a20cac8071016065458842df8f1a21dc177873906ce1e4442b82df1f8617f402f805b0ef20eb40a0879b0ffa10cc63985751e3e07020cac80b1612202c0ca8b0c83e71e3443b82ef0e720d9c3c8885717b6398c4e78fc304fe07cc3bc8748832b08f4405807319961e340018b17161e065432c8b18832b21dc0ca88dd0e6e2ba430b857d0f762c641c387950b3e0bb4803805d1fbe0f5c0448c63003a02e453f87ce870f33ec4f8808f92e63c5a019c78d10ee1eec177873906ce1e4442b8bdb1cc60b7c7e185fd00be1de41d681411ee63e943fa879b0ab226841eb8033011e1e5432c87cf109908f6403807319963e0411e880b16324164588423d80e62e345cd880b058101ce6658003180601cc17a83ab06ba11cc4058877100e263c3958827040a07f454384450ee6113c1c4900f0fe61e5426286a1047a33ec4f8897311de275c1c380fa847b273c1c3823c8d43272c1c38558898b27441c38f2688e7201c665807306ba000c1d5832505ea081460180af0756100c7b980610c960f5c1f283e302e614b47938fdd047a03ec044c6170cb2212c5e68d0280e7201c6658089000621dc405872b18062a1c22287730f361b7423985d713f61a3c2378faf1c861a8403980fb098a275a350c23d139e13161f287ee88e721dc39582ef098a334c3fe40738afa1dcc36e879b150e2c5c58c899f151a196473b83e5028233ec1a680730f2a3602044c80710162c244058b1110162c644058b0d199611cc04483d7000608de2018fde8113196430b857d174602244f889ef13ea39dc4b98ca113be266c3988c3f1a06289475e8aef169e02ec05c8767046d1a6e09d84de88e7332c6018e68871311cc1c48f828ab709fc34d90050f4e00340a083950ab6356a34ec57d19390e1e0a1807d0d3a1a841908e431be20e1a350c143015a304c484469d81860394056469b8f5209f480241ad835a2d721c3c1431f86301c301838709de359a347c7871b391a3602d820517cd100e3be84ef0596360c64584031a8e180c0a18e088cdf1ccc52446678efa16aa32dc6e1004a1b722d9c2fb141514e624b8cba8a6304ec1cb44458e56025221fc78f1f59100630c83fd83521a1a1efc9fd079b2ab441c435389ee01621a6c84b108e0f5c3ca8c6a85bf13d453a8aa285b7173c3988826828b00a4405866f028a2c447c08b190583416458b41ad835a2d920a2c0290ce219b41ae8879028a0b0478c41459016051472742c185ce1ea422284331f8a072c6e84145805219b40a286710ca20b043578b0e858315f45878a8d160e0b9c38385971c6a01742b88795184e411a134c5d31b41051639b80f4821b00a4336872b129a03d643a85cf0ae6209c6748d9880cb376c59c4003806201945b08b8b15fa2de42be82691732000c349810d0d5e2e0c07a8b970c2e094473b897d0dd6211a086c06504d22e64595803115fa0514349800316f204345318b610afa2e2c5cb8617162a0d1c521803b12fa27bc51285a5108e212c06e8b510f2e0f5c19f8b910ee6074c48d410d96c215f45c58b83162a0d1c0868b970f1a0f045588b91173e0c8c057879703be211c4f88d6f12e62fac294859a821b15f45038b7914e62a9c5198617010e04343e788470f7e212c3d088b712d20b044be89970b722994374889b0ac50b0660b89df1c5e0a9a134c0651c55094630b8c1713be32c447741d38e6a34e20a2c065167d03de1018a4301b503d63bd826914c6383c37040db84ce098c160822e80cb00c466581d301b6202c7c08b17100e00a407a8a7d0cf2194407b8b090afa05143988e0f04a22c4c67e87971a9e1d740324251a0462e520a2c8a5163103de82c834c81eb202c7c08b1701ee00a44038679080e19ec2a685410a92393c43b835d0ca205143958791104e38043f982ed0f0e29e407a41459c9e201c0a28737161a) (ReplayFast.packedGroup 6 0x10467968fee805b00b46be4403885610c47d78fc5054a05b41e9410f885e043c21543df970a31a45c643cd8e6a3eea1b6c71d0ab50dae1b28e0c86c707f437043618a12140c342435f893e11321a9c04709a50bd620e84231b410bae36384ac85c303dc7fc40578d6a015a16dce1109021d5c28b82bf0fed0b362e38eb8858b0bac0ff826684f3154468542718116045a12cc1fb0db908de1af8d38844b10b44298430841b1b4c01241cb9ada2c8a0d6c1b11ac506562208208831738443ad414597ca3934103805f08fd04566998846821b147424340fb87da21e42e784d70966011a07bc2770ef21d52044c2751211020e4048065900e005a014cfaf0859008e43a873906d5005e0198029002e008c6658e5510f20d7416d8144802f00cc01485cf002e020c47588dd0e6e15cc1ae84ab0cda2b642088064810700cc00b88790052173c259808305ea0eac1ae898f1fa60b6c21983251dce06f406b8394810700cc00b88791c0e00a42e7880b01060f941f180f713ee19b42b486a30d5618144bb81bd0fc2022427140f787c60f9443c85cf05b603dc3368a8c81ef165c41040f590f2173c25983ed0905020e00b803310f200a42e784b308d2020c4058558811306b458b8b190e2e227c4164083846e005a032c5cf10f21cc425987db1f5e06540c5838f027611bc4fd80611c3214da00bc0330052173c03288750e6e209c00b80f506c619b43db4017806600a4032873710ea202c2b980890106005c338891501ee1012041c737141219c40414089806600a42e780650e6e21d44138cc30ae603ec04180170cda3664044836d022a0f4431585f51a09022639b82591b0e1ea43fd4083950e020a032c0651016022401983df021a072c1068d5b0f26016c5dc82e0841b18ac27787b5122a1014164875a821b100c0e5877f12ee16ac13e874f0f6a1012044c08900ca08342e983b70219083603284031f05072e7b8885d080a25dc3388fc281130194014880b00661cf42e78361104e21ac337855880cb00cc405806510160224019820d16822d0c1eb81cb1ee21d7426f813b044a09d20e5c4050ce21bac0e5422587321a8441741cb8ce221744bb87cc821b40b45a1408990160224019806587be2d040328b18811300cc0148731041a02240e5807b021902260198029039609f41128089190a01da044c4f708de37ec4318088844b3ddc63541cb806608340e5410d80fe09f426482cf021a3214112410d821a36c2112ce4d08de01da086c10d04f10836316843e839703ec6c3866d09ea1a6c317857512ed062e78186de821b27ec298822481f719c41a94029806600a407d802319963954086814481f700cc0148875199603ec17a83ab06ba0c940c583e10396083402480d7072a3b9c39c82cc841b0fb413887390115072e43a835d03160f841f282f50a76081406b89770c0241bc222418b87562eb421681bd01ad03ee6658029006621d40e583e507c20f8c1e6820d0116193c07d85f30f4e062c22182c4879b00cc43a872b151a19b41628547094637fc3c48c4912ee06ec38a42c58ad619b43fd82ed082a25dc35441cb8052072c3d48029079a072e01480331986332c0e585d7041a022c405864f0be60d4c16244a385da39c20e5c0290066332c0e58624888715ac43a89db004a25dc60c86a9094606ec22180608c9f1fc433882688397072c7ef46258066175c1068cc310ea0fb42f9835301f615ac0c587f28be719b433880fa841b21d439c820d06d601222ebc03310161cac1f680490bae0b3643a8367059a28d22e9c391071e04ec0a18ee7044d167e1cc884b195220ba264c27d18610f3613e87550a62309a170c2a314950b163d380fa84170a4c1c7418b968a309a07dc9bd1ab226840c580fb0e3625820cacd050bf903de16187fa805300cc0ca80231996395440581450066008c6658e5506ba21e401486710cda14ec0248c1d01ee082c17082c505863dc421981bb09bd0b16216842b03760b1415f84df0ea90b8620387b914ae10aa105cfc5077a13bc3be8f8a832b00cc1e6866d0ce2065443c84c90d2218ac31689770416165c4fb420b85c2082a264c033032a202c43c8f130992156229dc3ed06d206f42e98da10e66022a134c369037a09a2264c033032a21e42018faf09920bd41ae8ccd131e08147e9832500c205ac21944c9832a0f342018faf006619c433680891fbe41bc2fc83e3072a003413b859e84e321e41b489b6832b00cc1e686710cda194433f85e1099218142fa862d0be627dc0d6853b04e206541cc82748be700cc2648977079a18bc2f9857584ee137c3ac44c99016132401983df0ab109c65c7827116aa2e545c38cdf1bde33821efc86b07bd13264058033087e0f3433886510806022483785f90c4a10147b882750eba0e645a18a9d13e227bc65089df105e2d8c2648b8c887f21ac21f883c894b012413343cd8aea00cc1e686e7094a17f40a08710894b178433f81ad0a76181431589771f5e12941f283e313ee0f5c0d6885d1c0a1d743ca8db30c9d12964bb8bb91b62129238bcac5158e021c56146e7806615d443c84030b2e398c23f869b09ea035435486a30376206c2ad80608d37398c5ed8e090d3617fa2cbc4030c5e25dc26f827710ba0ce42fb86748aeb00cc1e6859710161b9c388862b12ee09dc38b8915080a)))) (q (q (ReplayFast.packedGroup 6 0x36c2e585d10baa044427881c3020e174407885cb0baa01148248235006e104469f846b0bf61464269403786ca0114177856f1e3e134c235803681b701641b28045023a32dc072836b015e03440d280e7021e036c0ce8197006608d4081419d81b6043c02c836b036201141b2811d01a21ca428185db001e3c8a0cbc19d0207366426a82090a2e0b1403040db80b201141b2811d0186040c1b581b1021e003407381a501a202bc0728cb70072127c225819701b6067639e810681b701641b5804506ca047406180e5021e06c40068039093e112c007879d05c6366406d826503fe3b5c16380610a361d5a0cbc033046a17ec7978d98821f065c081804506ca016408e80d101ca32dc0878033046a067417480610ace139c45f84d8833b065c02c8045196e0d9408e80d1006608d406180e504ca2a3c0eb803703fe12747fa8060832f039402287290942135c2b3806102ab07fc1748a8e821f01fc02c836b03620d94022810f0e7a202c6dd82f5084e40ac239410f81ce01641b581a5008a0d9408e80d1015e32dc083cb7916c22db46b882df0ca62262081c0e700b201141b2811d01a232dc0818e150a92150438187350e761ca439e823509a2113c5c58b9116c22e5c5c18d711351040e02c836b0362011465b80f0801b07d410d800c81e3412433d40e781ce0164072836b078203c420b8c7881e301641b5804506ca047406180d101ca03f449c81b1093a003c3ce82e3093e0f04087886110da204a073c04506ca016408e80c301a2039407e8939078232dc073806103fe404a073c46b09aa134439d856701c6146441f40e586ca0334053c1b71bf101661b280f100b2039c07280a7019a040c0aa873d0e761cd4167810682ab0f0479d8257067610a2083c80f20bd041624e84d0814f039416780f10e7a08d408280dd06ca029c6fc40e5820a039202cc10500b2039606885af0b0214747014059859e03c439e8235020a03741b2804500b23684053c1a5037a2d845bc8b6d1ae2194c68689c080b303c439e873501561cec167810506ca011403e807b01ca06740d8819f1bf202bc06685f300be029c24484bd0982129c2258015020e148402c8c3b07f2417a02cc0151f1601646208646820f06742f9805f033e01ec05587030d4a0dbc291875d17622de45d682810eb61e5408382df16c1041e4b7897317e2278c73583de814f06742f9873d0e76037408380a708d613442a8856d032d041e0ce85f3033e1cf439a873b01ba0054083815509a215440cbcf2d0a320dbc0cb8b7885bf15f4203859a832f2d845b689c11a7a2ada0aac0fd002a03741e7857b06de3db41cc840a820f15b4268857b0d4903f60fa83c1202503c6167810506ca0114078807d01d206c407e8edb020e00547924107820a0d9407881b11bf2033416780e9008a01f46cc8197033a029c19b80db09aa07fc190844b00c2146c1c8884081e3004c167810506ca011406180cd0206041c053833709aa12740aa80f105c60b7a19bc0a708d63f1403082e9066d0b3e0828365008a1ca42ed85f502aa128416780c3102203c22fac72906ca011410f810501ca06740d880751bf2127c06684d709aa145c2f9cfc51bee01822edc22305c609922e9c4a10a97159c269443f90aa11e460d440b887e2e5a082c40b0e520414009443f887e278c6508b6d13822de2205c40b0baa38aa21fc5331061102e0228365020a13c42ea843f08160cac1e0905e89e313c439a80fc887f0bbc39d840b151d108e1b28ca68817080c08285d506ca329c82f873b0025101e299860716dd0cde19e826508520cdc117433d80fe01ec171826518b210a2167c365008a37e426b84d5036e145c0e1cfc51fe60182083c0f103ea0874131401386ca011419283271c0607d4083826505c6108420f8dbb022e070c16781550026204c0738035093a3fd2009c04506ca0c940838265083e045c1718e03064e07d420584211b76070c1678155101e03c4009843f173a26ba167c0e90be5070e1b28325008a041c132841f022e0b8c19381f51c06070c0aa80e50ba600d20e1c4a10f621c02083c365064e07d419283ab1c06329c022824d020e299c08b8df9067a17440e1880d04461bf437f8ff50bb6175c2038c730862159c43e84d30a3e37120e1c365064e07d42fa410786ca0c9c12681f5064a0efc1de83ab1c0634e402281bd0362108c6dd810703860b3c2a582210be74124409454b93fe31cc2b385f309a6152c5e245f3879e17ca167c365064a0efc1de83ab13fe1bf45e24107808a041c16782230dfe31cc2b384d6859f0cf4117807f059e374410484a7002603c22fac365064a0ef41d589ff077e011408b833d045e0b3c5e2443f86ca175c19283bd075634e402282ef05c6108420f800b1b763b6c6fc85670ba2134c21f85f38a3e3e2a2edc365008a00d42428dbd083e09922ebc0e5036236f22e9c49f1fe9150e2a1854d0d5516ae1ae8dc28b2f1cc42adc5c91efd14ee1e0886d107514de435883b107218fc24545319656238c57e45038e3e08da220c44116c1138e3bc8a530fe9133e10286dc899308045f344ab8eca232a113ca1b044d128e4c185bc848f39d41238bae890f2a3c241c1d7045d11a60978382889b077c32d4443972229b4571444196a211845c1443f879e3cb420885db099d10765f3820100c1) (q (ReplayFast.packedGroup 6 0x3ebc1f2842e86d706f42e8836a84671ce42e6880b009208cc13244278f5a1eac16744238d521a9c2b985dc882f3be474b8ba888232e5c08a8b98881710b42188df310a50a4e14982f2880f170c75a42e38ba20114171422983ae08a2202c9c317f627a21fec6631946270a0c6cfa103190af642382bd10950fe61b28c4282572414445812b01010fbe39a8c7687bf2c1c0328b0b16320b1458843b79c522ba21b7c35d10f2209a15bc77b10721b6c28e845685332c4c58787051621065641e864118f105260ca86e50292034c14c805f09ba15dc15b8323211a0a8c023883b102a366215bc6e50292034c14c805f0aee33a440e8d98832b1b940a480d30532032c0ca82b703f20c8c3c1881910750a6662b8061107e147c2d441958dca052406984dd08da12742d48c57032a0c8c84682a3008e20ec40a84d4832b11b467484d5104631e20a4c4dd028e0c941948a290b5a16bc6748c570c8a11b456b81f910460adc0ca807d02921d820edc07f0809051e0ed814683b316a42d6851f0c95051e1db883d03b2051c113c633010507661db883d06de004463c805b1529051e1db883b107a14841b781470532315c030822702e6076454243cf982224ec466436f876e2ffa19dc3610b310cde06f888a85eb00f444b40fd8ef6182201cc0fd00710b8e2b9873b09ad0b7e177873b1b490b3e144900881fb2f1c07e42c793d2198c72c42c58b0a198c6a742b79016274a144c80b151906e63958c548233033c0dc811884af15b4538424d87da21e4788835d104d08de24a8f7d13b108ce2418266845f05d432641bf8b8e371a05bc0b70b3502f640583ed037a1fc4134807d0dad02666cc807d1c2a1a8c355816f037d00de43c85cf0965001e4ef8c170afe252c41685990522056c2858ce7112a01544648947137608bc00380bd061a00dc4c34007800e0264745422f982e15fc2cc850b08c21db210fc65920922c6210dc7970e1607d432c87ff1a9d083610689c68413067c08f41ff80c2144c2d441f59c6e32420f7c2b71ac9070e2e28a10835b0e6408a419d9e0a25f20cbc60b1669060e32c8c6317f61a2a0aac60f1b65044e2be8da882232d043078b32821f2e6c32b8846820f0b647948390820720ec41e878318ad03f641e87831875039e102806081cb18341fe40db97d61f243598289046607ba061cb7716ea34ec5be40598a662dbc5bd860716c500e641d8839077230ea01bc6bd0ed9004e0cf80f0801f127c23784d2801b018461a8d9c80170d940228059035a003439485db043e003c030800b05de3fec547801318e606c408b80c3006e127c24240138ade174c3d5851f0fed002e06d85cb035a003c0308059001a01141b287290bb6174400980c30bae002c21f8dbd0942174c208851f0072099407283ab13fe1d5c022800d0e520d942ed80130186175c3d8800a81cb0d9449a80128073107c1924013835a003c030800d06ca0114394821f01b6175401c8013093e273201cc46b1399004e0068365008a1ca410f80db0baa273406d8045001a1ca42e585d1183610441af400f801a1ca40aa400d835a036c2e585d10baa0d94022800d0782004c01c84cd0986003c0e18061018604440ff818301fa17cc4ad8726801f0d9465383c106ca044400782e308520b441648f94801f030c07e8939022208d41e08365001e039c03e87b9176213b43a9400f818603f449c811107820d9400784e50226095c21483d7018624e400780af07820d9412b843310c219dc70d854f1b5a1e542be88b50c0a166c4b78c11109a2e6201cc00d078206b406d85cb0baa01641b2804501ca0ba417180610846030c08880fd127200e4089824d01ce204c1f5833e81cf21841f7842c81cb00341b28ca7035a2a3c0ff806103ea0d940228265001a0f0406d80c30222121419e810f0071004e1e081ad01b6172c2e8836505de1cec3c68c150b06320c28c8648801b01141b2800d015e13c406d85d50ba201642e58dbd034a004c39d823516f22e445b08b6d172e2e0c3af8d710ca636546dc403988d6003c24e854a801b0d940e98059008a0d9400681a5022e030c06d85d500721224824905f035a0d94177873b1e3e00dc5478015090900e606d90490b9617442ea80e6801b036c2e585d10baa0d94022800d0912130c25f803909e2223417780e7101e21943d780e481cf2d845cb8b790d26185c34e403981b6003425d84c30b9617442ea8365008a030c08881031742039c0fa832100721274007810f04ca0bbc083904910fa10b40d083e510b5043e1268197045d039e2ea810f151d00360068735046d003606d82090222030c0d6819d001a01fc2e585d10baa0d9402280e7021e09940728a8f03ae203c190803710fa33ca104c0db0b9617442ea80e7002506b602c8365019a06dc6de419d86ca074c02c804506ca06c408b807b01b6172c2e885d501ce043c54780e50642065e1f581ac821f0bbc44640e586ca01142438264801b036c2e585d10baa0d94022800d0186002c27881c305c60394073c235020d039600580f104ca3b5c16380e50ade1fdc28f84d281cb041c2088ded0ead00360228365001a036c2ea80e501ce412411a8037020631cc64f89f6820701640228365022e0b8c19e8321151d039e06d85cb0ba21754083403786ca0114162803700c103960228365001a) (ReplayFast.packedGroup 6 0x36678d80c98efe25dc06480110a36020a064c4df0192202403280d30385032626f880b1012019449b81c309be05ac3bf8977081a1df43b980d900e2171406a86ad10f22c12044c77f09be04ec0bd808901063e840cc89370386146c0648bd109ad02268248b99011208a4338866d09be04ec3bf8977059e18043be82751f5e1dec328832f168108a604486510efa1d74114819916f22d8475e89dd182241245cc884b07ae3f7c59f43978a5a09d4167432f8eba1d3c1cb839507ae167a0ccc08909be04ec3bf819884531dec5cb41999f421804296874f0ba60e5a044c4df0276022426b81750bf9022626f813b18561dfc3bd84f10a4201d45558173011105ee26f813b0efe0cbc3a786030efe0cbc3a684df02761df46ad8275209237c416781990a5a1524666817b07ea286c114835d0daa1c04409432f8cce25aa0ccd04912f61df426f8d5b1f0626440b98325065e0662290c4f109ea180c0b4814300c2351c03a451d837a1744352429f8a4210b4215816f053e01821fbc46f00e90b0e1618fd284d3228c5c842098cc60fdc4e140bd86d206f4134820901790cb6068832c89371dc44f844398c1615da1dcc5eb0bd2053c21c8bb68207040c1dc8bc718ae20e220dcc7f0629024639c8367146a21dc17785c9046601fc048421f843e2c321a9c67f1b163ffc3a18b1d0bae2c8212dcd9f1eb2362c7998072821b400420d822f1fc1023e0998396802f202c00b408d892a126c66f4017802e2c246048b04802f332c3138807002e1c844058ccb0e6e1904434810d06d2023441c8605011d043612d851d1016163c1a980170e6e1ce4086425b9016096a28ec5af1995106670e85e8811b1e2c3f28c01011a10ca1e5cbe30ea50d4e4058a61053b1614585425b8c822c3a086cae915a22c2455a86bf160d005e3ba801681d702b403a408f96222164586403581d600d200bc64110d220e441d8175100e2024047851d00c20a5c14e87fd1bfe005c12d84490eb1005e28e810d002e15cc324408f90d220e441d864f00be1fb431f86370c861464047880b0a762c12138c841064d023e4348113100e386c3028641011e364420c82ef083e209c764880b161e202c6cf86af12ce30944c18b090b3602bc34585bb0912037413888dd06a509c613885d8811f05d411e808f0795193e434883b1802332a320c72b10d20ada316cf9b00ba05bc7ad4625837a21ec219460d8e5a1a3a1c9c9df130a20c42f5839902460e4a105c4290416182617982bf071d17d61738ffc8be724fc4d2896f17da0c4c2ce4537837a174435644a78d6e261c0e786f2832b21ac0ca42a589ee01d20cac537094e0a940ca45db999e17aa2ebc65518c1174e0d080f08b5f1dd429d45a3818e01d225cc4b92019160e06b83248a67153407844a3885a10cc16182f281fb147407e445993d6211a204c4a312cd0ffe3d387a9059d0fce7bd806e876b210437041db949e20b20ccc07d03b5065e4458459177d064e3bb8c270eea1ea43d387a30e961e941678197076a2c5c3d287a30eea309c3a587a90f4e0b3c3bb8197076a2c643d287a30eea309c3b9874b0f521e9c1678777032e0ed40cc874d0812064c1ca83fe8327064c3eb87d30f2a0f5c1f284330a66367c58183f30eba160c7768af68b070d043ae858306ce42922c1c75d0b061d747768ace8b072ba41cf89e08a671e543ae83d71b66064c0d081990c0a05dc822871501a60162204c1930fae1f4c3ca83d716760f9421983f308120d745c54409964e1d7442843f3985227721dac3b507e60fac58d43b587d62d045a183eb0f2a1d741eb83b5109232a457643b5832606840cc87950eba0f5c6d9860502ee411438a80d30a65065e0c981a10fae1f4c3e887950eba0f5c1cc8aab208a1c540cb880b0b5d065e1cc83d70ba62c5c1da81971f5e102441385830b9208cc2d1458380b2160a1dac3b5077e0ffa2e9c39907ae16be5cb8bb3105d065e1eb8b371682065c2c1cecf163116063aa85470eb114563aa875b0a2a13e2017c6af08b6118c01089b30afe31943cb89d912ca00bc42381cf13de26140ea85e9014614bc71340db8e0a2eec3b180da87cf25bc2cd43d58f2e2f3a047cccb0106191c1d88d9110da14843de83e11616020c323886d1b2214841d887bd07ce386c6d683d501061814323814710da364429083b10f7a0f5c1f383e1011e27c4238c84b1631023e079857f011d0f56041864710da364429083b10f7a0f8455a8dad01061814323814710da20246c8852107621ef41eb83e707c20d9c324816f08660bbc1ea8dbb1c3616044f885831a2a2a844278bff08e1160e4258b548b0315fc2bdcca117a90f565ba8b6915f22e3c5c48655109627c44fa89731336114468e83d5158915de32a8d308a9718d4032451b8b8a130c2d68dc70a2f032403a45039f5e0e42278ce6317b601d2087c10f171913767398f6e83831f8c0e044d784fe0e5226ac60b149e36e2268c6b51cdd0f3623d83cc89873e3c7eb44c189be12fe36e86db040a11f403044bd81a612ee31e85ac894f30ec66044879266183c67b448587ca0e3a164cf850592120e1f282ce858f2e641638b6c87fb2c2c3038b0c80ef16141fe407580ea01da239c8091e3501e61ac8dc31f8a21ba03bc07900ee0b3a235c7770ae21fca22bc0d30b61112e03d8281087f))) (q (ReplayFast.packedGroup 6 0x4c651886cb0d9207940cb40d9806a036407541118d5e023206dc01d0771014e02980da821f021c3e7410d8f520b6a065c705177501d6065807481db04dc03a40d9826201d206ac13d00e903060608074818b031403a40c3828601d2054c0a900e9024e0498074802300440764071819e18f46574059808a2e92019c00309be052c3bd87730eba00cc044807100b2201c0618b8d16de2d8c5cd86570cc62f3c4f88ca10b4a2d4c01b8b4081871ccc06188a307da2d0c59d8797166a04443318d308187030c01b8cca8187202c0898b091632030c43c810c81872c6406183d7022604341b381bb085a0e6441789e319422f543318b0a81872c6406180d515762b141048abe81ab02e426e8b0a81870514580405980b21aec403880b162e20b45848e1b13ba304406189e71336278c650897300b2044c68485b90b76035406c843706c2363c0be8467035623b44a340d59c360164079810f105a277460880d516be2d9469d8b5c821f0c7c5e6810e81ab386c4f18e4501b101c604480d509be1df43b980710396332a038c80b011203540018773100e01c45bb8b6716ea2d241628b7c80e31dcc3bd80030112035440380711c361d740aa860b1b72278c4ee89e7194230444cd86851632022406a80030ee61d745d1884702b22e247578b4e82b31f040b3415596d62dc45b4821b168d04367548a9d0af627c206ac7330ab50226405880716321d743b980030ef6022406a8b170b2e228c5858b091622183c3cb8db281ab2c1440384df0efa1dcc08680d4828b2bcc557815515e104360e583df162503563bd8b17100e1dcc0f9808900061d7458c80d5109627bc4f989df138a2c346dc8b6b16d213f45a340d58006386a044cb05100e1dec00180330efe137c3be877307ae05ec0e880d501120a947d78db10c1239340a2906f088e2c640ac810d103210a20acc57900b21d740d28163035e19d413e874d0512153c32880d9105a2e4c5c68b5318c22dea06cc9dd13ce30444cd86870185022606a808903a205ec1eb8b05100e00cc26f877b0ee61d7443c81bb021a2c5c67880d8821b1dfc3be87731f5e36c42178e4d05e61f0c15f906f0eb5035604481d102f60f5c58288070066000c3bf84df0efa1dec3b9875d01aa3ebc3048da71a4903561eb82a9021a0a940dd84a31a4a2094179807f01aa18b435686510c0a2c5c06c8cab04b904361548399045e05b40ac843106822094086805904b62c5a086c10d0d5a1504353415983e60b54179807f00f603540ac867d0bcd05667ff86970e861a0458b40898ee607440f9808b02f60f5c58288070066000c3bf84df0efa1dec3ae88a3036e0da404482290552100c21682d5073205c40ac8fff0d2e1a0457242a990f20a9602c8d8b0d2e0d4c591422986d23ebc40a84a281132c141b484df036e0744045817b07ae1dec001880700661dfc3be877307da191c02c8e1b022608a47d78089085236fc17982bf0ce908a65848fff15ca39dc12e41d18e620f5c58280330ee6124426f877d1f5e36c41c88e4d026e0fda0bdc5970ee61df426f8b050396201c001877b0eba05ea0e5c8790c7a17140dd8e5082f707cc0bd8b9317362e345b7865716a6072c5bd417b82f62c620e5c65508b233d20bdc1f316262c340b3c167169a2d1c3cb843882cf059c305821b16d1059e2af882d0f8e279c4228f06815b18f428d408982ee02ac08b4033900e00ca038cb9317362e345b782c516a500ce26f8071155605cc019832480e3000c26f877d0ef61dcc0198ea51a9a1b6422b87e30cde202c6658fc500e221e458b8b1900b2386c089825d1cee2c22038c433058610b2019c80b06ba2c12001c4df015a01c400180890066152c3cc80d30db216b440f832681132024001cb15102202b403887730112000c26f40c787ae10b2001d0491716000c5c88b9916f21e6423d821b16a101c60638f1b00e103665978b65159a2b9c58083430172238a063c80900e341243bd8773015a02243ae807117262e545c88b2915f63bb44ee8c11204a202c12e407180e202b4044800280e341243bd8773015a02243bf84df0eba3e84038887d172e2e645958b8b20962bf43cb8eed13ba2cfc60888471092194458a83d70bfa0d3c0b1840a80e33b248248edf00e241240b380c701b1059e3cb8b7b20522d4c3418f7d087503665978b1d04362c8a063c79700e2031c4f789f313be271477681cb1c262bba063c8471016087a056c77b209202243bf84df0ee61d744bb80c901b2031c7478937081a2e440568139059e0aa457e8b9714e62e645198aa716562e2c5a88ac91dda1e5c24a870b13c6277465089b318222b8429c86f5192237a420b81d1066d04e64bb83f2815b1dfc04480c702f6032406c823512ee412426f877d0f32034c36c80ad00ea290c194881302ce0ccc4688600815b034c82481391a9a02b419a8812818f03243b980c71721063609c8074818f03640648b8b01922d840648089165641240648b990eba1dec04480c901b22e5c26f8b15046a1dfc4bb8797031a21244f789df105e3bb459f839915fa0d1c5218325018e0a94780418d819203643bd8089172e1e5c26f8b15046a1dfc4bb877d167e06344ee8c11108e1944731803115fa0d1c7e281999486168c192418d954e28cc539814b095639d472b857d140d05ee27b84750319) (q (ReplayFast.packedGroup 6 0xc6c4ef883102ba3bb4286801d1af641240008241125600142c9809b00d602fc07c8a7317322e0c58a815f102222cc5c5890b027e0dfc55980811cae07343cf814d0bc20b1a0aac3ff0ea905363cf87ff11263bc424c89f113661bda09fc89511c2181409185e5112604bc5b6867f02f217f429680f080d7277c1cf88311dda1434824824112560be446188c911b622540af82871df62e1c1c183db0bca04ba002cc5305f20e7c18d89df10620574776850d003a00041208987000a02c45398b830d7a3f22002c2f918a60e7c18d80011706277c1cf883102ba3bb4286801d048224ac17c815f029a225445988e11192242c00280810c1e0552015c01900022e4200cd049000209044958c5313be0e7c17c8eed106223643ae850d0ebe00642c7813f0c2600ac6bd831b003a2efc44a88b31192242c00280f9068629cc5cc8b8315c60fbc5a8858500d63be4202402b827e24ac4ef839f000241243dd88d910623bb428682410c26007c459890b056a179447982f906060dcc4c3802b0462412a09fc3730606277c00090490f763bb43ae875f073e20c430280190b1e143446c82411256314c17c8a3316da2e0c82583ef03961b7422681df1d760c6c0ae88951166224c464890b0cfe001407985de8033277c1208001146641243dd8b61048e240c46d8e9f173212941cf88311dda24ac62982f9003204fc18d8593016605544c3846906fd04fe00f89df1dda1d7c1cf88310a1a2364120892b05f22254459806f11c223cc485898703e20ad405281c9027d05564ef8e9f073e20c4776892b05f2164c0598987025e06140aa446987b20f6c510846882ab3a9c81e8155144112964ef839f0002336c418408393be0e7c41886131dda1434120892b05f2020c25244bb850a3a9a15ac39f05f20dfc55982b505091296037898682db10ac8008402821b29cc5198baa817b1cbc6c040a18e5e0bbc1a78266810717942c681c9156501be14788f10055000678e8c5313be0e7c17c80830002171476680011996020c405806f108620a440485590b8a21e41a088271016165c399808b017a0092037cccb0002020c2e28c53073e0be4181880b146a05640128bf3062e077c0578a5d0b8a1cac25d8be6804b0c0c0508ad0800338ec000802502da00040128083073e314c6bd82f90636007435d89df10623bb42868de5181a1eec2c78843048224ac2ab82831df60a1c1ed83830246025c09788df118e02fc1a18e330e5634ac4058b050f222b42012ce4713be0e7c6068e3313be3bb41cf88310c0a1d74000808318a60be41b9838b094a0c6c05785b10b5a00942e484811c22043451c805d00be13c47c6806f0a9a3a8c140818a894b020c0ef81eb1016094e58284a515a100064ef800104a6228a0aac067025d00064ef839f10623bb4286875d0106163c1208c5305f220240aa8b7514462dcc5bb859711b200045a487330dba077c18d815d058a224a0aac80913be0e7c42188310c0a3bb43ae808318a60be41b98c0d1c8e165c000873302aa11342d8847d08ea116436e8a7d0cf219ca041c0831c66393c4ef839f1295129651a873906ce0bbc2e685c9094914264838080889b02bc226831a80571b0401545058a16142441944b7807a3a0c25b85070a0a20ca29dc87312b913267d08635099114d606183948a43412476f451b8e3208d227ec72504690e761ce808089f3277c74f445988b2196a278c06f01e217ea265c71d046912be3148141092319c42fe4467854205c4030445983ee0804030818d1a55105e754884687f3173c1b740898106332c20b873106ba290c40480890dba1b6c102847908de3f141fc8060882f20243988089082d115e6548f6e887715b423c84d8882f1b7436d89fb08f211bc1f6440d93ea266c4f88ca112e6342461f855d086e2a0c2d98b5688171cc450f877b10821b6c224847908de01fc55e83ec855b0ab43b4876b11590fe62d182f682c7125448c8c53136a0ccc0b143f78e1e314476e43f3836a10fa1f6c7550eb2151c27c43578c1e198c08a409990ea173c39b882701320d5c58243e980fe01ec33e40998ae621d439b85cf008e202404c43df81c2037c5d543b996162c2478b8d09156e1754022844f0aa213620cec19d0d1500fe307803f13d10e5e3d1875486d30e5c0a08bdc800b02fc0028a7a86a70f5468d8c64866f0d4c62b83c7066d0d4e1a98c3501a60f24656435386d20d4c3708321107d0da62d8835388fa3f0219bcc57040a0ca462b82050c8a30d42d386e0807321ac01c42d185a2132a050c0a115d10cd639b85730b9e1ff44138f5f0131001e307800686671bcc15d86ee864f0d2c257431f804a271a179c0c502390b6e43d82ef0ae63d9216ac6131bc50b0e0da887b0fbe15c421f42a98c1e1a72152cbfb19f50a261768f8e84b71744540422f8cd63a82114c3e907d60b3a104c87b1f8a10b421581bb03e70bb403041d199021e7c29a41cb8e3e08d20e2c09d165506be0f286cc83571e7c6054197837a21ec1fc417d83ae081a0bdc669188905b60ef81b882cf182c3298d0d1429058e24a858512a625f42de866101c2225a0acc5c5146a237404580bc805f1954303857f0e0a0f544f88973005e166209bc1e5026e05320a2c1bd06a210c20a1c633206e220a09ec65f1c91001e60b8007126504de3ff88030389) (ReplayFast.packedGroup 6 0x198c584860f0226283c76484951a2a1694085819d12fa11744ef89850bd6053c12082c51062079c416410b892a1a72083c41719f612bc58640a990162b4476488290f2a201c73088090b2e2c1c38780a9161a087c67d81f513e21ffc2bd40a98b8a26742d68dc708fa041c054864b04e607ec668810a84cf150c33e86a684b718a403242498756121211cc2bf052508960de825a83e31e9c63541e78522155a0e3c359181e1cbc10183bf17cd04ae24d83d481fb0634075409b84fe09dc06a813309da0182018c775002e21c45fa8afd01fa04ac04d8031107504ae3ba887110761e8c3ba875310e22f8c60040fd8eea21c45fa8017170620e45ff82b718021cbc28980fc8137005c3ba887116a220ec00b887112ba2d842308b8b0d5e1dd45fa8afd0f760ec4595878d05f2079c2bf812b01360bbc49f8ae3134a349a095c01707622cac3dd8c010f1a079c438895d16c215fc3ba8bf515fa0be42308b8b0d5e15c46b88ec48137090400b83b116561eec600878d03ce21c44ae8b610afe1dd45fa8afd05f213ec1cc8b8b0e0e11843578a3314e607c48318b990f2a38a449f88051362269449881ab0dde1bc4366848f038e07b4729812b1df20dfa018cc0110e21dd400b856f0f0a2e0c04d8b8b00622b8c39d8c8281371e8c04d4031802e07c40188b9883e3300443887750f4a0f2a018c1f110e2257460083b109f60e64120801716561c240f586e505f22d8451987bb105215f47488031127e38a449681e7134a244c4be89b10cc61b2c74c826b06362b0481f876f01660a1c749837d031200b204dc871013507c6438801719ae1abc5c5809b8e461dd46c0809a83cf2dac00b8b6c83c32ad45848b0b0172198c15440438c3e38b200dc241003622a402141d38ad60b3a0e5c63b0471072639a8f7e82db0e440aec0ed00c10536041842e827f06f41a785d10e6a0dac0228df911a603a421d806102e205cc19e82cf0ad2385428e412f8692074a07fc203017d03e63978c74817f0f0481940ad88da16a2052c9ad040d02863b9839681371e8c3ba87550ea61fd43f984e3057e143c1788c0111ad024e84a8490810706d434f83ff208d01be1ad86248007000c2658c7680d7170c626406780c23e3c625402b82760da200fc6db0dba11f40fb8201015a0182002c001209200145cc40198b862a02002c001167e00640158005003e090449589df073e3bb4418828f0a1a01ac0498ea7039228344ef8eed073e20c42868005051e007c12088af000229cc17c806f0106019c4c34093800a007c4ef8eed073e20c4286828f048200ac0358895124a232400080f318a60be4025806f068a0c5c4c385930dd901ae0008019172224ac629839f10520be41818373029618740a98dd916f20dfc1a0887b037a0f5c1124067800a277c776828f073e20c42868241003e22cc485889511c224ac17c8081014a04bc0338185097500ae00c80011722277c000802b1dda0e7c418850d0c0a0014147875d003e077c824824112560be470b8b79014224bc6f28b611166242c0358ae300de0bbc4c38b15069e099c1308049043a3b1c5c181e507160204049813e80d70c0c1188d8a8057001400c800104820e7c17c809b00562b244ef81df03d62e0c629826b068603fc6ef806b1a8620cc3088b6d0ee6196a035c1eb1706079c539867f003e077c4ef890d00d6224c2ab883280d713447438b8a8057000404d806b10520c0c1b98ae3162a21ec1a7802a81371c0c002801f0002090449589a7073e0be45398ac901422db404d8ae30e5e1cec3928b8316a22e2c0f681e509a21abc4c38c8f0b1a394c284409b800200140508b6d0e06090462989df073e0be40f583431706377c07f872d0e32026c5a88b8b0a0a184401e88330a0e140405f84930cca1e7c45e8951096102fe00080050142314c17c839f03d62e0c4ef8b6d04820d0c6ef80ff0136079c00f8a7303c21c645c584d1111e241c49580810252221c4b4888b0e5a2d4401e85050e0619fc00c8ef91b2e043475382ab049224044ac84b68143146c27e85111705026e539801f03d624345c1871909a22e2a035c87b0ad601ac000807d000a007c00c824113be0e7c77688310eba1434147809b16da184c2ab83ff03d61fe41778ae281371d746fe823480d715ac43d89df1dda1d743d387f2806b045c08d85d1011500ae1778229086205b40da82db059e01241c3401d8ad637fc3fd8e0115561c52002cc5305f20e7c18d801d003209044ef8eed106214340ae80050d76155c62982f9073e0c6c4ef883102ba3bb46bd9049000224ac1438efb0706061404b802b0c1e131409788df124600d45cc402b98a60be41cf831b1256277c77682870706025c77d883102ba35ec824800117322d8401580bf118a248401ac04b068900ae01589df1dda1d7400280011aa60be44958efb20922e6459f8b1507b2314c1cf831b050e0e0c04b8123030a01ac0578d7b06820904079834300922b8c050872f102207dc36d8387171611d44c386b70d6a04340758525006a0b3a035c00518a60be41cf831b13be20c40ae86051dda14343ae802b015e35ec00c8001048224ac2c9809b00d60a1c77d8383030a179409788df11b6231c4c680bf0c4603cc1a1867f16c22db457184fd1d7631dc2ef406b8d760574286801d0aad001662982f9073e))))) (q (q (q (ReplayFast.packedGroup 6 0x458988071cc2087c5078033013a00ec13b827d059e05e401f8c5d00c21e5427d8cfb022a27c44f7896513be26146dc85eb0ed6028c0a88fec807f00944058001162600cc04e803b04fa0b3c13f8277003e2c340098b0b0c1604cc01f883107320e441648b04807f202c00f8b0d00262c2c305829d100e398401b8ec913c627746508c11127628544668b0702ea05c42e485ac80771d643ad8c270326023c1ff40339016007c58680131616182c011803700022c4c403821f10122c1401d8d8b006616ac61387588077024451a836705de1ea42e482328067201c7308d8b1dce16ac1ae8c5d06461e540d64013804a202c0118b0f006e000458988071cc2007c5868ec90076004c3ca8cfb13e226cc16b8b070b9200cc27887591f4209dc582809d10ee12cc475835d1b1500ce405801300022c4c1ff87510066415c01f8881013900fe01b8023006600fc40580011626004c3a884f7161e1e54764801f161a201c7308cfb13e226cc16b8b071fa227bc3d48809000a2ba403a80d300c207e40ee8065045900ce405803700022c4c01180130ea22c3c3ca8ec9003e2c344038e6119f627c44d982d7160e17244f789df0c0a17dc4188399072a0274582800511d60d7457440138076202c01b80011626201c00f88090eaa1d4c27784f70026018474a8295052e09dc04e8093065200ca049c09d00ea00ce6c580911609004e405803700022c4c01d875309ee1d54012801f002600cc04e40658462094a01fc5b10b5a1724708401385c209fc009851701f900ee012880b006e000458988071cc2007c10f8c270c6a13c43a58033013a04ec19740339016201c00f8001162600dc4048b05012216ac6c54025901600dc0008b1300461e9c01288671546280427a87770c6a18042fd864b027607642d88c370b9200545f44025848208fc40580011626008c3d385251d922c3c35788071cc2007c586821f16160a74305802518ba1d4c0a5875d105a3cfc4ee8c111276318c15e85eb06f6028c0c28e20804b08fc120880b003e2c34585860b053a000458980230f4e149458788071cc2087c50784db09e613a42f481db130a262c3b489ef13ce318c41883d7054e0e6404e80f703e205b2011c80b003e087c5868001162600dc4038e611d9220242cb8b070066008c43387a716160a743a98eaf0c16136c76c897c80472024405803300022c4c22280370b2e2c1c395801f161a3b244038e6119a60094011866f0076133c06986350b5608f440b85ac804b2c2c4f68eaf0f2a0a92011c80b006e0004589844508ea202401981b90e56201c00f802309923e846c589fb04b20a8429a809c8047202c01b80011626111423a847d101200cc0dc8807003e13c40118d8b13f602743aa8d2307fe3ebc82b80a88047116410081f7002617e4030851701d5007e404801f0066007c01f880b00022c4c43a80370b8a201c61387790c7a29642d680cf02e205ac3f386ad07a215ac3ea8be9055e19f40c5801507d237c4140401f9016000458988751012019400f857300460cd43f987a701e9007e032880b007e00045898037004a1b6c36e801f08fa11d44fd880907da1d5412d83ff0126096409c402590162c1c0328001162621d401b8099004a11ac2718060804b3b244058b0f0e0e00dc0008b13092a00fc57485c50cfe201c730879507fe31a44d889b5000a27cc04e84af020e2c2c14e8ee9146a009204cc5c5100e017402d863d14b216b42408e1102e205940b5801507162e9c7c5839104ce06843534065901600fc5748001162619fc01b8ec9100e398438187390e561cdc18f8b0f160e2c2c14e802502b22c12012c241047e198c24a86af15a207ac5078025156a00f40b183f7022225c42ca8a0308be115417e89a511f207a4156824a807f202c0008b13006e17144038e611d9212f401d8b0f0d5e309c01f87030e6e0c7c5838b0b053a198c7578d5f12fa1e544c28c5d1fee136c5fb899c807f202c01b85c506de2c1201dc72b189212fa000c0371052202c76488071cc21eec1608597160e086c58685c500022ba425e82c5161608342604001806e202c4038e611d9220a43dd82c10b2e2c1c10d8b0d0b8a1e5c404803b1616096c0e1820d0002211c32885fd049a2c12000c80b10523b244038e610f760b0401b8597160e086c586803b1616271c23e81c31012096c4f78001013a032432d84671a4500ee01b880b100e398476488290f760b042cb82c5160d00de4038e611052202c764880900ca2c2458581e7160e00ec1608b1301121cc41ea89ef04a22c3401b8b048077090411f880b100e3984404806503ce2c1c58586631612183c0898a0f1d9200ec574803f161e1abc5038099161a043c2aa884b057a0f74063c22f1a7a233a04ccb090e6e019458588750ae6008c55a81e10172122426e80fb0eba0cd2011c02311ba026201fc80b03ce2c1c39b880900ca2c24585860f022639dc40588071cc22c2c3318809179e1e542228033089e1d4c68484db083100ee4058b05048208fc40581e7160e1cdc4038e611012019458586631612183c0898a0f1d9223741fc835d156a2c3450380c7161e1abc087803b007e212c15e899701c2039434383dd1c8a278c5ac40c790ee1cdc1ae88071cc218343468e771f8a018442582f702d6031a0f3c80b100e398440480651616) (ReplayFast.packedGroup 6 0x45c1426380021d1212ec001173d096e15e802c830f17a42f781871ea109663b48fd509aa265c770409f9c3e161404f8e9d12ce262c2f542558e7601142e88d9884a7000459f415d82ba1d52127cc270fe508e62e58f7e827b197464b40a3827a028a0ffc58504f616ea0f0c01f1c7907662e58c5a83af0d8423241c185fa01520d8c5130ea506463a98e9b0fed02b62e580ac82fb2af471c41718dea1adc0f040ad815a094a0b7c0ad03b103e617780f882d315cc39687f282bb1d4c04dc27d04ee026c16784e909e605720adc3e3090504e63b4801e80f70d1c11484290382064403d833f1022075a092c1bd0b8e072c7e28ed4814f344401b813880b3172c05381ff0362016208bc15b021d03be3e48cc70249038e20f84250655003e1b280c1022d000e38e8c770eba0fec7bf85c900060f343bd84df1022003c28b8f0d01c60f5c40680ee81c7003c408871d18ee000c26f80e30ee61dec23d8f7f0b920fec36f880d10fa05a2007c71d18ee1dcc23d835f0e96003a0b4c3cd0a2e3c340b781691609003e001871d08f61b7c24f800f049e1c020b4c42d04aa10ba077c6050c6a386c5cb882d13ba304423840e382e22aac78640038e3a31dc3b9871d18ee1dec38e8f7f0b96011c00785c907f611ec1b686df18ee05f40fe880d09821df443e80d30b622aac0b78169064a03ac0718003102208e41b8844b01dd038e1988ff11f9610bc1b8400f87f611ec38e8c77001e0d7c29e80e282fb1c747bf85cb008e11ec1b686df02fa39344fd801500071c747bf85c907f611ec63b800304b21c04250851484b31ec407186fb09a5094e2d485ad08ee145c03042518d5e319c19981e0849b000458a40df85fa037c05885e2811326644f189f11ad61a1441688310112141c065424b837a0d2c1d583e1085a21ec105424785da10fa121c72d08f6170c2b9824109b2080402342418b863e3c75a423f868e15c42b58229041108f61778f6a847710a43f4842c836705cc356411f836603a408f423789ae0e441ca8277059108d626d83b484671954608893b10960af477885eb030a0562116c1231fc508ae4fa899b1a3a05ac5774097812e053c09642278746024a06ac0d50721087e29580371f11075e0eb822a841b3a6c3ab41439f623ed4604826917323ed4106821f16a23ed46048b83058a050c11a8b6c843f3ed45c5420d9f6a2e2c7da8b510a763ed411b8b78814f033c05341439f6214ec7da877b143e1b6c23e84751802050c1f68f0b052a315a004c80105f60bf436680091221029e1b280a683ff01141aa81ff059e0884106806108ee136428c85a880b303a402c41ff808a0d540ff80610a7e11b4106821d1dea0bca106c263053609920ffc4770ace13620fdd0470ad615c41f982ce83d327ec44241e782e60f2419241e1807223dc10b41dd9dce1d6a0ecc0750b59070e29785270969039e073903483731cb476341ad819e05da0cac51f0db240d20c9cd5b04e9063e824869280db01b4470418b806e005a0bacfaf08550436120810c82db09042ab416b847e1032003c23f0482001a0b1c23f04820f7a098c241047e04c20acc23f04820f7206dc23f0482036a029c24100a5052611f82410ac1051e11f824105e904e61208246805b09040164133847e282a092c2411b95044e120823f054d0446120823f0e81043e12083a8820f090411f85a081fb08fc1208e5281f7090411f812481eb090408740cb84823e8a064c23f0b1902a6120823f0b29028e11f8552813b09042464099847e090477c4093848208fc72b40918482224a042c23f0109023e11f82410879022611f8b58801308fc004406d847e2242032c23f1115015611f888e807f08fc443403b847e09045d44039847e090445d40378482090a019c23f048201b2015c24111290096120805480470904457401f84822efa00bc24119cd004e11f8b568003202c0008b17031e202c4038e611616198c7648001162e005c5898797101209744f88ca11366007c586886b00262c1c16b85a5161e22ac58440139016004c0008b170816202c0008b17002e201c7308b0b0cc62024009809d04ba27bc14e8ec9161e1abc1db880b00022c5c00f81951619007e4058001162e005c4038e611616198c4048013013a09744f7898513e2328414e8b131d9219fc50a8d17160e007c587802315d200940178b08804b202c0008b17002e3b2401285c9078e122c62b8c4a804b17240a4401f90162c2c0008b17002e201c7308663101209744f88ca11d922854583867f13ea266c4b9829d0b2e1cc40448b090cde00aa009c80b00022c5c00b8b131d92201c730801300722c340128b0b07aa27c4650801f100e3984764880b00022c5c00b8b130026009458583d513ea266c4f889731012051c574814b00722c3414e80230b2e1cc40448b0900570ff41dc40239626283c5878299004500961dd82270055008e120823f0d5e1e5c1ea89f113e635bc4d9896504762714065853905fa2a5c5db401f942a2c1a009c80b00022c5c5d88d91160900064058ec9100e398401b80011626007c586821f00462c3c357802500262c2c14e860b0066136c22485e9131226144c58ca112ca27bc4f38a1518c633ec4188b0706ea1e542e4809d01ee29640ff40338482202c00f8b0d00262c2c305829d004a3b240118b0f0d5e)) (q (ReplayFast.packedGroup 6 0x32026c37d00130934004880f1dbd002612f826908e6099c3cb884304ba099464a823104a6050c29d8eab031e002442389f113e635bc4d989c51d66040c3ae8bb10f02052c357804d01de1b22081c32f04a620fc6008259079611dc29185411b050026129825f0a763aac132847304ba050c254826904ce1e5c12686af0b0a0f541a9836113e227bc4f9820f0932125c6b78985138a2a5c4c3858504a614ec0c7834f00122a241e08f091b861122004c58f192a094c17c8009038207140ef895f07620f847d58103085220fa12fcdad0afa09a423982670f2e0994357825d192a094c0a183c91d56063c0178d5d0672125c0e28a91108e2fe454489f113e627d418082ff001635bc4b989b3138a266c02a827b1c5e3acc02684010045050e133826904a60a440a18dad07923aac0c7894e83ff198c0ff4243836a0fac218407b82b610ba027c58100f5003e007877b03ce204419982530ef620447858c0107860f1412c83df1b06104c299804e80c7018c3428687043e014404241e78ef6094c21b836b06460cc2007c25305821cd40228d8d0db6003c2378ef48093094c1e0877b1e163e2c0f3851306a9003604d8253069e20440248735143e08041b5800c80931dec12982430092097c785833386d60ccc1918e0b20de11fc3a98d830826153477e82ac84bf094c60083c30842104412c89ff1082097a198c33105c20d72006c00d1e150df63bd825307de0df40a1444998ae3e9a069c2530782034c1978fa68137094c1f089931f7e1f2c13e809b028204ec1678bb100c21d4c2a683ca888f094c4c98f1104a6264c1f083b11b623efc62b88111f4e16c40a1846d01d90f3e2bf8607079d1116027834902820b3a19cc43704a60ccc1918bb100c209dc19c443784a60ec441f8fa7078e0b843a7815b0f95025e2d68e11031501b660b8097150601b2099c5a5086e04ca111c0a104462af219dc6150675025e2bf8c17130a166c04b81d487970c8c1e542d3934e305c4c382d30d9d110e194852282ab0c7c0aa42178ada11e410b44418cca14bc2f4421784b2148a0e7c1cf042d10fe4d38c17130e0b4c5f6443d8276018221dc31f059d10a65d88bc70722048c0768cef0be10f7e5d883de84ff09fc06a41c185f607021cec2f9019203f4483839d004510960918d448207040c3028c57106a17ac13b81230729108e12c8279069510761948074839706f42e381ca84330f840de81450b8e08640e582ed0c9628fa144c225051205121becd4906fa11f462b903686f7200c1bd85ea8367018453c8325050e06ca041c2f307423f141768779010610ca130c25f04c21cec02444199f6e01d220bc84103160caa208c2590eb110360ae8bac88170b1c3a944058ed607b436543fd8a8607ea19cc581066309dc19c815b066219d21fdc2e102b50ba617483ad1bb90fe60de83d102b60fdc1d68df687ef06f41d082cb04b23ebc060806085970b2c167831f05690f46170835d07a10fce50e8ee50ea60b84163825902b60b3c1f6cfaf01a90f7e1ef875287d31d4c07b83df84b2018213cc14107fe057211dc84704f21a120bbc0cf184d030609d84d702ee0304163834a836f31240db83af047504d609a83488257198c2c2849502550f7674d875287a30e841af43cd875a0ebc26143cb84b20ad21e4c62704a500361e2800c878f04ec1a543bb8e1a3b0a1dcc2f1080d08e639a8238876f030c1a443b58cc616921d4c05f00b60d621d0c2f305ea018207cc87b01f10e5e0a0831f06910e2e2b582f70d510e1e39f82ce870715cc6a542e58e5e21ec17781b518ea10fa15bc60d0d1a3f1a007c46f001a06dc00742238e3e1eb411182e50e021fdc15b86da86ff11d436d437d8e3e37d21b5c33306d5096e401818f04b616ea1b8c65501110dbe78885b10b5a11ec147436d900619542ed884686d70c8c0304243907620e41918c0084830d0c13d40b78c3202da0c5c2b51a420d2a093c127031506e624b845b033901c60dc80711892354a0dcc24304821e240dc41c98b8607221b4c60f0afe3a321b3c6db0dc21cd44fd436193b2346c1ea435f85ee013e17082b4809b013c02641879006061a105c3e104150576772815c86bb016c2ba43598bc219321aac5e10c910d2e3008dd4869317f46ea40c3818637520c6c18d1ba90cf63188dd4866b18d46ea43338c723752198c5f71ba904d609a8dd4827704ec6ea414182823752197c6331ba90ca62758dd4864718dc6ea431f8ce2375217bc66d1ba90bd63178dd485e718ac6ea42f18c523752170c4f51ba90b262738dd4858f13dc6ea425989de3752029c61b04b10136026805282631b44098420b86a2082a089cf4b0225089e1d0822680cf170c03341638e5e10720a4cc9502c50086010814882670084099429f95560a7a038c5cb00e10b0639a88d284af170c12b41198b8e046204dc27f01350afe3bf84ce856f111c25c417f82fe056215ac5fb1ba90abe2ff8dd4855b180c6ea42ab9aa611ec2e58a59189100060008442831f00040c7410d80020432154c00108450a9e0008410854b000429842a18002110214ec0010df10a6e000905e853300048354297800240ba14ac0012095012e000804a8527000443e429180022d42147c0010bbd0a1e00085dc84f7000456442738002204a135c0010e8d099e0008b8a84cb) (q (ReplayFast.packedGroup 6 0x784012803b132a1f62081c99913e23bc415e8102800300041d4413780020d6209ac001054d04c60008402823b000414d411180020a4a069c0011c4502c600083d2804b1954608884b12761da43b5860b004a041c4b1803b030a034c119402b8056238401186550d5e02c44cb89b113de0744056810390960784680803a8163251435789a7016213444c38465035e0322058c98518a6269c0c3830d06160a2c18c407380021abc5448e23192a071417c8005073e26c44f781d1015a1efc01c80330076231c48580b100e620bc15281ef13c62774142896512522acc0a786ec80e70e7c17c876b020e379430e89dd00e6106c494814f070902c60008e23151207141cf8c950206041c41782a503de278c05881ed1ade04c2083c76b0271040e1cf82f90c3a02d4039410185e2040422282591b91040617882b480a30b6c7dc8050813721ec04d40ff809a031c1fd834a81ab02fc0268a3e81a7162c30584e10bd9031e0268503017f0cf43bb8422815f182c119409d8ca20ab204dd04703f615c46e4407b90f608f40e58fae80a3170c16f908907fd012643d83ff0fe61fd42b58020808b16142c3858905e2019464c8099185d010e4f2822505123e3c114877905da0e6a020c0d5059d00b618f8134804f06ec013402185ce0b3a007c001001e11cc824829a801f41242398267001e3b7c6d68a8904ca00043578e231d56185c64a818f0afa03d4503855510960af40638158801f099423982670d5e36b4544800f05220a843838021209200b42be85f2805b099c00087bb0cfe32547118edf0afa1c1c357843f123a027449f826d1d96254c4d8861f134a1dac05981ab17da079403d40218e0e1abc6d6802d00421482016c803060e0c2461040218e0e1abc6d68803087e26c40d58953049a0be40e287bb00421ae44448c211d861d740ef825307c2065c024402180020bf417d88030e0e1abc6d68e23192a19fc05d830f061a131c159861f13c6057c03d400fa09211cc1338dad1512099476f802d001e15f4000824d06821abc6d68a891c4624fc4d28041080a0082020c0010d5e24fc4898e230e123b0c0208ecb0d8a0c6c1298399073e21ec177842b07c20712020c0af017209ec2e8804505c6047424480dd081100860008e231b5a1abc49f896f008626944c389b111f612a454487bb0042166c302825306821abc112827b06863b0c39d82db05be0bbc3ae87950d9636dc75940218d5e325405d80b901660c4c00f86cd114e243c490802100820d14560821305ba0912007c00104ce36b4711880305f20bec17e830706120c140288709001e1dac243825305060e8476181c505be0e5c1ff400f8002099c3848ec30d5e388c007875d05b6094a007c00f13c620cc310802119f1003e6b789730d9e003c2cd405180020c14184830705fa0bec40186af1b5a388c610805100421dac75f811080a300044018309017e388a016c00108e6099413386af1b5a2a247118051005a1dac1d281ed062a2464489891717b224fc4f186cf0b2220ca016c05108e609946d6802d04ce1c246d68a890002388c07f8edf0952099c3578c951d2215f450389f1130e24fc46a897d136225bc1178043003e006c01d82530f420af442486510572279437b827b0b6e0582028c00108e6099c1328dad005a1c2476187030ae61abc5448e2300a21dac1d281ed02be278c6b789170d9e0c7422780b904f617446da4051951211cc13382651b5a00b43848001192a388c1328dad02020bec40180511d3e188405d809b01a5040613282670d5e36b4129800105f60bf4010824d05f207144018ec3095221ec16d82ef07c20d3c3ae8145080610c4169827b09f6069446a80b900360402016ca89005a099207fc3a70c4202ec039409b874e188404d859a81df0e940f681ee81a731b408340bf9d3e188466e409d874e188405d8210813725e44b988a113c60c743638832805b00042be8edf04ce1abc7118c95140e026c4be89b113de08bc0568037005a3a4449f89e3134a057c74f8f39002d00b62be86af192a0bec17e809d021a16f4128845b005a07ac4ba88fe815b1e84676409b934e305c4ef8137130e057c74f82fd004222c42ce407b804a005c4b6803f0aca115424784ac809b04ec6138278809321ec177834f048609841ff822103a6411a018c2df04860ffa017c2b5058e0eda013c3af00f5003e3108020801b05041cb82d9074100061298627000100260ad82cf036a10b2000c24d04a600c400490491dbe000412980bf040a07f455880af068e0f047558f0b066e18141b58dad009215fc1e783e68013412454480010012003414a8edf031e00043bd86bb1d56325412983b107c2264c7df883f02ba048c3028c570f2a0db46d68013179d003600481e7052900064078edf001a002412980bf03be2ac4132800104d2204413387970d5e02bc12983c11d5600247618659108e27c46b78973194226cc5608e250a7240fc0078ed501a609ec0a489e8801f36b45f585291a050036132800d1022050a006c009052a3b7c7558269001a2044133400d8136161412983b107c236c47df86591326048c3cb8bf9005e0db46d68605015a111a004c25300621484004847304cd002612688430012094c013804d031e3aac6d686bb04d203fc544800d0c0e0f54162816a801b1dec1298027001e) (ReplayFast.packedGroup 6 0x1b82054c87b00960934761872f05de0d3c04ec243000d020643d872d0ae61dcc0038383036a0c7c17683a10d5100b60168252808b1cbc6c6402d80060bc400c807110f601140e280d31512099c1488005092a254c0168ec30e1e1dcc1af80810ee63b0c038829105e209ec78a844f0b621b8478889fb02aa0d22040c5c7059a06fc2d6831f1ec60312016c72f01f20bc4003802d02c5001e3b980488007094c04e80190156000c6d680811d563b7c5448c9501a6006404e871905de1dcc0034003803202741298003015502061298019013a020405480aa8103027400c80ab0032000e00182ef010102ae05089fb1d0d02a63d1877307e6088c74340818e321e8c040409d803202a404e8d8b15123b7c1298dad1d56034c30b81c5192a1aec06d89f113de27d44b989df09f2266c75e883107320e9405540db838a3aac069861704ce0934063cef1018e15fc32a823310960af44ca815903021a1a04ec0a91dbe094c6d68a890032036c13380130499001e3dd809d13e227bc4b98451000d027632a8617108e08ec3ca8369132d004e3b982ef1d56034c30b8c950e5e1aec0c7857d013a27c44fa801312e632844cd82fb05fa23bc19d8132813b0dcc04e823b015e265206dceab01a6185c54480190e5e071445c81df18a902ae3dd816d0a0e142c34285990ca215fc05540c78ee60272056cc170c1e3394003409d87c201040268795147e211c12c809c808301346a287550ea60fa4205827d05c20ebc02040ab809a0ab417082368153094c00c8a890152362c0e282671d563b7c0c7808d9d861dcc0468d5313e20a4465089b3142a1c3c73e80ff0f2a0cd41f4408d8ee6211c046884a8153094c048cedf01220096012827281230bbc3978eab01a6071400289ef19f61e543b987f707de0f72046c34d07ae1e5407b815d040e31c41d7839081031dcc0c8406b87c20d3c39781b71b1a0dfc77a80c501d61b6c076847d02c500963978773012a36341bf847d02c603b451f4019a09211cc1268025001e006413282670e0e0a442e187091d863b7c5448081038a094c43d82db05de0d3c1f0806b026102062b980d3000a27bc129887b05be0b6c1a78795108e212432883d7053e1a8a00cc01904a501fe7c781bd03963ebc0308119015606b2014c3e1037a072c1a8802880e701fc3d381fa80230bbc1a78229028a098419f842b048600447cf402b87c20e3a00ccedf00e611cc012887b15120994069800f04ce1abc00c802b038a011433185850102184441681db13c613fc82d4081801e00941328a8910f6099c00c802b038a01142c280d301de1abc64a80811d8607ac69481ef134a0e9c6088bf1193624fc01189c313f202b40e08159092e1702040c00f004a0994544887b04ce006401581c5008a198c17780a9184e06ec1d7843300ab0d3c126404585e203fa015c0d301de1abc64a82f9000a0e7c77689b113de07bc4f189dd207e02b40f28d6f12ca24a402286c90b0e1624148845f00aa241c07d80808033099413386af004a2a24069800f0eba1dac3b480910cc61614015808d01523b0c0f5801912ce106c4c5824d073208b42f540199d8607ac2c2866301a6325417d82fd049a0f8406380190382008c1d382d513c6277448b82b31276036c68740c790f63e3c17683ad029902a62c282650d5e009417782db0522357c3ca824d07c2026a046c5850cc6034c3b4876b0eba099c3578c950c0a20ac3098107004623d40468ec303d6093400c81c11a6e201200ccec304ce21ec64a8435092e0064148808b0d6208644d280a904f5006643d85c3193215cc00c9089044a2e740dd83ff008e095c1c6408d8b0a198c357823105b60a4404684951abe0aec0e789708057161433186af1512034c64a81c500560be454886131bce1e7c049409181a609943b4876b0d5e009433f8a89001e163c17880ff038a0be400289b113de40fc05680c71d8607ac520804b1172244c4258091127e16d437940c784ca034c544800f004a0bc407f81c5000a26c44f780ad0d5e40fc4a987690ed61d7433f858f05de0b6c14882d7092a1e5437990470aa2024417588b88123034c54481c5073e0be464a80911bb2054c4898929127e2acc14c85870b1207341ed810c80572a240698c95038a0a5c17c88b913c627740f289651252162c1ce4025a092005e129801700e5006e0af8f4b1bca007a00bc02b1512003c239826504ce05040e287091d861c1c381818f1dbe3aac0698c9502721dac3b486c3004a27bc4fa89df130a266c6f2801b049a325400b88db038a0a443dd818f1d56034c02c80d504f6182c03480df025a3222012c84b07ae00940638de50c3a161411989dc82831c24761870705221c0c0c78edf1d56034c64a82f9000a25f44f7824d1de2212c15e884700b2044c374827b13c616fc02b8917029207945f9402b805601ce239811c8057063c76f8eab04ca003c2398a8901a6163c1338073005604e61b9814113ba304442583d7018e182c09c4141905a36e430280fe80570dcc0698c9500562774608884b07ae0094063861d02731614119402b81a632541268de5020e1da43b583730f76163c1f0802513e2328406a860b142a00ac41840258ed21dac00b83730f763bc415e80370302031c0b3802480d301a40d381e10d11009608386550c161da43b58ef1057a)))) (q (q (ReplayFast.packedGroup 6 0x3b7c001826904ce1e5c08e8a8901a60a540e282310392001414889b113de1c2c24a8c91002234440bd8170805b1dfc174401781a6185c0018edf04d22a2401684a90455003e23980170d763aac0018edf04d22a2406982670f2e00dc14a818f043633ec14889ef005a277c6d6847b049a0104302860b007a0dbc0078a7d069101060698135105a0e643ae8367005500f63028eee806f3b7c001826904ce1e5c00b86bb1d562a24069818f043633ec14889ef000a07140168dad07de1d7426f8439075e04ec19a83c706920b843a7871301e100b630b816a805309dc1d0401f91b212ac74f801e803b0e5c1af82ce8037082c1d783ad09be0f441fb40198b8e06f482483cd041609ca009c365037a0fe43bf84df07420ebc06040118cd60f6c425400f87c230c413b800d0efa0cf423e82591ed2148a006c43d147d001e1208a88800711cc8248003049a0d040068a89000e09ec1a18ec304a602740068a890006001c13d825306863b0c1338edf00260a441328003068221ec12682ef04862a2406983ff001e00140e283e100321ddc04d400f892a1c1c007887b049a25f44d88eaf18ce0bc4107835f0021004e0078a89000609ec129834300a23b0a003c25300060d04126800d0036004c003808b003a099c1488edf1b5a15f424a8003049a0d04009887b037a17d47618a890ee600a44be89ef0d1616f41da865101ba010401a81c51b7e012c42487950ea60b841678229034500a664a80d30f76001405680410389007643d81bd0bea171c0e5811f02420b3c067856b0a8631241c64007800609341a0800d00361cb42e8822500e206f4003808101d2000408d860d1e6d006e00681bd0026000c1268341001e171c00d808b04c6047c09081770091006e43d804280330f840ba401390f60bbc1268197047a06f4114801d0ad61cbc00785c70a861ab45559046801b000c12680d315123b7c1338eab031e003413d83431d86094c00c80911b5a185c3d9801303890066544800304a60d0c7618267192a034c126800f04ca1abc00c8707092a07d464b87a1004a277c002801b038a00ec06a81a702cd00964be89b113de16fc633884b01ba083c1eb8a44803309942c78253192a034c01e86af05f200141cf8057132e27bc4258c810132044c4a189e303ae35bc48b89650b1201940f286cf063602d4083400d84a600940c78eab04ce3b7c5448003049a003414880191b160714069824d011a36b430b85a517f6031a00cc267092a03cc75580d3003236b42be86170216004c0c18a07062202ec0e283db07b20214697400d804a3aac1338edf1512034c001824d068200346c581c507c206dc6a98dad0c2e1cb43dd8029018e00b44f7400d895203cc0c78eab1dbe034c3dd82391b5a185c00981c5073e00343d08134804b03cc0c78eab04ce3b7c5448c9501a6003c13286af004a0a443838495027a07d43d0803704a612547558edf01a6000c12683450462362c0e280d502ce05fc03b4037923e248401b801b13c627746508c110b7e06244254025831e094c2548265001e3aac76f8a89192a034c001824d004a362c01ec1c50d5e1eec06a81390c16161405787690ed627746f2801b1062040c1828964805b305c61f80ac805302ac04a4019855601ac39782ef0ee602541bf86dd008a11f477a80c50402058c3ce828101b20ffc1068018804b1cec02c40198ee60ffc3fb400d800a27bc4cb8d7f0302018a001d049049a204412982671dbe2a2464a80d301420dcc00680030032198c2c280251b5a183c0148291092a1694085819d12fa260405c8453130a26d413d85e9017a136c761870f094e01b43b9817907fe1d4a014c0d31b5a183c76f866310f62a24396802d04f633944b78773000e24ec16d81b503aa048c014402d90f627940de80bd005a066c014c3e50e5a1dcc6a280a50dc611e423783ec804f115c4234025801a161476f866304ce0284001867f00321eec0388291092a00a413d8eaf12fa26044c2889d12ae26d4012817905ca0f94761870f007a3c5403f844f03861dcc37085f1084a07a2012c07105223b7c13380291d5e26044ab827b092a0094761870f1e2a093422783e10ee6009c37081f103d100a6038807b0152022c014407f828e00f410a82b10de900a60da887b0052072c123807e815321ec2e3802900f606f40e5808b1f5e01fc39f878905da0ff4167402787fe21ec167815b05ce009c624809a8143094c0e280d3151200144be82671dbe0284006800301523abc14840a9836a21ec0e280d315120e7c17c807d003201c46d6860f11fa09ec11289e5015200040cf81a1049a0d4401a842d02e602c2050c1c50032000c0068a8901420a44069800512fa099c7578ede81431cb40038252805b1cb4003400d8006006401680a1001a094a050c003005a0284129400d81860f9400640c390f61c6421380c30376036a061c87b0e32109c06180db98921fcc3fa857103e5030e43d82f5075e0e2c1c340bd90f603e47d7823c8143006438c80a10ee604240be402d805a094a055c47908de3ebc51f802b02760a3406140a98ae60952016c02d00060064020c77307a2056c02083ff072e0bcc19883a0805b3b7c0168003038a02a4129409d90f61cbc177809c815300643b98a89010221ec069800513de02a44248795017a1d543a989fb20de) (q (ReplayFast.packedGroup 6 0x9402780850122017c00780a0804b021403c833d00ce01ac13282910e0e3aac35780ad0cb202a40ef8495089e308c0124067810a002c0334037809a3f8c1394029806e09ca00ec01d00fa00a2039c87b018601ec02a807281b3078c064893e81ab021c139403b820e00ea05ac07b016a0f9413f408780f600ac77380b880e7021c17780090376309c03940c387c609f4061408b9b56022a001c1b30005034620680028113038c0014005800a0222067c23f0005033612580028197049400140c7832a000a062c0e70005030e3e280028183362400140bd9dd6000a05dc12f000502e68198002816b092400140b3857e000a058c327000502be2d18002815b0cb4001407980f2000a005c00b000502ae002810e81530a7400140a79da6000a052d035000502867e28002813b3074001409b800a032a04bca43000502466e18002811b3334001408b9182000a043cc2d000502161a38002810703340014081975a000a03fc32b000501f61d9800280f70eac00140758406000a030c35b000500761d0801c80530134014801d8006013400e402980520e5200ec34b003a09640c94019800600640734035800606f4104806105a2033401a401587fe309c3fc4013800608fc2e180131f1e18ec1de8209206a362411481f90b4e041403a4013800621ec64c8013002a2e7412b8fc52082362203bc225037a21ec65a85f5048618941678aab073501c600181251f8a082409b8229019a1604773832a80db000c037804310f60b9c176806d07420184154805d083e0b3c1648583055d01be001823f10f606f42fa806d0d520bcc1d08fc505da01ba036c2f70875015e0018773003e0efc1fa832500ae168a027c00f0006370c7e2903500c23b9c17682a3009d01ae0018079067a019c14780970539019e0018079067a0bbc23b85b100d60c84130821d00ce01d2035c00300f20cf423b85b10832019e194818a801f309c00740638e5a36ba02fced50005017643d81b5063e0aa202dcc3d0005016600180d103b1010600180491f8a039c6c482f502ca0d2201bc041006d012e00183471b86039c23e805f0efa019c025401b85e6017400d405780060b1c20b401b8036096402b84df1b05015e03e82f71d460aba025c003097e1b84101826a808b000c23e833d0b6216a463b8363099a110c03a403d800608fc1a381c70e5a00f4023804500ba0efc0cc820908de08a424e84d2808b000c396868f01cd0086001887b068e08fc6e18c4901ce11f431d83630b62148c03a84e50dc208a4190842d085606d40104043800621ec1a3805d03760bd4104838b04510106001823f068e370c1788c4901ce11f41b18523083a16c201ec003068e1cb415b403780060d1c6e18c4901ce11f419e8d53053900ce163818c805b000c1a3805b077e1f8c52884a2803f000c073801b80be137c12c8f8a8033016c53c4007800a001a00bc0830005004e00185c302dd004600182f106be08a41a38dc3184e0824007c003067a09640c58270801b00144a581171265001e3058370800b0c0c001c253049a2044126880f002e099c008800f000609a454480d31dbe006413d80071d86004c6d6857d00360a441628005001a0712002c70b140e1e5c17c800504de25f44d889ef0d6a1adc6f48d110291006e00c827b1512004400780071d86004c6d68267000609a476f8797002e1aec12684a90036071402586630085006e133857d140e1e5c64a80d305f200143d9897d13de187c1178849014e02644f1894312e63a4472d88fe8033000c76f801704ce00441268269037a0064148870b003e0a54022801a803f099c00c8291092a000c134870b01e63b7c3cb8011001e2a2464a80d30462004c1a28dad1242249c2be801f140e353c4f189dd0cd626cc608803313721bd200cc011037a099c00182691dbe1e5c00b824d01a604fc14a820b00320e647d78dad06ae00440248017849a000c407811c80230934408824d101e099c755800304d2034c76f811d0f2e021c0088dad031e005c67d4011800609a476f87971d56093454480d3031e086c67d829113de11ec00281c507c2004430584390b0a1d741b383928023034c5448edf19f627bc00281c513be003c1268011000e3b0c028877d07dd004623d824d007a0102007d04908e6000c76f82691512099c3cb80371b5a00440e2800f0cc6010c126400f9512000c1348edf006e36b400881c5023a003c02b82f300b1003601683a100b2003412640598efa09641e882ca80af0934028cfaf001a09dc015404985e60122025c02d074201247d78061027609d400e40498efa085a008c267192a034c17c8005073e27bc0088d1102f6029c4f189171d220c5c35a86b701660432021c0d30c1e3b7c423813513de0e644c28fe30246075201bc00304d2099c0078013077600dc76f800304d2099c3cb804905220b14021824d0ca20f840804049806e099c001811d1dbe09a41dc83d50cc627bc4ef824d0006047423d8edf04d2099c3cb80410c0a101a00cc003003101161ea89f113661e5c24a812b0dea037410787dd0499004e01b8003023a3b7c13482670f2e0724148870b00260b1417880430ca20d2409d8f110b6211f4016806080872b5473f401384ce3b7c2e384950e161e5c009802d07aa04ac7c789f101ba06fc4d98fcf018a1bd40fb87ea806f) (ReplayFast.packedGroup 5 0x10b477380d701110006069800d0016099c1328edf038a003c6d6860f00223b0c3318d150522004c000824c8027034c76f866304ce09943848dad0afe183c357827b037200546ae8499003a004c49e81ff136a38940a4401d87b23b44560401581a632541338edf0cc6099430781b90afe1abc3cf87a100263a4449f81ff1d8a26244d280e108c6075477b81268027034c331860f06020bfc0a4810d13d204a44be898503a90006042857310f614dc03b89e50002021400983ff0f4e1f5c07483eb006a0cfc28989ff0eb1004e042887b0026309c14f8aab010608a403f854503b9004e04281b100e10046069800b001e36b4307800d10f6099c1328edf00aa0bbc3318d15049a00c4148400f801a002c76f85850cc6003c126826704ca3b0c38480cb008e21ec3578085019e0244009829104c6357c3ca824e801f003412682ef00aa21ec067824301220052006c0d3192a002c1328edf1d5600441b9807b001e36b41e7896f13ba3af47a5876b0019003e007824c800f328400340118016099c0e2801d01a63b7c7558dad0afe195413287bb00a60042011c973000d007600587bb003a09340698ec3038a3b7c75586550c16099c13286af004609ec05883990b0a30344f189dd12ca304449d837b18c5008e0698c9504ca1c240e286550c161abc01c8439108e04543b5876913e227bc4fa8399074635bc4d98985133602e40118ac11c4a1bbc0ef80c908823b746c780248073325406981c50caa182c132879f0f4200e43b58769004a00ec42589ef13ea277c4cd80a3181900ee64a80d30126089c0d48d2e8073034c64a87a10f3e099438486550c161abc6dc8fd513c627744f78d6f12761efc4258beb06f6036401c402581a63254132876b0ed200944f789f513be266c7188069007500960698c950ed21dac3df884b043e044c04989e70352358200ec00b04ce07143dd807909f600460698c951dbe3aac32a860b04ca1abc2c28007140e32844b28dd7013e337c17f8497007e01944b480990ac6318c62f8f4280170934008800b002f021403780cf008621ec00b805d00da0052008c00b003a002c00882728017325406982651dbe099c755800b004a36b407a804d07120202012c00b01aa002c05f8078801f029c03d83e11fc6022c043400b849a034c64a81c51d56099c13286af1dbe003c6d6861700163b0c1c0818f0afa03d40028965140e1efc15e897319420c0417f808f016e096a005c0d31d56003c6d68617038a0994133800b0522063c68a400b992a034c7558dad0c2e099c13286af1dbe002c13d818f0afa03d40028965109639141ba8d2e801f021476f82670122))) (q (ReplayFast.packedGroup 4 0x1d743b3876513e227bc4fa8ca1136626144cd805b1d860eec08a8e25000e36b402c827b0b0a198429c8c8901ca17a474e8ee2800f000c64a87970afe07540a880ab06ee03f41bc86b51e99001612680030002034c64a81111d5604741338edf0f2e00b406280071b5a185c0c78135000a0e644b983f10181001e000811d0efa0112001c269000311cc8248253000e01ec006800b00021dcc061800f10f6000c1ff87a7016a06d41618df10012018c3558061050d000e43d80c30ee601ec3a980f701a207ec0b4815b082a103c2b584e90005003e0698c9500f636b4307857f06e63b7c7558655079e25bc4ee899506763af44a5868702ae026a003c25301a6002c76f8663000200346d6860f0afe099c3b9800705220ed424a897d033a261422782350bd1001e133800100160034003803d0499001e76f800701a632547558dad0c1e1cb404a844f004631ba006c25300021dcc6a9800b1dbe099c00380210499001e0698c950cc616141488eab000e337a005c253001601ec01b400b84a600343ca800b00023b7c133800f002e0932007cc9501a636b42be8eab031e185c67d80051cee328439685a50521003600580010ee61d4c1398259010a015c00c809c801700a4000c253001a0004039800f10f6093403d808507c203340158fe30856) (q (ReplayFast.packedGroup 3 0x203c0018001000a0a4476f82c504cd0006139800100060474002800704d602cc1488edf04ce021404b821b1d560e840258dad0afa353c328802f06920ad4019801e800f09340008003023a01d4046800505223b7c13380a50036086c7554005849a00040698003001200141338edf0f2e047402580bb1b5a3b0c1dd860f0cc62f3c013811513e227bc3b387651366261471280068013000408e800504e6000402480a1017a0ee402080c500320294004802d008e1b5406386950d321362004c0a1010a03040628019014a014404e8841058e02ba002c0010006034c64a82671dbe1e5c08e8eab000a19543058439108e) (ReplayFast.packedGroup 0 0x9344088253049a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470525 : (runProg 6 (evenMask 217) (s2470525,get4 s2470525 0) p2470525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h43 h44 h58 h59 h60 h61 h64 h117 h122 h123 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u107 := (R u43 Z2170 43)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470525 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2927 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z884,Z3902,Z884,Z884⟩,Z1583,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3313,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z3980,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1742,Z2437⟩,⟨⟨(R Z553 u44 44),Z3514,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1235 57),Z4062,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1915 6),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z695 7),Z3721,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1452 u61 61),Z4149,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 Z2072 57),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3095,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z3922,Z929,Z929⟩,Z1628,Z2348⟩,⟨⟨(R u1 Z383 1),Z3339,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),Z4002,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1778,Z2479⟩,⟨⟨Z579,Z3582,Z579,Z579⟩,⟨Z1312,Z4081,Z1312,Z1312⟩,(R u70 Z1951 70),Z2678⟩,⟨⟨(R u71 Z732 71),Z3767,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,(R (R Z2143 u44 44) u58 58),Z2824⟩⟩,⟨⟨⟨Z163,(R Z3210 u122 122),Z163,Z163⟩,⟨Z969,Z3941,Z969,Z969⟩,(R u1 Z1656 1),Z2371⟩,⟨⟨Z448,Z3390,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4024,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1831,Z2548⟩,⟨⟨Z622,Z3632,Z622,Z622⟩,⟨Z1375,(R Z4100 u32 32),Z1375,Z1375⟩,(R u71 Z1993 71),Z2695⟩,⟨⟨Z787,Z3827,Z787,Z787⟩,Z1520,(R (R u43 Z2196 43) u59 59),Z2865⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3294,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3958,Z999,Z999⟩,Z1707,(R u43 Z2393 43)⟩,⟨⟨(R u43 Z481 43),Z3446,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1191,Z4044,Z1191,Z1191⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z656,Z3666,Z656,Z656⟩,⟨Z1416,(R Z4120 u60 60),Z1416,Z1416⟩,Z2033,Z2765⟩,⟨⟨Z847,Z3875,Z847,Z847⟩,Z1561,Z2276,Z2896⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u123 (R u121 Z3027 121) 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z3906,Z894,Z894⟩,Z1614,Z2331⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3318,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z3984,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,(R Z2459 u64 64)⟩,⟨⟨Z562,Z3522,Z562,Z562⟩,⟨Z1272,(R Z4066 u27 27),Z1272,Z1272⟩,(R u6 Z1923 6),Z2651⟩,⟨⟨(R u7 Z703 7),Z3737,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1457,Z4154,Z1457,Z1457⟩,(R u57 (R u43 Z2080 43) 57),Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3158,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z945,Z3926,Z945,Z945⟩,Z1634,Z2356⟩,⟨⟨(R u65 Z399 65),Z3353,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,(R Z4010 u60 60),Z1110,Z1110⟩,Z1799,Z2485⟩,⟨⟨Z596,Z3589,Z596,Z596⟩,⟨(R (R Z1320 u89 89) u122 122),Z4086,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1965 7),Z2683⟩,⟨⟨Z752,Z3778,Z752,Z752⟩,(R Z1502 u32 32),(R (R Z2164 u105 105) u122 122),(R u117 Z2836 117)⟩⟩,⟨⟨⟨Z189,(R (R (R Z3233 u59 59) u61 61) u64 64),Z189,Z189⟩,⟨Z976,Z3945,Z976,Z976⟩,(R u65 Z1673 65),Z2377⟩,⟨⟨Z454,Z3417,Z454,Z454⟩,⟨(R u71 Z1150 71),(R Z4029 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1839,(R Z2562 u58 58)⟩,⟨⟨(R Z630 u69 69),Z3642,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1403,Z4105,Z1403,Z1403⟩,(R u71 Z2002 71),Z2699⟩,⟨⟨(R u1 Z798 1),Z3833,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1526,Z2263,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3301,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3966,Z1004,Z1004⟩,Z1718,(R u43 Z2399 43)⟩,⟨⟨Z506,Z3472,Z506,Z506⟩,⟨Z1200,(R Z4048 u27 27),Z1200,Z1200⟩,(R u117 Z1881 117),Z2600⟩,⟨⟨(R u70 Z668 70),Z3689,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1420,Z4134,Z1420,Z1420⟩,Z2042,Z2770⟩,⟨⟨Z858,Z3879,Z858,Z858⟩,Z1565,(R Z2297 u61 61),Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u123 (R u121 Z3040 121) 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R Z3910 u27 27),Z899,Z899⟩,Z1619,Z2337⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3323,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),(R Z3989 u32 32),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u43 Z1751 43),Z2465⟩,⟨⟨Z566,Z3550,Z566,Z566⟩,⟨Z1281,(R Z4071 u27 27),Z1281,Z1281⟩,(R u70 Z1938 70),Z2659⟩,⟨⟨(R u71 Z717 71),Z3749,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4162 u60 60),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2122,Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3932,Z951,Z951⟩,Z1638,Z2360⟩,⟨⟨Z424,Z3376,Z424,Z424⟩,⟨(R u7 Z1120 7),Z4015,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1822,(R u57 Z2496 57)⟩,⟨⟨Z607,Z3596,Z607,Z607⟩,⟨Z1356,(R Z4090 u32 32),Z1356,Z1356⟩,(R u7 Z1973 7),Z2687⟩,⟨⟨Z771,Z3786,Z771,Z771⟩,Z1511,(R (R Z2168 u105 105) u122 122),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u123 Z3242 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z984,(R Z3949 u27 27),Z984,Z984⟩,Z1694,Z2382⟩,⟨⟨Z463,Z3427,Z463,Z463⟩,⟨(R u71 Z1156 71),(R Z4033 u27 27),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1847,(R Z2567 u58 58)⟩,⟨⟨(R u6 Z641 6),Z3652,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1407,(R Z4110 u60 60),Z1407,Z1407⟩,Z2011,(R u117 Z2742 117)⟩,⟨⟨(R u1 Z808 1),Z3840,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1531,Z2267,Z2886⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3305,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u117 Z1034 117),Z3972,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1724,Z2412⟩,⟨⟨(R Z526 u107 107),Z3491,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1210,Z4052,Z1210,Z1210⟩,Z1889,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3708,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1426,Z4139,Z1426,Z1426⟩,Z2051,(R Z2778 u53 53)⟩,⟨⟨Z868,Z3883,Z868,Z868⟩,Z1571,(R Z2302 u61 61),Z2904⟩⟩⟩,⟨⟨⟨⟨Z35,(R u123 Z3085 123),Z35,Z35⟩,⟨(R Z924 u27 27),Z3915,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1624,Z2342⟩,⟨⟨(R u1 Z376 1),Z3331,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1093 70),Z3998,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u43 Z1763 43),Z2469⟩,⟨⟨Z575,Z3568,Z575,Z575⟩,⟨(R Z1293 u58 58),(R Z4076 u27 27),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1946 70),Z2674⟩,⟨⟨(R u71 Z726 71),Z3760,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1481,(R Z4166 u60 60),Z1481,Z1481⟩,(R (R Z2138 u44 44) u58 58),Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z962,Z3936,Z962,Z962⟩,(R u1 Z1647 1),Z2365⟩,⟨⟨Z437,Z3384,Z437,Z437⟩,⟨(R u7 Z1127 7),(R Z4019 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1826,(R Z2511 u53 53)⟩,⟨⟨Z613,Z3613,Z613,Z613⟩,⟨(R u123 Z1366 123),(R Z4095 u32 32),(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u7 Z1978 7),Z2691⟩,⟨⟨Z778,Z3816,Z778,Z778⟩,Z1516,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2857⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 Z3255 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z994,(R Z3954 u32 32),Z994,Z994⟩,Z1699,(R u43 Z2388 43)⟩,⟨⟨Z471,Z3437,Z471,Z471⟩,⟨Z1176,Z4037,Z1176,Z1176⟩,Z1851,Z2586⟩,⟨⟨(R u6 Z648 6),Z3658,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1412,Z4115,Z1412,Z1412⟩,Z2022,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3866,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1549,(R Z2271 u107 107),Z2890⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3309,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z3976,Z1041,Z1041⟩,Z1731,(R Z2431 u107 107)⟩,⟨⟨Z530,Z3508,Z530,Z530⟩,⟨(R u57 Z1223 57),Z4057,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1900 u69 69),(R u123 Z2625 123)⟩,⟨⟨Z686,Z3715,Z686,Z686⟩,⟨Z1434,(R Z4144 u60 60),Z1434,Z1434⟩,Z2061,(R u117 Z2783 117)⟩,⟨⟨Z876,Z3895,Z876,Z876⟩,Z1578,Z2317,Z2909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2928 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z886,Z3903,Z886,Z886⟩,Z1584,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3315,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z3981,Z1057,Z1057⟩,Z1743,Z2439⟩,⟨⟨Z554,Z3517,Z554,Z554⟩,⟨Z1269,(R Z4063 u27 27),Z1269,Z1269⟩,(R u6 Z1918 6),Z2647⟩,⟨⟨(R u7 Z697 7),Z3722,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1453 u61 61),(R Z4150 u60 60),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2074 57),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3096,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z3923,Z931,Z931⟩,Z1629,Z2351⟩,⟨⟨(R u1 Z385 1),Z3341,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1102 70),Z4003,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1796 u107 107),Z2482⟩,⟨⟨Z580,Z3583,Z580,Z580⟩,⟨(R (R Z1317 u89 89) u122 122),Z4082,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1952,Z2679⟩,⟨⟨Z735,Z3769,Z735,Z735⟩,Z1491,Z2154,(R u117 Z2833 117)⟩⟩,⟨⟨⟨Z164,Z3211,Z164,Z164⟩,⟨Z973,Z3942,Z973,Z973⟩,(R u1 Z1659 1),Z2372⟩,⟨⟨Z450,Z3412,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4025,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1833,Z2554⟩,⟨⟨Z625,Z3633,Z625,Z625⟩,⟨Z1389,(R Z4101 u32 32),Z1389,Z1389⟩,(R u71 Z1994 71),Z2696⟩,⟨⟨Z789,Z3828,Z789,Z789⟩,Z1522,Z2260,Z2871⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3298,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z3963,Z1001,Z1001⟩,Z1710,(R u43 Z2394 43)⟩,⟨⟨(R Z495 u27 27),Z3456,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1194,(R Z4045 u60 60),Z1194,Z1194⟩,(R (R Z1876 u5 5) u53 53),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3670,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1417,Z4121,Z1417,Z1417⟩,Z2034,Z2766⟩,⟨⟨Z849,Z3876,Z849,Z849⟩,Z1562,Z2280,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u123 (R u121 Z3029 121) 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z3907,Z895,Z895⟩,Z1615,Z2332⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3319,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),(R Z3985 u27 27),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1747,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z563,Z3524,Z563,Z563⟩,⟨Z1274,(R Z4068 u27 27),Z1274,Z1274⟩,(R u6 Z1924 6),Z2653⟩,⟨⟨(R u7 Z704 7),Z3739,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1462,(R Z4155 u60 60),Z1462,Z1462⟩,(R u57 Z2081 57),Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3178,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z947,Z3927,Z947,Z947⟩,Z1635,Z2357⟩,⟨⟨(R u65 Z405 65),Z3372,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1113 7),Z4011,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1800,Z2486⟩,⟨⟨Z599,Z3591,Z599,Z599⟩,⟨(R Z1321 u122 122),(R Z4087 u60 60),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1967 7),Z2684⟩,⟨⟨(R Z760 u32 32),Z3780,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1508,(R Z2165 u105 105),Z2838⟩⟩,⟨⟨⟨Z190,(R (R (R Z3234 u59 59) u61 61) u64 64),Z190,Z190⟩,⟨Z977,Z3946,Z977,Z977⟩,(R u65 Z1679 65),Z2378⟩,⟨⟨Z457,Z3422,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4030,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1841,(R Z2563 u58 58)⟩,⟨⟨Z633,Z3644,Z633,Z633⟩,⟨Z1404,Z4106,Z1404,Z1404⟩,(R u71 Z2003 71),(R u117 Z2729 117)⟩,⟨⟨(R u1 Z802 1),Z3835,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1528,Z2264,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3302,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1009,Z3967,Z1009,Z1009⟩,Z1720,(R u43 Z2401 43)⟩,⟨⟨Z512,Z3473,Z512,Z512⟩,⟨Z1202,Z4049,Z1202,Z1202⟩,Z1883,Z2606⟩,⟨⟨(R u70 Z670 70),Z3690,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1421,Z4136,Z1421,Z1421⟩,Z2045,Z2771⟩,⟨⟨Z860,Z3880,Z860,Z860⟩,Z1566,(R Z2299 u61 61),Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 (R Z3050 u107 107) 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z3911,Z902,Z902⟩,Z1620,Z2339⟩,⟨⟨Z368,Z3324,Z368,Z368⟩,⟨(R u70 Z1086 70),Z3991,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,Z2466⟩,⟨⟨Z569,Z3563,Z569,Z569⟩,⟨Z1283,(R Z4073 u27 27),Z1283,Z1283⟩,(R u70 Z1940 70),Z2660⟩,⟨⟨(R u71 Z720 71),Z3756,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1478 u125 125),Z4163,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2124,Z2805⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,(R Z3933 u60 60),Z952,Z952⟩,Z1639,Z2361⟩,⟨⟨Z431,Z3378,Z431,Z431⟩,⟨(R u7 Z1122 7),Z4016,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1823 u44 44),(R u57 Z2497 57)⟩,⟨⟨Z609,Z3602,Z609,Z609⟩,⟨(R u123 Z1357 123),(R Z4091 u32 32),(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u7 Z1974 7),Z2688⟩,⟨⟨Z772,Z3787,Z772,Z772⟩,Z1512,(R Z2169 u122 122),(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u123 Z3243 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,(R Z3950 u27 27),Z986,Z986⟩,Z1695,(R u43 Z2383 43)⟩,⟨⟨Z466,Z3432,Z466,Z466⟩,⟨Z1158,Z4034,Z1158,Z1158⟩,Z1848,Z2579⟩,⟨⟨(R u6 Z642 6),Z3653,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1408,Z4111,Z1408,Z1408⟩,Z2016,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z809 1),Z3841,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1532,Z2268,Z2887⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3306,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,(R Z3973 u60 60),Z1035,Z1035⟩,Z1725,Z2422⟩,⟨⟨Z527,Z3495,Z527,Z527⟩,⟨Z1212,Z4054,Z1212,Z1212⟩,(R u117 Z1890 117),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3710,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1428,Z4140,Z1428,Z1428⟩,Z2054,(R u117 Z2780 117)⟩,⟨⟨Z872,Z3884,Z872,Z872⟩,Z1572,Z2304,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u123 Z3086 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3916,Z925,Z925⟩,Z1625,Z2343⟩,⟨⟨(R u1 Z377 1),Z3333,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1095 70),Z3999,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1769,Z2470⟩,⟨⟨Z576,Z3569,Z576,Z576⟩,⟨(R Z1294 u58 58),(R Z4077 u32 32),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1947 70),Z2675⟩,⟨⟨(R u71 Z727 71),Z3762,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1486,Z4167,Z1486,Z1486⟩,(R (R Z2140 u44 44) u58 58),Z2814⟩⟩,⟨⟨⟨Z141,(R (R Z3206 u122 122) u125 125),Z141,Z141⟩,⟨Z964,Z3937,Z964,Z964⟩,(R u1 Z1650 1),Z2366⟩,⟨⟨Z440,Z3385,Z440,Z440⟩,⟨(R u7 Z1129 7),Z4020,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1827,Z2541⟩,⟨⟨Z616,Z3620,Z616,Z616⟩,⟨(R u123 Z1367 123),(R Z4096 u32 32),(R u123 Z1367 123),(R u123 Z1367 123)⟩,Z1979,Z2692⟩,⟨⟨Z781,Z3817,Z781,Z781⟩,Z1517,(R (R (R u43 Z2193 43) u44 44) u59 59),Z2859⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 Z3256 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z3955,Z995,Z995⟩,Z1701,(R u43 Z2389 43)⟩,⟨⟨Z472,Z3441,Z472,Z472⟩,⟨(R Z1184 u32 32),Z4040,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1852,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3661,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1413,Z4116,Z1413,Z1413⟩,Z2023,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,(R Z2272 u107 107),Z2891⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3310,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1043 117),Z3977,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1733,(R Z2433 u107 107)⟩,⟨⟨(R Z549 u44 44),Z3509,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1225 57),Z4059,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1905,(R u123 Z2637 123)⟩,⟨⟨(R u7 Z688 7),Z3716,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1440,Z4145,Z1440,Z1440⟩,Z2063,(R u117 Z2784 117)⟩,⟨⟨Z878,Z3896,Z878,Z878⟩,Z1579,(R (R Z2323 u105 105) u125 125),Z2910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z889,Z3904,Z889,Z889⟩,Z1585,Z2329⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3316,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z3982,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1744,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z557,Z3519,Z557,Z557⟩,⟨Z1270,(R (R Z4064 u27 27) u32 32),Z1270,Z1270⟩,(R u6 Z1920 6),Z2648⟩,⟨⟨(R u7 Z700 7),Z3733,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1454 u61 61),Z4151,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 (R u43 Z2076 43) 57),Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3098,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z3924,Z937,Z937⟩,Z1630,Z2353⟩,⟨⟨(R u1 Z386 1),Z3351,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z4007,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1797 u107 107),Z2483⟩,⟨⟨Z583,Z3585,Z583,Z583⟩,⟨(R (R Z1318 u89 89) u122 122),Z4083,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1958,Z2680⟩,⟨⟨Z739,Z3775,Z739,Z739⟩,Z1499,Z2158,(R u117 Z2834 117)⟩⟩,⟨⟨⟨Z187,Z3231,Z187,Z187⟩,⟨Z974,Z3943,Z974,Z974⟩,Z1661,Z2374⟩,⟨⟨Z451,Z3413,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4026,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1836,Z2557⟩,⟨⟨(R Z627 u69 69),Z3635,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R (R Z1400 u27 27) u32 32) u60 60),Z4102,(R (R (R Z1400 u27 27) u32 32) u60 60),(R (R (R Z1400 u27 27) u32 32) u60 60)⟩,(R u71 Z1999 71),Z2697⟩,⟨⟨Z792,Z3829,Z792,Z792⟩,Z1523,Z2261,Z2875⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3299,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1002,Z3964,Z1002,Z1002⟩,Z1715,Z2396⟩,⟨⟨Z501,Z3469,Z501,Z501⟩,⟨Z1196,Z4046,Z1196,Z1196⟩,Z1879,Z2594⟩,⟨⟨(R u70 Z664 70),Z3680,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1418,Z4122,Z1418,Z1418⟩,Z2035,Z2767⟩,⟨⟨Z854,Z3877,Z854,Z854⟩,Z1563,Z2283,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 (R u121 Z3036 121) 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z3908,Z896,Z896⟩,Z1617,Z2333⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3320,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),(R Z3986 u27 27),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u43 Z1748 43),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z564,Z3545,Z564,Z564⟩,⟨Z1275,(R Z4069 u27 27),Z1275,Z1275⟩,(R u6 Z1925 6),Z2654⟩,⟨⟨(R u7 Z706 7),Z3742,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1468,Z4156,Z1468,Z1468⟩,(R u57 Z2083 57),Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z949,Z3928,Z949,Z949⟩,Z1636,Z2358⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3373,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1116 7),Z4013,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1820 u44 44),Z2487⟩,⟨⟨(R Z601 u5 5),Z3593,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1354,Z4088,Z1354,Z1354⟩,(R u7 Z1968 7),Z2685⟩,⟨⟨(R Z763 u32 32),Z3783,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1509,(R (R Z2166 u105 105) u122 122),Z2839⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3236 u59 59) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z978,Z3947,Z978,Z978⟩,(R (R Z1687 u105 105) u113 113),Z2380⟩,⟨⟨Z459,Z3424,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4031,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1842,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3645,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1405,Z4107,Z1405,Z1405⟩,(R u71 Z2004 71),(R u117 Z2730 117)⟩,⟨⟨(R u1 Z804 1),Z3837,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1529,Z2265,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3303,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1015,Z3968,Z1015,Z1015⟩,Z1721,Z2410⟩,⟨⟨(R Z522 u107 107),Z3475,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1204,(R Z4050 u32 32),Z1204,Z1204⟩,(R u117 Z1884 117),Z2607⟩,⟨⟨(R u70 Z673 70),Z3696,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1422,(R Z4137 u60 60),Z1422,Z1422⟩,Z2048,(R Z2776 u53 53)⟩,⟨⟨Z863,Z3881,Z863,Z863⟩,Z1569,(R Z2300 u61 61),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u123 Z3083 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z3912,Z905,Z905⟩,Z1621,Z2340⟩,⟨⟨(R u1 Z370 1),Z3327,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z3993,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u43 Z1754 43),Z2467⟩,⟨⟨Z570,Z3564,Z570,Z570⟩,⟨(R Z1291 u58 58),(R (R Z4074 u27 27) u60 60),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1941 70),Z2663⟩,⟨⟨(R u71 Z721 71),Z3758,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4164,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2126,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3200,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z953,(R Z3934 u60 60),Z953,Z953⟩,Z1640,Z2362⟩,⟨⟨Z433,Z3380,Z433,Z433⟩,⟨(R u7 Z1124 7),(R Z4017 u27 27),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1824 u44 44),(R u57 Z2502 57)⟩,⟨⟨Z610,Z3610,Z610,Z610⟩,⟨(R u123 Z1358 123),(R Z4093 u32 32),(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u7 Z1976 7),Z2689⟩,⟨⟨Z775,Z3789,Z775,Z775⟩,Z1513,(R u43 Z2181 43),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3247,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z988,Z3951,Z988,Z988⟩,Z1696,Z2385⟩,⟨⟨Z468,Z3433,Z468,Z468⟩,⟨Z1163,(R Z4035 u32 32),Z1163,Z1163⟩,Z1849,Z2580⟩,⟨⟨(R u6 Z644 6),Z3654,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1409,Z4112,Z1409,Z1409⟩,Z2017,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3854,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1533,Z2269,Z2888⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3307,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u117 Z1037 117),(R Z3974 u60 60),(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1727,Z2424⟩,⟨⟨Z528,Z3500,Z528,Z528⟩,⟨Z1213,Z4055,Z1213,Z1213⟩,(R u117 Z1892 117),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3712,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1429,Z4141,Z1429,Z1429⟩,Z2059,(R u117 Z2781 117)⟩,⟨⟨Z873,Z3885,Z873,Z873⟩,Z1575,Z2306,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u123 Z3087 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z926,Z3917,Z926,Z926⟩,Z1626,Z2345⟩,⟨⟨(R u1 Z379 1),Z3335,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),Z4000,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1773,Z2471⟩,⟨⟨Z577,Z3570,Z577,Z577⟩,⟨(R Z1295 u58 58),Z4078,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1949 70),Z2676⟩,⟨⟨(R u71 Z729 71),Z3763,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,(R (R Z2141 u44 44) u58 58),Z2815⟩⟩,⟨⟨⟨Z161,(R (R Z3207 u122 122) u125 125),Z161,Z161⟩,⟨Z965,Z3938,Z965,Z965⟩,(R u1 Z1653 1),Z2368⟩,⟨⟨Z442,Z3386,Z442,Z442⟩,⟨(R u7 Z1130 7),Z4021,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1828,Z2542⟩,⟨⟨Z618,Z3621,Z618,Z618⟩,⟨(R u123 Z1368 123),(R Z4098 u32 32),(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u71 Z1988 71),Z2693⟩,⟨⟨Z784,Z3823,Z784,Z784⟩,Z1518,(R (R (R u43 Z2194 43) u44 44) u59 59),Z2860⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3257,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z996,Z3956,Z996,Z996⟩,Z1704,Z2390⟩,⟨⟨Z474,Z3443,Z474,Z474⟩,⟨(R Z1187 u32 32),Z4041,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1857,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3663,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1414,Z4117,Z1414,Z1414⟩,Z2025,Z2753⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3873,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1555 u27 27) u32 32),(R Z2273 u107 107),Z2892⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3311,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u117 Z1045 117),Z3978,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1736,(R Z2434 u107 107)⟩,⟨⟨(R Z551 u44 44),Z3510,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1226 57),(R Z4060 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1909 6),(R u123 Z2638 123)⟩,⟨⟨(R u7 Z691 7),Z3718,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1450 u61 61),Z4146,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 (R u43 Z2067 43) 57),(R u117 Z2785 117)⟩,⟨⟨Z880,Z3897,Z880,Z880⟩,Z1581,(R (R Z2325 u105 105) u125 125),Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u123 (R u121 Z3026 121) 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z892,Z3905,Z892,Z892⟩,Z1586,Z2330⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3317,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),Z3983,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1745,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z560,Z3521,Z560,Z560⟩,⟨Z1271,(R Z4065 u27 27),Z1271,Z1271⟩,(R u6 Z1921 6),Z2650⟩,⟨⟨(R u7 Z701 7),Z3735,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1456,Z4152,Z1456,Z1456⟩,(R u57 (R u43 Z2078 43) 57),Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3104 u122 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z939,Z3925,Z939,Z939⟩,Z1633,Z2354⟩,⟨⟨(R u65 Z396 65),Z3352,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,(R Z4009 u60 60),Z1105,Z1105⟩,(R Z1798 u107 107),Z2484⟩,⟨⟨Z590,Z3586,Z590,Z590⟩,⟨(R (R Z1319 u89 89) u122 122),Z4084,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1962 7),Z2681⟩,⟨⟨Z746,Z3776,Z746,Z746⟩,Z1500,Z2161,(R u117 Z2835 117)⟩⟩,⟨⟨⟨Z188,(R (R (R Z3232 u59 59) u61 61) u64 64),Z188,Z188⟩,⟨Z975,Z3944,Z975,Z975⟩,(R u65 Z1670 65),Z2376⟩,⟨⟨Z453,Z3415,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4028,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1837,Z2560⟩,⟨⟨(R Z628 u69 69),Z3641,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1402,Z4104,Z1402,Z1402⟩,(R u71 Z2000 71),Z2698⟩,⟨⟨(R u1 Z795 1),Z3830,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1525,Z2262,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3300,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z3965,Z1003,Z1003⟩,Z1716,Z2398⟩,⟨⟨Z503,Z3470,Z503,Z503⟩,⟨Z1198,Z4047,Z1198,Z1198⟩,Z1880,Z2595⟩,⟨⟨(R u70 Z667 70),Z3684,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1419,Z4132,Z1419,Z1419⟩,Z2038,Z2768⟩,⟨⟨Z856,Z3878,Z856,Z856⟩,Z1564,Z2289,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u123 (R u121 Z3038 121) 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,(R Z3909 u27 27),Z898,Z898⟩,Z1618,Z2335⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3321,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z3987,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1749,Z2464⟩,⟨⟨Z565,Z3546,Z565,Z565⟩,⟨Z1277,(R Z4070 u27 27),Z1277,Z1277⟩,(R u70 Z1935 70),Z2657⟩,⟨⟨(R u71 Z714 71),Z3746,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4157,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2117,Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z3931,Z950,Z950⟩,Z1637,Z2359⟩,⟨⟨Z421,Z3375,Z421,Z421⟩,⟨(R u7 Z1118 7),Z4014,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1821 u44 44),(R u57 Z2490 57)⟩,⟨⟨(R Z602 u5 5),Z3595,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u123 Z1355 123),Z4089,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u7 Z1971 7),Z2686⟩,⟨⟨Z768,Z3784,Z768,Z768⟩,Z1510,(R (R Z2167 u105 105) u122 122),Z2841⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3237 u59 59) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z3948,Z980,Z980⟩,Z1693,Z2381⟩,⟨⟨Z460,Z3425,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4032,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1846,(R Z2566 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3651,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1406,Z4109,Z1406,Z1406⟩,Z2005,(R u117 Z2736 117)⟩,⟨⟨(R u1 Z806 1),Z3839,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1530,Z2266,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3304,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3971,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1722,Z2411⟩,⟨⟨(R Z525 u107 107),Z3488,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1207,Z4051,Z1207,Z1207⟩,(R u117 Z1886 117),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3707,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1423,Z4138,Z1423,Z1423⟩,Z2049,(R Z2777 u53 53)⟩,⟨⟨Z866,Z3882,Z866,Z866⟩,Z1570,(R Z2301 u61 61),Z2903⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u123 Z3084 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z919 u27 27),(R Z3914 u32 32),(R Z919 u27 27),(R Z919 u27 27)⟩,Z1623,Z2341⟩,⟨⟨(R u1 Z373 1),Z3328,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z3994,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u43 Z1760 43),Z2468⟩,⟨⟨Z574,Z3566,Z574,Z574⟩,⟨(R Z1292 u58 58),(R Z4075 u27 27),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1944 70),Z2666⟩,⟨⟨(R u71 Z723 71),Z3759,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4165 u60 60),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2135,Z2811⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3204,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z956,Z3935,Z956,Z956⟩,(R u1 Z1644 1),Z2363⟩,⟨⟨Z434,Z3382,Z434,Z434⟩,⟨(R u7 Z1126 7),Z4018,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1825 u44 44),(R u57 Z2503 57)⟩,⟨⟨Z612,Z3611,Z612,Z612⟩,⟨Z1365,(R Z4094 u32 32),Z1365,Z1365⟩,(R u7 Z1977 7),Z2690⟩,⟨⟨Z777,Z3791,Z777,Z777⟩,Z1514,(R u43 Z2188 43),(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u123 Z3254 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z3952,Z990,Z990⟩,Z1698,(R u43 Z2387 43)⟩,⟨⟨Z469,Z3434,Z469,Z469⟩,⟨Z1170,Z4036,Z1170,Z1170⟩,Z1850,Z2583⟩,⟨⟨(R u6 Z647 6),Z3656,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1411,Z4114,Z1411,Z1411⟩,Z2019,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3861,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,(R Z2270 u107 107),Z2889⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3308,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u117 Z1039 117),Z3975,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1730,(R Z2429 u107 107)⟩,⟨⟨Z529,Z3501,Z529,Z529⟩,⟨Z1214,Z4056,Z1214,Z1214⟩,(R u117 Z1895 117),(R Z2620 u59 59)⟩,⟨⟨Z682,Z3713,Z682,Z682⟩,⟨Z1431,Z4143,Z1431,Z1431⟩,Z2060,(R u117 Z2782 117)⟩,⟨⟨Z875,Z3886,Z875,Z875⟩,Z1576,Z2311,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 Z3088 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z3918,Z928,Z928⟩,Z1627,Z2346⟩,⟨⟨(R u1 Z382 1),Z3337,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1099 70),Z4001,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1775,Z2476⟩,⟨⟨Z578,Z3581,Z578,Z578⟩,⟨Z1306,Z4079,Z1306,Z1306⟩,(R u70 Z1950 70),Z2677⟩,⟨⟨(R u71 Z730 71),Z3765,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,(R Z2142 u58 58),Z2823⟩⟩,⟨⟨⟨Z162,(R (R Z3209 u122 122) u125 125),Z162,Z162⟩,⟨Z966,Z3939,Z966,Z966⟩,(R u1 Z1655 1),Z2369⟩,⟨⟨Z443,Z3388,Z443,Z443⟩,⟨(R u71 Z1139 71),Z4023,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1830,Z2547⟩,⟨⟨Z619,Z3623,Z619,Z619⟩,⟨(R Z1369 u89 89),(R (R Z4099 u32 32) u60 60),(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u71 Z1991 71),Z2694⟩,⟨⟨Z786,Z3826,Z786,Z786⟩,Z1519,(R (R (R u43 Z2195 43) u44 44) u59 59),Z2863⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3261 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3957,Z998,Z998⟩,Z1705,Z2392⟩,⟨⟨(R u43 Z478 43),Z3445,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨Z1190,Z4042,Z1190,Z1190⟩,Z1863,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3665,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1415,Z4119,Z1415,Z1415⟩,Z2028,Z2764⟩,⟨⟨Z845,Z3874,Z845,Z845⟩,(R (R Z1559 u27 27) u32 32),(R Z2274 u107 107),Z2895⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3312,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1048 117),Z3979,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1741,Z2435⟩,⟨⟨(R Z552 u44 44),Z3512,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1234 57),Z4061,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1912 6),(R u123 Z2640 123)⟩,⟨⟨(R u7 Z694 7),Z3719,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1451 u61 61),Z4147,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2070 57),(R u117 Z2786 117)⟩,⟨⟨Z882,Z3901,Z882,Z882⟩,Z1582,(R Z2326 u125 125),(R u57 Z2926 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470525 ok2470525)
