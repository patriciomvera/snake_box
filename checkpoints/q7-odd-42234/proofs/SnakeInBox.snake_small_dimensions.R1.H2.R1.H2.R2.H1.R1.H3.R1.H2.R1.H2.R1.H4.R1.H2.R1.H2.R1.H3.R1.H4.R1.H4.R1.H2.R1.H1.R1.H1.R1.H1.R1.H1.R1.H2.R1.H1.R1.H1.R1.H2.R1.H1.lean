import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2441140 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 138548666662936) (lf 548883) (lf 548883)) (lf 4094009381) (lf 972888033719779464) (lf 16980517101)) (node (node (lf 47832447000599) (lf 126458065109076) (lf 47832447000599) (lf 47832447000599)) (lf 33538661834773) (lf 14430150867) (lf 1720498)) (node (lf 10805813397) (lf 105015911276699) (lf 104576584825608357357961290) (lf 3547567)) (node (lf 125905692598437) (lf 175925887369248) (lf 6778806307) (lf 3375445))) (node (node (node (lf 385055) (lf 100067638165556) (lf 385055) (lf 385055)) (lf 3288719399) (lf 5167996997) (lf 1957999)) (node (node (lf 963870386017198226) (lf 131956025983066) (lf 963870386017198226) (lf 963870386017198226)) (lf 846776247694688404) (lf 119311307530437) (lf 68726792364093)) (node (lf 6375596055) (lf 4094074925) (lf 999920078253801626) (lf 3162391)) (node (lf 100616656707747) (lf 55531042054213) (lf 7449927751) (lf 3211615))) (node (node (node (lf 14161191059) (lf 119858981978166) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 1695823) (lf 140203907735759)) (node (node (lf 7969822190145161576584) (lf 138553901154406) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855784546461073558) (lf 1540278906820018198) (lf 1720444884832075870)) (node (lf 10805821596) (lf 1135011022429913244) (lf 139103053766813) (lf 3162411)) (node (lf 3288670245) (lf 1630279) (lf 7584145449) (lf 3375481))) (node (node (node (lf 99516339626131) (lf 136351925076026) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 8781650092566125297862) (lf 141303419347153)) (node (lf 981871590655615122) (lf 1531963) (lf 119311441764553) (lf 141304358969585)) (node (lf 12013887651) (lf 69823216672815) (lf 12913148743045081579550) (lf 3522871)) (node (lf 1342097980676988962) (lf 963883583378350274) (lf 15906463915) (lf 3408255)))) (node (node (node (node (lf 1597603) (lf 102265856147496) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 1486230763086635074) (lf 15906676941)) (node (node (lf 87421443301523) (lf 139652204838996) (lf 87421443301523) (lf 87421443301523)) (lf 1387141674136010772) (lf 14698602707) (lf 17181909208)) (node (lf 14832345237) (lf 855787295844221082) (lf 104576584816600607743361050) (lf 3244301)) (node (lf 1026915284316102818) (lf 6644392003) (lf 6778806309) (lf 3539285))) (node (node (node (lf 1695919) (lf 119858847760436) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 7315628109) (lf 69826572574799)) (node (node (lf 1261021641035644936) (lf 1884262) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1396149973036711958) (lf 121510599237781) (lf 14020088513050138345532)) (node (lf 14966595743) (lf 8389107741) (lf 51133398294605) (lf 3162395)) (node (lf 127005875314855) (lf 125907571876035) (lf 15973802182) (lf 3309933))) (node (node (node (lf 12013756563) (lf 131953610063926) (lf 12013756563) (lf 12013756563)) (lf 7583703087) (lf 7449731143) (lf 16040911023)) (node (node (lf 10404368998033204142098) (lf 139654083887216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107875993) (lf 119311441748167) (lf 1720444884026638398)) (node (lf 2617548835) (lf 4228341815) (lf 995415378645057692) (lf 3309867)) (node (lf 101716705222823) (lf 56630687883331) (lf 8121098341) (lf 3539321))) (node (node (node (lf 117108525703317) (lf 117661166649416) (lf 117108525703317) (lf 117108525703317)) (lf 3959840803) (lf 114912791199944) (lf 1085498367919390896)) (node (lf 2214830107) (lf 94905178124558541550665770) (lf 119311441666201) (lf 141304291852528)) (node (lf 55528894275619) (lf 140200551866551) (lf 122610245099679) (lf 3522875)) (node (lf 12550774955) (lf 1646665) (lf 130857723052202) (lf 92369177608216)))) (node (node (node (node (lf 11275534473) (lf 119858042454056) (lf 11275534473) (lf 11275534473)) (lf 11879686309) (lf 13758980291) (lf 139104396091621)) (node (node (lf 118208171548823) (lf 126458199326806) (lf 118208171548823) (lf 118208171548823)) (lf 103915996995733) (lf 14698569875) (lf 140754200232120)) (node (lf 2214846491) (lf 1548349) (lf 121510733439179) (lf 3162383)) (node (lf 1368103) (lf 13624729795) (lf 130307497435301) (lf 3490135))) (node (node (node (lf 1812111379) (lf 131953475846196) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 15906480331) (lf 13503521126143398363182)) (node (node (lf 119307280507017) (lf 2080894) (lf 119307280507017) (lf 119307280507017)) (lf 101717107957927) (lf 8117540287063797563540) (lf 141304224522429)) (node (lf 12819095703) (lf 103916399665309) (lf 68725718605853) (lf 3178785)) (node (lf 127005875364007) (lf 117111747322053) (lf 130857387475110) (lf 3457393))) (node (node (node (lf 46730922074131) (lf 109963645616186) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849709) (lf 14966989007) (lf 140203773452463)) (node (lf 102814874558611) (lf 136901614280873) (lf 122609976631495) (lf 141304358756543)) (node (lf 3422871587) (lf 4228309039) (lf 1826911) (lf 3391797)) (node (lf 101716705222793) (lf 118210990497987) (lf 8120999977) (lf 3391869))) (node (node (node (lf 954848893111279762) (lf 131954818023496) (lf 954848893111279762) (lf 954848893111279762)) (lf 12148170899) (lf 5839167571) (lf 1007715)) (node (lf 6241394717) (lf 94905178124557991190806554) (lf 136903762026649) (lf 3195139)) (node (lf 10773348923201055662114) (lf 140200551833759) (lf 140202699579551) (lf 3440961)) (node (lf 12550758563) (lf 119311039013063) (lf 68727060930661) (lf 116558433779736)))) (node (node (node (node (lf 1417373) (lf 131952670539816) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 14698537163) (lf 139104396091565)) (node (node (lf 118209782145171) (lf 139652339056726) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 1531274456545771588) (lf 8523833435)) (node (lf 2080595991) (lf 33539064504349) (lf 122610245001371) (lf 3293455)) (node (lf 56628540137507) (lf 1613893) (lf 129757741613220) (lf 3440987))) (node (node (node (lf 5570256915) (lf 102266795671606) (lf 5570256915) (lf 5570256915)) (lf 12819226795) (lf 14832738501) (lf 16175194287)) (node (node (lf 6789122479188201341064) (lf 138553766936676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552530086) (lf 990910679573102740) (lf 1153060608667254972)) (node (lf 2214846489) (lf 139100905971885) (lf 121510733455565) (lf 3227941)) (node (lf 1035927981531660455) (lf 954875284611965122) (lf 6913040457) (lf 3424627))) (node (node (node (lf 46732801187861) (lf 1523770) (lf 46732801187861) (lf 46732801187861)) (lf 131953275027628) (lf 16040714443) (lf 141303419363565)) (node (lf 120407194820755) (lf 1116994424628740264) (lf 999917878962176150) (lf 140754602934462)) (node (lf 11476967587) (lf 8523341855) (lf 69825364451407) (lf 3359031)) (node (lf 828755251310133384) (lf 127008023060679) (lf 7583899689) (lf 3506557))) (node (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 5839151171) (lf 811059)) (node (lf 10805813403) (lf 103916399648939) (lf 1117012018962432152) (lf 3350935)) (node (lf 99517413499043) (lf 1144019321196232862) (lf 1144036915530023070) (lf 3342661)) (node (lf 3020251173) (lf 119310502109321) (lf 68726792429645) (lf 125354526933016))))) (node (node (node (node (node (lf 141841429446674) (lf 139648178307096) (lf 141841429446674) (lf 141841429446674)) (lf 7315234853) (lf 972891882211819656) (lf 16175177933)) (node (node (lf 47832446984211) (lf 131955623329876) (lf 47832446984211) (lf 47832446984211)) (lf 1387141674136125476) (lf 14698586323) (lf 2039929)) (node (lf 12684894365) (lf 105015911211163) (lf 104575551798932480008470554) (lf 3383707)) (node (lf 125906229469349) (lf 1597507) (lf 6913024067) (lf 3391829))) (node (node (node (lf 148439304618014) (lf 102266661453876) (lf 148439304618014) (lf 148439304618014)) (lf 7449485359) (lf 7315497035) (lf 69826572574823)) (node (node (lf 963870386419851410) (lf 138553095848026) (lf 963870386419851410) (lf 963870386419851410)) (lf 846777897163456660) (lf 119311307530389) (lf 1711436586065690716)) (node (lf 6375858207) (lf 4094074909) (lf 990912328639266970) (lf 3211543)) (node (lf 127004935774371) (lf 55531042086981) (lf 61029808365639) (lf 3318163))) (node (node (node (lf 10403111059) (lf 1490998) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 6376005711) (lf 140203907735727)) (node (node (lf 7969822190145161560200) (lf 139653412798566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974313) (lf 1540282755446259734) (lf 1720444884832075838)) (node (lf 10805821592) (lf 1135011022429847708) (lf 139103053717709) (lf 3195179)) (node (lf 97318121824421) (lf 47834058006599) (lf 8121016393) (lf 3408249))) (node (node (node (lf 117108525670547) (lf 138550948364346) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 114912858317001) (lf 141303419347121)) (node (lf 981886983818403986) (lf 34638710399003) (lf 136903762043093) (lf 141304224751857)) (node (lf 801734203301724323) (lf 69823216672799) (lf 12913288357382577569822) (lf 3359035)) (node (lf 11745468587) (lf 1035941177416278210) (lf 16040681643) (lf 3441023)))) (node (node (node (node (lf 13020446866) (lf 109962437656616) (lf 13020446866) (lf 13020446866)) (lf 11611234469) (lf 113813212455107) (lf 15906676909)) (node (node (lf 100615582834835) (lf 119861129461846) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447603) (lf 14430134467) (lf 17181909176)) (node (lf 14832607389) (lf 855787295844155546) (lf 104576584825607806998102042) (lf 3260685)) (node (lf 1026919682362613922) (lf 13356277955) (lf 59930162520133) (lf 3359063))) (node (node (node (lf 13825851550) (lf 1474612) (lf 13825851550) (lf 13825851550)) (lf 7449468967) (lf 14027432139) (lf 69826572574767)) (node (node (lf 101715094462613) (lf 1966192) (lf 101715094462613) (lf 101715094462613)) (lf 1396146124410372118) (lf 119311307415701) (lf 1711436585126035516)) (node (lf 10671579287) (lf 68723570810925) (lf 68725718605909) (lf 3195163)) (node (lf 100617059360931) (lf 117111747289283) (lf 15973802150) (lf 3342701))) (node (node (node (lf 14161240211) (lf 136351656640566) (lf 14161240211) (lf 14161240211)) (lf 3288703017) (lf 7449862223) (lf 17114718415)) (node (node (lf 87421711769747) (lf 138555109113976) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297257) (lf 119311441748119) (lf 14093884496544365527102)) (node (lf 2885984291) (lf 4228341807) (lf 1135028616763703452) (lf 3391789)) (node (lf 97318121824393) (lf 56630687948871) (lf 7584129097) (lf 3187075))) (node (node (node (lf 117110136316053) (lf 1638472) (lf 117110136316053) (lf 117110136316053)) (lf 12282405043) (lf 131955422773452) (lf 9445818464107209818288)) (node (lf 1946378261) (lf 94905178124558541550665754) (lf 136903762043033) (lf 141304157634800)) (node (lf 29140078370853) (lf 140200551866543) (lf 140202699612367) (lf 3350935)) (node (lf 102816082649251) (lf 114912455614661) (lf 15839346858) (lf 100065759117336)))) (node (node (node (node (lf 13423018121) (lf 1376296) (lf 13423018121) (lf 13423018121)) (lf 12685025453) (lf 14698520779) (lf 132507057823949)) (node (node (lf 118209782161559) (lf 131955757547606) (lf 118209782161559) (lf 118209782161559)) (lf 103916265447589) (lf 8043744303020015894674) (lf 8523849851)) (node (lf 2214846487) (lf 4094124085) (lf 121510733373595) (lf 3211535)) (node (lf 30239321546787) (lf 14161600707) (lf 15839568068) (lf 3539287))) (node (node (node (lf 3422724115) (lf 136351522422836) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 14027432133) (lf 16175194343)) (node (node (lf 101715094446217) (lf 126459138850916) (lf 101715094446217) (lf 101715094446217)) (lf 101717107957911) (lf 990910679573217428) (lf 140754468831452)) (node (lf 14966579351) (lf 139100906021045) (lf 68725718556749) (lf 3211553)) (node (lf 819750800968704162) (lf 125907840344261) (lf 130857387475110) (lf 3482023))) (node (node (node (lf 46732801122323) (lf 116560715481146) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 16040730831) (lf 9372026984762097385646)) (node (lf 120407060603027) (lf 136901614280857) (lf 122609976631447) (lf 140203773386943)) (node (lf 6644097059) (lf 4228309023) (lf 52232909938767) (lf 3424565)) (node (lf 6789194545579406164104) (lf 127007083520195) (lf 6778593321) (lf 3416479))) (node (node (node (lf 954862087250813074) (lf 136352864600136) (lf 954862087250813074) (lf 954862087250813074)) (lf 12550856883) (lf 6107603027) (lf 1007699)) (node (lf 4093878293) (lf 105016045559987) (lf 136903761928345) (lf 3219847)) (node (lf 95119098552483) (lf 860289795624386718) (lf 1144036915530088654) (lf 3522881)) (node (lf 837765199746654370) (lf 119310502125705) (lf 62129722662957) (lf 117657945423896)))) (node (node (node (node (lf 1679517) (lf 136350717116456) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 14698504387) (lf 139104127590605)) (node (node (lf 118209782210711) (lf 1785946) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571364) (lf 1531274456545771540) (lf 8523833403)) (node (lf 4228112411) (lf 68723570860085) (lf 120410684874907) (lf 3326223)) (node (lf 56628540203047) (lf 46734143692867) (lf 129757741613220) (lf 3490139))) (node (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 15906480325) (lf 140203907735783)) (node (node (lf 7969714099905612644488) (lf 139653278580836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530070) (lf 1761367) (lf 139104060407996)) (node (lf 2214830105) (lf 139100905971869) (lf 139103053766869) (lf 3309861)) (node (lf 1035927981531652258) (lf 1026932878649893058) (lf 6913040425) (lf 3506547))) (node (node (node (lf 10182836931263069331474) (lf 125356808634426) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1466419) (lf 14966972615) (lf 132507192107217)) (node (lf 120409073901723) (lf 1116994424628740248) (lf 972895731106496662) (lf 140203706269886)) (node (lf 12013838499) (lf 69823216705591) (lf 69825364451359) (lf 3408183)) (node (lf 828759099802173576) (lf 127007486173379) (lf 8120770601) (lf 3539325))) (node (node (node (lf 30238247673875) (lf 119860995244116) (lf 30238247673875) (lf 30238247673875)) (lf 12550824083) (lf 5839151123) (lf 679987)) (node (lf 10537361557) (lf 103916399648923) (lf 1794139) (lf 3416479)) (node (lf 125905692565667) (lf 1144019320927797406) (lf 1144036915261587614) (lf 3227975)) (node (lf 7315234859) (lf 119311039013001) (lf 68726792429613) (lf 126454038577176))))) (node (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 972891882211803272) (lf 16175177901)) (node (node (lf 47832447049751) (lf 136353669906516) (lf 47832447049751) (lf 47832447049751)) (lf 1387141674136125460) (lf 14295916739) (lf 3080313)) (node (lf 14832378013) (lf 102816351084699) (lf 104576584825608357357961242) (lf 3178765)) (node (lf 125906229502117) (lf 5033730115) (lf 6913024035) (lf 3424597))) (node (node (node (lf 1433759) (lf 116560312827956) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 6241755205) (lf 62129856897103)) (node (node (lf 1253401) (lf 139652607492186) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 121510330785941) (lf 1711436586065690684)) (node (lf 10805829783) (lf 8389107765) (lf 999919527894007962) (lf 3277079)) (node (lf 100617059377319) (lf 11953940561512800755778) (lf 61029808365607) (lf 3342687))) (node (node (node (lf 12013723795) (lf 125356540198966) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 7449731147) (lf 17114718439)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 12617996332616565440534) (lf 1720444884831944766)) (node (lf 10805805208) (lf 1135011022027194524) (lf 139103053717661) (lf 3244331)) (node (lf 101716168335525) (lf 56630687899719) (lf 8121016361) (lf 3424633))) (node (node (node (lf 117110136283283) (lf 139650460008506) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 132505178595529) (lf 1153054011731837136)) (node (lf 981886983952621714) (lf 34638576050203) (lf 119311441764505) (lf 141304291885304)) (node (lf 1351717) (lf 105015911309487) (lf 122610245099727) (lf 3391803)) (node (lf 102815948431523) (lf 1035945575865450695) (lf 15973843146) (lf 3506559)))) (node (node (node (node (lf 40134926082057) (lf 116559507521576) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 13893214411) (lf 16980484301)) (node (node (lf 118207768879251) (lf 1753174) (lf 118207768879251) (lf 118207768879251)) (lf 101716973740197) (lf 14430134419) (lf 140754200232120)) (node (lf 8117414157133615939732) (lf 846779546229620890) (lf 122610379350219) (lf 3293453)) (node (lf 1026919682631049378) (lf 13624713411) (lf 59930162520101) (lf 3408215))) (node (node (node (lf 1204243) (lf 125356405981236) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 13758980293) (lf 69826438291535)) (node (node (lf 119307280507029) (lf 2031736) (lf 119307280507029) (lf 119307280507029)) (lf 1396149973036613654) (lf 121510330671253) (lf 141304224653533)) (node (lf 12819095707) (lf 68723570810909) (lf 51133398294557) (lf 3244315)) (node (lf 127005338427555) (lf 125907840311491) (lf 130857387475110) (lf 3285391))) (node (node (node (lf 7748434236364146507923) (lf 138550679928886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7583703085) (lf 14027448523) (lf 17114718383)) (node (node (lf 102815008792731) (lf 139654620758136) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297241) (lf 122610110881991) (lf 141304358887647)) (node (lf 6644080675) (lf 4228341791) (lf 1135028616763637916) (lf 3457325)) (node (lf 101716168335497) (lf 12027736546106405347394) (lf 7584129065) (lf 3219847))) (node (node (node (lf 117110136348821) (lf 125357748158536) (lf 117110136348821) (lf 117110136348821)) (lf 12550840499) (lf 131955422757064) (lf 1153054011731607728)) (node (lf 4093878299) (lf 94905178124558541550600218) (lf 136903762026697) (lf 3162371)) (node (lf 55528894308389) (lf 140200551866527) (lf 140202699612319) (lf 3375425)) (node (lf 11745452195) (lf 119310502125765) (lf 15973564586) (lf 102264782405656)))) (node (node (node (node (lf 13423149193) (lf 125355600674856) (lf 13423149193) (lf 13423149193)) (lf 15906250925) (lf 120410416439491) (lf 132507057823917)) (node (node (lf 100615985488019) (lf 136353804124246) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447573) (lf 1744981) (lf 8389615707)) (node (lf 4228128799) (lf 8389107771) (lf 122610245066955) (lf 3244303)) (node (lf 30239724216359) (lf 14161633475) (lf 15839568036) (lf 3359067))) (node (node (node (lf 1812127763) (lf 138550545711156) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 14832771277) (lf 17114734831)) (node (node (lf 119307280490633) (lf 131956697071716) (lf 119307280490633) (lf 119307280490633)) (lf 105015777091751) (lf 972894631594852500) (lf 140754468831420)) (node (lf 14966841503) (lf 139100906021037) (lf 68725718556701) (lf 3277089)) (node (lf 1035923583082487970) (lf 125908377215173) (lf 7584145509) (lf 3359091))) (node (node (node (lf 46731190542357) (lf 117660227125306) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833321) (lf 13893198023) (lf 1974385)) (node (lf 120409073885339) (lf 136901614182553) (lf 122609976533143) (lf 140754603065566)) (node (lf 6644129827) (lf 8523341879) (lf 69825364451415) (lf 3506485)) (node (lf 828759099802173604) (lf 118211393167559) (lf 8121098313) (lf 3441021))) (node (node (node (lf 954862087519248530) (lf 138551887888456) (lf 954862087519248530) (lf 954862087519248530)) (lf 12282388643) (lf 5704933395) (lf 1007667)) (node (lf 6241361941) (lf 105016045559979) (lf 977398781112287384) (lf 3227907)) (node (lf 99517145063587) (lf 1144019321196298414) (lf 1004422578034032798) (lf 3547567)) (node (lf 1417261) (lf 119311039013061) (lf 68727060930637) (lf 119856968712216)))) (node (node (node (node (lf 1679533) (lf 138549740404776) (lf 1679533) (lf 1679533)) (lf 8707709976289488486564) (lf 981897982156300482) (lf 139104127590573)) (node (node (lf 819742003801809042) (lf 125358956118106) (lf 819742003801809042) (lf 819742003801809042)) (lf 846777897163571348) (lf 1531270608053633044) (lf 8255135803)) (node (lf 6375596059) (lf 68723570860077) (lf 999920078253867210) (lf 3178773)) (node (lf 10847144907794660253730) (lf 55531042021443) (lf 1892455) (lf 3178845))) (node (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 15906611405) (lf 132507192058063)) (node (node (lf 7969822190145161576596) (lf 131956831289446) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828762948696850582) (lf 1540282755446358086) (lf 2089087)) (node (lf 1297054836638056472) (lf 851282596235411612) (lf 121510733455517) (lf 3162407)) (node (lf 1384489) (lf 1026937276964839618) (lf 8121098343) (lf 3539315))) (node (node (node (lf 99516071190675) (lf 126456320278586) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 16040714439) (lf 132507192107185)) (node (lf 120409073868947) (lf 1116994424628641944) (lf 999917878962077846) (lf 141304359002361)) (node (lf 11476983971) (lf 69823216705583) (lf 69825364418639) (lf 3424567)) (node (lf 828759099802157192) (lf 127008023044291) (lf 16040960203) (lf 3359103))) (node (node (node (lf 47830433718291) (lf 1736788) (lf 47830433718291) (lf 47830433718291)) (lf 6863008549520194945170) (lf 6107586627) (lf 1666398938913718322)) (node (lf 12684861595) (lf 103916399583387) (lf 52233044189211) (lf 3449251)) (node (lf 125906229436579) (lf 175926021685296) (lf 6913040483) (lf 3342663)) (node (lf 3288703013) (lf 972891882211819716) (lf 13429734148748914294828) (lf 131951596797976))))) (node (node (node (node (node (lf 1597587) (lf 100066832859176) (lf 1597587) (lf 1597587)) (lf 90673421238059478307651620) (lf 1663051) (lf 16980484325)) (node (node (lf 10256632915856673923090) (lf 138552693194836) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1387137825643986964) (lf 14295916691) (lf 141303956054201)) (node (lf 12684861589) (lf 855787295844221098) (lf 104576584825608357357895706) (lf 3195149)) (node (lf 810742502202319010) (lf 5033746499) (lf 1876069) (lf 3490133))) (node (node (node (lf 1695903) (lf 117659824472116) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 7315497029) (lf 62129856897071)) (node (node (lf 18143619768341) (lf 1867876) (lf 18143619768341) (lf 18143619768341)) (lf 1396149973036711974) (lf 121510599237829) (lf 1711436586065559612)) (node (lf 12819112095) (lf 8389107757) (lf 1810525) (lf 3375385)) (node (lf 127005338443943) (lf 117111478853827) (lf 131407143297191) (lf 3514795))) (node (node (node (lf 14161207443) (lf 126456051843126) (lf 14161207443) (lf 14161207443)) (lf 3288719401) (lf 6375989319) (lf 16040911055)) (node (node (lf 10404224882845128286226) (lf 138554572243056) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297269) (lf 122610110882003) (lf 14093884496544365527102)) (node (lf 1335331) (lf 1564735) (lf 1135028616763703500) (lf 3260715)) (node (lf 92919941079177) (lf 47834057990211) (lf 6912811049) (lf 3449251))) (node (node (node (lf 99516339658901) (lf 116561655005256) (lf 99516339658901) (lf 99516339658901)) (lf 3691405347) (lf 132505178579145) (lf 1153054011731837104)) (node (lf 1286173) (lf 94902964506261946789871642) (lf 136903762043081) (lf 141304291885296)) (node (lf 29139809902627) (lf 105015911309471) (lf 140202699612375) (lf 3440955)) (node (lf 11611234467) (lf 1035945575865442498) (lf 15973843114) (lf 3539327)))) (node (node (node (node (lf 110512261243017) (lf 117659019165736) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 120410282221763) (lf 16980484269)) (node (node (lf 100615985504407) (lf 125358687682646) (lf 100615985504407) (lf 100615985504407)) (lf 103915996995749) (lf 14698569923) (lf 16711876792)) (node (lf 1302559) (lf 855786745484361882) (lf 122610379350171) (lf 3326221)) (node (lf 1026919682631073957) (lf 14161584323) (lf 7315693637) (lf 3424599))) (node (node (node (lf 1543675923) (lf 126455917625396) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 14832738507) (lf 69826438291503)) (node (node (lf 101715094462601) (lf 2064508) (lf 101715094462601) (lf 101715094462601)) (lf 105015777091763) (lf 990910679573217476) (lf 141304224653501)) (node (lf 14966579355) (lf 103916399665325) (lf 68725718605901) (lf 3277083)) (node (lf 127005875298467) (lf 125908377182403) (lf 15503769766) (lf 3309935))) (node (node (node (lf 1220629) (lf 139650191573046) (lf 1220629) (lf 1220629)) (lf 7583703081) (lf 14027448519) (lf 140203773452495)) (node (node (lf 120407194837147) (lf 139654889193596) (lf 120407194837147) (lf 120407194837147)) (lf 101716973658265) (lf 122610110881943) (lf 141304358887615)) (node (lf 2886000675) (lf 8523341883) (lf 1135028616360984732) (lf 3375413)) (node (lf 101716168319113) (lf 113812943986883) (lf 8121000009) (lf 3375485))) (node (node (node (lf 810733705035423890) (lf 126457259802696) (lf 810733705035423890) (lf 810733705035423890)) (lf 12148170915) (lf 1728595) (lf 1153054011597390000)) (node (lf 6241361947) (lf 94905178115550791936065562) (lf 119311307448473) (lf 3187075)) (node (lf 55528894341157) (lf 140200551833775) (lf 140202699579599) (lf 3408193)) (node (lf 12550791339) (lf 110514274869385) (lf 1941613) (lf 109961363914776)))) (node (node (node (node (lf 147339658756124) (lf 126455112319016) (lf 147339658756124) (lf 147339658756124)) (lf 12684992677) (lf 13893198019) (lf 139104396091597)) (node (node (lf 118208171532435) (lf 138552827412566) (lf 118208171532435) (lf 118208171532435)) (lf 101716973625493) (lf 51132995624981) (lf 8389615675)) (node (lf 6375612447) (lf 33539064504365) (lf 122610245066907) (lf 3260687)) (node (lf 56628540153895) (lf 945866985711370435) (lf 15369535652) (lf 3391835))) (node (node (node (lf 3422740499) (lf 139650057355316) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 15906513101) (lf 16175194319)) (node (node (lf 119307817394313) (lf 136354743648356) (lf 119307817394313) (lf 119307817394313)) (lf 105015642742935) (lf 990909030104334484) (lf 140754468700348)) (node (lf 8191210140627843104918) (lf 139100906021021) (lf 12839352759550854397980) (lf 3178789)) (node (lf 1035927981128999074) (lf 125908377247941) (lf 8121016421) (lf 3391859))) (node (node (node (lf 46732801155093) (lf 119859250413626) (lf 46732801155093) (lf 46732801155093)) (lf 97318457409704) (lf 14966972619) (lf 13577312605488510795824)) (node (lf 102815008776339) (lf 833265998702641304) (lf 999917878962176198) (lf 140754603065534)) (node (lf 11208532131) (lf 8523341871) (lf 52232909938719) (lf 3522869)) (node (lf 792726454291169416) (lf 127007486189767) (lf 8121098281) (lf 3473789))) (node (node (node (lf 954862087519273109) (lf 139651399532616) (lf 954862087519273109) (lf 954862087519273109)) (lf 12282388627) (lf 6107619411) (lf 811091)) (node (lf 6241624093) (lf 105016045559963) (lf 1117012018962530456) (lf 3285391)) (node (lf 125905424130211) (lf 1144019321196298398) (lf 1144036915530088606) (lf 3178821)) (node (lf 3288703019) (lf 114912455598217) (lf 68727060930605) (lf 1245208)))) (node (node (node (node (lf 13691617436) (lf 139649252048936) (lf 13691617436) (lf 13691617436)) (lf 3288719403) (lf 1679437) (lf 9298240007367613317292)) (node (node (lf 963857191877664914) (lf 126458467762266) (lf 963857191877664914) (lf 963857191877664914)) (lf 828761849185206420) (lf 12544200348022960848916) (lf 2072701)) (node (lf 4228112407) (lf 68723570860061) (lf 999920078253867162) (lf 3277077)) (node (lf 96218610196643) (lf 46734412161093) (lf 6913024071) (lf 3277149))) (node (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 8707854109071898132676) (lf 132507192058031)) (node (node (lf 7969822186296669536392) (lf 136354877866086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855785096552431766) (lf 1540282755446358038) (lf 69826438225983)) (node (lf 88521357631641) (lf 1135011022429913260) (lf 139103053766861) (lf 3227943)) (node (lf 26940786663461) (lf 1026937276964864197) (lf 7584145481) (lf 3252619))) (node (node (node (lf 117108257235091) (lf 131953878499386) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 16040845519) (lf 141303419363537)) (node (lf 837756402579759250) (lf 1116994424494424216) (lf 999917328870719638) (lf 141304359002353)) (node (lf 12013854883) (lf 69823216705567) (lf 69825364418591) (lf 3506487)) (node (lf 1400875) (lf 127008023109831) (lf 16040960171) (lf 3383707))) (node (node (node (lf 30238650343447) (lf 125358553464916) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 6107586579) (lf 1728691)) (node (lf 14832345243) (lf 105015911276715) (lf 51133398278171) (lf 3514795)) (node (lf 99517413531813) (lf 175926021685280) (lf 6778806339) (lf 3195211)) (node (lf 7315267629) (lf 936859236700815496) (lf 16175177957) (lf 136349643374616))))))
set_option maxRecDepth 524288 in
private def p2441140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17cc43e83c71162241c4918721111a0d4445385e103d219cc206801f066e1aec29389390e6712641cc85928e43178c0f781f111ce1ae40158455082e115c26f800b0e0f011434046b986da15c436d45f3927a22bc491890703d217cc2178545003d17ce49e88af120e248c2f081f10d7624c417c800b0a07121c34043c7927a22bc491890703de07c40f48699122a226c20d8419082624d4005802b003e037413d854112a50d4648381ef124607a449e88af0a060cdc00f840d0056043c217841f03e224c4005802d066620ac17a83110bc619d433986b90db61b742a888ad0d0a1f043e187c50e061bec37e878b0ea21dc425f84bd050a0a0c02c805702d205bc00b87050e0e1bbc37986ed0e221c843998003010e04f41e3837f06a2008a281c93d115e241c49185e10d7624f445789071246178c0f7850306da00ac22b86d50dba1b7c4a888aa8a07241c491893d115e07a4217801f01fe150444d80e71272149c2f1840703de077c33982e10dae0c2436d86dd0dbe09b42a88457115a22ac415802b09361264342810f00a60e8c3e087c30e061bec3ca874b0a06031c39486ef0e0a005c2f9832102de0934103493d9246241c0f781f103d21a4c34a88b11136106c20c8413126a002c015801f127a037413d836d02160c2249cc9071246178c0f781e9085e007c2a0889b0d3222c44aa86d70daa0db449c49558f061bec3e186850dba22b24a9c309026a147a49ec923120e07bc0f886930d2a22c444d841b1296002c49dc0dd0a3d1ae648389230bc617840f7893b115e1ae417a89150dae22c249dc6930d2a22c444d894b0da924e622b802a9247241c0f781f1127624e433f893511361a6434a88b1115e24f42f286070c0222ac491830906da00ac34a88af0d3222c44538953114e1b5422d895492bf0204154495d8ce6256e1d0849892b3065c15349578fee020402b84bf093625064a0878a92ab16d42d488a89247241c0f88939126a226c34a88af127a179430088ab0c0e229c47c893b009603344918950927b241c0f88939126a226c34a88af0d3222c449d893c9273241c49c894f860a1a0249fc3c510d524e64a78907127624e4292889b0d3222c434a88af127e255435686d492ab17944a7c907127624e4292889b0d3222c434a88af127b177c31a8645115622a449e86b4929b126443e493f927e1aec2ef86da927324ec48381ef03e207a449c889b0d321a5445888af129e25344aa86d10d6d255648381e903e207bc49c889b0d2a22bc49d86991162253c2f286011156181c45386d712a71b744a8c5c91159253e2ef86cd0d6925362f286ad0dae24fe17f86809273148c4a588b10d2622bc49c8541003d24ee48381ef03e20bf449d88b1127e22bc34a889b126a14944a5c56d129315ac015493f927622c448381e9066e24cc49f801e928f1bec3a88284928b18d436b493f8bca18d432288ab115224f43598439127d250e029849a92831c0c3c0493f8b6a164c453493d8dba16f445648ff800605bc47f493b920e0bf40f881e90d261a64457889b066e007c49cc53f126f148c49ac4911243123c00549118a7e007a483c907122222c449a890f0bda24dc186830b04f209ec490800a926f24444588935121e17b42f38907126624c4457869511361064015836b124e0c3a49ac9111162241c1b6830b061e19fc13c827b001624c42f58933115e1a5444d856d0a4924ce19b88f89263106c208889b0d2a22bc497c337125b0cd400f4911920e1a4c34c88af1136244420d891512570c34493c279123f09ec00549158d2622bc19b8914922317ac47c83370a820c3433f8522920f244407e890701b6247448788b10d26245445788f90bd524762f385ed0436245e218801e920f244407e889b122e1a5448349119222037413d80d111360c1c34a891d115e246647c85e69223246406d80d51222002c13c8307123a179c2f688f9083222bc0158693123d246649380e101fe226c34a88af123222b435d86010c0e24a645585c9114d249e44d8695115e1a644588919115a033447c85e70c6a1914492c8ab0b7a22a248cc92504f20c0400589111136248c34c8695025e22c448c88ae9223036c06a8903083623e42f688af0d262442492c307025a24742f385ed08622484005892301aa106400f802b043208f40b149239136038434c869501fe22c445786dd0d6d248620d8417113600ac34c891f86d622c248ec12d048200ac3258459116217ac3498699115e226c48dc0d511f1245e44d8695115e1a6445885eb05ee03f419a801f081a245c09785e70c6a191445588a90b7a22b448cc6dd0db1245e44d8699116200ac32685e6922b1a4c34c88af11360cd4489c413003d2446458890f8c9a2436325802a92171c4c484c0170de61c1a483c8f9115d241637680029207106c2f54901800623fe00b86ed0f961c1247ec7c111f71f7c3ac48f98c1e183400f48f7883215ac28e48f586b61b0a479c5f111e30c94352419b87b2135a0ccc199033623be00180230de21f3438948ed8e26008a475c6fd0fa923a61c685e491cf122c472c48d0015238e0d185ae91c3024c26d48df835216ba46ec3af0969236e0ba829e91b3060c2cb48d7905e16f441848d5910216f444148d391a622dc45f85b51189234e46988b30b7a22d2469c5b70b9222f2468c0fb003d) (ReplayFast.packedGroup 6 0x2c360d185aa96171f0c584c7d30fa229d23e2c7c70f8a1a123c7c7c70f1e12f23d8c7b30f612c1e20e8b05871a164a581c2710d01264624084d68f0f1e1c4c8828496030d3c3614aff8c460f1451286c095670204551835515660aa257ec33312f5124e002800909252bee1548721054d1c5638a802295f3191436a4af78c222a424d1c6df134510261c3840895eb12040cd4af382ca165a578c67f0836240c182852495df07c41874aed8c6a1baa575c04f05092ba623b8aa295cf17bc2ca4ae585f217aa571c4850d01272634b89c895c31a5c53a4adf86d21b5a4cdc99b0fa11bee37d87d10d452b7631186c095b7138c3444ad98ca6179256bc06b01852b5651686a695a71a8c51686c095a309cc3404acf8dce1a22566c2cd01812b2e13a8680959309741414ac780ca0a824d8c09313612b1616c806b05b92b0e1ec84e708052b06273868e957f015c1434abd86aa289c55dc2a715731f8c3aec7c70eb92ade02b87dd8f06126a381c7030fba289a55ac09301812ace3c887a70ebd2ac63c687d30f6d250623883c5074212f44a08498955f09ac3404aad86221a9a37fc6ff0f0e2a5a555ca21152d269e4d3878a9553191436b4aa7943e1f02552c79101020d2413286ff0ebe0aa2551c081097d2a863c080810e061e2c25f4a9d953a0a1254fc47109312a7650f874e9537124406f4a9985a21a2a54bc47109352a560d785b2952706bc2d74a918dbe1ad23b9c6df0d651c063808772951f09941544a8d858e09ac14d447988f21bba545c08115130d241544a878dc61a2a542c7590fbe1c9a378c7cd0de1242e485802295070f042604a818102130253fc25d0551273602b89cc94fb0c4c1bf4a7b84be0c4c14147058e0a005a53cc471120b015c24d46ef8dde241253bc3c5097929d619286a694e7015c14249c78912271a363c0230c621c643d187ae877b0d3c3634341871a10b41de433f8682006419f4a718906147a537c6b70d6a15144f54a6d808a0272535c1a903b529a621b84330b25299e31f8a65835a16aa531c93d083928fe1ef8a3e94c310e41dc4a5f89160f7452d85a909be18fc31e8a5d813600aa52dc00907ba29662d485af0c7e06ca52bc86b14ab139c4464a4f949e295440585cd10d929562ec85cb1029294e31f866c94a3223c2da8890949f22d443885d310312936526886f0ba6205a526c5b9149716ec40549118a822442524c3d70b5126c627289b0948f18cc2d44a458752165a521c699144d29060d082bc947f18f42d44a3d8bde164a51dc483147309b43404a37835e0af251ac217003d28ce0c885aa94630b4c3454a2f8d4628b64c487ce933f188c4cf4a2b8c6a2542514c4eb0d111d4637d875112e5289e1aa86c4944b1dec25e4a238f8e1e3a510c9410979287e3ef878a943b0b4c50dc4eb0d1d286630086b2942f17bc50ac1df0bcd284e24186809423060c507c5ff0b291c6e3d286f980461be438d4a0d86360baa505c38b07c5282619986ba940f03741874a058c26007a501c62d0d81280647586a693ff19842cd49fd876a164a4f5c61713d523ae475875293f723ac3c249f9835216aa4fbc27306d20c224fac56f0c9e1b524f9c3d90b5126560d4899493e308f401549ef8ede27b63e9875093d7186400f49e9876a165a4f3c3b1095d27963ac87df0ed91bf637e87c48e531f2c39449e3826a0dea4f0c6c508961b0a4efc26d06111c4e01180c90e261cae3e6872a93af275c3a749dd8836148a4edc4bd08921b024ecc6290d81275e38187dd0d892756199830893a70b1c34549d1830616524e7c64b0da92736238849c939709ac16382ba93930c5435349c78aca271620c852493870eac25749c18c3a007a4dfc63b0dad26f63e189bb8fa61f424dcc9890e9d26de271868e936b138c34649b3858e1a3a4d8c48109b526be2738688935b23ec3a749ab8aa213624d4c99d0505269e38189a58f821a124d1c6350da9268620d85248eaf1c043ab478393361e0a4cfc7030fba1b0a4cec75113371bec4ccc7c30d09265e4c58684932b09ac16182bc93271bfc3c349918f4e1d524c7c7d30f052636168868e93171f044c4c7df0fb9261e2b384de8def1bdc06449858dde1d040f0473f8f7e1cfa4c1c31305d1260631985aa92ff0ba43b1c7030ec525f61ec874a92f7181c35a497989da1a223bdc78f0f8e1f8a3a1c7bf0ef51bce01187130de61d0c0f0474b8902138426d47478e961d4237bc72f0dee1d1c0f0497784d60b1c15e497587b216ba4b9c25f06360a0a4b8c10b0a9a10bc21e85ea927b10bc49e496f8902138c26c496d84ba1f743f187030dfa1d3c3b6875d050a0dfc05382a892d7165c2ca843b0c2a007a4b4c5970b2a10ec1dc496788ba254a4b2c65112c71174015496183e217b24aac6330bd9254e120802a92a31b8436a493d88621aca498c67f05f6147a491c36d06d600aa48ac641120f1b7c36a474b8fa61f0a390c085010606622f9c7f700ae20aa1e3c04f09350d461e388b1120e07bc3a5802b06da24f445785f310fa248c390888d06a2229c2f185e10cea1b6c36b894b0dba22b434287c30df61d4448a86bb062224c4199841d105610b449cc28302ca166248ac3c71162241c0f7874b00560db449185e30be624f445787210dae19cc446895510fa0d4445385e10a4e1cca3a5c93d115e)) (q (ReplayFast.packedGroup 6 0x319445788a71056097c40988b105c20d3c3dc83130e9e27b43b189890ede0ba43618b6103be188430085e698eb154403c896e88ff11fc0014c738a8a23e2638c5db10d9319e633859498df12042728c6d81261362635c47d0f2d31a6189828498cf059453d4c6594c622ba631c1650b2907060e0837c98c3165c2c98c5f8432061a62eca6908d10c5e04982ba82d70c5c0b5828294c7181c5318c5b96ae1aca531c61d0d6a085c10685990bce17ac1d7845914c5316635986b5127a314a62bc39915e5315630386b30d6a164c21c8c5382161522628c00902ae25a2627c77b0d81312657f886a9847308c62488ae989b1c043f34c4b97d60d6c0cb8c4a989322c4624882a98972ae46084c49982630a4170834f06261b143f187e70ea61c045988b6102ca311e3088594988b093c1be4c4386b60aa2620c45d07c130fe3038592987b12141d7839698770d7c1ae890a987313c4166868c986f0d244274c358e1e2692619c24f0f3530c63428894985f097c3cb4c1d983a031a616c0030e5930ae166868a984730a4611882a98531a6c34e88a49847229c6118812984f2fac612c7970fc1308e60989d71161308612f867d0eae1ee260fc3a30931275e1a789d70f71307639588ec983711dc25f4c198d0a305e3e0898917e11ee618987b8982b1a6c5f64c139162226c2aa888c982309941534c0f83c617a2606c56f181715c40154c0988a2116c2014c07862a0df25b9c1f116e50fd61fa8668980b02042614c03876e1662600c23b047e058a5ffc1ad0b652ff60f88bad0bcd2fee5d685e497f300a422b8bf78bda1e9c0f94bf588b6115c1cb4bf388b60f9a5f6cbed17e30d3c3624bef825e037a5f6ca2710712f863df8be097d70d6c3624be988be194c2bbc0250af515ce2bb80270ae52f9e34b869310c92f96099809e97c709bc3404be189060ebc20d84b70bca1e9c291860911a12f7e0048161083a17b242bc7df10ae21625eecbdb0a9a12ba5edc4b5021212ba281c2710a051efe29c87be93cb026415d48578d4a0c6c41547df8d2a1a5c42b47d38412179a3e6c38d07561f2a3dec00504e21ef23e5c5e50f4e187a3d1c1590f451f1e0b689728f7f143429e87a7003d1ef603287bb853e0a7410b81888f73097c0b682828f6f0d241be47b589060ebc3d9c41b072d1eb6276868e8f4f179410785ec8f47082c0c3479b84ca0d240cb82a70ed727941be40178ed6005a011c7a300451c2e3d6870a8deb1eb437a40038f7e000a39cc7bf0e711dfe3e6877e8e831f2c3a0473d8f961cf238bc7c70e2d1e5e3e987b68f2b1f4c3cb47658fa61d92387c7df0e1d1dd63ef87948ed31dd43b447918f4e1e6a3a6c7a70f21081e3d982068cfb1ef433e47198f7619f238bc7b90cf91c3e3da867c840f1d3410340238e32008a385c7170045005e38780168e131c2400b46f58e16005a001c6f500052f662de85c51032060c2e189e910e12f5e34288ac877b1a6c1de469185aa1a425b6c27516d92e3e16a8b8e93ab09b44ea48f58d3623d25eac69311e12e5e34986c28f17082c5cb475981021a143e087df0eb21e2c2d8c2ad0552064433d8a830b611bb62be85830b0a000c0b886ed0f961cda5e9c27316e12f463048594979f042c2a78bcd803a0d125e5c3df0b652f2620c85e4978f199c229866e978b106432385e4976b2ed43424bc38bbe16525e0c5e10a452efe14187538f8e1d4a5dec1810b292eee1d9859a977318242f28bb7885a164a5dac7d10f852ece07f8308976304bc1844baf88ee21e25d6c6030c0a007a5d5c8f90d692ea60f483068e231c440114ba7865a1a9a115c22d04560a9a5d2c0f505091c3600b87a30e192e8e2aa8ba188ee12f25cfc9bb0f192e7634986a48de31bc40014b9b83de0c1a5ccc67b15451a462798690972f05640c64b95801e02e25c9c15f02ba0c1a5c8c3c10b512e3e00784f301812e363bd8aa28fa31f4c3e886a4971713cc3474b898c8a1b6a5c3c6210b512e160f8830697070f4426d4b8186222dfe0b2828296fb0ea42c94b1384f62c4a5bdc3d109ad2de62b386da96ef11dc43d4b758766164a5b9c30f060e03f448e4a058c0e179a30ac61514092dc60d482b896df09941ad82ea96db06bc1604b6b890614ec35b8a7116d3147410d80fd127a007a5b3c3d70b5d0dde098813512dd0dd61bb802506e92d961b18b638abe1b125b0c813115622c442c8b5f849e0d3c1be4b5d8152204c006886a96b70f84227845d0cd12d661b389668ceb19d44d44b578a8a150c00f4b55839e10125a9c13506f12d4614f829b020e01c25a7c43708d125163708944969b09941a482a68f6f1edc33e4b4b82ee16525a4c4cd168f27c42d84b458c860dac36b4b4384a6190c3364b4186de00aa59fc25f04ba20e259ec48109c612ca59dc3710ae21b6259cc13109bd2cde07e85228e231f2c3884ab18cfa2ac425e4b358dd61b52599c99b0d451c9601180870e2e1eb43924b3184be0a0a597c6dd0da92cb637086888fb31a4c35146ff9392015c37f87d88f0b1f1c3c28498965717c41d086a3165327ec24c4b278f8e1e12592c6dd15f12bd62708af4964712245574b218faa1d7415447618eea1d8258fc04901bd2c76244868096370c941424b198c42179a58bc25b0d012c562f886fa9627010c1844b118f1e1f52587c6330cd1) (ReplayFast.packedGroup 6 0xbac1bf852b0a6604445eb41c1869e0c6c34d849510ae1c4c27d8c1316c22b843ea87db0ea61c040e0897290af12541a7869b0d8a275c3f187e1114e1d4c4dd897312fe059427d885683c30c6c12f8a730e9e1d5c3b187db05d62b8408e852b194d05560aa81e096c3097c29384fd167a0bac0278cb68de71d4c142416790261a6c12f82e10dc60d3c1898b610ee21dbc3b687530eca26240b58b3105d60ba436289e10d86059c08e82270de533fe4dd875a91d723ac5704cfd91d60a1267dc4810906304a67cc3b5096933de4dd89aa99eb1ea42fe4cf388e212f2566c09309d62b32678c5e519df1ab428e419b89ce066a676c34f19d70c4c6224ce9880a164c2008437089e11aa673c4ed1961339659e8a2914e1335e66b851c85c7250c171869f0dc9338e1da8c678bfe164a171c2e30fc61d4c4578813115a17442eb88a7115618446334ce18f4617aa66fc49104ee1a0261fc3b5187d336e2de881686330d6c4af42e385c6204c4568ccf0aa20c646098cdb19b90c6612f8551115e1a143e18765090614ec28f80c50d360c6266dcaf519b533762e288a899b7176c4354cd98f2a142a66bc12f0a4533363858734999306c42d94bf1880e17925b4c1ab057128a607d803d00dd14a607d84b68a131d943b74319869e334a178c25f06310b8e34d88af115a2fc443e88130d36097c5b4889b0ab2156c2e888a7199a28a434282e30f8614a427e87651212332447682f10d850b8e239869b0d0a1f0c4c789ed0f2a12641cc86070b3205943d18b310bd6179c20386210a120b8c3614b6990fa1a6c27d8ccd0d0a1f0c4f68765069e1b0c4f0831304be0a1417582e900a604745b44ba58c0e1aea18cc31917493356214890899a70c4c1754cd18d0a015c3e189ed18d1333e34d8bf0999b1a143a38c5e9287250c4154ccb863a1a940fd82e899930d7c1ae88ec988709946214cc780c60432662c42b08d131fe13289aa92f71a143e189bb1391250e45888131286097c4bd831b05c22f9c44d834f18fe1d3c3ab876313121f6c17586c509fa2b8263fc34f198a31fc43e831b05c22f9c59887c702ca229c42b87cf13121b1456d8c1290af0b84573885698ff226c12f831b05c22f9c2958ae10faa1f3c3a98989050a1b1402b8c7f1825331644d82e117ce22b466387cf13121b0c36285c50bb618846628c12998f0c6c12f8ae10d0a1f0c3e0876513120bac27e86c4998b21ac661c9f311511e3e1e2878e9983120425a4cbf820a030a65eca2d0d89250e4a188b09977046401a80c8997308940f04943928613ec170897b17ce204c1a7871384be0c6c4bf87d50f9e1d4c3b18989050a0bac36186c513c203ac0188cad023a1c4a4bfc25f06362b84352842912fe1e7c07780f505d632de14287530ecd1e7e29b86f50f3d26764ce828492ff097c4bf41f9829607e40f04cb5805e11ec25f4cb3876a166a658c3b5095d32be23d8035097d32a61d784ae97af097c0b582850dea00c439780c895d72bac2594a29933a05aa4a1c8b112f60b845f3834f17ae250c12f831b19521b143f187e10ea6288c4dd8765050a2b841758057092e04643fb84bf14522232654c25f063604742af82eb111a1d9c3a9828500ae31fa4a1c81309f632a412f831b195a250c3614cad84be0c6c11382e90ece1da43a987db16621f1c352816519572b9c4534ca9902613ec12f831b194e27844a1c7e30fc21d4c4dd876518be05ac57082eb0a66250c3948704994f097c18d870b0e221cbc6538ae10d4a14cc29a870512ff05ac0fd897f0e9d329e12f87d50f9e1d4c3b1894305d52f5e12f831b17ae1f0c3e089bb0eca262435282e90d8617bc652c1df1631328e24484eb18d9250e12f8c5f050a014c064447588ea250a4edc55d13b5328622484bc993f15745128a0292f725ec4154c198d6e1ad430e8910966f16042bf86f092f725ec17088b1115e1a6c64f887d090614ec49e8b37115a154460c4c9f9162204c27d8313084a1ee459888a702ca326a212c313069e1a6c12f874f0eaa27b43b1898913261dbc17582e90d861b141bf837d023a089c22580e904961c4447686f90e621c1439587a5027a03242b0805708f62a5c212849c993b05740f949ab8eb61f8415486c500f226aa64dc6070b2932662388898992f024c6494c958912324426f85650055324e27483d909b532461ef802a991f031428f42f1844e0bc2646c47500a61f72645c6070d6532262798688990f139c2024c8583ce179a640c471097d31f6238871698bf097c18c8c2980b20a12611c5970b26055c62f4b6b8c1616625b4c2270e252cde35b86b316d2147a49ec53b0d66181c29d86b70d66086c2418b6b166e041c00f893d0a4600f45f74b378436120c29d84b3096e13b421d83bb003e0e3459b497b905630a44578c23115a267463e889b10fa204c2e888a708e625ea5c0c5830b0a23ba4bdc25f0d0a1f0c4c784990732181c4bd8b810b3131f6293868505c21f243808c7c98f314a460f4c23985221f444d8473115e308c1708c81114e28a43fb805718f21d544f689930ede126c2938c7c98f3097c63c4c838ed21f9a640c81305c21ee43aa89ed13261dbc63e8527120a31fe51487f698fb1adc35983110c022d8263dc8a90c4622aa63cc285062225ea63bc6070b3105ae12f816a98cb26b43dc4c299852))) (q (q (ReplayFast.packedGroup 6 0x1e0e3c18a9e8b17162c1d24e43891e1a02720c62b06c22e5a71fc3270bee2ed271ec057051132862258ca093b7287c4c489da9277124449d4e3b82fa0a8251ec7e30fc22c9c4dd8a3d093138e64fd8d9e9aeb1a5c6ba4e37864e0df271ac35512bd38ce20d851c982f1a1434d8c169c63124c3404e2f871e1a02716c731027938ae14f803b16a138a60ff837c9c4f03741864e2586360a12711c57909b1388606e85229c3f1e5c3ad895e9c3b11dc6128db69c372e4c0d94e19808e1c1a70bc04f0fb938561e08a468327099c0c98d68995312146544e1387c216a251ec399147a1a8a708c5ef0cd1383e03584b29c1b100c69684049c1718241d685e508ba0e5a704c3151071381e165868a9c0b0ccc13683069b5b1f9c380837c8f6f0af46d682ba8a130d2413287b70a120ba2701c1f10bd537ee14f829b020e37ea700c26d053637fe1978331003d37f6137829f053616542cb8107087637ee10d801e863f1a8c35385f5063e1c1259bc2d105a600423f2c58d0bf91e463c887e48e17120427184ae88ff10f4085801e88fb11f423f444584da34e2134c7950d32140468486c5088a046c01880eb045a1c2c38a88ed0e5e000c59b80c704d21e5a6fcc3350d6930762858501023603bc60e4df78d6e1acc19b89ea9beb23e419d86b6834f069c2d54df395ea25f4099809c9be31b0c4f08117044623b26f7c3910b5137ae2d58deb0b5137b63198a470b5637ae1e981af001537a62c68d269bcf019403680e09a8b120c6a28a709bcb011c5f24de384ba0a9a6f0c67f05720af4098809e9a6f101469b84009bbf01040394ddd900a20bc41088311866208a5ebc89117ae215233ac24d121505be0b786749bb7042c07f830a9bb310ec1dd4dd78d3215543604dd589de02ea6e9c42d083935de1068d769ba3084c12c4dcf841607ca6e6c0ff01c1372e14e82a105a2062247fc55f06b21b221d1c3a3073a23fa223c4c1088e12fa475c8eb12e537263248d6a9b8f1b7c36b46759a3a0cac33a4dc58256027a519c6211465370e1f184de9b8301e41604dbf81360b02501c55d140536f623b8555097d36ee32288d29b730d644854db78d3215543624db58a3a117c2f24db38c9615ac36d4117822a045c3624db18c8a16ca6d7c23304b1366e0da823f1b3536b611e81b4845307cc2f64221845208820a8c15102920a0a110c22106f936ae01789009b53020464045b18eba288c2d84da786660a826d2c0810559368e29586950d4d368637186889b3f11cc295849a86430c8414181fd83fa0df2660c4e51981367639c817096132c243b74d9b846e179a39fc73f033936660f785ec9b2f09041bd4d9583de0dac1874d93864a0d5412e87e30fce1d4c3ae870105060a9c6c8c1bf1b15363e349852b0aaa32f46b24d8d8d32155455e4d8b864a0df26c4c25d06a602141544c29864630a21e1c55d078612f253ec34914f9361e09280a29b0b1b144f08560933b0c944ce4aa183de0c3a3c3c0570f0e29e2542c47314f2155455040a981522a141554d8399fa1a921b1c363055204843624c638656318a03fc36300fe0aa2553c685154e13026c0c53b1aff120c25b4d7d8ebe1d345514d7b80ae31a207bc0f701e62a5a6bcc4e909b135de17c81f29aeb0c543524d7386362ed26b8c053050935be0b78321050535b61b0822b0d8535ae0f785e696172c2c3424d6986aa0a9a580c69b1601162e4dd858b0d45359e31989f28b17263c3cb858b093135963498a749ac704d4097830a9ac30dfc3e287709abf030c05f8091028135762bf85810ddd356e0ec81dd046209626acc4eb1aaf0b543464d559376354e19286aa9aa3093c3db4d4f8b5216bc32481b2953b11c402b8a9d1545290e2aa8a429a9b030c05f81250281352e30085e49a930e8c1ce89009a8f191c5fb4d4588ae148a6a1c12d06e5350632686d69a7f04a40a04d3d8bf60c9c3554d3b8c16182400f4d3980d60a7269bc393089e0f9a477c3c9079623ba69ac3390676007a699c6b50d6616540858a349a6303542914d2f88e2015c3c3849c9a5b0e2c1f34947928e1d6a695c309041a0c3a694c3151865349e33c82829a4b0b1c4bb82b900760d9c04f4d2386a21a7442c4d218d2e347e1a8885891ff05a447f4d1d865617ec3524d1b8b0209843cb4d19858e0ae268bc8fb0e1e0aa4153858300f601fc0cc4d158ade193c36d4d1382560272688c1a905960762171c3b105c5343e26d845b141534361db85929a1715544474d0988e61412683c03b00dd267602b899c829b05340b84ae782ca2b9a682c053000532961748ca50d85340e2148cf58e1a33d261dc52f0a6230ea3b4c7690fb534064c987188e3711c440645618e361582666cc250d8532de34d835d0c561b0a4e0c61b138132b62ed8870994f1ee444e4b6984ea2da218ec31d18c717dc3524c5f84061a924a1c94310552f5e0cb8c1096c30e3421683ba93af147c4bfca29096d250e0b388b08e2711cc24c4425809e2672171c48109c212ba0f0c4830a7612ca0e0c4e10965059e12f89430d360b8c4098167115e0c6c1a781c110fa1c4c36289e10d8632b40f084250faa1f3c3ed87530ec61c0462f82eb06fe047442bcccd0279109634d831b15c21a9429585ef084a1ee44b98c63114d1c4e18d825f0fc61f843f3875313761d943808c5f15c2) (ReplayFast.packedGroup 6 0xdc40128b6d0b4e3db447284de9eff106c7894f7d84d60b0c5b84f7b8ade3dd27bcc9c905d6149c6474f7783b6076410882589eeb192c36d4f738b5606c47554f71889e0f827b7c64f0ca200aa7b6cc0d0916137a7b5c3690db53da60af815b03ad3d9e5a286d70c8200aa6d5c067053933560d482bc92272cf438581070876007a0dfc1bf0a3d1cde2418a71037f147406a8912833b0c94110837d05060c840df819d0e6e05c20ffc69306aa16942c18daa81e30c9434987710faa1f8c6c5837f17aa29d40ff8df101e2335257dc75d0e2e160c57d4f658bda1e9c64e4f6386fa27bc1414f61859a0b2c008499189c626425d4c33517513d7e2768e5494df37840d0800a8c2f29bc30b8f4e9ebb13b45964f4f8d6a1acc2a18d349b570c9412e86c30fc61f843f387530eba26ec38082a7055229d44788321050a054407a84291b553d2e30485a90b563c1c0ae85ec942b28541744e51885a17aa65bc6b70d66185e30b8d34988316ac62085ae987705f42cc49e9890227a44498f4b11223d3c4c0435f8d3a1f0c3e089bb131232dc728835f0c521564360435f86be0c7434e8c3b0e220c7a728c7c1131232dc3e189bb063a1a7436289e10ab61c444768e51063d27a62408487090a002c2e485d7111e203c0bb89e883db07b40154f5b8aea1b6a7abc67f02f20ce41504c038ca21b5a19dcf5706720cec6014f578cfe0a847ab84a513821aea7acc30d025a03827abc67f00da0a824f4c4810baa27a2601c01f1382300a7aac355107d3d4e4b085e71266086c218861e9ea316dc4484ac585362b141504f4f89023d2c4488487090a002c0ab81a3101e17442ed888f13d327a44344f4d83e2058a7a5c481090e121400585c30b8a16dc434880f111e3d260bb89e89c531b0c4f086c68403081471441fd840207f27a3c76503f53d16070801f025a0cd40f283069e8723e435d4f4180be3a0a79fcf3f102a17144594f3f8b6e174440b4f3d9172174440e4f3b861a0c1c6e6c12d1b9930d62388c349e730f5c2d64f37914636dc4674ab585922ad279ac6010bd13cce29e8539003d3cc633f8485090e0a7c0ba800a9e5f01ac08181051a7219fc2594f2d84320a82795c56d00553ca60c189d10b2e10ec6fd4f2786aa2322792c843032e22a2791c48d01393c8608583429e3f086c10c82a2930b1a141a4898485ef0cdc19a82f7003e244420985209d670af42d78eb30b553c7622c84890a4a261c28e8ec981fe3b2278dc03b01392ec609a8bb09e330d543644f17926a229678b88cf0d2a229278bc6930d32228a78ac8c70d262322789c5eb0bca08ec0f94f1186922bea787c23903e53c3629f85411a6a2eaa6facdf50d653c2e084829c99630ed465885930b2e2f6c21e8f098432007a783c45507221072782c09905813c0e0bb8c009e0309e40054eff800e027a77ec6510db53b260958ec89df7090411c85e68e7b04d439e4ef98a561f6277bc0d506191cf6096851e8e6f1cf439b4ef5864e09341be49858f921c043e088fb0f861d944dd8697062a09944e48d75063a304417582e9085203bc3828221029e2612779c6410da93bc60ef821c9ddf025c0054eed964e2a7a775c131009907460e880109dd3113466240898112002a569c69315a53b9e4a188229d271a4c74987d89dcb16d44184ee3960228b46ba4ee1836216aa76fc217060d3b766ba8edb945a333a76cc9bb1ae93b5e411826510413b5641183151bb93b4e09883729da3149428e80ff01bd3b3e00c854e9d9b217c2f8885a9d971a8c34b8d5310453b2602180de9d8f16e42da88709d8b21f4295889a9d8709140ea4ec188ba179275fc44d085611aa75ec3410a4a147407f84390a9d3aee0d282b89d7305040a18101001e02fa75bc10706893ad6165830f02ba06d26a0c7b913de33aa4e7c36f1a81257e2b789ce928f251c4af4eb38262259a758c88f0b76203a757c23f00552a760de8e0a82cf09fc0b349e584ba2a722a5c27713c9151e2a3801b0a95382e35e894299971a5c66541678d7a059a205c40b1c1534961398d24982b0b8460a4d0d8c26343218ec69706392fe622f8bf89d231a5c7484beb8c7e069a5b7c69b17d507ee34d8b6e82ab07ec0aa4c9d846e327272ec4551cb935de0b08d769b9f05646e74d138086344a756c4570bd93aae524802a9b8b010c6e24ea9859a2e2a753c3b5096d3a961ad8c109d4700140be8b509d430c945644e9f836616ba74ec2790d013a6e24086809d33263c54f4e97946213d274ac00500dd35566aa87c29ae71a5c6b94d838d2e0c6c6c14d51862a3542749c7030f9d3a4618d86a49d1f13c4746c2d50d1d3a2e13d86809d130d546f14e8782be1a02742c15903113a0e27784b29d0307c42f349878912261a73fc1a1057139f61c983e69cf709741554e798c7616aa73bc5f9121539d625c84b3090a0eea739c25d12bd39c6003806e9cdf1a1c15d4e6d89e21a3a735c1ff040a0e02734c18f02c5399e1358d189ccb055c0c44e6384e62c72730c7e31446320272fc1dd03b6055c0c64e5d87220f8a72dc48d0d0139663718a189c2b11c470a84bc9caf03c41bf4e5585961a3a729c48115a13946298852f12111f361d787cc9c9f1b1408fc11f097d39361948e4b8a6a1a9a724cd93144d391e166868e8ceb03144ef4249849219d2722c1911bc5)) (q (ReplayFast.packedGroup 6 0x85c81390c9174943c61b383650055389e13d8e26a1df28240c28910a1db106c1cb85e508ba42a2875ce0303e2058c20c85e7047e194a874ca2f0d85439e79984b6a1cb0f441cb440f891e147c28e80d5081e007a871c0dd127634ac18485251e66042c217854ea1c3122451c4d6b8c7235aa5cdcefb17353b7e76f8186a1bf397426f50dd883218dc2f250db895e12dc03584f89d9f007476750d9891e00ac06d8524a1af33443f950c3a18606d286ac34f186d434e4068197107943463a98ea0a1833ff4136820b2181432681785132192247c6954d2f911a20ac69787f691d7206446388b510be23ac41850cf915e433676d8858a19708ec11b85b2a18708dc86150c984f2079418750c78aca15a401550c58692216a496c6bb075624b2861c231043943066ff8306a17f289c42250bd88e229da6dac48f19ae36d482c802a968b1b845a2494f929e17aa5c2c279170942ee083804c95df09e457750b981b60c3a85bc3350d7542d622d845f0b6542ce461881f0b8e21da793cf27109142c61aa8846a15f380c33f851b15dd42b649a8680a157380c00550a98bca416432942fd8a420bf42f550a7993a179a83fd07f013d15de0148576a14b16d442d50a1a142233a851c75d0e022a244248ceb100d2b6682c8db515b1428643288c31192207c694884ea13f120c55748eb82da23aa84ec8b3102e1ee4417509b902634a4421509985420a6c16980709db73b6c4e4509797ce1a9a84ac9c9145a2c02849c623160142465f386a7062a21946b28822a11f065c5a6508d8d4e0c5453a8822a1170c541928822989b3134580508988b60f8a843c49120d1421642f81671061420e021800a986f30dc4325081869e217283fc1330256148264ccc99111141f65808858a0f72c0482586c29b6b10646da507984d60b0c14d507785e21e7a83ac34f10b141ce174811b019141c64488aa30ff541a6015906900150b9e34287c30eca21641738842997321f4446882b139a1fda177c2ef19720baa824c697209141be01580d320db414400f4bd790aa20fc1a48bd6a0d720ec53b8846a0d319fc0d582c0a0cf02043fb506586922122831c349107941861278814a0bf00ac5ff800a956711c41328ab2a0bb083448c42e784ca0d24173505b85ba1eea82cc5e5047617aa82bd0570c4621245b7885ea0af21745b78846a0ab009432946ab8d561a9c34b8ecca0a7217c5708830a0a319340f185e6a09f0364005504d9d2220aa825c3551071412618d82eea08f136c822c03b0015410e0f685e6a083079c2f54ed7819e036476b801ea07f147481c85229daf32140054b3f967e3b5a81ec67f05820ae41628de4a0770d6c41e5039825e3f3a81bc86306b621326c3c0c30f7a361c05f5035869e216a819cb61077610e428e5031869e218a809c38d091e17ac77d88e90606149409a9012a05f07a42f5502d924e1a02815c48315a140a631a85e69ffb09b47fe50279df607a4812c5e70bd6106432950238a1a179422f86529dab3b5441a50218a1a1b4c2f249c5938a00aa7ffc48f1ffd3eae5f18faa9fff001c20d8ffea03f250c432501d90a622240b38824a037042408582a0a0330b0c7f5501784821b5258fcb1f0a4940561628feaa027117c01550119df60de2807c94310b140361899002a0172f8c00550099182232c2e2881ca00f272442d5005835216ca801c863109a23044638c3310393ffe7ff8524a0033e243404fff81fe04b406f4e51974a0cd419b82f51ca2007a7fecdff05413fee096800b0922147a710c02b08ae06762488e2082a305440ce4ac784e22b1a7fcc4df09ae13ac6894ff788da1182466c861119a2a7440d4ff5885a0e341dc4bd7907e2f5c4074ff390aa059c4134cd384be334a7f8c88910ca20dc40188cd04be26727f7c02906e53fb67c584da9fd709ac14f4fe987160f827f3c2cf05393f962b589350a393f3e01e8fce9fc7006c00e83429fc30c944164fdf899a0f82346c6e70d193f7613c823d03d6058a7edc36d00553f665f3869b10c53f5e63d86c29fab188c4544fd3826a04b42904fd19286218a7e7c0fb01bd283612f8a0c8183205c42e8ceb105d01d605f80c1020201d27e6c88308e2224a792cf2510253f2e42a847110a53f26168829a9f8f22e446085bb1039345e2da882c97030cdc00f43619a2e1c3c1b08b809f8b007c2098bfa9f8709b42f38603175a3bde6ff8ef69f8304c4095830e9f7f08f41bd4fbd8256010c0514fbb8a7a2cf27dcc8c10a56227a719c48f1c653ede19c86190d69369e1368da6884b109425b4c8b8a76322a7dac6371f6718e40154fb1953e1264239888a9f5f1a047d6c26f1f5709c40054fa98c8a27ca7d3c17712d13e964f484e51c1d3e8e26b84d907be02440154fa180d633027cfc3d90b593e7611e81b28c2f1b7c30b4f8984ee3e627c3c5710ade3e740d88f8904ea3e1a7c4c1b105823e2426a8bfe9f3b09dc01581b11e093e6e15b85b28ed31da41754f9984ea002a6e3c6431b8d3e5e0d282c09f2b0dbc7c9c37100553e4625a8bdb00dd3e3e1e988de9f1b0b247c64f398c9e3ce27c6c371011e0afa7c5c3dd00153dbe04d8f6e9f1336fc7828f6f1f0f3e140054dbf86e236fa7c2c3dd0b65254e22f813512a53e0e31e8f818c7e00aa7b6c66d0cca085412b47398e721c22472c5710136) (q (ReplayFast.packedGroup 6 0x3f8e2dc886a8def47ec14e829f1fc61bda8ffc68f09ce122455791eaa3fb2abc5a8c26b0922123c6f091d516a147ee01e80fb00e1433e7678f210a4e13ec45488af114e21f442c88b11a42433c891857d062a0d3c84a844b0faa1f3c3178b270ec647e48a3826510860b1c1e351f985d61c5c08e84710ac147de2758e8c878f096c33d83c7053947d66e785ea95672acc4004d018afa0e8468051c7911a1e1c3fb49ef8dba2cbc35985dd0a41030659f91c7018227bc84e51c7902630cc127884502da3d8a632c81910be22f445a883118ca471a8f9c6dd1e1947c604c87b69a03340424c4c218afa30828f7c8a70b76204a625c69b189534667868fb704d62abc248848f1a32002c30688f90d5e37ec14e815700ce37827dbc6e31f6e244465b51bb890646ec800476b8ed6378a8f6c6d90daa273c1b8890c9e8f03147a3500da01a218a8f5c4890a3e147472e8ff8a3d3059c41651e78a4a1e9c02480df20ab009c82a51e5887a187a5b5c18516d510563d9841507c943b624490ed1f5d478e1378ea2a3c3188c77151dfa08a1eea8eec5b5115540965bd8680a023084410982a09a3309ac81289771a3204c480851dba2a61c5a852d0a510bd361e03582d309e2361a8ecc4e3239d454e132884295032a0404091530f25475e3a68718a3ab055c00551d38b8e204a38dc71b101d473e24491cf09b14746003809ca07740ec42951cf89ae397476451cd90ea171c40e516d8c3645b2764c51d1d921492391c5df02c5021e0178471062a1a5c35387d5164e1f3c12f8a7900b21c3c2c280030de21cb43848723019217dc3b48086a3972444288860f20810e8e02c83a28ed3099434b83151aea0d243b4417b8c3a05ec2cc51c9917a471e424908f103140660c190189fdf009c7f751c586de1b6a20ac027000e105406f8524a3872e9428f86f7842e03f400f421f86fa0dfc10f81110ded470641e8821120a1faa8dfc82d0afa20ba8a5c9110a221e9a778c25f14f60c4c8a5816505d20914778507992221ac40bf90789793192c5e44f1d88ba3c728dece331d9e44228ddc4832212182c5b591b98416240a8dbc5ef1a76177435180cf0a4e1482884c41b1c6644247bf506fa08641bc00551b58a7a3ccc69d8b6b0416179a8d9c4190f4d46c669d8df8a35f10643e54f1184ca3c428d6c5f11ae93b3635186a7062a3b328cdcfcd233621228d5cd7510bd2a6e00d843d153546a61b6800b225b124489651a7830a3ccc86d51a58c6a17fc6fc50fb8d2e43ea8d1ca711afe04b47e74df99df6179c6e785988c33244430c8df8a20b10648ce910511ed458e20c9162a3431b4c8cfc2391e6a143450c519d975a437250bc3150d2e26ec3b28d75142e0ba28cdc2650f2d3d9e1b48f66a33335fc3dd829f02f23cca8cbc36b232b2dcc00551938906464628f8fcf096d36d620d8db4a31f25cc415518d89223a2a873c01921cd462e352869710b146266ba8858a30f159c36a47b3891e1eca8c2c86b0742229a8c1c56d1ff5460620985e4811b02340054e8380d23a0a1d1c053074545fe089813ca2fb40fc6bf517b91f215048bcc9330d6d45de75f846b08a617928bac1e91c4d45ce29f892f0d6945c611b815d037530be34d8c2ea2df13bc257516d8a7e1aca8b5c41b00153a0e2418e82a2d30d5453f4a6f891229ba5e0c0d517823bda8b3c6bb1fce459603388f89e1b3c346fa51638f4e1cda537c48f092229ba849c8c72126218a8b0c10102060a725bdcb7b1f59457e3f689c9100145762da8892998b19ac66285e89c1f13bc707515b8c06438a8accbad2275455e13c830ca2ab08e41844a9b8a3a2a6c29051538ec20ab28a8c53b1431453e238883c981f2eb431c8c0ea29b2444286902ea2970c4c1be514990aa097c413514790b2097c4155145818a334a73fc2751cfd450e6678822980b0f146025141834a00aa89fc7e1199d44ce3029132a27b120c257513ba1ba44ec0154f7f80123dfa89dc639208544e64dd885915c220aa0b9c17303ce087289bc41b0f4d438e2098e029dd709ec8718eeb005544d606a85249def09b477b801ea2670cbc12a81e902fe0872898c48901ba09ec87189c7061e15a4897c1ef00552dce13c8b72a25b09ec871512b8d261f540788db986ae36e239bcf330e6d439620d90e4a25309b46ff911ca24f180c2098467076214e421f51258d2622ba891c9c910b144864a1885a970344745d48b80a23f34d435d511d86120c1c06a8e569a3f1a6c68f511b8bf60c9c5ce4e5783d2007a194c7c90e021f0c4dd83291cae1a9a0dfc911037d4466317911786ae1b0a88ac413087d38de1258e369c970cb47254e8584163a126dcce4d1b7103de29a80f70d4d444e04c83d100151d1e3a38a7aa22301946bf510fa21e06144888ba4a21f085c303817d1a6a104c789510d92221aea622cb0110a5201e4248c45100d442e29a85330e0943b620d90ed1c66442629280ff1a75441e03382a2a1fb188c42350259b3643f40d59024a20b03fc292497fa1ee3ccc4bf5103926a2aba873c48300da439a880c491160543fe07a8d02994b1d9c3f18ca4a1fb05746cd50fb8636097c174413b8276242a87cc5e106193c668588f150d26230442686231e3142c636286c11e4e188c85850f79e6629c2710ce21127543d62b58ef2a1e70c0420a8524a193) (ReplayFast.packedGroup 6 0x5941d4839923da337c8ea8f990d0237847b082cb0d0e1e8c2018a0508ba34b28f6c87d16021f8c4468b270ea620ac4e687eb237b0c4c564518f8f0a403a889d0ed18ca22a445588a710b2188c2be887d105631f634d825f18f943b606088b0a1bf181c887859499070d3c5808c8319a5428e248848f20e205dc0055071891e25a25ddc6af177634d2812d071108d3c4e43c87f1151620f2743cb010fc61d749034dc389ce136488984d698fb2c0463e888c98cb030402486e31f6e30bc703900e985f1b8c50c8bc719121b8c50c86010d6a24447db8bc70426199c31c866f042e1a2c34482d707f6075c0dd91cb1d0d1c8e3718722978f14fc2a0891113d61ad410989ef8cde2f1c23440c180921b7478680490dba47b402486dd0d1230bc851868b165e1b64120834706e604b44f7853f0a822eac47c83111a66370c16a8c651bba030442c4dc3967e223443e88431056251c3fb4c2f93460122391d16d0c2234ca024cdc30e4612240248c2f0d0e40948e74c2f80921c8c34484e71e26428c6e182c70e4612248768c2ea1471b5436c895f0c9a437a789c723185e1a242738f1300931c8c61790a3091246f434089690092463a907c6d50db243d432190dea147370c3918489185e139c34484d909ae01e41e8920f0dce3b24340825b05660114005815b02be165c2ca83ef0bde182c2ee86db068e36bc0eb8ed5201a3b5445490a310be20e44048325032e1dae127876aa14735d43ea90a30fb5483e391848909ce135c1e88c2f2403122426c85ff0d021654022918f82b6002a876d1bd23d629848764ef59dea171c2df88189deb21c42e0880a9b873bd43918c2f0912463a024c489009201144e38dc29deb1c8c617868b158248049078c2f0e46122477a521599be484e7cc8680a41f1c8c6178ac1091246f4340896902b609f40248045138e0f8c4c35201873e1b9a23cc47b08f137f60be8dfc98af10e42c9494780ae251a1cfc39f23f90a2602b8b270ea6273462b8288a3fb17fc2c9859523eb3fd46704b29869e4802391c8af1152216459491f50e461b9c4e9920e8e472ca43918c2f1e2717fc2c985951fea06140be8f12965347d442c894316521b9c70391f516521b9c42c894310fa32948fe4b298e4647d4617885912860e7e2ff85930b2a3fd40c081771e250e6e7fa8592810f0f142388697211a2ca43ea839f07362c9c5118a97217a130409080869d2f2cb43708e96a3eb1c8c515886b0b7e22aa8c5cff51e1741648fa4ca585aa1a2a391c859231632e48c58723058e09ac5a886f71e16147a391cc2f0e46462c65286e7241f1a2c1688f46994b1fdc5f3888d1162210c18a8349151609943ae85ff1949462e8c58858a3fb1fdc59f8ea2a3171c8c4a18785223721f43fb91471d470c54415911b116132e61698b8a8e4721645158c2f0e463a8c18a8ea91dea12442478cb923aa37847b091ed0d0e34dc1d9859122ee2f241f384029973165c2ca83990bde462c3ea8b2719713bd68de90009d470b1c5c591fc8e4728ac617872310fa3a8c3479213241e2cdc77a82d51e8d2ca6594908ca42729a423584532411483e20184051a5a1174904cfef0db53a8e6178a2b10fa1c8c27986871dea463c33f8491091e3a8c0054ef59dea124424780a124120d1c83286db1b661934015800b2426165469d85dd019e14840828136a4131a5c18a8ef51bbe123c2489209167e0cfc17482eb03be031490786db1b6619340158b3f24121a5c18a82eb018a22ac05081370016051408285210bba1654909c1772135483e36785ed0bce144469d920b821a049c0a14ef59dea0d1c36d920b241e36cc908c64d0055483e06780d9237a34ec0058681241b056c2ca520b868e1b6c28f8525085e153c22c81050c9a1a040158137008a028277ad209167e0c5434b88ab05d6031477a52098ece1d744469207908646de54587f69deb2cfc18a869709f6147c2928527085e153c84680e70faa1f3c3ed8b270ec61c0417482eb1056223423a84710e2e161477a821e8f0b0b545c54723985e1a2c36c86d51912090443e8373024e04b43c282d10372463c33f8491091e002c0be87230b29463e8de8fae8f0b1a5c19f82d7231e11bc248848f1bbe002c0bb85950b2e34ec8db8399021a1f542938784a31f1a5c28f85250a4e177484685950faa05943a9918ea40b16e443a520385a61a3a852d0a510b9480618a825f1ced2a2e1328a8aa2370d3c73b4f47a13622aa617c8a7185e3d1a785c5251d9e10bc7908f0b0a9d437e24484e7005604b409890df0a4930be5158c2e98fb31f43f150cf914e3d1e8ee88a8985f433c617911b091222a4457887d10b222c41a783151e8e20ac8a389431cee0b543fb4f4791620b1c16888431026423c3ad8f470a3d446e61788a9115e229c43e885911623484446857d069e11c488d882b228e47fe38b80f0a2370b1c169884324061fda617d0cf115e21f442c88b1062a0d3c617848923fe20ac8a38e770fee328c275884309b201e4078875d151139de02b86f38de603c2617c8a91162229c2be88af1a42216443e888d08e248044159147185e1c5c3f087d520fa280c66788f11c9a446c317855f1ced480645888a9114e15f490292010d1d481643e888d08e222bc69088590fee480c8fe8842a40709943cb875b1c69480645388a909e6))))) (q (q (q (ReplayFast.packedGroup 6 0x8544e8493f91921a6c858919b0fc1070e0e186dd1e1a20aa38ecaa51545070e0248551015a070c024856d0ad620ac37fc2c700560dbc5b49102878f263c4dd8797155a0f1a221c71d00b5070e45781c3111a1a5c2389153127e2ac20e1cf47111a20ac4c684f3108611c434b86ff0fed02b60248551088602b47db86e3106e209c34d914308e2250c3f18e07167e1c5a056c57716a615444158953139604cc015845108be22bc4e58e6704d60b1c44681c310d616e434788a709ea37f405681b5030640520e1c47100f21a3c27984bf1c561e340ab89bb036a35d40e18e1092a715444a98cb9115e1a5c44691530499254e4a98897119e2acc42649538d2e1fdc446847110861bfe13291d71545110e024856b0ada1b84221802b234219aa221c82b1d2e01242b5856d149a1b8454c8551069a110c44b881d109a20042388d7d211d110e2b5856d149a1b8454c84430cd600aa221c95306e608cc22186fe949b00ac38cc36f0cd51bfe6ba87d50dfe1d742388bd68dff1a5c8ed87d4810f021c45646ef8c861b7c377439f83fe35a2126c4710e321e5c3a687e1217a333c43b4087a10e09344548859010e2232090c6071936373c2f34087810e09fc09089430ce219dc2be8551073e1bfc4cf8f991fa91bfe13f88b1114e22ac57f8de110d50e7e13f89430ce219dc43e8551073e267c455859f989222c21cfc67904fe22bc75187f68243021c2be827f02421c8c371859f2241048613f89430242267c1cf88a6824309fc88d88ae810f15b42b580870afa1b7401588a70c0e193477d86d6810f293443e856d0ad6154442c888d09f61bfc01588af0cf209fc27d88ab0c9a2d3c754886b024214d40434b4f9e8e210c16a83491716285c435878d21791bfe457888d11561fdc09085350dfd29362b6856b0afa2932336c66d169e199a63ec6e10c6a286430090210dad293601588a713f71cac335424d849a22a24f2c9fb0d451e9670389428cd71b8432186d6849b2164335887d049a1e924cfc4f3001e30242bd813302522e3a3d2c8b11156188c63e424da10e19ac126899f0f49272624b8284933f22bc36e8c89194a3bd23d8c6dd18551e96843824d0ada15ac43e8551115e223436e87a5139e00aa3d2c7f706262794421466b8cd62162395c5ff1df519ae843824d0cd609fc45789430dc6167a335d087049a19ac39188ae8cd7421c126887d0cd60d3439585630f432934453472ba40a22e2335c66b115d1bbe8cf8dc68cd71b84189825f1432149c8e34657842619aa2cfce07185d158e3718ca4869b13cc596424d90b20d342a8887d049a223434b825f08e21e5c455878d217a21ac7548b8b05aa426a23ac43708d50d3642c855104be1a5c1a6887d111a11c438b87e3088f333c458434d8ad615b443e86e10c6a1b5c1a6869704be1c3c3e7802b11e208cc221c5ef0ccd0936126834d88e22232126c3150d2e097c387874f14e61fda090c5850b061a5c238834d0bee093418e87d50fae1f3c51187b10ec6167c26084bd0886478409044438896110c32b41218242158c3d087a50e561be465d834b19a50d3634b831304be111c29989c9069a1d3c1a7899e888f1a5c189825f08e229d43ea87cf164e288c3b1847500061cb43a282ef1976032408e84be869b1a5c189825f08e2272437a87050e9e1d4c39787410dde1d8c50f87d505de32ec6578447069927263828d710ddd0d3618986970d4a2724214825f21aa04741a68cd2a1ab158c3d087a512121be41a58ccaa183016424d5087809222b2134c47304d139de1928e76863f0c7418f4e518c0e39427a2c0051e89387634c8e1c928f09744a34b5189122d427fdc0051ff53e1e1b78f869e0b183c81749138182244a645c2771e09298e6458a62a09319148c38aa913ea1b542b889f10b6600ac11c85ed1df610c47834db98d2636e218fc697063d2f065e0801e9fff120c8d34eeb81ba3baa7a2cf4501c5327e1e58c9e99071a6c6414ffb84ee47c27c3c6511f0d3d4e0f88f52953b09fc54e4fdf8ad644127ecc01d21813e9609a8ffa9e83123c8434ec980123e9a75fc0091a9d360e12f8d82951309745444c958362325262aca6318a92dee33f8b7a9d0714f47414c0f8032303a6f2c64d232d374e24790e49a33097c8244c879ffe38ca506c6971419244e10d891298cb121c7a049b989763e92269c2e121a911fe29d913c8683116c7ef42b38d7a3f620e8c4d31bc905ce1c68dd28183086c23f40af8bfe4372024c0490182319468c8489015e3c3486f8be303a2473c3438b2323d6244435886ad02e622a48f7800b02fe09c414d41d18912139c26c868f1d922cdc75f8341080902be42c88a918ca012468c80af239e13ac87688ab0c4621f441591470fee0c4c58089b914e505ce2448e3308363dfc58e854123cd02be24484e709b2135c34786891d920f4475f82b30682321c7b080af05ae344c0e8851f12221ac435681730016011458e42b38c0e165458e80450566056c13e4d1998ca012468c91139f3222a47eacec7114d3e6630385932316165268ccf9919723e648768c651156346442c8e879d0e22a268cc0491e1a0304163826b16a2346483c851f0a3a47ec2098d3505393a1e44686231d0d3e6687680c100923194889918f1bc3181c2c983b322ee22ac42c8fd50c0e164c1d98d330b2a) (ReplayFast.packedGroup 6 0x96c2c286e7073e22044128883110e222441e8623064a0d543498abb0d86434c4b68ca50fe10e7e2c286e703ea398c244868104b6280c454882b06a222c4421839f06aa39dc55d87f7194a3c92751c3551575280e45785859406181c49785850d753a5e1cd902e95772aec3614e8799fa1a9a49bc419126d280e743893514053a1e30490e29cc3060c7e44bc18dc22a62313d1ef115107d6341808703ea189c5e08d0584da07c46828fc30c6e00ac06d830d22b637fa726d1250d8136261b3809513952aae2388aaa9a0b18e40f78fc2978307d4341808716eb09b4856472386661c8c8ba800a8e472444504860d1781189e31390ce8c27184c5ba46278c4e1a0c04381f504da31f43408e4312b6124439181b900162d3e136817d1e991c8e1638dfd0e452b6600c818512d51c8e5688cdf1241189e341808703ea189413686270e4602bc63385ff1ad616540be818515b244a46ff801f20260dec5d8800b092201847754ad988260eb421c8ab1833a002a391c1f50d06021c13687232159293616988fe94071824209905921522b64811840b0a4a0374855495b85a23ca247fc26d1bfe380414e818500ce007a391c26d02fa07c4875860b0c123bda313c2c719be390c6fe800a8c4b181c877859483eb07d44464585922207a481790270737144c18541f5915221f44ad8683010e07d4310839b10560e7c458858511562d14370895121ea3caa2c2c8af064a0d443108b4f0c4e189447887d50f9e1d4c3ae8585108609cc1b48cdf1c8646522c2c47104ba362438782850e2a160c2c28d04873f188431188ab0bfe02bc2ca8d6b0bca179c015820b01b629347e2849104f629445d8813321750e6e31087230c0e0e7c1cd85e4873f181c60c8c9b0b260ea41d990c9125e44320fac39f0fc61f5443e895b10561a0c043835103ea22c460c88af169e23c20fac683010e0d4447f86c10d86280c2a8834706aa0d5c42188ed04e62ac4457912d1aca2f547268527085217bc48481f5081e002c857868095631a0c04383510d860d54421872311562ac4715c5c1102537962f78d52978f2f1c6fb4a6f84e60ae21cfc82b073e37942e085bf102622c434180870eba21ac537884304ba38d43c287f694df21ac7548a6e9bcb20ac341808712b63064457839f12b621f419285c10b7e204c43587851c552d3e2f78c7d179235c40154ab185961a3c53784f3169d0e7e4158ab11bca1d7443e847112b622c44558723115e0c941cf88431c563aa48fe4e2b85121fda558c683010e2ac44ad8de51c5622ac1a691fc9c571a0c043895b183238ac43e4de5905637944ad875d10fa11c434180871cc222c44558723115e0e7c4218ea9169f428c568439f84ba0e7c5a74e6190fa256c45587231c5722bc3fb83250511379643e895b0d06021c60c8de515632ac44184e218ada38461b686d89bcb379465286e1115537963a988af064a22ac3fb86e114e6381c12e884294df2b441658a6e98331b7460c916d125d378636e8dc7a2f645cc3594d95905e35f6772882c92b7256c8674d7186da35c263ecc7d04f603746ca4d7181b62bbc65ec0250ada46a465dc41b21b131f632681ef1bca309e20d85ec97d315ac6d984190c96258449a8fe50a4a3b3c8f283030bd12ace76791e492b71a0c043895b0c331b8c30c8df692b720ac457888d156622c45f4887d114e11c43498029004e1a0c04388a90afa2d3c421827312b6149c71084190c6e390c4b0800a97d320ac341808715662fa42bb857b025e04cc09a8c27115d312e13d8bb11a563adc0264c4984e60aec75a82c0984f22c4446887d114e22a4238857d15de2d3c421827305760b0416581b497d320ac457888d10fa2acc45888a70d06021c45484710d2615f45a7884304e6390c4ad85271276002c0f890f1061e2dcc06d8fb297af1b1436083470c422dca4adc47114ea1f545938a790fee0b345c5895b10d52d3e349825d06aa47fa559c683010e2ac65a286e121ea3cac5154aad8d2632f44784aa5883244d48ce4a51804a036c28f8525085e2f3c2a7830d02123bac526c41b03e2002a4fdd15d111d267e34b869b119d254e34d8265184d021e04388ac8387060c6fe81c28dff244428f41c383ba076411881ba815b2c9c24d408791522164056857d010e070c37f882b12a6437c453495380922fa42a886e713a619e426988b1115e333c50b87e08dff070c41591f3009215b42b58551111a21f437f8679108600ac45783490c9a285c5a7875b236d09362be88a6838715f40248551038615dc5a9882b114e0934163826b1cce37f479481b4849b15f445385ff13a222c44218c4b1025070e024856b0ada31f41268a4d0dc22a640e1857d0cf222e44228815218a18d4847893f942e1d6a126d1bf038727ec01540ad91522164024808710fa02b40e1857716a609344a9882711260b1c4e585b5111e16fc2e089d31bfa21a440786e7126a24fa4a9c1c3009215dc5a985511056272c03c88b11cc2333a49fc1330aee00ac22b8a99133e41e46e28522849b021c43e80ad038601242a8824d104e2264449883f0d3642c43f1875d211e203c4a98a50849b021c43e81c30092154412688b110863c9434d826515790936043804910fa02b40e18551127e22c4421869b1d0e09944cf824c92a70b440248577030637f40dd81d504b2)) (q (ReplayFast.packedGroup 6 0x9e41a381f1061a37443b58fd3018217aa3b5c3110dce012434484890012104c6ff8ee51ea618843b583e109e624c443e476b8b5e238c0c8891b0ed61b0c3f1875d210f210c78ac2a71dd70974415476b8d263c54426881d0ed620d2772c68b0d1200240028ee519120b5c47181a302ee0fcc0eb4a51947229426e3c2f705fa153e0248b8101b607d400584910a9d2e0659189f112ce16aa2a7ca390a3e14945e7842f0836153c005810904f60e6e4a78eea85ef0bf4024839b04f20bdc340491b919220dc427876b103d0bde13c82f7239607c435d891b06190e6e8c6800b091e1a0484385411b8d0bf617e8619225a01241cd863d0b520f6c8ca439b80920e6c13c8633170142e60a28136873718641cd8048a10f147428f80db164630661c8800a873744b460c8bad0016035449a89a085fb0bf41cd8049210e2f144a38ab2a10f0bf4024893b0c8e38cc8ca42fd85fa0e6c02490871566306660c8dc90055421e17e912d00923064719800b16e619240154e9787a63afa5c0c5ab035a057485c802a85fb0bf44a3c53f125e24442a088f903d23a5a498c8b1111a20ac42187f706aa251a17ec9310cfe2e04306841305fa1aea498c681037e24c47a0c60f0d75371e47c8af0964716bc75785a8873701241cd84891cc63a74340827b00163e2c20d9086873701241cd86e71646009c014840f1d6e371c70dc6471d55371e345868909ea371c1698ca518562f3c70d4b2387361b9c345912d20e2322486a8f4105ae44a486e83b31645437689483b30c1229a488a4f4198323d0286ac39b0dce01248969071153243545e7912d170a002c86cc3d307521eca86ad12d183238cc01590d5001541c6024868b0d1213d41698ca518563b940048c61075a4372772c3e121b225a275bc45908aa16a26e3c93b0a3a123c8ea9070881f16ac22e85ae8737103c75b86251b8e181c64d8ee50d621e8c1cd85ea9d6f3adc772c607174a164c1d9892e881f103c3128ee4a1bb0ee47f48ebea1b347542d74ee58c0e326c8fa8592881f3b2475b893b0016103c30e8ee49d770b2c75d4f01929e389c7804c2584ba309268bcd17105d435613c8f0316e543261d4800a940f09ec50350bb8c462aea857c6930d8a28b45ce50ab84ae08241098306a14708640c65057801231827a0d12d15a2027c7a0502783d234ec2f549179e32245c2c9501fa29e20fa7e3c4310b2527ee4fd889094e709745394fb3864a20da08bc11706fd3c662cb82190b253af612e8e869bc347344604c1983ea036c8968aef001507d60128027197501260fa80770ace0124370920f0d1101260fa80770ace012460c8de117d207d403b85670092378475e8ee798fa00aa75ec0271ae130660fa80770ace01242448c191d3a31f47458cbd997a00aa745c4890d0236cc18089c69cef009c65e4d998036006430f4bc7847e17b2591c43d0b2525b604982cd12da0c5a1cfc253034a076a03bc077009215441cf8bc71f6e2c8c6cc88b111520acc5f687e31cbb1d74724c8591086423c4094dd390c62074847884c9b332c8c5e381f5131a47dc16884e70026070c617d05711512c8e5e38b2303e92f1e0fa8077009215445e38c2f1b3247dc7e8901f12862f9c77388091072364c5f64d999cee22c2617cbc7185e0e7a5e3c1f500ee01247d9900f00ef07d42448a3900ed253e8aa830c80ef07d44a784e7073e1a3c03b8bc705ae18642448f191d3a374c6cc8e8b0015366620d90c70c7236626e9c4891d7a13646e9808c80ef07d44a784e70d1e0b1c13981f509123a747218dc3001601dc8634a038cde199411a8256929f07d487088b1073e253c30c90271ced253e1cf861903ea253c5e38a031f8e39742a886931086204c724882a9cbb07d4275848923d6135c26c8ecf1cba02447da852501aa3f125e3c8b103ea0e7c5e384e7131a47dc73189af0dc639da5c1c00b013a2e0a5e3c8b103ea43845e3508789123fe429250579fc6229a5e3d027178e0e7a4e4c25d064a0d544d589bb13da1e5c4e486a6978f2f1c0fa91f71ced2f1e3718bc6a04f398c0fa4f1998ce1a041d48926929f122463385ff1fea35ac4a790c70a4939de43e88af10861fdc415835504ba39da1cfcf190c4e3c640fa839f201e415c2739026a0f3100c200843308d5415e78c8f46a04f1a2486f86e69f87472442f4f199f860e7c024855103ea3c64273898d167e47dc45890150fc61d4c6bd502386aa0aa26bdc85910fa1fdc6bd882aa02b415c60a904b0d913c6680a839f009215447e190210026433c80988b1115e0acc78c87e30fc21d4c4dd882b10b225cc57388f0a0431b9c6525015873e444a809c2d103853f563738e069f9325dc4f889ca9f870e7c0fa84891f862abc8074fc383ea0e7c0248fb38ad215941658e55099e450415e82bf04ea09dc1bc82390482309c0054f479dea22f440b85d910dd3aee13983651d753bde35d843f125d166e0c0859a80ef03742448a0301320d940268309020e01da772c5930d760eb44974eb78a8224444e08bbc873f07d42448a39073d3ad610b818e994708d40ed434584360d12520c09314810efe21d83be940709cc65182cd062e1594878439f873e433a0cec6b1125e104c0ce496d93e20af22c2c48904f209ec005841b0b0a23e43568d308b0b36d48a68af0873f07d424486811cc6) (ReplayFast.packedGroup 6 0x1064293834711d6292c2b58525018a1aaa525c81d1172218c6a088348d57345c19286ab0f9e1d8c506885892ff34b483c41a5927a1ecc166818b09062abc27681a48f671eb40c5c18b043a105636e88ae8317062c49e8cdf09062b2c10e84150d9a2f840054415843a120c49e8cdf15961b7465e91bb075e002a0c5c18b043a24f416586e11e8d0696241893d19be3e420c5ce21090624f4565821d0dba32f4370868f082a15442b586d10d9a06941f28aaf03162d8425387cd0a46002c6e282770f6d062e19f818b0f66002c13b87b7057201e401d8d7f0a4e3ccc86185ef1d961f5442c8a230ea6427475884c3078a292c4364415843a24f424186dd197a38843478acb1cee2abc4bf8019082a3b5666f800a9d7b2b8c0054e77890640cc2538e32997b0da463e8e9d1b6632f24bfc48312fd388649e82bf89e2391a0d2c56b0ada1b4401581a5057e0ae413b8be499fb0c9475e4b21864a354c12e8cfc927b120c49e8e9d043a1b7463e8e77005624fe2b5864b22c505060a08101020a12ca49ec93d09e21a3c16a821d0dc21b745a08ed51c42403249ec93f043a1b8436e8483127a138c4b791d91a26147c2938cb1115e25bc03c884310b23484132834916423b3249ec21d0dba22bc82987b5043a1b8449e5053843a1b84795c8ab1cbb22a42df886a81b3033c06c8d3b241a09f2651c02b1d5e328a49fc21d0dc21b7449f8e21168213c441a8e8d2019388627888a911562164746909a9b17017c25a4b4189e2480a49fc21d0dba22bc241821d0ace1b34340825b111a210c42c87f715160d2449f4949915e24f6889890d911a210c42c8d210fee2a2c18a87d10eb51ed624186d389da32c211cc4ed131908763da82391c0e087211ccc7d1c42252448686d4843b2d04241893d1e5608e436c86d5068e19343448373025a149428f90f7115e17742f185270a7a129c48b833f0da6091410e81651b16401c82985f11d95362e59f87d50ea643b441546d38da644e43b746d39b1620aa11cc56b0ada39743da91030ada050c49e8f2b067e25e400984830da60dcc87a823904661a043df85e70bda43ac69d8519007e043287ac93d12f222bc369856d06e61ed47f789f1047208cc00990f516821efc8869113914e17c4455510d80263cac3da848303ae063410c801d12060eec25b804f23122cfc3ea875316372c6c41550f589063da67b486809e572a643da4e5da4221b5a3dac4830f6a273c72e86d91b663caa72ec68b055f0abc34047b58f6a388463e8e5d1b6600aa72ec7b51cba1b54879c64b124539762b589228f6b1ed4344868b1bc313c416b47b595b61ed436c86d71b6615b490847b592f23fbc24183e51bc21ed47d74de1890637846438fae9bc3120c5f1856d0da60dcc11c87bf220a33163d9911100152d0687a8f5d0c6a28ac2b68b410cda094c0154b41945615b487a8b41168a00aa5a0c6350dae28ac2b690f516823d7431a86d721ea45448798239046633142f78de1115239746ba88090b8e2142882cb610bd9440e2788d56a1e7254436b856d06e5397672e87d4a1df427442e50ed864a0a0a875d0131ed209f2872c649034d438e32391aea1c30f8459150dd92d231840c3801d077143560d482cb1d662dc2838ceb707222c8a830c6490bd93b9e42f8c11109124c602481eb126215b41b68b8897ff002401583e10ca22ffa498c1eb126215ac773501f8ca2002c4e2c3d30b5124c60f580491dfa27144984f53a2c205024e2c04903d63bf424880dd13893bf61b58efc92633d4c015893100913f16830837c9ea707ac024800b1b8e3c565c08efd0055371e3278c4b87b616a256ac75d14fd2486533802a8c331a4c56a86c08a2f3a1418641eb85ee01240f58bcd0a2e299c86a802a8a2f012417b81eb179a18642a88935147218cc523876b0b560f047e2819101aa24842b48c4b0016106c66b85e50a4e2f3c2f78bb104e6145c44c8c99106e233c25e8b9f1aa5145e8928516928f0d544264517940e1f8c3f0875d144626ec4a386a30a2d281e5138842928f20fc80f84bc92432e04503802a8a2f3a2441a41eb85ee01246e3892104f21a0428b81ea924346344908f15231a371c17b8f5301b604d4005894713b93f364498fcd09793d4e024918d1ea60bda78acdc705ee012478a867f0a2e43740f5d071005607ac5c0830ea1bb24d478ace9d1e29435606d9071826a2bba78acdc705ee01243738f150d0209ec0058f530ad243648384f538af63e2c5914f159b8e0bdc0248f150af62c8c5c091311f153c5651c82f701b6312c005841b19ae2acc2f286211e29312e099813518953c562a8841b19ae149c45588af1dca3c5434988b09e2b1a8c35385f11fc13b963e789891c9a22c2503c64903de17b4503916a846308d411885aa9ce708dc11d85aa9b8f012417b8bcd88b6117c2d44aa5911e211473987f894a3226441b884f1ce6200a3b5c1e90c0a179a2a7c00b08361f2a17ec01b17990bde2a7827905ee186402482fd068e341431981f117fa24c42d585e701aa43c40c885ef061a0c4445888af0d261a9442187d50eba3c522a7c2f705fa18642a7893515490bde17b80490ed624c620c864712c1246e22c8455152907960f2830c8ed70bf417b8935231a1a04879800a85ef0bf46e3827905ee01245c08a5100922e0406d802521e2))) (q (q (ReplayFast.packedGroup 6 0x37c893848300be0fdc0058ed704e2019402681310db5017e1298f33043a18d429e8bad190a44dc29381c103aa062c06f8e2109060fd41fb800b115a017c270809709b1017e36d8347024e0dc4769805f115e1a143e182511376457c846888d01021a5c41c405f89de017c05e43f781be08740e082530c6a3ccc29e8bad0056119420c8bfe87eb413410e42538906075410e863520a6070447b802a8383037c10e9127038214f45904251967e1f0c3e089bb11f60aa4426882115c220e20e0c1d5043a18d463e802501be449c2418e330a3e3f3c0e0919309660944069900a838331f4012848303aa147c7e780df07ea070412943f5831622b2129c0df04a60874710848303aa147c7198635238a0b6463e83b5004a3f3c062912709062994259868504a21f0406988fb001620b489d85ef0b6e1da216cc02500523c52129cc7d004a120c8c881d58ada15ac015821d04a6120c0ea80df17c60b641d38503001509465d6801f04a20fd216cc48317c631f42b380df096e4444662903f203e42720eac21d12960754129cf330a1a303a0eac21d01be449c31a81d50da23a0c10e863501be449c0c581d50da2273c7108eb1067e14641d383b50ada050c16d89d70a9e002c89d85ef05b22d0c129819f07ee076a16cc2d910351b465d6801f04a2199a331c663045e179a0eac18b115a15b406f821d0a320e9c53281431c423ac419f88b70da20ed40c58635090631944eb854f00162b2c0ea4c6581be08748938b21975a41b2532cc651d06456400548b7a24e198c128913b003e002c741814313ad146610e88b71e661434607894a83ab0b6c19f86850f8626ec4f68e25009e043428c85ed20b208dc2f781d51cee40224ebc0d3198d22de758818b0906430a422c1a91e71206e45b88bf0b76206a16cc6851e7a40343e141ab86de06ac13a82c0817b02f46ea800f05b1090e164800f073d07560ea878b04851efe2db88a6843b062c10e87bf1642275c06f47bf843a037c1da88450316234c2b5856d0056193406f84830d021efc01f84b307da16a2422c18b01be08741da8a651642234a416c845105929960c580df043a0e9c2a789d7876a234a2a7c64512962994005421d93ae3ccc78c89d7043a062c2a788d29aff009c20c8ed096d7193459a49d7843a120c71989d72222402a4ebc21d13ae037a10ec56b0ada0874015864d0f7d08767588483218a08748738d7f207e104c00f8b6b0316234a10eceb1090635fc81f841b043a1a0401f800b02b6165a10eceb1090635fc027818b1b020874462883310c222dc46585f11b053e5e1b78f96a18b3ac48624e25967e20ac42c8e25115d431632284831afe1a0481f803f0836002c0af85aa9b03062c241853b1b023ac481f84132186439c47c911ea187087445650b7807e002a10ec859043a20aa4ebc48322de275a796d11f1a6a3cb284ec39117e52a961e98396908b21148628aa4a01b26ec73b4d2d9a5a403284dc8c70b7a2302829ce330a3a147c20980cf175a3b5a826c6350ed61cda4ebc48313ad11e623c8796a01b21bc2ea88bc95cf26ec4f68ae6927f22f442e893f108d3ffe29d860f216d3ef633d82ea8ed3230442e8769108d2ffe5ff85e881bf062c06f88ac858b0b1415d40df81be3bf643585c311513ac663e894a9a5b16f42e1887084ab09540bf81dc997b005405c4ae79aea2b9c4b94bef9382007c35d82170b292fae1678f28927f2614460421d84be0c4c21240df81be159c5c4821d190e2fac5f7893f234a129c9004bef81be2fac2418fdf0ace2e2410e8c870c8a40cc5f7853d1e6614e45d684690bce2ffe104866897df468c5c44beb81be159c590c54f127f2e2424188f70a3e04b45c0421d8c8a159c77e91630d7200aa06fc64501be087449f853d236a153c8ce8cbc927f24fc10e8b89190e191424188f71c25037e322893f0906037c5c48c8720662c847ef8e1296432e248d1854f8c8a1b540c5853b0dd5037e322893f031615b44a587bf0a9e2fac06f8b208a9f15ac2b68bff0c8a1efc49f848316460f8469680070836153c291801b17dd34b61f0838b1a5a11fa258c5d510d903e62e588b681bf0054241800720e216a42d5903f0a460e2c0d884b101be3ef486d82d909f203e405c4e779aea216c2e888089c431b7c8a8421d8ad615b45ff821d075e2c826e1cb4d1085350682688589a5b120c1a0838b072240fc6c04cbb80ca23aa5f0c3af205925262e785d1101508762b6856b03163c642cb8b231ffe061c4a58965034d062e0c5821d1292159c57a4949843a13b40c586890dba120c65887ad1eba24fc32286810b5216ac1e983d70562057c005803f008a12d425983ef0f7e2e244f881270176252210ec18b043a159c4c883df17120ddc5c0421d83160874322893f197615ac5f08cbd9fd216a265dc64517121ed46438e1297c324fc0c584830d0219142b5856d0f7e2ffc25b903f007e45aa49fc4830d023a7463e827b127e002c4a58cba964315ac2b690e0927b210c590882a91d709b47fe832f04160c323dac64f24111ece370868a8d5718ec4a8421d8316120c565864519be2b44005841b17ee1e9c4e787191e661b743e6917c834b06a47bb418b890624f40c5856720a62b2c6e1418b927a087437086dd0906062c2768f5f0f6a32f455787b31ec206944bf88f71b66) (ReplayFast.packedGroup 6 0x44e08a8113055106ae30287d30ccd053e0c2859482232e241b7856a81d30444074885681b305f42ca40af9106172443f405f80be053c0d580af009219141dc85a9037e15ac06c41bf80be01241eb81be81b302bc02f80490c8a24c40a783730d56036445781d510b10dce02f80af00921914498814f1712321c0d583730b5606441a380d90346002c7d289351606149c7678c9d0bce17bc4578b3f10860a9c3ad89bb1d950ee602f80af126206ac0a780491712191406c86ab07720dcc6a18c87068e16ac0c883f71fa6147c8c184130cfe12440d1815d02ae179c30f8019043642644988b3f1156292c42c8843142e1d6c60843f79d9e2acc85343b9971215ac1b88419178a2a6c871431fa1a21f520dfc05f0092371c20781bf12d2337c8ea41bf80be24c43da8048833b406c84c412187220f8206cc05f015e01240a78b24815f22b40908489029e03640ce80af1e3a0c7c59a40af833a03640a781bf0c9602bc59a41bf833a0364090805f0c9610644e38db317d2258406a80dd0606002c5d68902833b03640908489029e06747318f1d0daa1064678419d81b204840a78e8b1e3a3fbc5bc40d98356053c01580d9033a0dc428c419d833a053c0d58121091200ac06c8d710a320d1c6438131025a261c28f83e31f5e149c3a383f70d0a1f0c4c789bb22be22bc415908d0ce624120cec14f03560484244802b01b235c45c486450ad60d1c6438b351f5e1c6c0c88e7881b304840a78489035600ac06c8131033a321c0df898707c61d1c1b8805f1f5e1cf434240d9829e06ac090819d091200ac02f8b790db20ee42b68c9b21be3e642c98b1d0e8e0ea41d9815b1f12470c00580d90a82025c85c456d829e06fc2b6473d8f8627b439e4747812235e239ecb3f1af50ee62ee8cee84a7392445441bf829e06ac090819d091200ac02f8b890c8a41241a38c8702621cf44c38527122214fc35886ad07b20ee47d78df90d0a1f0c3e4898f13da1d94380887d10b220ac453886b12ba3bc20cec489037e183c0f483351c4e240c7ed8b8500150486456819d0242094c5e485ef07931a143e189bb231222ba18fc4190c9635fc29280d317f5094e0a781ab0e8e094a18ec31d22160c7a129c121033a22bc12983c90c6a22aa3a3c1211f26146238dc6850f821bfe47d90868ddf05740d9412182421bbc3038bc88ddf053c4d188d30242192c0ce8419236617b464e85aa8cd705948de4121911a053c4d1819d00be06ac090856b0cd6181c86f8c9b1f32337c2c9816507521bbc2de85c5001605dc40c46ef90ba20bc368c7470d0919ae0a789a303560484469856b9f262e22090c14f1346067402f81210c8a15ac30390df19363e642c98b3f02ca0e641d483b30d0a1f0c4c789ed10fa2a7c2938ba523860c442488283001605dc6ee456b829e268c6dd8121833a06ac2b58121029e15b64d188d28ad7053c2b581ab033a0dcc6a1856d0826321c1a388430d0a1f0447d85ab0eb206446f18c11054e208c3f6825b1a6a3ebc248914b23aa1aec8b282a08adb3f4c8a585248ad7053c36d419d833a053c2b5864b08322cd44b089351fbd15ae2b5836d035600aa2b5c19d029e146636d8aed0db1067628c864b03563f6c0a781ab0db200ac0fa80db15de002c24881bf033a45d228cc14f0a3206ac36a802b0832258449a8fe5037e1ab40f485e884a7094c4574567859e070a2a7c25d186914661b686da858b09ac16244b191be06a44fc8f8d12c90b1604782c484a317542eb880a81f303e446288b50b9e21c207cc25101f221ca20ad18510f906ae0a7805f03560b6402441ab835622b21fbc05f110e214c41e86970d0a09943e189bb0eca0fd618a8f78879721641a4884284a3172425841ab8356053c63e82510c86471445783c990b2210c13286850692285c3e1425390b2261442142518356053c5b5421f92d6060400f41ab829e087c0a78c7d03560094014864d0c0e2ee482190511efe41bc49a86fe835706ac469421f8c86241a10ec64d238906ae16c814f8ada15ac015814f043a06aa0eac1d51155087602f80490c9a3b820d5c21d18fa053c0d5866b10b222ac02f804921ca19340eac843102609941a481d51aa108760a7805f009206ac20a8aa883ab285c3b741ab80be01242b6856b1701053e2b3888d00be159c1288c7d010e1a1402f85510ace31f4128808704a613ec0a7821d10b21f0c3e089bb143e320403c81ab06de31f445791231aea149c2f78db5001609dc7cb8d9b0581053e0a7888d10b222a40ea83cb07921a143e088fb07e9053e43c888710a620f418a869720c61a1413283290f861f043e489bb0eca23ec50f870119960ba41758c11029e32bc10f43f59e22210a129c6ef18fa159c02f8251010e19342b6856b11a6181c86f8c9b2086414446b8165126a24443408ba504b60c444d4425184a222b452383c10ace154412981d583aa1a12129c6ef0c9a31f402f888710a60c5434b8bb50bde179c11b8e7884a322b4342805f0ace193463e85510f8223ec50f825110be3f341e08db1199206448328ee684a31f0450f805f0ace15b42b585510bae2c8c872871b078212f4407421d80be21f20eac7c1143e33cc44641c1921a22ba0c5cdc310b1037e454887d10d642f444640bd90fa2a5c446405f84a63ccc10e86350a7a2eb4642913703aa)) (q (ReplayFast.packedGroup 6 0x21f465c8a27082a3bb43f1471b944e20fa28bc26d0dc637dc19986b513d6406c07f8516878703a449885a718262234458884311360d540cacaa314461f8c6db40e9832603a465c81951f6e304c159c7f7111a210c38e8858832b064c0748cb91026210c45786330e35064e446847110f903a6047895d014a0b4c54388b1111a134c159881310d6210c457887d114e105442c831504ca064c3b387710fc60ba4175837f20fa278411380e88327210c42c8265164e1d745118717093a062c0c98c43078615fc01781950006021438a495d89ea0032488cc9900be169a3c3c5ef17391aa6704884c815302a4523463f861a0c1c0968d9681530f847b880290151169e31f878710f1134e61b84d320950d0e43a83a1117106c61aa8840815318f47b6408f811e02760be8a0e811f02a400385a7013a26cc163826b21aa18cc2d485ab1bd60f741c583db036213d400a85930056023c30a409d81520d0c2d4809d14b118fe3c38b768b4f02a41d78c6686870e2c63340b989a63042054c00b04e2256c05480b913a61a2452c834309da169a1a1cf7107c20d0c0d9840e8b4f002c138895b0172274c52c8689146202a427a83ed18cd0d0e1188a52817302a4005827112b62b6437186810a06010402380b90c2a007c2c983b308660d0c04b863d0c7e0f8474f434384e226cc16384f5053a26146c483428173291c371800b0a0609c43408491116e151c05486e118263c5c0258047008211bc4ad86a90172169c4c28143021a0cc44ae829f058e24424c2c2d319723d4c65e495d916e151c6098143021a0a4c34784f51d5606c4488c87d116222bc51e8bec8d530f04371800b0a0609c43408491116e02a43708c131e2e011c020846f12b6009c01283e1130206cc4d982c713960fb414e83470b260c442f788b10d8a1f8c3f08a23137612f43548896921b00a412b40b98b56103c7c040a980161234581408f811e04fc03380b8813b2a6432c89d0801b18cc4d988430d1e0b4c3fb888d01022cb445883551b4222bc4c68813013a16a438d85ab07820e2c1e98393032221ac25a800d1502013c33d80a8813b18cc6d088af0d1e263440989b310862cb4169809d0e3734843fb888d010222c41aa887d0b621dc43ea87e31c6e289c4f08b65182624c442c9123062a14cc09d409d8c6622bc69088430fee223404088b106aa16ac0c882ad0eba1f8c5138cfb1f5d025e2d58669046206ca022ca2706aa2b543f1403f808a15444b78079012e42442938b3d009e25ac4d6803e812f26143ea40458d26138c2408045009e12cc293871a80df04cc26b404585662fb43f187531c4900fe59f8b1a8077138c56d86dd0d1e47dc4c682cb0076025c04e806f0a8614ec27184810d0201145e685790266136c1ee83bb096a00fc7c8404589c612044c8896f07ba01141dd8f908b0b1db44c487710eba2fb463a902280df02748fb8adb0dba138c34782cb0076025c4c684810e162cf42c2838b0776006c037803f0d01161624084db09ae04cc488409d95b602741db83af0b0a2cf464d818102ee1c1e00f859b80c6002a2c2cb570d5a2ef21f7c177193500ee271868f059647dc01d809d076a25941f78b3d08ff252c78d43ef96ae060464d409d95b61c2c5ab86ad0b3500ee271868f059626348fb8adb0dba2434240809d0e1612d423f8f910a862d5c0278005000e00ec823896f1e0e15447828584813b47dc271898d0d1e0b2c56d890d013a25743a583d50dba25bc1f78579004a194c097837707623c1c1d384e309021c1c0278987125e249c184498792de15442c2470789661ab42f243ef8aa225741d886dd09c607842b4804f14520fbc2c2c8b1214a22a46be90150fc61d4c59f8c6887df1614497911d129e0dea04ec4e30d1e0b2c4c691f7013a078429d8ce502663c6a04ed1f709c6263434782cb12ba0e9c56d890d090202744c883ef0e0e00642a28b3d208a3c6c01282591ed11c1e4ae83b1013a264478383a7003e1c1c2718481001601bc25986ad20811c1e2408706813b01e436e84e3090215440998f1b013a15e425980290d620dec58988b1202a1f8c4c2c75d12d5257627181cd12ba25924b5c82b22d2210a0f2c27903c9259627184811a1e25ba4aec4e3090224444a5c0270266282c4c849119e36027425980070a860eea486c6e315b5073624084b51f2200ec003896f2112136a04bcdf312fa2bd401d809703c215e4604845f039a3e7a483c4f1090e362a47bc6b518e61ada46bc09300e9231645588a91136348c56e88b0916f3b1445748739aba17f2379c3250de521860608f4e848f1a3c0d48cd501623dda09dc37d06fe091c09d4857993a2f1a3bec1330ae91be637c877d08e2320425e872500020f32416c88919321272411c3d307520ffa40dc67f072d15d62ba805f0af51ed621e85488f0f11cc238888a8ed305d40d081d88eb31214243800a8e8f3a3c00a80c380da0b4c2788f2f01851cf6136829d1c0201b4784471b97da28b48484673864a093c584837c8adb0c941aa8d6501e21f6c3a9875d0e020a0c6c88d688ad70c9429587868a330d5471a83f78eba03c20afc15f0cfe103c2d586490bba335c01543b990c2360c41943738d9a1b3c09b42a980be17b40b08bf71e1e00a40128f5a83ab135c26d856f0ae20114005802b0c9a2f7a0dfd1b91efd) (q (ReplayFast.packedGroup 6 0x120467d8c4102ba0ba401383e10b52188431f83110c310ba60ae826d06f62e4c187833101c10a2e2438a38844f070416382d10d3e1af408e800b090a28e403fc1c105a20b1c1698097044e13ec89188590fee1f5403f875d0985089e35e81c1058e134c168869f023a1a4c1698097044e0a2c240912310b2210c4dd8c7e855b1f3c4c48bec85171af426986930d3e304c5f687e30fc226ec353915f111a1aa431980810b61089e0e082d1058e1af408e82d309c6268a0e0c097011e1a3c3d98a8705160ab41a18551116222bc690887d224621643ea87cf062a2c9c3ae89890ec6108c27d8227111a02f454f804f160210543108cb9098609ac7f58b510dee0a7410b8f21038214843dd80050e4d089e593834f10fa139c4ae86770cf62c044f082e9044e47e2211c87d1826226c273839788e625721a1c2ad05161ecc34789310686304a156c2ad150e1ecc04b88af11622234866868f0687291c2648a38855b023c543828b012e0ab465c8397110e0d0c54f8781143e38521cbc08f012e1ecc14582ad19720e5a1e1ce990f190e5e25d88a71162348443e8193082a3b6c54f88590f022c9c49889890eea276c3ea889b0d8a14043ec8d3d084636e2156c4bb011e2a1c145868f0f66025c27a82ad115e210c458887d04d63b6c42c839707861f545938a23017a32040278079132a1eea1e1c7b31162025c3ec85ef1b9218cc6f68d891d550e5e0d78eb314dd0ab645784bb11621fdc6908193171a289a145c68f150e1ecc04b8e6d09c60e5c42188b10fee22bc690888d06aa02041458a270fc618cc2d8428b915e223469087f71162210c60982ad08660a2c67f9122872f1a8434784e3150e1ecc04b808f0952229460983c3116222bc446889b08ee3b6c42c83970f1a288c4dd87950fc61a9c2828db7062203141a389de872f11dc13587bd1b7a12f403c83c113962a4c1b3800b0f76121483884ab072d0f0e4588c13108622bc446889b08ee0f0a4d1cc13114a2fb43f189878eba133e44684c390861fdc545885889531a3c736808f099e18cc24187bd2016120c27180090b5216ac1c583db21ce12a42ba8a1304da2c7a254c7bd09c600940d9826b098612a48cc44cf8d1e138c3d68633041b37bc75b8e12812f025c13584cf14260832393c5ab0b5206bc60c44c3a0fe3f4c4e5420d812e0b1c04784cf130e1ef44d189b309c61eb47368a870f6609ac4528c13111a22c42618eb306ce06bc00587bb00da291c3198bad072217a47428c9d041a0a6a261c26b058e399c4e581af00f21eec02789a90e4e262450f86c1098618845c849a996ba1fda4d1c097058e023c26789870f7a26cc2718e6d04d6027c7e482bd0c7a06bc625800a930f025c350c26b21a9133e04b82c7150e26cc45b84cf09d632e4557848f126a06bc62044cf812e0b1c54388b712621ecc13589b30a4e023c37b8b510382261c35084cf0ad2325415e49878a4e025c163826b150e22dc49886f716a2147a350c26b058e15dc5a98e67139606bc8ef800717c9070666a851f0a46133c22b877c812f025c168898d150e070427188b70912291c1ee8fae8383025c1688a87131a070465c84f1116e261435088ae930b123c248800b03463102350c097131a070427882d1150e22dc4988bc111623ebc42c88b70a4e1a8476e85511c651a862f78db48383025c5e082d1150e210c45887f7115e348444682ad10861fdc4468081116236f444d8355115e3484145875b0eba1d943f186c3144e188421981c110b217bc3508265142910ce1368432851702044588dbd11362a2c71a828b10b2096c219c93119f61a02156c08106aa1e4c51187610fc60ab4054ca330d85025e4c2809700be1ecc370863b05a62b6c42187f71136223423b80a90f261d845458859168a26fc4a88f6d06da11442ba428f80be226c23b8a1f01532a8c2a886aa812f149c4c280970d1e0b4c047800d14b62cf43858065001637cc5338dd9077600742198257161d025e2938985130e13c427180a9012e2b1c457884311621fdc4468d2106aa0a3c12d826d04de38d40e0885914b2002c3ad86a107221d9417481df12a90a3e4d182a085172e6471a4097930a138c276808f0516002452c818907b6007410c84690c66025a145cc411cca055c108821916b62962054c98509da138c04780a90d0e0a2c14c828f042e1eec732829180123102145c527130a02a4343808f0f7a0a2c14889a389461a02145c29f0cfe09bc25b8a590716002a054c98509da023c3458295051602a44d18dd900120e2c52c49a39346007480889ee8153261427684e30a4e12dc24280a89347280c21989ef0462095a4c3c6e3196d2616293898500be1b8450c88b6930b149c72c811c81d303a408e8da1011e12ec40988a70ba6295a08ec08f01d2287425d88b110261fdc421887d1a3e22bc1aa898509f624c442c8265062a01fc29989870ece1dc43f182eb1c6e2fb44f0811d0275261e453875d031606444ba822b8ba621aa03fc84304ca347c28b8edb212a1f54225875d00fe08ac2b0498590860d544578d1f011e21f445b889b08e6145c3ea87cf164e2624361862113e6257643e84150931145e89186a30bde18cc6e485ab0dde179a1e1cd1f144e3a4c3f085ef0f2a14043198bf081d3023c07489311826145c45b88a50786223445887f71086) (ReplayFast.packedGroup 6 0x292e2188f07149529be3ef86a494cf14ac4454a659f1616cc52e89f094c319fc1378fec94bb04d459c4a5b805641c46a349c788ee271a52cc8a50f861f044dd89890d463cdc44b4a4b8bba16a251dc6330036180c334842b17f502e605c8cff1ae928b60678522944b06444c04a178352260250ac19d114d282e0c88aba93af055c0d9477b9b6e1dec6de49c78aaa28946db484586de0dc4422802a935b32742f649a9859e060c5f58dfd0b2e09c486449a3801e31b40498ab502523ae24cac9f901e606a446f896702620af44bfc3dd1f1123ae799917c8f3b1b0411686c4894b213c35484d31b5a41ea222c6070d66164c21c8d32886f329c408420f9fde1b5c22f86d883d72d5c2528f56832b03940a1810c80e310ec2574043866609b410786dd0dc601c40028007032a1674222843703d6121c0328043053a372c1638b370d0e007425a8cbb0776035c4bf872380520dea0f5c44500e209b439181ea87430e843f74445832a1674038820f0dc61b74222826d066639843ce801111d626544a789df174a181c34080051cc206d40038041008e0a744bb868706f6164c013897f14c12656136807100961a020cac19511d709b472d807083d707ac038800504da0ccc6e5801d003215247964043886e01c424681eb041e1b741368333158e138c01d8377155e3a141bd830d0052010c7114195832a2232140c2c70539065614081950f3b01c4107826d0666121c0328ac7053a06143438b5709650656199826d00e2065414e872380821a020cac445041e1b7403881eb182622c400382c7032a0d1c7d7804b13a90a0610786dd03d601c43718445066610dc1a38281116107ae0388007000a083c36e81eb09061c8a21bc071000a09b419989d5007a3f646e54281982610dc14041958b4e226c3fb8195108510de003800504da0194563829d1b960b1c00e8219041623ac31f80d706f600a420e85e88503169c44d87f71156229c4548db70fc6288c25f8aa300f2210c4ca819d8b9a204a038c20f0dc61b74222826d066601c4504819d050210dc14d829d23f60c342ef81f11d0a002c3ce8ad1091634940d490ce91a322ac2da88a68f3b24c4340848b072616a44468c130b4e1dce3fb8843171a231221bc20f05020674498807114121b8c36e844504da0ccc16882c7166e1a1c21b82a123f60c344a789df0bbe07c40d983470d0216ac005848b071e34dc85988a91826186c85886c90d32188c450461b8fc6288c06f443784da0ccc10c8e8503123814186863f0f560024096801b06f617b4014841c850301c43038a08833b01c4504820f066606744e0861b00da1cf46d386870b2212e20cec19d00e22824136833311a21dcc4d18281003e01b40f88dca8503111421d84370f3a0a024d1ca0911f218340368e748ee7083c19986870ee52346107819d00e2282437186dd066638143b9826d061a04b41638b370d0e18fc1bd8fbf005211d43de84850902120c2d58e0d1bce376425c47bd895e12cc21d88d0833b01c43078a0880e3083c36e844504da0ccc35689a31e7601c40acc1e916ad01c60ce81590416002c03887bd10e738bc2c9407180e2007c62b8dca841f0ccc35b8873041e017c4d1c53b03d521ce19986b715fa09b40028bab0f7b00640848dca841f0ccc35a86b7087a2bf41368f3b041e2d5c00f819d021205646e5444584da0ccc169844505360a74498806700ba1eac105801f0f7a1ad421e86b68f7b09b419982d3053a017414d84451262019c3d581590016082c00f86dd10e625744d18c1311f210442f286210f7a1b0436486990361268e13682d3053a0174005826d09161a023d5c26d06661eaa4aec6dd116121ce36e88b104da0ccc169829d00ce0a6c222893100ba2574105801f02b2002c36e8a1d18261ef44398e8511f2459c20885e50c42268c4ef83470d91268e6e682c501c1257613683331c0a0c341b380e090e709b419982d3053a0174033829b11fe05f44e0800b075a164a3dec2d306661114136829d143a019c02787bd0fc62c9c05e47bd8a4e23e450440ad815a1f8a3d5cf591c091e7619982d10ee7183439e472783c201b447c471f981241e2381cc41072616ba0b4c16908fa1e5a37bc21504b114de3ce84290e0a14dc1018e3c881311dc2aa8c1d081212f2379c60d230119b66de8555189d17f623b86990aaa2bfa2d8c55116dd146612e85188b170d5412e86f28a2f18443b944a9803207a448c443385a20702211c4b508722cf21a1c26b1e510476336811d1ed90c5e26a8133164509a634c82690d8103a60e082c701d101be135826f14da3e2c03742e989c60b4c061806b1abd0a3e169826b159a0c5c0938f528517060c2c8828180221012113cc9313e602447c140f391be0f740d4840f13f2322c005827516da3c0c52e409793d212ca02dc485075e12dc0608598806726ec4c7869508e6368c3518499040a03cc21387050dea005c38f87790f56025c019805b050221cc3cb4033800200cc2c54097931e11cc24c8427074217f2006c1c105a60b441638097001a22c469088430fee145c37087cf051e4124446411d88d2007412b407f80321532006c1c105a20b1c34f86bd023a01fc2768693012e210c006851715ea1f3c2a8870280ff025c0e082c705a21a7c35e811d00fe28ec145822714ce002413686bd1472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc12c85eb003a1072263c4c70d1215c436681ed91ce07b44d041d1891a122c26885710ade074483444d18cfe1b6c2688dbf121d134636c83ad0db6192c245867f07c63abc04d8e6f09b90eb61d685631a2a2e24246848b09a215c4366905e875b239c82486cf152a2c341d64a959f2a0f7c54a43ada0921b3c1d682d70d1d0eb626485a8851b181c0568c9b075a10fc27184810d1e1a04146815b216e249c0f08b12887f181c2c98c9b1f323fd40218ce0875b181c2c98c9b075e0eb41c68f9900862c82056c03b23ee10fc0568b1f00260fbc3038c9b0b260eb41c68b20963f122c00480071582139c1e882cb09ae136c0998b8287df404c0e7c2d1068502b60e7803b193607148ea8ac1015a3e620e7c1cf23ee084c1658ac10026076c7bb823316d2322c00541cf87de00ec7cc843f0076084c02491f71582139c3038c9b0b26073c78583b31e0e1c7a123d1f720260b44123495d92ba26ba1f7c0ad07de002a21fc03b175602b421f800b1d9225d60d18974887f2eac01d807b09160f742d48a9b087d1d5e36e8756887f2c7c30383ad14d23f1c21f4bab80762eac2d488e311ce2a6c7cc4bab87b200ec7cc4b9984d609c47c58d4e841f2aa43228af9026a15d41078bf908b62a525c9c89f08e622025bbd03b1111084e3008212913b36dc413404d809a002a371c6d7026a1b52321c02b0aea190c4a84095812a002a337c8910aaa227a21acd0b1139084e37186b30d6a042c3448435003e084c33789ef09da0fc45bb805f148e01da21ac6e3021600742a18435140601ec54c833c9537139c1ec819b08be2a6a5c8c16710110e861d087f0971f1554667421d955e0874473903c8f6b1adc3da86b49677257c4e78b3b00552b0e168818313a2077410a8ac280cf019c65f4ac38306356a38fc71f20f2135c26e80271e45114e2738ac307b227cc229907890e71e44280408b811621cc0054b8d9e163adc0b946af830627444e086af220d2de62498be296ef1acc62986b496d707142d74b6584ae19a22a4c05f0a912d76138806105412d4e030800a8c3b18740a74b5194d2280a5a1cc610d160b5c6448d4f21ba0f6c7f44b3988be15d259bc8e714712cd6592806101a2482c4ef4b2585a636aa0e1c1c30d1e165c1fc8012964317ac78587a3125e01ec5d24b1f9f32326c3038043125e164c35d8ff500f6338248fcf01129e058448f4b1b88b604cc0154b138b26165478587a3161f05cc22c85e6961307c42c98a8502e6380a581c40f0b5e31047f4905695ff002400291d50b292bf6373868a95db1ff4424889301021dea391c0270e452b76136830c87e70b540eb801307e60fe440d4adb93762f52550c5b711852a162f384590bd5295e3238bca9343122c24484318bce17b4218841c9283239c34048c5984a289a438c3251c791e2605282a506aa0204361866d0fc6226c3ae84831262130a348c365154102fe27882d300d602fa13dc4f3001e01d45c780071d72009c1f39078815b09ec72d408590e221b42da886e80f724c42a3804310560214498852710fa226c23991f70fee015c056807a848f2b04009407b9262151c03d86e30dba021412388b11156226c69184bb10d6295c72a884306aa1b0c31086231985091e43e85271262151c03d86e30dba021444d8d2308e647dc3fb8057116222ac24d8781157e210c16588ab048e229c4ca85bf1151091e2e588aa810b24c42a3807b0dba1b8c02185270b4e091c415887d18260b8444680850fee09cc53c87811312435446242479262151c02182471055167e1868307025a0dea123c9310b4e151c03d86dd0dc61a441398ebb0f0a091c2cf89310a8e01ec37188aa848f0b54123459f982622a4446889b1a46167a348c87d1262151c03d86dd0b4e1b8c29382e1010b304c44d8d23108622ac44688b1008a09746c68abf06aa387451380850106054c3a787e118521e546848501018e0e24616407b80f6381c421407b90fa01ec49885470a4e1e244d086911ab222a4446886b1282315445349a18f1221f449885470086149c4d089af1136348c41588a910d611cc12e8d01088a229a4d0c87d00f624c42a380430a4e169c4ab478990fa24c42a380430a4e1a2c34482d50f1213d454289a095ab09e47184a858c8a2be48728aa9026a3aaa4abc82b12ae22324d0c9311162226c415888d150a1fda3c4c9310a8e21f403d80430a4e1d5c45883550f12226c34c86c50fc62c9c56a882a8f1311cc44d475793ea248c2b1c9f50db2300c605407b90fa154403d86d506c343cc36c407b916224c42a38c13135e010c293889b08e6156c2ac86991056381c421835504ba2b543c0878911f62afc3ab8a7f1bc622ac0c885630fee004c4d08a7300f60594188836103ae1ad4454865d0b552b5624d8057194a1fda55fc355131223ec3618de30c42188c0c885ab1151268612e8abe927738cc49d800a89970b1c6fe8183036a09ac3db89b3013e132c55741b584d60b1c3db8025026206d4733448f891e2682317c1f122ad0d76317835d0d852b1e4218b6f10b1160e2c18c6a956b3ddc0128ca2890f121c2428f4900152a8e1d383fc9537136c18b84d6952f34ec543c5950b2606141db801e80df1a04281806e843300ac0d990b4831308640c44a61979a2c8a037c06f14c12a0632289ad1b6108a601486470451) (ReplayFast.packedGroup 6 0x1b9c54c89791e8d074630380770bfe17bc3738a990d16229416384d32142057c0e8827d05ee14ac45085c110210bde869847084fb3ee444041d18d4643a43ea87db0eba1c047e1862310ba211c6a8881682bf23046e98ab903a1033e57688a080ef182c02f82f700c6057c067899f00ed033e30582f700c6057c4cf9101019e017c30385ff0f561b9c505868913a613d445890d9001605f45f1859707da16a43108843111a1e243fb415f8c0e22bc17b85ef115a034e34287c313764622067c489019e106c88483dd218e432c83040cf9f562c72031c05f0c0e0bdc30583b90682120c205921500c626b44ee88ca80c70ee41a084830c160bdc20592151e66017c69d8ce70d02103c0af827d01a6018c87b84b31f76033c2bd49ad85ee17bc42c882b1ae622b21a0c5ef0c0e0bdc1a08859105622bc3fb887d00ae360a1a0c05f05ee0d0480747ff8dce3222207c4190c8e26b420743418ffe28ca067cd3b019e28b428f85dd068216a2519c60700be17fc81088ac945f439413847ff9056181c3ff88ae93bb218c46787ab206e213434287c1131223ec3618a3318211ffe17b88590bde35ca1dcc6070bfe0bdc2f783b9213621646b9882a877317fc4558d3b07721ffc02488ac8fff120c06184f111590ee64ee860705ee17bc0248885119620cc3ff80570771277630382f70c1634ec2f78f33081622a402f88b100be1eac45788590c4627743f089bb1a81277624186c111ea154453880d32426210a4cfc40b0906140c805493781a6002a483cdfd16a60a723d5c99f17ce218a238c853110622245bb883d1102267c13290ba8817120c20d83af11d50bde17b840b12610bde456849108e20bdc69d85ef120e1eaa48fc6930d8a149c517490781aa0c44317805f0bde28d409a8907126e15ec015848913ba247a483c52700be241a51ac31100be17bc18583090bc219fc2918527120f1a143e189bb0fb23eca3d5c99b06a21a92205cd3b01aa182c20544918c0e22ba205c4831e660e6e291841b20590bde69d80d500be182c30385ef21ee0bdc1cd862f062222bc4588693176a22b21cdcd3b01aa123c493860b0c0e24ec205800b01820424248839a88e334ec06a86091bfe18bc5ba440b927624d420c852501fe037400f840b00150a3e23889da84e3386c015412582122d5c29d806504161eaa05fc0bf119101d604982cd002a3fec1478074818701a429e84b2817f017c45040a380d60b4c278801501862b5c05f8125120e0ba40518d8704e20edc69c8a35053d241e05f82d309e22b5c09289071f42028a532cb610f9a37642f243f787ee378a51bc8f7066a24cc62d48c58d32231250dc64515522be410786e306d608642ba845712c1282e6158689194a32242788a31168631445814a018dba1a22141ca01050525b60788325177d259e00488e187ba353a2a5c3d913e616bc3108a0a89ab0b3404984d50cfe28dc47344d5859a13ac63688e112ce152c26a496789d623841ef8c6d026a25b44b3827504ee299226acf8b09aa2db24d0c1351701257e1ec8a9311ce1d5a482c06b1a99236e1aa8aac91af0d5441b4757953627ca387c2cb15822b2c0098d1114d608440c646ed84de2e62367c2d111b5174e1ee85a88b97041c10b82990679131e0408044847b08f40dc402f805e47dc26385cb042622aa2e5c5cb098e00bc2758481091220ac45588b7115e204c2b68b2d1161172e421848d805e239c33f82cd091a290400a44c98c463a8a263c4c911ce122c2408655098d132601791f7099112362758481091a0b3446b456d84ba15b2264c02f09d61204244848b113620ac45488131a461324166884304ba172c45b88af0ba622ac34486e10ada22c22e9c3250b9a29d445387d50ea62dfc4b445cb805e204c26482cd10560a3410988ab049e210c453816d0b96174c45886dd2091174e12e83551ec5172e4738311062621643ab862f170a07c40968d970ac71c8c4d044c9943600ba126c8e711c61324347402f905600bc240848911621fdc43e889b10d6347c02b83ad115e093440985d3051a229a126c48909020934017887d113622c468f87f700ae0eb445788ab10d602b426ec5cb114d0eb67628e3914e9093601784810912084c45288b710561fdc43e889b115e29d402b8e3883a3424c46040e58cfe4352017c46f11ce123424484811bbe0eb40e880e5167612041d6848908de239c2468ddf03a20394017895f124500be24083ad091200bc237828d115221642b1824d09b9158e34e889a89bb2cfc387874f1af513462b78ef2805f1224240846f11ce12346ef83ad03a2039459d802e87431f541d088ae805f120424488a9116e0d1c237802f0faa257c45789230741039636e86cf116e03943ea882b115e0e840f88de50bcd0e863ef908c81cb22a436e8547116e1b3c1a38b27005e0da41b8833f01ca050c086882b10fa07f624d849900ae0e641d091b10ff100be59388b7238220ac3ae8753164e22dc12e8a7f12b213441928ac9050a137453a802f0e2e1f6c376870103f9137634a87f5120a21ea268c801120a221a263c5bf1dea3b1c7d3886c83a33dec0e883ad09021224246848b11ce11bc1f184c70db21b6c36e88b709a2137403c8d1315de22bc3ef908d0faa2c9c3ae91c110562a2442c44d18dc2004c343864d1e8e2ad48ea815d03ba)) (q (ReplayFast.packedGroup 6 0x113c47b44ad942624c2140c26b0501016e02d8fac86732d5c19c854516ae27040c284ad05423eb41d78598895b2d5c0c28545138212b42cc4b758daa1b5c1b58c0c96d3250c5b1c93110b1075e0c081d696c316d45afc5cd102d0eee78d91d1077612d22b1ca3911ce07c42b18b7296bb03ec0954b4784ba1a4c1aa8cf711e12d1640a85c111652d0e083830a966b14c43844b2588ee387a436c5c710d92c861c58c608feb1fd402b887a900b421442c86bd1fa247a42f88d7510b242140b388050fb61c048458b5e963f09cc5688dc90eb2380c0f8891b21e200ac7e08b6c962714ac0194905859e2412551c3d11545045e1ac8116848f1b845a284d1048d2c362988ba695e31a144c58dd695db3e0c5a34ad789c6395401f4921858e070204cc3df0136248404c40938592024a55fc8e309b6135c0488a6091c7238c47340938126237c4bf8cd48abf157c7274ab988ca1992095cab90256001255cd08302560382556ceb305712a6e1aa80f0951b156c1ac86c494e30c946d1470f80ae0eb2350c6a10e1d29be165899494b70d1c0794a4d8dba083e824820e948301dc90a81bf0b2925de163826b057225dc0988efe946b0b1c13581af057225dc04fc131013d28ce1358e9a945b2f8c0054a0f89e239c24eec28d1605276690a8e3308362f3466b8574935b055c0c3475789121d5a4d1c06521a9267e2ae89d880eb13ac03a498582ca283a4a6c079098923de23a89fc90c323dc4308df4807f138c109898d007d112e2e4885a8447112c1118710928f3eb4150471f89ce263400883d913661c7a19dc33b02fa1d6249ec04f009923ae34287c3137614cc3c184270fb1235e1ac8b6290af18ac88b4033931e00cc6cf4847859213a44d1484184c6014c143483189c232c2417c5551db5032e04a80cb00991fc636e86d68fbf06bc3dbc7590d010fd634b83f48f13347c55f4585854a161203ac4d500e9075602f81d48ee71af485840b7897602da3a3c00914b51b4e24188ea8917451c6bd427d891609f218cc26506310d7634d835c8d9f017c45846cd89122612331c6451d5508d611a86628d2309d4520416384de058a061c483018510ce13786ce81d310cc074457b95e2249a281c2730d21037632285e480cb3e3c7c4400b80ca002a068c0d10015032e065800a81af035c00540998132002a02ec05d001501ce06e800a8097012c00540418082002a01ec03d0015011e023800a805b00b40054007800e01ca071c00701c5038600380e08143001c0504005800a038204fc005013d132e3f887f51b462002246c8110a56203213bc27715090c7e2de85c5103109de3038195119617fc84d41958bde17fc303807700c20aa4238819504ee348c44d427790fa22ac45b88af0d461f5459382770f0a397213bc5a70be6126a0cac4710552018403b8d3b0c16181c2ff88af063e395427388b723ee22bc2468ad10fbe004c1658547067e20ac845868104b609dc0398195004a09640ee816505050c7e15491f70bde181c03b8061063e11c615484710bfe3caa238c4870da5103e3f089bb0369102e418882f0b8220121ffc947119d0ee646b882086e71b9c4bc436f824e043218fc8b710fa20ac3fb805712790aa62ff88ab1c5622a2145c8291146210418f8d5284fb303426b4247981a3844015421d89262b2a0e8ce190141070e43591d3115106d6478882a817701a427880ba816f409483584bf14ee02043f74061836a09b413580610c1634ec0e882d12026060c0e1868f0f0a2a6412380b7016202d41518e8f0b2e03f47fa82a903db193432583730055074630381b504da09ac2ff88ab1086216445788a91a52204a0dac06100ee34ec30486070bde256c34081b503a200440f68dff04fa08741b788e703e60a2c2a388b70daa2cd4005838f1a6e1a1c14e804f06a222bc4f280bc86df05f45a78b731fba06e2145c6091bfe2ec434080771a76181c47381f30aea151c22d8451166a43241ff427d8c9a192c2ef802b06da0c1a0b1c17d02c507b60f6821d92b617fc7a341ed92b6074400881b500c21a0423780771a76182430385ff0bde09f40f68fef043a139c2768b7910fa22dc1b785911cfa0ffa10ec0110bde38342028e9b073222dc4a688b70f022c9c47d87d51152374c3ef86a283db17fc3048061036a087413e895b03a2004434080771a76181c2f7828b07721a1c60481ec87731a244bc86d709ce21f42a388b716722de4097812906de0a4c14b810c86df165c1cc83a91f62002c5938b5d0faa0c44537900283db1a1c3668e0d0ae207b2145c95b03a200440da80610d021b647ba86db0d0e19342ef8e0d051606e40b188e6843b256c0e88011036a018434086090bfe37ec3478dfd0b22239c0f984f504fa0ffc1c983e717e6087213ec46b08a208767f78f7483e7140c75e41d1836a256c03b8d3b0c12181c2ff85ef149a32e45928747062222dc80187df0d461f543ae8252836b0184340895b0c1618241638dfb1bfa06d43db80470996002c526839503a20dbc42b821c83a307cc015864b0bd9018669d860903a209b46ff8a4d04fa0b1c546829d00c2132a1a0c5551ea9033e06788c884fb07443048dff04fa2cdc52680770bfe0d042378c130ee622321a0ca3903a109f613681f102fa2e147ee859e83a3074430385ff04f90bde1638afc84fb) (ReplayFast.packedGroup 6 0xc743948741044a05541424341829641ca0aac9bb0d2e392c18d86a71d221d9412f849700a61e5c064811b21f628341a08154886f26ec34b831b02d21a9c748842918c627b46d1853111121c2454e8b31051326ec34b831b0d4e14c474884290eca097c144843683f307e487d42258d2e0c6c12f82eb1a3208940fc4437886a1e5a144c4ff08fa052c68c416993763a444f6897302ca32ac02f889b13761a5c18d8e910d4e347421485310e1227b434b831b04be29ec6f48168826b0a2457389bb1d221d9415685ef0d2e0c6c3538527026a444a21ac2030e72053209ac6e11eba28ac31a86d7068e04d487d81df0bd2441422b870b0c850ab621a89bb0d3e0ab221ac05f05130a2445843bd875e1284800434180420322156c8b715c10a263b289bb0d2e097c5ea834f1aca17bc87d8a0d03be0d041de843514de0ab444080490afa0a2443d42ad869e1d944dd8bd5077a0ab412f84831aca149c2f790fb03be0d0453789ed06362bac2768478855b26ec6b28bd50bde1d941a790fb03be0d041de8a6f141a114c2c389ed0d2e097c13f82e1086e0ab4877445386820b8422986bd15ad114e229888c88f33f8c4544453877a26ec6b28765069e28340778bd5085243ec12f8ccb13da1a5c18d89731bd21c140a58478886b26ec18d84951b46226c5378048877b0d0432a89bb1aca1d941a78a0d01de2f54214825f199633d21a0c9bb1aca1d941a78a0d01de2f5421490fb04be332c4f6869706360a14018870d0e0a1cec3a48729115623cc598814b02e23594077834f04fe0b840de908519d607e43b680210c56262406484fd07790ab62be828989fe1e5a0a6c58d029909c64738c9684ab2d04009825483c30b246e241c58bae23220dfc073061906b633f8e3b11cd061e12d8938830b45e4359415d80122f12087c217020e007a031c595037e120c8008063019f120c02f868102b642dc0f08ace80c7138c03189fd0b2a3c2c20c81bf07c213c442c84130906017c067815d1162059c415818502fa043a0aec1770302043e00f893721ed033e2ca8f0b083206fc02f85771b9e179c329868b0b5e3ebc0e282d680c727f4278801310b216547858413083206fc241805f0dce1a1c29d910f23861a045f786bb0aee096c7c4815b1aee00642f381870c422ad40c888b109a61a6c55d884280971b9c4d782f7021e00b48678cb9019e043c60988b700c600b445888af02ba22bc60988b700c622c451c8b790096188472688a7162a1f82025cbe50b5216ac1e9804b0366253c0f78331123905761568ecc821f1b9c0168049126232e45f289af05ee22ac1ba810f0c4242b42d5868103a205740d68f650bce09c4209851b0a2a187c09b8019028906c644785cd101d057e360815f0d85043e458810f00c624c442c84d320f61f843f389bb0e0246b418a8fc4821f018c40083ff109a225c36180810fc619b43ae88a315162d8a081c5bb1179036621a85b50cdd018e45289310f5500b65fc80d9005a2b0416b895f17e5015e1548be8805b06c406c8b69005a012449880631482164c49a8a9307da2b3a016c0d916d222c401688591fa240747f98167105214ac417402d96d222940d882a517f203644588ad104e6124c5f48c610bde065469d83990752034401680470a0609c40878367061e0c242ef8311020616a409b83c10aa2169c1448057106a209c414852b0785015e2d383410d821e7402b4289910e21e458886a480af114c35287d51446015c3f987fd098a18a43924057964e015c1448a67093d114e44b8801144227321a0c7e30fc226ec35284cb110e0a2444b41b181b22fe45b482d715f9057e1a081b0819f3c9c06740d996d20bdc5fc80111162057c5f286e708a61a2434580d90a8e123442c8a3915aa353c1e983ed052e012c2c985971a760a4c4a78309021a049c138448d915e123443e40d980ee0364856448d8d2622dc60985a7147a305214bc29716a634ec2ca415f855216542c9818502fa12941d9801f07521c8c0af8dff01a2277a0afcb69055216540c2817d009222c442c848d02be179c3108ec52129129602481732151123642c80491162077c64e8f0f1cce057c18a848d1f86220c4508b990eb512364528315094a205c246862321291296127850921fa12925ffcdcf005205ca5fccb690ffd2fce154804917d316542c987a307660ea45e24b6997d22da4587cc9b0c0e1e8c2c98b0f0bd52fc64ab887c96d32da45f4c04321be010c5f3cc9b0c0e3c2c2c9817307660ea40148dcf17890dce61f837297cb09ac74b8fac925b121425984af00d223e44964bdf8732308c5814bcd809e0a021ddc48109c6264426d813307752f2e3ac8be0979304b40024bc784da07cc0f8891d0c5d2f162f385eb08b210725dfc27315a22b8c3ac8e0303e22a1420e82fd174d2eae6008652974f43c418340b3876a26dc0598cc0908b2114165806516e12d265a485aa970321147be43c3878633ca4d0cb2f13421fc25a4c4ed19620ed43ac81570b2d2806434889710f22cac44749f588b62cba26cc5a907be136436d813117011b8e50086dd165e1fc437189f516912e664dd8da297070f045d14b7f8bb2204a5bbc6e715312c763768b1c94df18cc2f346a194de1a824e0cb5300990cae1958c5f1a4d0a8e33f84ae80b70a7c02d82a291ef0ed427684050802))) (q (q (ReplayFast.packedGroup 6 0xde23a0cd630af102ce01d821311ee02cc008473b8eb212da0f5c1eb0eb11ce6014864116c901fe00e807e8e5f002c25942e9955e28d43ac406f85d21204271806e8e4f191c2f6408981120132272c6ff20010dce27283728e1b1fdc4468843010225aa384c5750056405c36c417b897212d45ab817b0eb102ce05988f68e0701ac1678f311c1d040e5b0810310311bfe3ac8481035e1c0a371c3dd187911a650189ef121a11a2357c2910eb11a4643585d99026176445541d7842a075a148c1a30521016e0c1898d05a22364255805a8cfb30ec3ac467980d20432337c13314d9190e27784b88c53121c75341f58c52120c0fa841b19ae3ccc0f4902f0436358a315caa1117518a64938a128c4b34146ff81e900e62b7218dc31b113509ee4588c130ee61f8c51185a7111a12fc03c871701be22ac13d802d168a15f45af427b85aa09ea30ec82708ee20a22dcc8b5042622e22d0c5a10fde171c3f445a184ba02042d0857d0cfa1e5c3b0878d055630140cb880a8b4321b440a4577912e162c41345679122227c3fd80810cd903664fd855501b2228228dc53b0e4e447a28cc7e3144630142dc87f8878715542958dd70b422aac67983c30f1a09a61ce82688a2b209c40788970ada20fa15ec94918e2205215cce03085e057204fc2bd013e0ae2284c5ed08ae10c227fc12b09b5136640785d71125132e40685d7110505ae7d6867f09de01ac0b544c79f5a241a260c477154d12ee1ec89f30c9e16bc4728b22895b19440d3439387b213a455f40b585a61a3c518808f17d62b0c46c89d103061abc13680b51fea3c7c1c98a810dcd129636b86d51df63032250c00f0acd125e16486908467294c11989be891b09ac0d48f7d05863aca21cc36d060e07a418480cd003e11e45d88b8911f2179435a86350dba123421c847c891b03347a1447d8b26234a23cc1f103d2035c0668411003d114e0128027174e167a1a8c5a9235e04843e5433f82be24c483d428b8f16428c2f3416982d219142d581a321ca0cfa0b4c4530c8a0b543d988ab21ca27e42d581a302d23a3c1d0805f116e16a45c58479177223fc78380dd0bde0e4c0b288af06a20a2a1c9c597071625a21a8c05f0c8a27e487285ab034605a42298e8f074222dc16a8b8b0f6622ac23c8bb911fe16a478380dd0bde1a5435187d50ea6210c1a8882b1d421a040b2839312d111e635e891100be22dc457847910fa19142d581a3032216a41e0847d0aa22e241a3836d00563adc6e385ed124e40b417a80411fce105454f86ff0f0111f620a83c288f3222c34a8a0088a719141d088af00be226c32289f9108619144fc85ab21ca068c0b4888d08ee439432289f90b56068c0b4888d0fee02042d483c103220e8402f842909821e343c9876109860aac73d83510cf220ac3db82d1116e0f1c43e44299a4222ba1d0c5a913ea268219fc6450b5616a402f8bf714963c1c2f381fd803a32720b4c6450b52017c37185d313e6239c6068c911712136435c8d43024e0ddc275885902d23ebc2a388b7115e1a5c12d90b7062a20ac1d0833f021a3a1c43e8b2703fa11cc3fa4373981a3e8a1a8d0e506a209b4493882b06e622c402f86451b8e226c2d485d3134200ac1e08391111a22bc1b680dd08ee2e242f78551162223c21b9c92704b60d441b9888d0ba60f7431085af03223a8a1b9c373085110de13990d4885310a444d8d1f054a0d5451387e30eba288c3bd90670d7a3a3c5d183c10b5e06448438043019110a668f8931095a3a3c13682730fee20ac263884286e712ec35e8551182624c42568e8f0e6e09b413987f71ffe20ac4218519115d0d062998c1e863702041aa877a85e30ce425b83b7075e34d44a3429b83060a6c5228fac85df00844cc428981a2007a0f0c2b903c20b0212fc2c3068508a624084f118de2b340948140844b0e9c25741f9969219141b941579936055c30e86070b263c2c5f3842d1fea2d5c88f41578c4a443a067c4450c0e326c10986dd03f22c3c3d181571206033c016843e83f3181c2c98c9b0086437c5c641578c0e326c58787a30bce240c32481f902ae3b544eb41f98c0e164c2d783ed13b905c62f38667035608bc12b416b874e12d20b4c68111ce0e4c1f084550f4e08a20aacb211d7d052e5d18892823701dc4fe40c981d22dda01cc41b19ae1d1a010c169004200e44f6831b04be0a1440f816b0f8e05344dd86971d2243fc3534039837a05544f689bb0d2e0c6c17886a6804326ec748869706361a9c2148751040605343b2825f069e43ec506814b01de1c343d480390f2e13fc010403984061f92010c75113763a44101869706361a9c214870d0e921bd4397876504be0bbc01c80c90042046c0fc41558d2e097c3a889bb06361a9c7488429086a1e5c10189ed050a125c3cf875113763a44101869706361a9c2148289166905364f6831b166205543b289bb063604d40b4869718c61a9c74884290a621c343a4822509fe1cec12f827f05c21e5c0a681bd0bae23320aac155092a26ec34b831b0d4e3a442148c6313da41da0aac437137605a474885f10d2e318c18d86a70eca1d440aa8889153a05c40778d19044a052c6ce874482e326ec74885f10d2e0c6c353842918c61d9412f86f50e1a10d4397873b0e921e5c0b8822500720d020aac75113760c6c3b289ed04be) (ReplayFast.packedGroup 6 0x3a3442182a9102609740c3895881bf018406f4187905613ac01787810d020f2c49381871fea0e2c82c827c8963114445880b5105629c43ea84d10ea62c9c1f6852b09f6348425888130ce614bc017878112ce40b41e5452f97be3ec2258d1f709623ec4421839915e63a82268c86b114e17342df881302d222a2266c17d166d0fb622883ed1161114627d8d21092a02d44158451091f1c3c3fb4451816a20ac295869f0d7a19543738ca5102615b46158842816b1954295847310d6348424a8b2b114e02d434843f597e2210a1f6c86b0fee2dfc02f889b08e6348424a8ec510d62cac45386550baa22b405a870f10550ef60808144849309241be439f8dce26ba1a8c93106a2012c40242698f1a288c4c787e3153e09a424d40d781ae0c221b8ca8d0f3a23b21a8c04905961a2c50b86e686971c8c21842b185621a02175c05f0c8a16ac2d483d707a610c411bc2370ddd0a0638c8656823b0da45b940258c761aac012811c84df1b8431d8689047225442688571099a2bb211cc6e1137d07e621785e4826b04d45328451121d04d602f87c70e16007421791e50bca41643258c0d005602444b7407784de38ea030c1351826018411c80770dc20a040fc8ec485b319145c482d90b5216ac5dc8f070bca1e9c2f68f4b1e1e3dac0d941f99156204c2e0869103f222a2140c1350472304c03b86e11156018440985510502170434888a903f219145c482d90b562de4755837103650a0609a889b00c2204c03b8c130dc222ac34a8551105619cc1a38b8904eb1704454423980c2204c09a807718261b8445581bf8b9a229a030c1bf0472229c13a8061105509d603b813518261b8444d888d1156154c2ab8239114e1a5413a87670faa29c46318a7510fa13f429785310f561c1442c87110696283213ac325037e08e44538b270ea60a04421827515910a0609a888d037e08e445382811ca904ae07e812a850306542c98399077a3b1454f887c84eb05940ca859484ab0c4418a828110b20da44fb8b5d139508e60df88a9026a01dc60986e123b9016e0c1898d1586165c02d83f9016906fe09a8169182506ae0298059120104d603b869f00be1b9c45881ab10b206fc4218239001a20ac09a875b144a3a2211cc05f04ea06fc0d58859116201247478239105604d43ad870c847309d403b869f00be1b9c0248e8f090606fc0d5855105a208e412a80131e66404c5f18e3321ee40cc827919284eb06ac42c81bf1086099402f88b100ee1a7c37388131286003402488a9211e1d6c4dd876509060d3c2a883f4837f017c45881ab10b201dc34f86e7037e09d44908e0a84eb017c4a1909f009106fe02f80770d3e1b9c0df8a17009106fe16580770d3e017c37381ab09063a3c7af8013073e2b2c42c805f11621544340900104d6123c20d882b018a2fdc3108c828357017c458869300ee1a7c3738931090607d42a887371f6a3a7400e860503d244dc49d857b0bd218940398527083220ac6958a7500560d1c3ea85030eba210c53f8cfd00f224f203bc55100ee28ac60981ab10b224c434484ed037d06ae03b85511456304c45882e1069e09d442181ab04ca1884319907d00921f8424189bb0eca0fd213ac5511456274c3d241ab80ee154451588b11826210c13a8813153220ac09a81ab0eb60124881870c84eb01dc2a88a2b10860c5445881ab11521e6c84782450eb609d433341ab85c226040d58191193a3a94537875b04eb17bc76c40778fb2216418a86970e12154444688ab00ee22c402f86d90daa2be444d83470c9a09d445484770aa6210c619826510262a646a08afb0fa901de3ec86bd18260bac03b85930b2a1a241f6868a85d71f6435e8c130e12223442c869f1dc6188463d85ab0fca1b4c6ba87cf0ec61f543ae834f062a0d443f782eb126a32240d784c285d71af46098551191e0baa3f7cab31d9e327458c42eb8d2e2c5c17547e588263d92369c06312f20d44532801d08261b4a031c07700c51f6638485510fca017c49888b109061a242788e9d1276149c3ec87d50eba2b4451c870c8fcb15443f247098aa217bc45585f1114e1a2c34485950b261c241f6c7ef00be018c78580491fea00b41f68b6a8fdf154460986d51e16192c0b947098e121f963f28c128e1324c4241857b0d01195e36c86d506da190438441bf83ea120c39b8e9d1f6a18140f491370af617a40df8ee90cad1f9636c86d506da192c38447cb84a60b5426143e39e0e3b041f141e58a862d5c29d892f1e8a0792167c54316ae14ec0f3815c83b7119c2024067801e0b3c033890483b3076410881da864f0c9c7358bb4846718ec1198f6c8c1f09cc0218b1f0f6e183c0d781f11cd10de6385837916791f1e24084e30e162f6c2a640b59586004c05a806180c227423d5c16908e216542c9817717951ea649387b682c3138c24083250d4e23c429385ef095e2cf46548e9b076e2f140b090b68f033aa42758e55002a08a403a40a99b2602a41fb47518f463b7a38cc3690e323d9c099812f18911d2651589cf0daa09d436c447f8bfe179422686648053206c4934025805200942ba431793e62bd44be863d062d0de623f896484eb0de43258f94813f09d404f4747876a34dc65844519296259208ec6e112a204742288f6c832f065c4ac8d69068e2514458474584da07c43db4379a0aa)) (q (ReplayFast.packedGroup 6 0x2aba115c3b50eb205f42cb42078bd6179c82a84591d5d07fe3ac84af09660ec438341f78eb21cba0eac1f51b6a249c039830f1a8a44ba0e7c33b05e212ac2cc41c380221eb427683b50e8e100416b848107a23eba0dcc685119506de1b6836b00561904300891508ae17a417a86b4833b204402f881e82271f2438087c111f60d4c089837e832f193460641878dba3152090c1291a7e050c00d8101020a13c473a411580d234ea075c847092e239a074c3b7075e0ed4240805f08e21a041f181d481cb07dc38240df83e22e1417e815c8193237481640bd95c6400205ac35507ed02a675b8120811f0a2c2f286f703b901d60db81b9047a08fc5b9405b880e380a02bcb8503e22f2418640559f0e3032028c05500a21b6a02ac64f0ca23dbc7ca802b16da23944738dbf12fe137a028cf9500972a541ef88e71f36137a024c6450d022e2454a88e68063039426a86a0805b00c407580c6802f125403a804900a2005c415804b116200b43c285f307da014403a8049092a012c016869f1fa9012e00b882b00ea348424a805f1136012c3c2848e8097005c03a80510096014e02f8056809701d402a805f1136005c41580751a42125475485f30759005e03a8017009601540298813009209d4455405380a2012402d404b80ea012424a869f16ee012a00bc0490d3e0bdc24a807500a20b1c560819300c226cc52a80490b0e22ac1f48d2100be226c76282551b461f543eb87cf0fb62c9c3ba8701153e02f42808505070a1084027803101d60e947f590190eee1de40b288130e52005c12785f71c6e081c1c0811505ca031a028c049219e012445588a70be201d4690849500a23b140298a5509e61fdc047882b13ca29e2047c0491156229c2f8849500a23b1403a805309ce2954279808f1086348434f826b058e28d435187d5164e02f402787bb108a0322047c7f700c234846d486fb0f19014e028889b08e6125476280491156229c03a869f00a6018404785cd1026263472a88430ffe255a047c8a7009222ac03a808f108a0672047c07500ab05a41754053809201d434f8fa9073d014602480750d3e017c1cf80490d3e017c4588495126222ac45385f100ea22340308351158e210c3f187e1144626ec6d48d4119721fda024c075092a014402987570091014e03a805109ce014c72a881315820b1c41582cd0be61fdc7b08689092a226c762847314e21f545938753093e21c41cc816502da10144ff88a680a701d40288ac100a620ac168881309ce2cb424a80e9115201542dd88a680ab210c02a826510b2125403a805109ce2cb4029882b01d22b0416882a9099a165202ac49500ea01442738b2d00a620ac0748049113611cc7628ac105a2204c45488b110860d5469089590eb626ec3cb91231df215f42f788a716122cda029c07500a2139c59688b110860d54690827f0b1609741fb85f30f0a152c7924051811e22c4370849500a60124762889b00c2223403a8d21069a1a2c3fb8051058e0a0441591470ad501463fb888d092a012444d81931086255c0408da90e3a2f043c687931e4a263c3ca87611b4a02f454f85010a0a0aac1a9805100aa0e141338c2d018d023e24a805300923b1403a808f1d522e2c3c2884305a6204c2b6882a811f014c454808f111a12540248ec51136064c0308d210fee3b6c3878859105609b405482c7016a0f0c6db8bd7114e0d1c2ff895b1b36399a05ac7e30fc2288c1e385a319e502a618d8842811f014c24a804900ea023c3fb84951d8a226c030888d1a421c3c30c8dd70cda20ac18887e301022c9c4218bcd0179023e030869f1d522e2c3c288431c9a0b4c4098d931055014e24a808f1d8a064c030807500a622c43708689191202a41f88233108a2f041fa40a98c7616a2029c08f113612540c98061111a195469086bd01d220ac3878052811f1254030805f126222c4074885908a220aa03acd21092a023c41580750fee17cc05488b101be24c405a414d882a127206fc495075a226a054c49500be070a03ac08f029a22ac4158495030e1b8403a81cf0152329461588a901be204c421879304ba1d840cb41cf811e053445581870dc23294453822b102501d6370826f09d6355c03a824710b2094c156875a830f029424a88b1096213ac0c388431caa01d20c3c08f005e20ac690835504ba27241fb896d168e07fc2c688a9114e02a6047814d115620ac6908187014a073c45884b10f0247dc421881306aa02a2258c08f029a20ac24a888d00c2064c029893110b21146156913e80a70c94690849511363b141d68d8f16261864029835906aa0d5c3c68ca10e4a36f20e7c6e104de282a0c3c08f029a22ac24a818704de13d459641878fee20ac6908495030e24c40e1c70f1135061e458882b0fee02d65948858811f21ac0c380b5011e016c2ec40b5830e1254024889b016a11440e781c288a3114400990130385114624a80491d8a226c0528a1d01be00cc3c64187985e12540c3805f113602d445586e10f6609bc34482d309e9061e24a88a70d3e22c407480c9115602d42f8889b12622c7442c80611db9053643584dd1056195424a869f030e12c444d805f126222c437388590d1605343b78ced10260b5416585f307db162c421418790560c9424a80491152226c22883ed14e222c43ea87530eba288c06f84eb0f02) (q (ReplayFast.packedGroup 6 0x164c3f1875d1d3a1204023870d210e3a3c0c8812a8547022c31789330bde0c4474e848103e200241128057068e0d1415189230c96142451582d99b3206543d582d8854722bc03090af116105060f880c10571022e02b80470f522b8c17f808b06ee063c2f68391082e2644491857881171ea457182ff05e61d64112805711360d1c1518a37013a304c45886990d8a1f843ca814106a6149c35685eb080e022c2804353813a22c402386990d8a1f8c3ae8f430cf21c320a0c127028213c40a142a38f522b8c17f822500ae226c02388af0d2a0a8c2f685eb0c42063c2f7836d1162103c0af42a3915e1ea45718759044a015c44d8347008e210c1c68417124622c41a982a3096a149c027840711361a541b288270c3a15544398db686cb1a5467e4353808e22c4457869509e2018436282e98fc609de3ae870c8467138c211422580ae226c02188af0d2a09b45718347008e28e43ac84810e8a18bc1888dff06622f1c310818f004e0db445886c30fc226ec10382b91c060ab4216842b114e2e742f888ab001a0f9c61784ed07f9081e3c388ae831f243c6cb4057890607d402f80471b2e0e6c2418f33226e40b2023c0472056015a04ec6dd146d015e02382e9013a015c1b4804704e607945c281f112e1027602b836904e60d4c04e811d170a2bbc0f8890f01fa3f044e580df868a037a04ec2e9008d022e23b888c80af09cc02387b700ae22bc1098047001202740c781f104ee022c502418f822a139204ec04700ae22bc04e8f5f06d5027604e804704e6015c45781e5008604ae0d38eb51e82063a04ec057035e068404e8103915e084c0818b450b71027602b88af035e084c023827308e21edc0f8820680af015c04e90cf0d3e011c0958bbf0256011c458889b0d3217bc0da87cf1312394c0238273116201845eb87b68257011c163812b0c0637fc39e412b808e1d1454290f10256272a04ec0570d3e011c1398471177e1edc04e823280af011c1398057022a0892174c75915a1015e023827300ae1f7c4c0405780ae1a7c02382c712421b9c61c89b505d108ce023827308e21d143db820702c5022e119865280af1a7c0238273163e1a046cc8759068a015a023c39f0426011c04582bb942a22aa119c36504650ade32283a081630f044e3888c812b2ecc3da408b8086011c4988b0e808f0b2c75d839f0426010c03d8047015a2b048fb801301163d0c35d80190dee397a045c3351ba2397a023c39f0d3e24c4139808b016202543408ad509222df40234095873e022c3c280b11b8a01e403d893106a6395402182131d760b2c44d827305760d1c73f8ba90612096472f892f12660fe41fd82b71dee00ac2088094857722c43bd888c81630e7c03d843704260b2c13982bb115202c446842b78d760cd44978dd11cbe118c20683f91ded02c634f80b081170e7c03d843706a624c46098e551162010c1098ebb059609cc27a808b074902c62488e510b25022e34f827301623ddc0d082b71752096472f849101150e9644d869905960aec1a3861b1fad0e7e4578385802e21f21c0c4af141e12da1b5cc2f086e183a1a9c6dd030907fe5ab81fe86a32e6c2f585e70b3e11645d3432386460a12178c4b705e20edc2c8911e869b17fc4fe831d8bca3ba4332428191de098c140431b80d63f9a0acca370d5a056217bc6bb02b305642f341b78c6a1b7c0db86d685d7239c0f88a8483cb15140f242e58c0e0b3c0be911f076e31da16fcb8515de04bc07e800485a70ccc1358a3911ce06bc0f88a57174d0b3674088e6847f08fc8bf42ad9bfe0edc2cc817d05321cea155cb730f6d0aa648d8726851309cc112c6ff0d0107fe3ac822503fd04ae1398ba702560c3a0a8c32507ee09740a8428188f61e5a133ce57178909560f781e908f200ac20684170511091e2fc8908847f1bd439a41f78eb2270c0fb423d8e220c72033c4ef00ce1c0a11dc73f0e2908ce139823b047e140c183812b058108ae29987830d0a109c6aa41c79186017c44f41b98d0a1f0434989db11d6242a0d3c2791e9905ee44a8879104e435c42a415b907a20843f58cd11071046e4ba83d911ce137a08ac17b038e27f40ad8d3b0c0e0ed446c8115196213bc27688310bde069c08d417b93fa17fc08a83b5154a17740bd411b823622947a4859b0c5206e481684d2834f27f42ff81150236056c7a486451496069c0bd902d17ed071e0ad811500ca1a020bdc15b076a165c1e9817b038e16b20dcc5270a7a304c52c81b90d461f543e7875d13121b14528415b822a056c5f2868082f704541da89fd10462a94226847482b70ed42cb8c6102b61a0408ac3b51e32165c4fe84870456120c4d687a30b56188408a823302f612e421e854d0c8a08f2119c233090e0ed478c8597045626b42d585af13fa181c276862107820bac240848308de229467d88b10d821f8c51186fd097a30c211ec67f0bde149c06080ff19f6250c186886515a6218a119c487076a3c642cb822b135a16ac319867f0466121c115823d0022091c27682de848f0ed4674423d8cfe045424383b51e32165c11589ad0b5618845b387a313fa13bc0bd84b90a4e03043228ba71fa233ec458908b0c3104562518487076a3c642cb822b135a16ac5b389fd047a101408a8010847b29a432d846a84672ab41da8f190b2e06a40d789ad0eb2) (ReplayFast.packedGroup 6 0x1a5400d806115c6022c31084a70a9a104401483c108ba0f9432288b10d821f8c51180839746223203fce9d00ae022c8168091113600f4571826d04b60e0c00d80471086013c73884f100fe22bc03080850d2a02ec0f485e3003e107c1d58029095e164c29380830c6a19144558cfd1a2d020e1e086211162210c23b88af0d2a39343f187e115a6186451187170f2a08147f084c50a0a160404180ed120102ee18585eb12e20e3425740918256240a042c01b111901fe51b892d00e31ac45ab81e9061500f602b808b205a3a7400d8047007a041c084806902020c2c0ea86bb03a207bc2f1807f074e0ebc03888af00c2226c34a8621108622c42b981371f6a00ac32386c10ace27ec28c808480ff015c045902d15c6006c0148bdb08ba13b41f2802b0c8a074a01ec057011640b401e838d0bc6376c25b403d8032015c045902d15c609b474e801b008e210c2f5905902560be444d803d09da13c4009807f013a037448786350c9622bc1f2869500c230f440d878b094e043409486d91156096434381dd017501fe00d804700ae022c816803d09e2074474e85eb02562b8c17c905904da18844588573182601fc35d82e91c9901fe2538105005204dc4b1403d9d3a015c045902d0bd604ac82c801900362f6c25980c9074e149c5ab8105007a01c42b981371f6a00ac32390ce807b2b8c136889b0036022c0238079014200f4038c0dd185d00f6310868f116222bc34a82d50cda145200dc08b008e1204038803d205a12042718bdb00360e9c1d7838d07160eec82c84db09ae030c13e809108be15e201ec481205a1204038803d003e08cc57183ab082209b401485931ce20f441ee91f70f4100f603884811d3a138c02b81e900fe12bc59e803d0157249c1c6902e80ff015c24084e300e201fc19a81e9003a02ac695892712061532055c0570902138c038807f05f62b8c816407f83d20c1c1858927205e240c1c884fe80e3120474e84e30116015c023884300e2177c2ee89130f6e28e4816830b011e007c47c8bad1a7622bc055852700fe00a425a83d107ba013c5148135116236543498cfc80ff138c240838b09ae143c03f40ab89c612042578b3d071628a426d84d70156065c346408f8032376c3de408b80ae011c5b98759011607a40f7812d124e023c27180d900e2007c5ed83a7075e0e2c26d84d7077604cc8fb82190f4101c621e807081b31794474841117b6007a047c08b025a0c1417c892704da015c5b9812b03de07a43ac8047011e1794474859308220e4420b828b003e00ac5ed84ed09e2074417b88af00c203642b98137020a040425b40d9913622bc34a8013008e210c36b86e10d0e096445581dd0b5202ee0d8882b08ee1684454408f811604b4182892700ae2dcc09581ef0eb2011c06c802b011e0e2c05d87f102b223e42b984b7032a04040e88136817704b4493808f0716022c0f780d900560c14136805716e604ac0f48759008e02ec25b84af09da13c41f281d11ce20ef409b801b0ae608e40b481550c3d02ee0968927011e0e2c04581ef01b200ac182826d00ae2dcc09581e90eb2011c21e8225003e13b4278810507ca074409b8573047205a40aa91e4811f022c0f780d9005617842f7812d060a0be4493826d00ae2dcc09581e90eb2011c61e881b074e0eac00f808f115e29940908527094e041403080bb03a21a2409b86e10ae502ee4218e8f002a02ec09986db1d2622c2090c121027e19e2090c89b03a2048434484b30dc204040e9c573026d048634a84ab021a048436d88b1036a09dc3ea408f825a249c04585e1187a07a440d83ab003e0e9c0f780d900560c14136805716e604ac3ac80470d3e084c3f88a3702b215cc0ca81d1002604dc08084b30d0e023c75f8102832b13c449640d981b217bc0968927011607a402b8b730eb2011c42181950716116c25b86db0a4e2d5c45888af00c23a4a0cac08b0bc204b4493826d00ae2dcc0958047187a206c1d383ab032a1a7c53281d30dc21b5a0e9c8b111361a542f7857308c206d433087d50d121d74278870c832b22bc10987f10ae63fda06cc08b0bc204b4493826d00ae2dcc09581ef03d21d6402380d90d3e084c3f88a3702b2181c47c860d04b215cc1458069032a206c23083a708d906561e7838b07b6004c25791710d0e074c08140d9811617842f7812d124e09b402b8b7302561d640238843115e0a8c3e68bf500521b6c1ed88b1032a036446d8d94854722bc02785ef1136210c155845b05461b6c2bb88988557206c25586890dc219842b9846085471a541e0845b0db622c45d18b9f036908962578bdd087a07e2096c057055504ae0f781e903ea1cdc799802b08ae351455883051c85022e02b8b73011604ac613892682572b8c039830e8117015c5b9808b025600f6571803d061d04ae095808b00ae2dcc3ac826d124e17b41c684af09e239c45148b428257015c6ed812d0bce23e42a6408b8256022c096c43d085e17a2045c0570256376c045412b80ae2dcc3ac84b3096e13b45f091048117015c5b98759003e40b448c876b0f9a153425b405780ae0c043db805706063a74241830115c62f2400d8bc5025a011c0c784310a121c8c515809d05b1015e1a38057113608940458e9d03e218bc2408141054605747018e81150a10b4310892305fa22c434c8c130d96))))) (q (q (q (ReplayFast.packedGroup 6 0x30a4124403d866e006c01388e7007900be00d802711ce001c02180051262226c02388430a4e1aec0c28311066e24bc36e841f11621a641aa802f0d8600f6310868105f22462017c3550fc61f9c3a9875d0e0221f4415896b14e614b412e8321047e0dfa013c0070086084c00289311136011c421802f004e149c35d818506221b74458869906aa289c45587e70e0200f41be824f102500f6458889b0d32210c51387e70e021f8c3ae875306aa20ac386908715920b540c881651d860df2013c02f000a010c013807b030a1b7445889310b4e226c023884305c201144154027800e00144988027007a1b744548c5901b900f601e802f000a24c42d3889b008e210c17088b1008b1a6412e8a27008a231455e87e30fc2054c3a987950a0a140401a81190712000c396802d0646031a01ec0431055009e01780051262010c0238027105500be00289310aa2304c014cb2f0dba0d82013c2131086097401486dd004d00a62ce889b116200f434c85830fc21dca013c59d0d3e31540814007800a001c0c2807b0d3e181c1098043003624cc47c804701fe016c4988027012a1a04473830d0bbe00a450d8102805324c402383471156226c42188b118261a6439186c500ae1f8401485a908162d1412e8b5f0b0600f2014c5ab07cd009e47c8007030a03fc30389330426011c33f802f0bbe0c2c12090f300e201fc013845f08ba00a203fc5df0bba249c00289310ca61d040414071800a24c444d802f11f2001c0c280ff1266177c18590f311620d1c2ee89270706096c293801b0c0e010c02388430b4e304c0388bf101620212038c9310426011c01e402f924e0e0c12d8007000a084c4988047005e01c401e86d7165e0bfc756892280e300bc4938047003624cc0028007030a01ec47c80ff00b6010c10989310b660e442f682ff0fe2015a017c927008e006c4998005000e061403d88f901fe016c5ba8f85005d016e11b8f9d061500be10980050c0e24c4023825b00b5001e00d8607000a00bc4938071005e249c1c1825b000a24c436e80470c0e24cc10985dd0bbe01fc3a0800700b6020e33f83dd03360efc40d4007808e0014498821300861b740178927070601fc2ef85dd0c42096c44d88b10d321ab400d893311f2181c01e833f0c921f8c0158a23019a0c2c093810d000e02141e08082810b206c1df87851a9d01fe12d867f004e117c22e8647005200f2017c6dd1266011c01785df0c7d00be00d893311f21a0447386dd0086084c0028931008e00bc391805701a20c22017c6ad11f2181c499801b000a00bc0f7802b019a01c4493902d061201041b740718dba010c1098931008e015c473868104b6174c02dc89b11621a644218c7b10fa229c454847306aa15f46664057870622c444d884300ae3bac01e4057908616a41e0888d06aa271a01ecc130b4e226c458869910861dcc3f1875d144622a44468d69097e327c390402f800a24c444d86dd11621a6402388430d5a23e44998043042610c43a085ed080e0e541c88681005e0c2c0628ff90b4e304c28587950fc2289a017c25b1262226c4588699008e0c04017812714ba043400385a904f500be12d889b11621a644f885b3005209ec0a18007021900a626b84df09d629b200dc0051262011c00481f1003624cc47c8b850c5e03fc06681850dba063c1a5401b800a24c474e849303e209e402182131136011c421815d0572380c7408a850d6605cc21586210dba22c434c882b005e09741aa84e70a962aec5d58f2516aa2b02002c04700ae022c310801b005211bc241889b0eb22e1457780fd018a001404e88f9116233ec701869902be101c66c87e0800b015c0148759090600f400d88af00c200a4241889b0d2a015c3ac8aef170a031418882df08de022c31080050db222c472687e113761e54103805b0a15001602b80290eb22e146ff848315de050407e808b008e00145d68d3b08761b9c322807109720a640d3898d00e901c63ac84ed094610cc527400580ae00a43ac8b85065e006c45780610906226c34a8aef01fa001401380c50282121433f846f008e380c15684070a161e64511807109da13c4251868707c210cc14f8e650b5e02dc446407180ae00a43ac8aef0906380c5c280fd000a009c0b9814109720a54347403d95de2e1407e80de805340b4014805715c60c1401e85eb071a01c46ed852880e300a45718305007a17ac1c68411080e3a74048826d018a0e0444d801b01161884293854d013a22c460986990a0e1e44360403d80ae00a45718305007a376c47c843d0bde006c0458621115e149c030854d15a61b3a01ecae304da00a401e84b7095e03ec507403d8bde2b8c1368e9d07560e9c1d790a3007a23e45d6801f042a01c4344808b0dce1914617407195c609b445780291d3a006c045862100ae13c4030807100fe07d459c893a80ff22bc44d80e10d2a04bc0da86d91dc901c6009868703ba293a01ec08b0bba00a4182826d0036188402b80471a62023c066889b09e2243c4588c130d320ba436040299d3a022c02b8047205a2b8c13680290bbe1774185821b018224cc01e83ab075e007c30f818d020e255431c86590cba12cc0dd868b07e6378201ec4b7095e041c507402980ae40b45718e9d007a01fc04284b5096e00a40388a36810b0eac055801e805313b4048889b115e) (ReplayFast.packedGroup 6 0xfc00d8a14807f006c4098057115200fc02b88a9006222c401d888d004e001442c8213115e005c030887d00c7333c3d687e30f1e21aa02bc0310036001442c8057115607044a140578d1600c400d8655019e1b9a01dc01b00762b044db887d002e10fc457403b8036204c453803b0b7622a201dc8a7000a216401888b1069e006c4098057228e20ac189816d1ec6093c45582130075015e00d8039014a070438f8690806300c400d87b30f5a1a42022cc4112ee2c0a018c87d002e01c2013c0271152006c4098031007f17044554031842622bc00b887d004e22a400d88130f5a171c43540278036001442c802703821ecc4a14027803611bc01c80a5000a21640188843004e06442d585af0c421914458894316023ebc3f183dd130d00c600d868b0d1e00c445786e7002e017c44d887d08ee138c446403188de001442c82b7155e250a013c8ab0036204c0028859169a1d743b88d51115e033c50a401b8072006c0528045007e22c401389b710fa005c4578ac100ae00c4421800510b20994126801304260d3c34d90e51eee06446b48abb0eb618844f685d31f5e122a02bc87d002e22bc10990ce807f009c0318027003600ee4578017136e21f2013c045003600e4052800505a2009c457803b10fa122c2f98755132600fc35e805f11362574239814c807f00e405282d1000a006c01388af0076122c3a78213115620ac16588430f1222c2013c2cb0036001400b887d09c6009c596803f1161009e002885905a220ac010876f0eb60b2c4218045114e00e445585f114fa009c6c14045803600e40028859015a22bc34b8017062a21f424084e31caa263442183cb228e20ac010875b0ede26ac53e88b100be05843ea8753050a009e0538a88803700e4052800510b2011400d8213115e005c030887d004e1a2c3d680570dc2004c1f788b11056333c02dc0210fc1009e00d8213115e0114446800510b20b2c16880270f95015e453801b042622bc00b887d00c2001442c83150d2e223402288a90d161eb4370886b11620f141a790af199e3b6c4e385f90bf61f8c3f0879f14461d940778fbd14ed006e4468045115222ac00d82cb00ae017c44d847700b601c645780638dba1a2a02dc2cb111a001442c801700c221f47af886b14ee1e344dd8021235a20ac1a188a680af006c1658afd008a001400d868300ae226c04380631ebe30ba02bc045000a2164458869b069e3f5c3f1875300360b2c45588a9111a00e405285fd10d63d7c703848b0b6a229c14d81831775006e022888d0072029400288590796130c3ae87e3003622c434d8fd6803700e40528005111a130c3af874d1086011402f889b003622bc023c00510b2017c44d869d0072210c13283cb1152223436e8c55114e15f4592404582d2223401c80a5000a21644588045115e018466787e30fc21d7401084c3105624845bb4045911a22c40028859069e00e40528045134628bc1ba84c303a21d743f18db71602333c44d8621170e15442d583d30346413c49a81370a3e04140a24045a1ca084c44688b100720294002885900260a4402384c30eba1f8c0228b00808f0b2c0d24045800a18845c380a917ed00e600288590fee011c022878500ae22340388ca50dba22c41a780390fc636dc5808ccf113618845c385510d9a02a46784039808e1fdc022878500e23a3c02d8415114e015c4468ca50dba22c40028859069e064c43e8b270eba288c54f849d21ca149c07a807b0d9a276434080391f5a31040c890868073001401c407b9162001442c834f1136304c4e38cb50782237c2d788430322254c7448d5d0885016e02387f7008a00143c2805a80e3011c3fb80450f0a0014617805b9d1e3e6202bc04523ee1fda022c04700ae1b740028045041e22a202bc057000a403a02bc04704261fdc65c8690805f00bc67640478fee22bc00b887d09e2015c023876f00b601c4723884280e3204c00b887d09e2001442c8d5111562cb44a1405b99720afc05140578fee22bc00b8e8f10f9011e3fb801710fa13c400288590042480c41540458fee167400286dd008a1d6c65287b104a5011636e89ed194a1b7402f800510b2204c62a8a31114e1ee44154043800a216402f889b0d3a2234454881310d620ac23b8c21114e010c2a88061115e1b743a44043878a017c44d8477000a216425e878d0042061c4574015802a010c11480448087010c1cf404589c60734074862680871b7459d4029842622bc1c2800510b2138c59689b712860b1c0148842805f188c6264029800a216445882a50052028c4a14029800a216434d82650902138c1ad89ab13760a941bc8527042622bc0029122804f20ac010875a80370184574888c800f07bc6e48a4b20c1001600388af002e001443e4007800a24c444d802700ae22c434c8047005e006c4738007042600a403886bb00f6016c3f1902d11c224c410980430eba22c4023884305c2102c44d80451d1211cc8698b9280e3009c00d88e7000e40b4497841115ca1a0202dc8e70ee61b046e48621205a06cc7c240578dba00f65ba90f3032e1b62014c551007a00a4458403d8036009c47380070426001402388ab007a1aec03d88130b8222a4470902c807b011c42180051262226c1aa8043105609742ad8559042622ac43e8699062224bc20f803d0d861f8c3f387530e02)) (q (ReplayFast.packedGroup 6 0x3c3c88f81f300321522094c3d9152609c2093c0d9020902e62aa80b8801b138400641218c6e11fa012ce81004902be19d80ae8233006481340e389f6038a086c4fb0839042e27d85728213148c44d41058a3a226a081c51f113501ce039889a820324dc44d40ff8a1a226a07dc539113503e629e889a81eb150444d40ef8a26226a06ac0d51135036e06d889a81db144444d40e98a76226a070c53f1135037e2b4889a81b3106444d40d78aca226a067c41b11350336209889a819724d444d40c98912226a063c4831135030e34f84290d4d02ee34c8408817311dc13440b78d2a06d2059c69906e102c6338832a801b05ac0064005a292001200ec93f003902be19c82f08093015402440ad9f12032a055c699151902a624086ae814f09cc5d340a389c22a8a04ec63d157102661618768812b150c171409184f20792047c4d9005d0236305814e8117001c4584029815e00a2043cefd002902164928014807f3cf401f408391aa00a203dc00f00f50206290889a80ff149444d407b8352019453581d91b5e2dc2038c69b0d890016002817a80df001482d4063800a11f2030c00501f1017e002900880af00147f84053800a2b12028c00505b9011e00286e8808b001416d4043800a212a020c0050dc900fe00288ca806700143754031800a13e2017c005112900a60028884804f0014419401d800a22fa003c02f000e00ec00a40078c6a017c00e80270d72001a013c03f000a00cc00e8dc90c6a3a0406e803100be292473c85a90cc60f4c49181731e0e249c01386db14760bf42158029163604a40e581c903e6076c27b805d172900fe0198635041a037200ec03301ba18d42f3805f1302327400e8f07148d00ce01985ef00620f2400a4033805e18d402f801500661ae4003803a8067005401780330077229c01cc5b7115100ce00a863500be226c2d483c10066248c36d8551134e2e8444640338c6a017c52589610b520f0400a8bad0bde00c4214889b1b8e249c06888af166622dc44687590b36013403c84c0800f001c51f802a8063180454886df143200c40db86350216417419e40318c021b7c31a86b51bea07e469a402f807200c405281b7005e07bc31a85ff1d0200542f2805f1136195401d836d0056105c8168759116e1a143e188af006621f201dcc670c6a17fc2f2805f02e6115c7ba4031800a18d42ff80391d021dac018803b13fa1d6427c80d9205900ee31a85ff0bca00e40db802f1d0209540f7805f0a8e00ec36d836d05ea0bfc01581430d02105c2068041021a099a01dc05f0c6a17fc2f28457007500e631a85ff0bca017c01785ff0b2a2ffc63340318c6a17fc2f2802f094a00fc01c8ee9006208d433440318c6a17fc01785e50062017c60686db008605cc8d240438c6a1b6c2ff802f0bca00c401c84551fde26c47fa91a480631ae474081ef0056239c6068030807f17fc31a84a50dbe1794017805f007e1b6c395804306d20db4740830305ea0bfc015814311ce3a6c20b8455081a137c2a382671e360432021c635007e1b6c39585ff005e373c2ca403f8bfe18d42f2805f0ade00ee0b98c668073017c01c842b089a2c1a01cc4e90cd208bc1048257001e100c20283d502e500c620b8455011a137a017c5ff205100a68558668804f249c06b40258bce09542f2401b800a1bac36b4017800a1bac5544015800a22b2008c05f113500367d68b7b07a219bc3a54005800a216401c80a50036204c013800d115600544468011058e210c261875d0ee2354445780170dba083c0234017804e00441638843001a22ac00288590036204c01c80a5002a2234261875d0ee2354445787e30ebe1d3404083cb11621a6c5b788f51fae304c3108f0d0de61a1c28d8b8703262a0a008c01b000a21644a1800510b220ac1898027003600e405282d7002a00344558813002206fc012801711ee011437f82b0802f017c002914710fa34bc1cc8016804b006c4098039001a22ac00a81bf004e029416b80530085005e10e8c60802b001442c80171056006c409800d11560094454802f1162009c01c80a505ae00542e68053114d009600d8039014a005c4158813001a22ac0028859004a22c467687710ede1d4c01087b9091622bc45380b305190096013801b0072029400b82d700aa014200bc01b1026003445582750072029400d801100de0094458800510fa005c52688ae804b009c163801b001a22ac421800510b2099434d80250796152c348402591523c94264400d804e00e400d8813014a001442c8213115e1a5c00b831510fa009401888b1069e0034454802912860b1c42181c31e4a09943cd8585114e2aec125837f017218b409c85f90275003600288590036084c457801710fa009401888b1069e009c01c80a5001a20ac16b80210fc200ec364855114be264404c896e8077084c457801710fa120431085d320010036109800d115d00c67ae826f0051009610988af004e00e40528005111a018401887e30076017c44d802508ee0b1c1594025842622bc00b887d00c200c43f1803b1eba009c00d8039014a0b5c01280428077001422388588063223410988af000a216401380390036204c05287530eba130c163882b0f7225cc4c288a6804f006c0028859004e00c4458803b111a00fc4558213115e250c00b8061001a21f403188a8807f) (q (ReplayFast.packedGroup 6 0x213c34287c313da21940ab8c9b0cd620da04ac8c30b7a2322032c1a900ca2ab2048c699131223ec4f08857015608ec744408784da0ccc1698a390ac6239c0f8863e80df11cc63c40698d36235a031c8f902a900d61668ad08017032c09f4001802a002c0008063076a045401a851715ee18445ab82171965018e005800711561754435400b8002018c30889fd010e00040318c4702ca01a400586d110b1002e0008611026a311c686811500160a2449789270d762d5c0488bbd0422082c4a0875108a62d6c3918aec80d3002c41540638002011c5314001802a229c0008023800e00662e488aa800322c400c81a507d2002c0118015018e1a6467d87590cfe27a4000868512861f044c48a1f0d8a2fb460d834703423702011c015034a00640118063182e2162031c55115ea00ea011c0190d0a1f044c480af1a3e002c34287c300321f044c4876501d2008c02986c4806f033c0bd402390b21a6c2a8882b10b2040c1a79144803322c400c8cfb05c206941f480150003031c34c8759028e11bc4f486850f861f043ca8989143e276c3ce86c50d82157c5d18c1b11da1c5400086f10e8600dc1e685a30f2d00664588015034a006404a892f09c228dc0238601030a07a42548fb50cbe114c0518926803302ec00581a502161a143e08989004628dc050804700d2006430086bb125e0cdc1d88467028a01bc25b400180020e1c60e402380161a143e0898903361a640df822d0d7e287c3e18063217e1c6c23b8ba3023e346c4ed80230f5e28dc02386550c6215f4140406989de04ac259892f00d2061a05dc0e9146e011c30086bb012e24ba057c053033502860748997037e18840ac4097819a0424039c07301b63ed203dc2c900f501f62ea887680df1aec19b892f145212ac68385031dee10340158367026d018e1dc889c806b181c03140198d32006425980970eb215545eb40199452006408383351d2a07fa00ccf430c5e00640ff403190ee1754464400b801634d42a1818f0062048c0da800b1a6a150c00a803113720ccc34287c11312218402380350362014e83a88b0806b18342a180c7019a0414084812f1f6a1792018c00b006a00c430b8d350a86063c02982bb1702433a029c00b00a600c603e800b1a6a00c404a841f066601bc00a407d801634d401883b10a860ccc063812d096d00c601a8a33001634d420f8333002a00c4050806f8d0a1f0450f89890f861e540d9807d116206fc1a7806f08922e8c42a40a18a86031c09684b280fb1fcc3f68b8f100501be1ac8357069e23b442a877f1b7a01f405d4035801634d42a1818f002a00d430b892880a7185c029403590c2011c32a800b06660c4400a806f1162134c34286990f861f043e48765131223ec3808bed13c2062c42188590ab60884621826503f638a401a8583033101be4308047001634d419985430622005406380cd020a042409780c5031a077c17340539a6a150c0c78060801b200c427886515162262005c00b00d602bc0d1816b0636003430b82ba801b002c0d1816b063601ac05782a11d0a218400a800d0d5a011c5378f3e801b068c005816b00d60c6c05786bb0c020aea005c175001607ac05e400b82ea218435682cf0a8a051419c854316ae03a40d1800b02fe01bc7d6800d01c6014c050861703da17941c885a9219d002e0ba8b57034600540058189032e003474d4197934a23ec267418984da10e448784a8801705d443086ad059e002c19c81a3002a011c0298317007505d600a86bb1e862e94306806d038205d413582a1053a2b8c1618e85031200ec0088645032d070e08685ec82eb3d0c03681a302ea12dc1d38fae83831aec300804710c105d633f81750eb106fe6eb888c837716dc45d41878d6e061c35d41b78f861f043ca8989111a11dc34c819b0aaa0d1c33a8504836b185c03041b38f8226240d8c19b1161068e0d18339034b05e400a405381d2042c5ab854510c2011c0d281450672014c050837501c604da0d2cfb517f6246420b81e3005505e643585cf114d01be150817900de0a820bfc26d1ffa01be0bf806e83472e9435d860100c1066e6db888c824701ac09141978bda246c08640bd84d602f20bac2a1053a05d4028412d819a04b20cac0dd0c8a0832092cae3145a0a82029c601059e21843588b5704da44cc029812500dd063e30380af05ca0ccc69a85cb039e07da0c6cfb51e69061e4f5804682470ec4321411f8246047a04fc1af013d061600f8b570966041c35d417b874e2a920bbc06d13a223641db83af003e002c0d181d682e70f646a7416d819a17aa039c0d502d22ff40394169819e17920b0c0a906e5057e0bb81a3034d054e323815282ab05542f2415d8bca1dac0aac0cd003d054e06c85e4829f17d4484414d819a04120a1c0d50211050646f8fe90b2504fe039810282773fd448b4139853a0a840c1805080ab27442ca8e790c76164c0be81b30b520154118866907d6317209ac3af0b2504ce064868081af037c06b802a825b041481c8108825713bc4f340558c9e01542d4411184a232b440c4055889e0442025cf950c9e0154025411193a22b6439c4049905617bc322800700922b7c1b4802513aa00ca024c6450bce0374003826b0022083c019868100920e540958f95022204340fe903c825719142f380dd04d6115c7ba840d1236) (ReplayFast.packedGroup 6 0x231a072c0011181038e00088ce81c3000444b40df800222e206bc0470d450356000881c817717ec123400b914e002c01c40b381f6180c04b40ab81ae036403f409d808e1f4204dc68501761f02005c00b114d005e0008a2f06da005a005c5c90016001c455400b914e172400540538d0a00b602385550f861f044dd8989161a318c352899f029e02ca012c55515d1002e04d88ab0002014c415800b017201040128633063a17bc0558684804f134c34286fd01e1009602380c7062e1a143e1802110b218cc01380250bde2eb45da80f90286035418890f8804b00b431980c7013a05740128e8101f2040c2cd877d0099037654d884281b70d540a840c58bde02de319817081572b6c3e14053914e014c04dc08b1191014e342800100a6021c41587c30f821bf44dd80211312287c04d8041016e17bc50b86330cca02ac6b38ee90bc902ae02381bf03361afc503409b808e3474586885f17aa03c405585ef0bf20d1c1ab8f271b92242447681a904e611042ac82c100561b0404d8449029502ee0238a1f131211dc2aa8dd713b6157c3ce86c680a7021c3428001118e1f0405d8053112d02ee0008a1f131211dc2aa8dd71b6e18841a3903107fe09cc0d4900505820f044a64087914e1744409400b8016005200cc047022d002e4538019002a05e443e88a7000e00e402386850f8627b44dd898f105602e40b78d67010e002c61a888c810f011c34287c3131e359c4dd8e4b02de1bf43e0867b04c2098c6a488b1093a021c05140b9800222ba005c6770b0215fc1a0800a810f17cc09488b1010e223202cc047065a14d402c8e868143031443f407381aa2eb40394087810e028429580b8815f2a6c41e40ad808e1a143e08a1f1312157c0dc40a381462a6c41f40a3808e23ac147912a807f000401f40a18c66021c5c185a8810f18cc2d4898107a606bc7c480cb0d0101c63428b130f8501be2e7886680c71a1437e8a9a80a7359c2e78874808f00042144037806e0f6406f8a608087032406b8034806f03244ba811b145e344c77780cf00fd00d6093810301b600aa016c0c7006d009e4e28926804711cc5d74003885a0432000c001000e021400080110006181c32280dd17722c14051400380060052005c1ab0b120a1a001c8a70046000600a88b10002011c300800b004e010c00186850f86263c43e84730e66002c34c87c113121f0c3b280470c02149c5d2802d0d821b1431080531a962edc497402d8a4e010c415800b0d32009c02380010aaa13f4446802d10b2014c669402d974a18045688337125e239c309813b1c05000e34c86850f8226243e189ed131e21f441588a7015611cc68d80bb00c6323424d84991a920e8c1ce8d6f14f6000c8a3872d006a00b2031c82b0d321a143e089890f861d94031834f19a613f4667406390fa1a143e0898901561a6442c803500721f044c486c10f3a19542ce86c7051e173c4468d6710d500d62aa888d007218cc01a4043802a22c4000887d0086055c00584730d0a009c02386010666282429387dd009e06dc0d68ad08087000400586850f86263c023860110fa11cc3e0898901561f2438087650d32229c037804310b2014c0388b010336018c24c84151ace00e2031c5270a5a13f435d831106fa0bb411180e48087002c239802704d6011c30083331412149c3ee804f053a369c1618e8506a1009e00a88b1004e002c023865500021a143e187c110fa11cc47d89890d32210c415835504ba3a2436187970b4a02ba013c0151162010c01382e102ad010e421800b008e009c50886850f8226241aa819b10b2204c0438cdc804f002c023800100c6009c00a88b10caa1a1443e8473114e210c132804280c70054458865510fa229c421882b08e60974342804386aa1a643e187c10f2e15f40574027802a216445880270016265c34c8a06804f22c40058555114e223404380388017011c000800b004e03a40ab80431286018a021c043026603a43008b4b1f32326c2c980cb0c263c2c0c083a9043e036407a81010d76038c08780ad0ae9018e023802701d22162021c0e90c023e240678f0b1935009e00580470c02000403181570142009c458804310b20c4c0b38b4b1f32326c2c980cb0c2605940c083a9043e2cc4080874f01c626242d840a18002011c300800b00c6055c42c894319362d2c06581811f32164c1d48613043e040407185510142265c60a4063808e180407080470c0201cc497862f019603b40318efb13c5018e497830b03d2018c35d40ed8c0201cc49780e300fe07a4067892a8017005400588a7008e03a442c80390c0218cc50b85e51286033455780ed223d03a6300807301d2038607080cd012e380c06540e98a0609cc497862f06120c34065836703d200ac00f80d901ea050a071c0e30206018e07a801e801722c401d80630d0a1f0c3b280470c0218cc2f381df0016134c68f8b3f10b2260c415400b808e180431985e5019a05a40398dc91d020574493892f0612278c07a800a80c700ec02386010c66054c6a581690bce03347d68d35223e03d407f80ef00c605740f3820b03c60dd4150802b00ba41141de8136805b11cc4c78795093600b46844047808e0052071c0e10299011e0238445125103162db8880817b3d4444740bb88e614b486040af931223ec0558d6d1c51028e75b810c8143)))) (q (q (ReplayFast.packedGroup 6 0x401c6ba82011a0500c62db885d21020c543428d61020e1f043e4802f01762624380811706f900be1a78122805b1a1447e8318804f223443e819301ed00861ad8265131223ec5b78151020a043c2b0401981ca16dc06f400b84fe00060008014800b05140564001905602e401a8001000a002c00c80210bae1754013899900220c9408f803513760384538880d002e219a013c325111222644278685045604dc12e81070f8601644f684351d41008608c80be803326640058005003226ec000810b0d0a1f0437e80a3015d002e002800b0042009c2ea887710ce011c00840278042047c7d488b08043002c0008021023e00044f983d90c4216bc0c8884304ba0d54095400b800a000401a8883109200b412e88c9133a01c4008400580020c9408f800b006a04540178005022217540548be11076165c12e8165084a149c0a34005804e0014005811f022a0c9401a88c900a6041a017c027000a015a013c00b023e0454000802d00431754031883a800b00840198027000a002c08f811500f9009e0108005006a00cc4644021800a047c0058115000200d4018814f02221754256883b10a205840108349008a004c3ad8e451eed0016005811f022a00042c3859d006a00140138111037a00b42ea883b04ba0d5405a80f112da05243a980910eda036a016c6bd00020552013c00b0276047a002c6bd004e000608f8005009600b402d80e306d21914000402d806a001401e804b02320c9402d802f0d0a00b4047402f823e27e4077862115e200ba02dc00500960c94089404b800a047c192800b009609cc07e81070bde2b44571875903e2380c48d8351025a0432025c04b007a015e4cc800b023e04541928021013a2194029c5ef0329012e005811f022a00f40028325009617540298868809700f4002811f0b3a00d404d8892807b002c08f80350096015c2eb803d00b6044425d881e807b0c94002803d0225015e025803d000a002c08f80350d7a175c02b805b0222203409480ff0fd1016e4fc88df16b203ca025c03d000a00d408c403d8016047c01a811500b600f408885d501e6012c43b405b8016047c08a8035007a04442ea89f911be03cc310834716b22e5c02d8850807b002c08f8115006a04444fc88df01e62d640a54005806a0044002803d038a207a01ec093007a001434286fd0f8200642eb807b101e08ac0a1811b225500160028273007a047c4fc81a911be2d6416081e1025e0c3c2938e731636178c040407b812621f200cc325006a220c4498685045604bc08387c30f821f2437e853513da26240a1870101e2006408e4005812600f4008811f006a22c40a785d70baa2e444fc8621000a01ec1778850800b03b40a780050d0a046c11580b10dfa157489540ed81da1f84622411da2560d5c0a94093807a0c9408f800b006a045408889f911be11740a085ef020d00f600880c9007a04742eb8ad100af015c5c8881e80af047c005809300ad04760648ad1029d00f6064800b023e00d408a8111132a0abc0794037872600da019c035006600f2000c03500010466023888281fb09cc1b4801115c62b443ac811d170a2bbc325812d01fa043408c41558f8a05520a9c15304061c444388e2c82b3031c3404157863e22f20aac0351e4e03c20a7c03502970bbc42f402591261ff4012884881ef03dc056413d81ae14ac43e413b81921a0449380cf0dc503fe23980fe826b175c66d41198232007a090c5bd01d1047e0428035800e00d2089c99901c326ec6d180ec805f008c01780e1104e1fcc43c80ff8a562ada07acf831ee503be4fc88df05922d645e940ed81da209202bc0570d0a1f044c488fb01ea188409d8a5b01dd03d62d589f90322134c59f82a702b5030e4cd80c281c7011c44440dd90de176c40b40b18d0a262c07a405780ae038a055c34f0f82044c4c4835d029d010e2e285c3101500d600a882b0172010c01a887d008f14ac0974043817220ac19288b1006a21f4342812f020e1f0c3e087c90dfa14d44f6802113121c0406e80f110b200641ab8043111a064c0a181b90e22054c3988537027900d64588035008e045405c882b01561a1437e828901b902ae34287c31056008442c404380e6032428180ab008500d600a88b1026a01040aa88a9105602e419286850f821f2437e89890e020374078814b00320d1c05c887d105604bc29586850f82287c3e189ed137614d42998527064a041c02385870caa01cc0908cf515de140c02180b10406032c01a888d0326047c4208551097a0984477404384e6140c021802b01fe0d9c18440ed81da00844294155905602e41778858826b005409a88a90b8a204a09ac8b10d0a1f044c48041008e055c2ff8155026a249a0abd07d0c420d320aac5ff0d022d2c3ac40478016005200dc047140d0006000801a82a7011c19340f7808e03da0a8c0471ad9053e0238d84829b011c2af414b808e44620a3c0470505051602388568287011c147413f80021aa209dc04720f504de023854e825f011c585412d80020bf200ec001003904ae0238aba824f011c85f4123808e0ca202fc00100bd047e0238c348237011c71f4117808e37c2087c04706c5042e0238c62820f011c5da4105808e278207fc001179d03ee0238a2681eb011c36040ef808e1b0a020c001008100ce000803281db000444340e98002) (ReplayFast.packedGroup 6 0xc003806100ca001400780491d3601c434287c11312287c00c85c90069001e02180070062000c0178a170d0a1f0c4c7801b1ace013429583968063000c0458a17008a05e2017c06b000a012474d802e8037006c458402f8006017c00d808a805701244a7805d13c6040a001c00301ca16f401580e88007000c017800700ad00be00180110076008c0158039005e020a001c03b000603942de85c501d2010c06a4003807600e401580570106008c001802f88e614ac0028bd11c2e01a2001c02b00ae00ec002802d000601ba015c03b008200c400fc00f000a01ec2ff861316fa35ac2ca825700c6007c01e802f01a201f4015805d06ce0142020c043007500ce02a8615006500e601d800f000a012403b804700aa01fc016805719c600c201ac03911750026000800900e2009e3e089890f8626ec4c788ab028a046c0134009808617fc02080b680030014007804912823a6c000815f00a2019a001c049019601b40f88075033e000c031859e800718240b64001801e00140248e5300021a0430488e700c6019c03682b51709000601a8ad111ce0bac00480010006380a01fc00500923a6c00787b703e206bc04f82a9034e00fc053407181120012035c00500d6012406380b300e6018c0388e85010901ae0638005001e012403580b300e6018c00f830900aa03e49054039911e1554093400f800a0124046800f1156175c01c8812811b003c494408980920562007c007001d000661d8000810b0494000408182ee000203fc139000101f6263800080f702340004079852e000203bca97000101c656e800080df28e4000406d969e0002035d133000101a67fe800080cf478c00040639bfe000202ec9df0001016646c800080ab01b4000404b853a0002024c26d0001011e1988000807f0a4c000403d82fa0002011c1830001003e05c8001001e001413680390046008603885ff004100e65f58000804b20f452188788047001400780230096195405286850f862c4c43e4023800201044d4826d0bfe01240398b7d02e2032c02e80891f69003e007803f001e0af44588041001e00e40118f3f018a016a011c0231e7e009400dc01b0d0900e6020800f007a008e00080051e7e03d41b382c4801f02e4007817880371f0444689890aaa006a007c00f004622c432a80a5008e229c01c8393111a210c58985550fc203ea011c001001e019c1f48655014a001415280ef01d6028458980bd0f1a1f843158023033606fc2aa814d194208b43df86f8801f003c05c404d80de21fa007c00f02f1012600080730091003e458800f008b010401ec001000a01cc0248001000a01cc13680cb008a2b744a789df13c60dec03f81310bc6033c2f0803d02b901260f8862f1bfe180c0b640478002019c43e400f8002003c02f82430132032c02381bb038d011e0208001000a01cc02289df068e0d9c0158fb508ca0364332807f021217bc2a8891e808b000400283111bfe119c00280730c06033404b866500fe149c31085510c3100f64e08000805f119431b8668804b12041134005800a02e2005c00b000217bc0248054800b0014069402180822d4423440058002016403b80050bde27440884019804a2322006c5ef008d001600c8077000a00040088645011a2ee42d585a9193a0f5c1e981c2800b006403b8115000a003401186850f861f044dd898900c6035c2f78593073201aa006c005003201dc08a83d90b5e0034010817315fe17bc02d402180020f6446c88e307523eba006c01900ee001408a805900ca00f42eb8044800b000400c8077011a016403d802f09a600343428be50f861f043e489bb131223ec3808021009a17bc69d80e71aea0012026c00100ee164c2ca83b3075205f400f80cb16a60404073804d000a01e45474021827e201a002c01900ee045402c8865000a217a006c001003201dc01784d300f6045402c89d1135217bc69d80e70d0a041c3e187c1027e26ec4c488fb2356003408280051c820084034823d1e2500be000802f019606bc0be85ab1786058a03dc001006a04cc01b86ec80ef01ec34287c3137635d403b407b80b2444a002c85310aa3f2c08d800480cb0004161806480ef0164225885e80e32b64000406b8d0a1f0c4c789bb0932425c18a885280c714ac4448853171e21e202fc48d00010166003805880b71a144de813c80b3016434287c3137646242f788590f921c042698041003218cc3338245180d016602080190d0a1f0c4dd91890bde18cc50b8ee10cce1f4c12b403d90be00f44414057826a055a029c9d10001006600c8084809700041da806b09de33e425c87590cfa030403b404788e61cca00cc007003101164068809007b14ac4bd401d9e52000200cc01d01ca0484000801d0032284402f401d807a007404a402d84be000200ec03d003a00b442e88bd06be1a12016c001007a007400c8045062a2f640168082808b16f442f402d8a56030a00ec03d012a00f4022801d000200f402280190b7a217c424831504ca34b42e2881909421ff4342802d01550116454803d003200042e285bd04be206201ec03d1161010e5088000807b006402080010d0a1f0c3e089bb1312462483e85ef0c4228440b84035819200ba019ca87000100c602180dc805f2abc0004019803218ac01888b30b7a1a1481a885b0f861f2401789bb0e02)) (q (ReplayFast.packedGroup 3 0x3c008800b00b5003e00080070042001c000801e800b001c0008003001e001402481150222343401980630096014401f8002800f021c000c0050092000402c8681071e006a000c001000e0184001801700090006001800f000a0064016802300a6016434285ef073210ec3e187c100c601a44c789bb1312013c06b8527002647ec00e8969071e00ac0008d9f004a20b200ec01900b20ea400dc0050046000c0298059087601a4024801d02be01e2009c0050046000c0298059087601a400781150026020200cc00700c2006401486850f86263c4dd88b100363be429587130b1e229a00dc00300ca001c01b80268033) (q (ReplayFast.packedGroup 1 0x2e400380050d0a1f0c4c789bb0006004400040038a56003406b40018006001c3428009001600040e2819c800b002c00280010995002e00280070006) (ReplayFast.packedGroup 0 0x2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441140 : (runProg 6 (evenMask 217) (s2441140,get4 s2441140 0) p2441140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h28 h32 h44 h48 h52 h58 h59 h64 h112 h113 h117 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2441140 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4030,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1074 6),(R Z1849 u116 116),(R u117 Z2781 117)⟩,⟨⟨Z484,Z4117,Z484,Z484⟩,Z1275,(R u121 Z2093 121),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨(R u70 Z670 70),Z1466,Z2297,Z3339⟩,⟨Z884,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2497 57),Z3707⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4048,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1116 7),(R u6 Z1912 6),Z2806⟩,⟨⟨(R Z524 u67 67),Z4136,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1320 u122 122),Z2145,Z3178⟩,⟨(R u7 Z704 7),(R u32 Z1492 32),(R Z2326 u125 125),Z3422⟩,⟨Z926,Z1707,(R u52 Z2600 52),Z3752⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4068,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1156 71),Z1958,Z2840⟩,⟨⟨Z578,Z4156,Z578,Z578⟩,(R Z1374 u123 123),(R (R Z2194 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z1530 u96 96),Z2365,Z3517⟩,⟨(R u52 Z964 52),Z1746,(R u52 Z2654 52),Z3858⟩⟩,⟨⟨⟨Z453,Z4087,Z453,Z453⟩,(R u57 Z1225 57),Z2005,Z2899⟩,⟨(R Z628 u69 69),Z1428,Z2251,Z3295⟩,⟨(R u65 Z835 65),Z1552,(R Z2404 u48 48),Z3579⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z1794 u67 67),(R u117 Z2736 117),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4034,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),(R (R Z1875 u5 5) u53 53),(R u117 Z2785 117)⟩,⟨⟨Z501,Z4122,Z501,Z501⟩,(R (R Z1295 u28 28) u58 58),(R u121 Z2102 121),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨(R u70 Z677 70),(R Z1477 u125 125),Z2301,Z3375⟩,⟨(R Z894 u66 66),(R u1 Z1659 1),(R u52 Z2545 52),Z3715⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4054,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),(R u6 Z1925 6),Z2814⟩,⟨⟨(R (R Z551 u28 28) u44 44),(R (R Z4141 u48 48) u112 112),(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R Z1345 u28 28) u59 59),Z2156,(R Z3182 u64 64)⟩,⟨(R u71 Z721 71),(R u32 Z1497 32),Z2334,Z3441⟩,⟨Z933,Z1722,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3816⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4073,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u32 Z1172 32),(R u7 Z1977 7),(R u117 Z2845 117)⟩,⟨⟨(R Z602 u5 5),Z4164,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1409,Z2198,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z795 1),(R u32 Z1535 32),(R Z2377 u112 112),Z3524⟩,⟨Z982,Z1760,(R u52 Z2658 52),Z3864⟩⟩,⟨⟨⟨Z460,Z4103,Z460,Z460⟩,(R u57 Z1234 57),(R (R Z2059 u72 72) u112 112),(R Z2908 u116 116)⟩,⟨(R u6 Z635 6),Z1450,Z2258,(R (R Z3315 u96 96) u112 112)⟩,⟨Z854,Z1573,Z2421,Z3596⟩,⟨(R u117 Z1039 117),Z1799,(R (R u117 Z2750 117) u125 125),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4039,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1095 70),(R u117 Z1884 117),Z2790⟩,⟨⟨Z507,Z4126,Z507,Z507⟩,Z1301,(R u121 Z2109 121),(R (R Z3103 u116 116) u123 123)⟩,⟨(R u7 Z688 7),Z1481,Z2307,Z3382⟩,⟨Z898,(R u65 Z1679 65),Z2586,Z3722⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4059,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1142 71),(R u70 Z1941 70),(R Z2829 u53 53)⟩,⟨⟨Z562,(R (R Z4146 u48 48) u112 112),Z562,Z562⟩,Z1350,Z2165,Z3200⟩,⟨(R u71 Z729 71),Z1513,Z2339,Z3469⟩,⟨Z942,Z1730,(R (R Z2645 u116 116) u123 123),Z3829⟩⟩,⟨⟨⟨Z425,Z4078,Z425,Z425⟩,Z1193,(R u71 Z1993 71),Z2850⟩,⟨Z612,Z1416,Z2207,Z3247⟩,⟨(R u1 Z806 1),(R u32 Z1539 32),Z2382,Z3564⟩,⟨Z994,Z1774,(R u52 Z2662 52),Z3874⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4109,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1252 121),(R u57 Z2067 57),(R u57 Z2923 57)⟩,⟨(R u6 Z648 6),Z1454,Z2265,Z3319⟩,⟨(R Z868 u2 2),Z1579,Z2427,Z3616⟩,⟨(R u117 Z1048 117),Z1830,Z2764,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4044,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),(R u117 Z1892 117),Z2794⟩,⟨⟨Z516,Z4131,Z516,Z516⟩,Z1312,(R (R Z2138 u44 44) u58 58),(R u57 Z3117 57)⟩,⟨(R u7 Z697 7),Z1487,Z2317,Z3388⟩,⟨Z913,Z1693,(R (R Z2592 u113 113) u122 122),Z3737⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4063,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1150 71),(R u70 Z1949 70),(R u117 Z2836 117)⟩,⟨⟨Z574,Z4151,Z574,Z574⟩,(R Z1370 u123 123),(R Z2169 u122 122),(R Z3208 u125 125)⟩,⟨(R u32 Z745 32),Z1525,Z2360,Z3491⟩,⟨(R Z949 u67 67),(R Z1741 u66 66),(R u52 Z2650 52),Z3837⟩⟩,⟨⟨⟨Z440,(R (R Z4082 u48 48) u112 112),Z440,Z440⟩,(R (R Z1213 u72 72) u96 96),(R u71 Z2000 71),Z2887⟩,⟨Z619,(R Z1423 u96 96),(R Z2219 u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z824 65),(R u32 Z1544 32),Z2396,Z3572⟩,⟨(R Z1001 u116 116),Z1780,(R u52 Z2666 52),Z3878⟩⟩,⟨⟨⟨Z474,Z4113,Z474,Z474⟩,(R u121 Z1260 121),(R u57 Z2078 57),(R u57 Z2927 57)⟩,⟨(R u70 Z661 70),Z1459,(R Z2274 u112 112),Z3328⟩,⟨Z876,(R Z1584 u96 96),(R Z2432 u112 112),Z3641⟩,⟨(R u6 Z1063 6),Z1840,Z2770,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4031,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1076 6),(R Z1850 u116 116),(R u117 Z2782 117)⟩,⟨⟨Z490,Z4119,Z490,Z490⟩,(R (R Z1291 u28 28) u58 58),(R u121 Z2096 121),Z3052⟩,⟨(R u70 Z673 70),Z1468,Z2298,Z3341⟩,⟨Z886,Z1640,(R u57 Z2502 57),Z3708⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4049,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1120 7),(R u6 Z1915 6),Z2811⟩,⟨⟨(R Z526 u67 67),Z4138,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1321 u122 122),Z2147,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u7 Z706 7),(R u32 Z1493 32),(R Z2327 u125 125),Z3424⟩,⟨Z928,Z1710,Z2606,Z3756⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4069 u48 48) u112 112),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1158,(R u7 Z1967 7),Z2841⟩,⟨⟨Z579,Z4157,Z579,Z579⟩,Z1403,(R (R Z2195 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z1531 u96 96),Z2372,Z3519⟩,⟨Z978,Z1751,(R u52 Z2655 52),Z3859⟩⟩,⟨⟨⟨Z454,Z4088,Z454,Z454⟩,(R u57 Z1226 57),Z2038,Z2900⟩,⟨(R Z631 u69 69),Z1431,Z2252,Z3301⟩,⟨(R Z840 u113 113),Z1553,(R Z2406 u48 48),Z3589⟩,⟨(R u117 Z1034 117),(R Z1795 u67 67),(R u117 Z2742 117),Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4036,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1089 70),Z1879,(R u117 Z2786 117)⟩,⟨⟨Z503,Z4123,Z503,Z503⟩,Z1296,(R u121 Z2104 121),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨(R u70 Z679 70),(R Z1478 u125 125),Z2302,Z3376⟩,⟨(R Z895 u66 66),(R u65 Z1670 65),Z2547,Z3716⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4055 u48 48) u112 112),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1129 7),(R u70 Z1935 70),Z2815⟩,⟨⟨Z556,(R (R Z4143 u48 48) u112 112),Z556,Z556⟩,(R (R Z1346 u28 28) u59 59),Z2158,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u71 Z723 71),Z1499,Z2335,Z3443⟩,⟨Z935,Z1724,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3817⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4074,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u32 Z1174 32),(R u7 Z1978 7),(R u117 Z2846 117)⟩,⟨⟨Z607,Z4165,Z607,Z607⟩,Z1410,Z2200,(R Z3237 u59 59)⟩,⟨(R u1 Z798 1),(R u32 Z1536 32),(R Z2378 u112 112),Z3528⟩,⟨Z983,Z1763,(R u52 Z2659 52),Z3866⟩⟩,⟨⟨⟨Z463,(R (R Z4105 u48 48) u112 112),Z463,Z463⟩,(R u121 Z1246 121),(R (R Z2061 u72 72) u112 112),Z2909⟩,⟨(R u6 Z638 6),Z1451,Z2259,(R (R Z3316 u96 96) u112 112)⟩,⟨Z856,Z1575,Z2422,Z3613⟩,⟨Z1041,Z1826,(R (R u117 (R Z2751 u113 113) 117) u125 125),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4040 u48 48) u112 112),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1097 70),(R u117 Z1886 117),Z2791⟩,⟨⟨Z510,Z4128,Z510,Z510⟩,Z1306,Z2112,(R u57 Z3106 57)⟩,⟨(R u7 Z691 7),(R u32 Z1482 32),Z2311,Z3384⟩,⟨Z900,(R u65 Z1681 65),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3724⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4060,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1144 71),(R u70 Z1944 70),(R u117 Z2833 117)⟩,⟨⟨Z567,Z4147,Z567,Z567⟩,Z1351,(R Z2166 u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 Z730 71),Z1514,Z2346,Z3470⟩,⟨(R Z945 u67 67),Z1731,(R (R Z2646 u113 113) u123 123),Z3830⟩⟩,⟨⟨⟨Z431,Z4079,Z431,Z431⟩,Z1196,(R u71 Z1994 71),Z2857⟩,⟨Z613,Z1417,Z2209,Z3257⟩,⟨(R u1 Z808 1),(R u32 Z1540 32),Z2393,Z3566⟩,⟨Z998,Z1775,(R u52 Z2663 52),Z3875⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4110,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u121 Z1255 121),(R u57 Z2070 57),(R u57 Z2924 57)⟩,⟨(R u6 Z650 6),Z1455,Z2269,Z3320⟩,⟨Z872,(R Z1581 u96 96),(R Z2429 u112 112),Z3619⟩,⟨(R Z1051 u69 69),Z1834,Z2766,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4045,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),(R u117 Z1895 117),Z2796⟩,⟨⟨Z519,(R (R Z4132 u48 48) u112 112),Z519,Z519⟩,(R Z1317 u122 122),(R (R Z2140 u44 44) u58 58),(R u57 Z3118 57)⟩,⟨(R u7 Z700 7),Z1488,Z2320,Z3390⟩,⟨Z916,Z1695,(R (R Z2593 u116 116) u122 122),Z3739⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4065,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),(R u70 Z1950 70),Z2837⟩,⟨⟨Z575,Z4152,Z575,Z575⟩,(R Z1371 u123 123),Z2170,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u32 Z751 32),Z1526,Z2361,Z3495⟩,⟨(R Z950 u67 67),(R Z1742 u66 66),(R u52 Z2651 52),Z3840⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4083,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1216,(R u71 Z2002 71),Z2888⟩,⟨Z622,(R Z1424 u96 96),(R Z2220 u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z826 65),Z1547,Z2398,Z3574⟩,⟨(R Z1002 u116 116),Z1784,(R u52 Z2667 52),Z3879⟩⟩,⟨⟨⟨Z477,Z4114,Z477,Z477⟩,(R u121 Z1261 121),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨(R u70 Z664 70),Z1460,Z2276,Z3331⟩,⟨Z878,(R Z1585 u96 96),(R Z2433 u112 112),Z3645⟩,⟨(R u6 Z1067 6),Z1843,Z2771,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1077 6),(R Z1851 u116 116),(R u117 Z2783 117)⟩,⟨⟨Z493,Z4120,Z493,Z493⟩,(R (R Z1292 u28 28) u58 58),(R u121 Z2098 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u70 Z674 70),Z1471,Z2299,Z3372⟩,⟨Z889,(R u1 Z1647 1),(R u57 Z2503 57),Z3710⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4052,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1124 7),(R u6 Z1923 6),Z2812⟩,⟨⟨Z527,Z4139,Z527,Z527⟩,Z1322,Z2150,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u71 Z717 71),(R u32 Z1494 32),(R Z2328 u125 125),Z3427⟩,⟨Z929,(R Z1716 u2 2),Z2607,Z3757⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4070,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1163,(R u7 Z1974 7),(R u117 Z2843 117)⟩,⟨⟨Z580,Z4162,Z580,Z580⟩,Z1404,(R Z2196 u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R Z1533 u96 96),Z2374,Z3521⟩,⟨Z979,Z1754,(R u52 Z2656 52),Z3860⟩⟩,⟨⟨⟨Z457,Z4089,Z457,Z457⟩,(R u57 Z1229 57),Z2043,(R Z2906 u116 116)⟩,⟨(R Z632 u69 69),Z1442,Z2253,(R (R Z3313 u96 96) u112 112)⟩,⟨Z845,Z1571,Z2419,Z3591⟩,⟨Z1035,(R Z1797 u67 67),(R (R u117 (R Z2747 u113 113) 117) u125 125),Z3885⟩⟩⟩,⟨⟨⟨⟨Z161,Z4037,Z161,Z161⟩,(R u70 Z1091 70),(R u117 Z1881 117),(R u117 Z2787 117)⟩,⟨⟨Z504,(R (R Z4124 u48 48) u112 112),Z504,Z504⟩,Z1297,(R u121 Z2106 121),(R (R Z3101 u122 122) u123 123)⟩,⟨Z682,(R Z1479 u125 125),Z2304,Z3378⟩,⟨(R Z896 u66 66),(R u65 Z1673 65),Z2548,Z3718⟩⟩,⟨⟨⟨Z368,Z4056,Z368,Z368⟩,(R u7 Z1130 7),(R u70 Z1938 70),Z2823⟩,⟨⟨Z557,(R (R Z4144 u48 48) u112 112),Z557,Z557⟩,(R (R Z1347 u28 28) u59 59),Z2161,Z3198⟩,⟨(R u71 Z726 71),Z1500,Z2336,Z3445⟩,⟨Z937,Z1725,(R (R Z2643 u113 113) u116 116),Z3823⟩⟩,⟨⟨⟨Z417,Z4075,Z417,Z417⟩,(R u32 Z1178 32),(R u71 Z1988 71),(R u117 Z2847 117)⟩,⟨⟨Z609,Z4166,Z609,Z609⟩,Z1411,Z2201,Z3245⟩,⟨(R u1 Z802 1),(R u32 Z1537 32),(R Z2379 u112 112),Z3531⟩,⟨Z985,(R Z1769 u3 3),(R u52 Z2660 52),Z3868⟩⟩,⟨⟨⟨Z466,Z4106,Z466,Z466⟩,(R u121 Z1249 121),(R (R Z2063 u72 72) u112 112),(R Z2910 u116 116)⟩,⟨(R u6 Z641 6),Z1452,Z2263,Z3317⟩,⟨Z860,Z1576,Z2424,Z3614⟩,⟨(R u117 Z1043 117),Z1827,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4041,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1099 70),Z1889,Z2792⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,Z1307,Z2117,(R u57 Z3111 57)⟩,⟨(R u7 Z694 7),(R u32 Z1485 32),Z2313,Z3385⟩,⟨Z903,(R u65 Z1684 65),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3733⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4061,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1146 71),(R u70 Z1946 70),(R u117 Z2834 117)⟩,⟨⟨Z568,Z4149,Z568,Z568⟩,Z1353,(R Z2167 u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z732 71),Z1516,Z2348,Z3472⟩,⟨(R Z947 u67 67),Z1733,(R u52 Z2648 52),Z3833⟩⟩,⟨⟨⟨Z434,Z4080,Z434,Z434⟩,Z1202,(R u71 Z1997 71),Z2859⟩,⟨Z616,Z1421,Z2214,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u1 Z811 1),(R u32 Z1541 32),Z2394,Z3569⟩,⟨(R Z999 u116 116),Z1777,(R u52 Z2664 52),Z3876⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4111,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1257 121),(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨(R u6 Z651 6),Z1456,(R Z2271 u112 112),Z3321⟩,⟨Z873,(R Z1582 u96 96),(R Z2430 u112 112),Z3620⟩,⟨Z1057,Z1836,Z2767,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4046,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1105,(R Z1900 u69 69),Z2797⟩,⟨⟨(R Z521 u67 67),Z4133,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1318 u122 122),(R (R Z2141 u44 44) u58 58),(R u57 Z3124 57)⟩,⟨(R u7 Z701 7),Z1490,(R Z2323 u125 125),Z3412⟩,⟨(R Z921 u3 3),Z1701,Z2594,Z3742⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4066,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),(R u70 Z1951 70),Z2838⟩,⟨⟨Z576,Z4154,Z576,Z576⟩,(R Z1372 u123 123),(R (R Z2191 u44 44) u59 59),Z3211⟩,⟨(R (R Z761 u8 8) u48 48),(R Z1528 u96 96),Z2362,Z3498⟩,⟨Z951,(R Z1744 u66 66),(R u52 Z2652 52),Z3841⟩⟩,⟨⟨⟨Z450,Z4084,Z450,Z450⟩,(R u57 Z1220 57),(R u71 Z2003 71),Z2889⟩,⟨Z625,(R Z1426 u96 96),(R Z2221 u123 123),Z3291⟩,⟨(R u65 Z830 65),Z1549,Z2399,Z3575⟩,⟨(R Z1003 u116 116),Z1786,(R u117 Z2729 117),Z3880⟩⟩,⟨⟨⟨Z478,(R (R Z4115 u48 48) u112 112),Z478,Z478⟩,Z1263,(R u57 Z2081 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R u70 Z667 70),Z1462,Z2280,Z3333⟩,⟨Z880,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u57 Z2490 57),Z3651⟩,⟨(R u6 Z1069 6),(R Z1846 u116 116),(R Z2776 u53 53),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4033,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1079,Z1852,(R u117 Z2784 117)⟩,⟨⟨(R Z495 u3 3),Z4121,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1293 u28 28) u58 58),(R u121 Z2100 121),Z3097⟩,⟨(R u70 Z676 70),(R Z1476 u125 125),Z2300,Z3373⟩,⟨(R Z892 u66 66),(R u1 Z1653 1),Z2541,Z3713⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4053,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1126 7),(R u6 Z1924 6),Z2813⟩,⟨⟨Z528,(R (R Z4140 u48 48) u112 112),Z528,Z528⟩,(R (R Z1344 u28 28) u59 59),Z2154,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u71 Z720 71),(R u32 Z1496 32),Z2329,Z3432⟩,⟨Z931,Z1721,Z2639,Z3763⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4071,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u32 Z1168 32),(R u7 Z1976 7),(R u117 Z2844 117)⟩,⟨⟨(R Z601 u5 5),Z4163,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1405,Z2197,(R Z3235 u64 64)⟩,⟨Z792,Z1534,(R Z2376 u112 112),Z3522⟩,⟨Z980,Z1757,(R u52 Z2657 52),Z3861⟩⟩,⟨⟨⟨Z459,Z4102,Z459,Z459⟩,(R u57 Z1231 57),Z2049,(R Z2907 u116 116)⟩,⟨Z633,Z1449,Z2257,(R (R Z3314 u96 96) u112 112)⟩,⟨Z847,Z1572,Z2420,Z3593⟩,⟨(R u117 Z1037 117),(R Z1798 u67 67),(R (R u117 (R Z2748 u113 113) 117) u125 125),Z3886⟩⟩⟩,⟨⟨⟨⟨Z187,Z4038,Z187,Z187⟩,(R u70 Z1093 70),Z1883,(R u117 Z2788 117)⟩,⟨⟨Z506,Z4125,Z506,Z506⟩,Z1300,(R u121 Z2107 121),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨Z686,(R Z1480 u125 125),Z2306,Z3380⟩,⟨(R Z897 u66 66),(R u65 Z1675 65),(R u52 Z2553 52),Z3719⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4057,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1139 71),(R u70 Z1940 70),Z2824⟩,⟨⟨Z561,(R (R Z4145 u48 48) u112 112),Z561,Z561⟩,Z1349,(R Z2164 u122 122),Z3199⟩,⟨(R u71 Z727 71),Z1512,Z2337,Z3446⟩,⟨Z939,Z1727,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3824⟩⟩,⟨⟨⟨Z421,Z4076,Z421,Z421⟩,(R u32 Z1181 32),(R u71 Z1991 71),Z2849⟩,⟨⟨Z610,Z4167,Z610,Z610⟩,Z1415,Z2203,Z3246⟩,⟨(R u1 Z804 1),(R u32 Z1538 32),(R Z2381 u112 112),Z3563⟩,⟨Z991,Z1773,(R u52 Z2661 52),Z3873⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4107,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1251 121),Z2064,(R Z2911 u116 116)⟩,⟨(R u6 Z642 6),Z1453,Z2264,Z3318⟩,⟨Z863,Z1578,Z2425,Z3615⟩,⟨(R u117 Z1045 117),Z1829,Z2753,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4042,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1100 70),(R u117 Z1890 117),Z2793⟩,⟨⟨Z513,Z4130,Z513,Z513⟩,Z1309,Z2124,(R u57 Z3112 57)⟩,⟨(R u7 Z695 7),Z1486,Z2315,Z3386⟩,⟨Z907,(R Z1687 u113 113),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3735⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4062,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1148 71),(R u70 Z1947 70),(R u117 Z2835 117)⟩,⟨⟨Z571,Z4150,Z571,Z571⟩,Z1365,(R Z2168 u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨Z735,Z1517,(R Z2351 u48 48),Z3488⟩,⟨(R Z948 u67 67),Z1736,(R u52 Z2649 52),Z3835⟩⟩,⟨⟨⟨Z437,Z4081,Z437,Z437⟩,(R (R Z1210 u72 72) u96 96),(R u71 Z1999 71),(R Z2883 u64 64)⟩,⟨Z618,(R Z1422 u96 96),(R Z2217 u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u65 Z821 65),(R u32 Z1543 32),Z2395,Z3570⟩,⟨(R Z1000 u116 116),Z1778,(R u52 Z2665 52),Z3877⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4112,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1258 121),(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨(R u6 Z653 6),Z1457,(R Z2272 u112 112),Z3324⟩,⟨Z875,(R Z1583 u96 96),(R Z2431 u112 112),Z3632⟩,⟨(R u6 Z1060 6),Z1838,Z2768,(R (R Z4024 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4047,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1113 7),Z1905,Z2805⟩,⟨⟨(R Z522 u67 67),Z4134,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1319 u122 122),(R Z2142 u58 58),Z3158⟩,⟨(R u7 Z703 7),Z1491,(R Z2325 u125 125),Z3417⟩,⟨Z925,Z1704,(R u52 Z2597 52),Z3746⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4067,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1155 71),Z1952,Z2839⟩,⟨⟨Z577,Z4155,Z577,Z577⟩,(R Z1373 u123 123),(R (R Z2193 u44 44) u59 59),Z3231⟩,⟨Z766,(R Z1529 u96 96),Z2363,Z3501⟩,⟨Z952,(R Z1745 u66 66),(R u52 Z2653 52),Z3854⟩⟩,⟨⟨⟨Z451,Z4086,Z451,Z451⟩,(R u57 Z1223 57),(R u71 Z2004 71),Z2893⟩,⟨(R Z627 u69 69),(R Z1427 u96 96),(R Z2222 u123 123),Z3292⟩,⟨(R u65 Z832 65),Z1550,Z2401,Z3578⟩,⟨Z1004,Z1789,(R u117 Z2730 117),Z3881⟩⟩,⟨⟨⟨Z480,Z4116,Z480,Z480⟩,Z1269,(R u57 Z2083 57),(R u121 Z2944 121)⟩,⟨(R u70 Z668 70),Z1465,Z2283,Z3337⟩,⟨Z882,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z2496 57),Z3663⟩,⟨(R u6 Z1073 6),(R Z1848 u116 116),(R u117 Z2780 117),Z4029⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441140 ok2441140)
