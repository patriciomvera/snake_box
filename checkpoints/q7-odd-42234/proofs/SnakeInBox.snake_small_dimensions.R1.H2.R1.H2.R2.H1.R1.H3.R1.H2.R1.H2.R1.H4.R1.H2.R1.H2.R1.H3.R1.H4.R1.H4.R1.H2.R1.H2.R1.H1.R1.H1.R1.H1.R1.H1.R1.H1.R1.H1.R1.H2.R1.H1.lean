import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16175194287) (lf 286739) (lf 286739)) (node (lf 126455515504802) (lf 3490139) (lf 126455515504802) (lf 126455515504802)) (lf 106115691405471) (lf 136904298930391)) (node (node (lf 117110136283283) (lf 2072701) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686309) (lf 3473791) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 53332690034719)) (node (node (lf 120409073901723) (lf 3260675) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824083) (lf 131953878499386) (lf 12550824083) (lf 12550824083)) (lf 113813212455107) (lf 6778806339)) (node (node (lf 106113677893785) (lf 3195179) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559963) (lf 132506252353741) (lf 16712016103))) (node (node (node (lf 147339658756124) (lf 62129856946257) (lf 147339658756124) (lf 147339658756124)) (node (lf 97318121824421) (lf 3424613) (lf 97318121824421) (lf 97318121824421)) (lf 35738222010401) (lf 1794139)) (node (node (lf 87421443301523) (lf 2089087) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449600047) (lf 138548666662936) (lf 7449600047) (lf 7449600047)) (lf 1026937276964839618) (lf 123710025195735)) (node (node (lf 10537361557) (lf 3195149) (lf 10537361557) (lf 10537361557)) (node (lf 103915996995733) (lf 123159530176596) (lf 103915996995733) (lf 103915996995733)) (lf 7315497029) (lf 13134568224772871192612)) (node (node (lf 6644129827) (lf 3391803) (lf 6644129827) (lf 6644129827)) (lf 68723839311931) (lf 14295916691) (lf 15906463915))) (node (node (node (lf 3422724115) (lf 132507057856721) (lf 3422724115) (lf 3422724115)) (node (lf 128105521160329) (lf 3375473) (lf 128105521160329) (lf 128105521160329)) (lf 106115557171377) (lf 120410684874907)) (node (node (lf 101715094462613) (lf 140203706269886) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737416605737) (lf 1474612) (lf 35737416605737) (lf 35737416605737)) (lf 1035945575865442498) (lf 9371954918371161194702)) (node (node (lf 4228112411) (lf 3293461) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119897) (lf 125358956118106) (lf 66524279119897) (lf 66524279119897)) (lf 6376005711) (lf 13208364209916567371846)) (node (node (lf 55528894308389) (lf 3391811) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187757) (lf 117112149942421) (lf 13429788193594314162220))) (node (node (node (lf 29138736029715) (lf 1720498) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452195) (lf 3473785) (lf 11745452195) (lf 11745452195)) (lf 5033730115) (lf 139103322218709)) (node (node (lf 7969822190145161560200) (lf 141304224555201) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132504104607913) (lf 1753174) (lf 132504104607913) (lf 132504104607913)) (lf 15637979273) (lf 123710025179297)) (node (node (lf 1318945) (lf 3211553) (lf 1318945) (lf 1318945)) (node (lf 1116998273120764072) (lf 139653278580836) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 16040714439) (lf 57731273498665)) (node (node (lf 1026919682362613922) (lf 3211601) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 9298023808194401697964) (lf 1540278906820018198) (lf 139104127590573)))) (node (node (node (node (lf 1335443) (lf 140203907735759) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 3342687) (lf 31339370061863) (lf 31339370061863)) (lf 140200551866543) (lf 136903762043033)) (node (node (lf 117110136348821) (lf 208915598770236) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218149) (lf 98966247473176) (lf 15906218149) (lf 15906218149)) (lf 1459212463857246274) (lf 69825498701903)) (node (node (lf 981886983952629915) (lf 3350935) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538661834773) (lf 116561118134336) (lf 33538661834773) (lf 33538661834773)) (lf 14698520779) (lf 13060754226330580041762)) (node (node (lf 864779649745649816) (lf 3178801) (lf 864779649745649816) (lf 864779649745649816)) (lf 105015911276699) (lf 5839167571) (lf 16175145189))) (node (node (node (lf 13691617436) (lf 62129722499121) (lf 13691617436) (lf 13691617436)) (node (lf 101716705222823) (lf 3359079) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238779502624) (lf 1558297154224275482)) (node (node (lf 86871620378770) (lf 210015244501054) (lf 86871620378770) (lf 86871620378770)) (node (lf 16040468655) (lf 102265856147496) (lf 16040468655) (lf 16040468655)) (lf 1468220762757849154) (lf 123710025162959)) (node (node (lf 12684894365) (lf 3326221) (lf 12684894365) (lf 12684894365)) (node (lf 103915996881045) (lf 136353669906516) (lf 103915996881045) (lf 103915996881045)) (lf 14832738507) (lf 128108474179749)) (node (node (lf 12013838499) (lf 3178813) (lf 12013838499) (lf 12013838499)) (lf 68723570860077) (lf 14698569923) (lf 130857723052202))) (node (node (node (lf 82814444134824463330082835) (lf 141303419314353) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8560118005452542083208) (lf 3482023) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728417) (lf 990912328639266970)) (node (node (lf 101715094462601) (lf 141304359002305) (lf 101715094462601) (lf 101715094462601)) (node (lf 11215908654132681343016) (lf 117659824472116) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 13356277897) (lf 9371954918370892693662)) (node (node (lf 6375858207) (lf 3227927) (lf 6375858207) (lf 6375858207)) (node (lf 66524279021593) (lf 138553095848026) (lf 66524279021593) (lf 66524279021593)) (lf 7449731147) (lf 13208364209916567142438)) (node (node (lf 95119098552483) (lf 3342661) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 121510330671253) (lf 16175177901))) (node (node (node (lf 46732801122323) (lf 25233924152) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417261) (lf 3219847) (lf 1417261) (lf 1417261)) (lf 5570617411) (lf 139103053717709)) (node (node (lf 50031738740763) (lf 141303419248833) (lf 50031738740763) (lf 50031738740763)) (node (lf 1080969475564880040) (lf 1884262) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 15638143113) (lf 123709890961617)) (node (node (lf 53328528777241) (lf 3195173) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531963) (lf 139653412798566) (lf 1531963) (lf 1531963)) (lf 53331750412365) (lf 66528037642341)) (node (node (lf 56627600613411) (lf 3424597) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808193998979228) (lf 122609976533143) (lf 62129856897103)))) (node (node (node (node (lf 1122313) (lf 16040911023) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 3473761) (lf 57728185999397) (lf 57728185999397)) (lf 1144019871287689374) (lf 16711885013)) (node (node (lf 954862087519248530) (lf 141304224522429) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3288719403) (lf 116558433779736) (lf 3288719403) (lf 3288719403)) (lf 15369543875) (lf 52232909938719)) (node (node (lf 2214830107) (lf 3514795) (lf 2214830107) (lf 2214830107)) (node (lf 33538661720085) (lf 125357211287616) (lf 33538661720085) (lf 33538661720085)) (lf 14698504387) (lf 59930162520133)) (node (node (lf 1008911880453062808) (lf 3162419) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 855787295844221082) (lf 6107619411) (lf 15638241449))) (node (node (node (lf 148439304618014) (lf 13577312605488242360368) (lf 148439304618014) (lf 148439304618014)) (node (lf 101716705222821) (lf 3309929) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421857) (lf 122610379350227)) (node (node (lf 1253401) (lf 141304358887647) (lf 1253401) (lf 1253401)) (node (lf 12819226791) (lf 119858042454056) (lf 12819226791) (lf 12819226791)) (lf 15503777987) (lf 140202833862815)) (node (node (lf 14832607389) (lf 3260687) (lf 14832607389) (lf 14832607389)) (node (lf 846776247694688404) (lf 123159664394326) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906513101) (lf 127558718357668)) (node (node (lf 801734203301724323) (lf 3277119) (lf 801734203301724323) (lf 801734203301724323)) (lf 68723839311925) (lf 46734814781461) (lf 68727060930661))) (node (node (node (lf 14161191059) (lf 9445818464107209818288) (lf 14161191059) (lf 14161191059)) (node (lf 32438613270563) (lf 3424627) (lf 32438613270563) (lf 32438613270563)) (lf 7121298999747529801888) (lf 139103322218715)) (node (node (lf 101715094446217) (lf 141304358904033) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751783085) (lf 126455917625396) (lf 106114751783085) (lf 106114751783085)) (lf 15638143175) (lf 193520556818464)) (node (node (lf 14966595743) (lf 3490073) (lf 14966595743) (lf 14966595743)) (node (lf 101716973658265) (lf 131956428636256) (lf 101716973658265) (lf 101716973658265)) (lf 14027448523) (lf 130857454854342)) (node (node (lf 125905692565667) (lf 3342663) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138605) (lf 972894631594852500) (lf 16980484301))) (node (node (node (lf 46732801187861) (lf 141303956185273) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094042157) (lf 3441021) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 9298167940976811344028)) (node (node (lf 87421711769747) (lf 9482770506746634698944) (lf 87421711769747) (lf 87421711769747)) (node (lf 3557187603) (lf 2080894) (lf 3557187603) (lf 3557187603)) (lf 1044953874094915720) (lf 141302345375905)) (node (node (lf 10625756950164884652056) (lf 3309863) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 94902964506261946789871642) (lf 138555109113976) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1513271052884099148) (lf 13282196226605860028456)) (node (node (lf 1324114368627269666) (lf 3359063) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 69823350956091) (lf 972895731106496662) (lf 69826438291535)))) (node (node (node (node (lf 11275534473) (lf 140203773452463) (lf 11275534473) (lf 11275534473)) (node (lf 89464347826477860678582308) (lf 3195235) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356260921) (lf 15101272217)) (node (node (lf 47830836387863) (lf 140754468700348) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243499) (lf 125354526933016) (lf 4228243499) (lf 4228243499)) (lf 14295867589) (lf 69825364418591)) (node (node (lf 4093911069) (lf 3211529) (lf 4093911069) (lf 4093911069)) (node (lf 11363464594523139899412) (lf 138551351017536) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5167996997) (lf 59930162274341)) (node (node (lf 6644080675) (lf 3473717) (lf 6644080675) (lf 6644080675)) (lf 1548349) (lf 6107586579) (lf 16712016041))) (node (node (node (lf 13825851550) (lf 141303419363561) (lf 13825851550) (lf 13825851550)) (node (lf 128105521160357) (lf 3342701) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744825) (lf 121510733373595)) (node (node (lf 10330428900450345598984) (lf 140754603065566) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1450033) (lf 131952670539816) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 140202699612367)) (node (node (lf 2214846487) (lf 3178773) (lf 2214846487) (lf 2214846487)) (node (lf 35737953542169) (lf 136353804124246) (lf 35737953542169) (lf 35737953542169)) (lf 8707854109071898132676) (lf 57731273482311)) (node (node (lf 55528357404707) (lf 3408193) (lf 55528357404707) (lf 55528357404707)) (lf 68723570810909) (lf 1531270608053633044) (lf 68727060930605))) (node (node (node (lf 12013756563) (lf 811059) (lf 12013756563) (lf 12013756563)) (node (lf 102815948431523) (lf 3375481) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 121510733455517)) (node (node (lf 7969714099905612644488) (lf 141304224751841) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607919) (lf 139650057355316) (lf 132504104607919) (lf 132504104607919)) (lf 15638077637) (lf 123710025212113)) (node (node (lf 12819095703) (lf 3244315) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184553) (lf 126459138850916) (lf 136902151184553) (lf 136902151184553)) (lf 13893198023) (lf 130857387475110)) (node (node (lf 125906229469349) (lf 3260747) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472861) (lf 52232641470535) (lf 132507057823917))) (node (node (node (lf 99516071190675) (lf 140754200363192) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686315) (lf 3359103) (lf 11879686315) (lf 11879686315)) (lf 14161600707) (lf 1826911)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550840499) (lf 119859250413626) (lf 12550840499) (lf 12550840499)) (lf 43435877294147) (lf 9445746397716005126304)) (node (node (lf 123705863954589) (lf 3457321) (lf 123705863954589) (lf 123705863954589)) (lf 11584825526706189451290) (lf 16174948559) (lf 128108608659625)) (node (node (lf 127005338427555) (lf 3490135) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705567) (lf 14564384981) (lf 13503584176538181550126))))) (node (node (node (node (node (lf 548883) (lf 140203907735783) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 3162463) (lf 1384489) (lf 1384489)) (lf 140200686117051) (lf 123709622509721)) (node (node (lf 99516339658901) (lf 25502392428) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685025453) (lf 3506559) (lf 12685025453) (lf 12685025453)) (lf 55530505150531) (lf 53332690001999)) (node (node (lf 120409073868947) (lf 3285391) (lf 120409073868947) (lf 120409073868947)) (node (lf 837768498751226002) (lf 136351925076026) (lf 837768498751226002) (lf 837768498751226002)) (lf 120410416455883) (lf 6778806307)) (node (node (lf 123705863938201) (lf 3244331) (lf 123705863938201) (lf 123705863938201)) (lf 103916399648923) (lf 16175079633) (lf 136904835915945))) (node (node (node (lf 1417373) (lf 62129856946225) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 3457381) (lf 101716168335525) (lf 101716168335525)) (lf 35738221944865) (lf 52232909905947)) (node (node (lf 118207768879251) (lf 69826438225983) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 139648178307096) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 123710025195727)) (node (node (lf 12684861595) (lf 3244301) (lf 12684861595) (lf 12684861595)) (node (lf 99517816152213) (lf 125358553464916) (lf 99517816152213) (lf 99517816152213)) (lf 12249124497688531386436) (lf 13134568226422339960868)) (node (node (lf 87650737709102135901454371) (lf 3440955) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504365) (lf 14698602707) (lf 16040681643))) (node (node (node (lf 1812127763) (lf 141303419347153) (lf 1812127763) (lf 1812127763)) (node (lf 6789194545579406164104) (lf 3408241) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728441) (lf 999920078253867210)) (node (node (lf 119307280507029) (lf 141304359002361) (lf 119307280507029) (lf 119307280507029)) (node (lf 62125695672361) (lf 102266661453876) (lf 62125695672361) (lf 62125695672361)) (lf 14027382981) (lf 8265145767599913156766)) (node (node (lf 6375596059) (lf 3326229) (lf 6375596059) (lf 6375596059)) (node (lf 35737953443865) (lf 126458467762266) (lf 35737953443865) (lf 35737953443865)) (lf 7449747535) (lf 13208364209916567371814)) (node (node (lf 55528894341157) (lf 3178821) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187741) (lf 121510599237829) (lf 16175177957))) (node (node (node (lf 46730922074131) (lf 2039929) (lf 46730922074131) (lf 46730922074131)) (node (lf 12550791339) (lf 3506553) (lf 12550791339) (lf 12550791339)) (lf 5570601027) (lf 123709890928797)) (node (node (lf 1269787) (lf 141303956250849) (lf 1269787) (lf 1269787)) (node (lf 864788446912544936) (lf 1785946) (lf 864788446912544936) (lf 864788446912544936)) (lf 15638143185) (lf 141302345490641)) (node (node (lf 35736342749209) (lf 3277089) (lf 35736342749209) (lf 35736342749209)) (node (lf 1116998273120764056) (lf 131956831289446) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 16040845519) (lf 66528037642343)) (node (node (lf 1026919682631049378) (lf 3342673) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9298023808194401697948) (lf 1540282755446259734) (lf 9298240007367613317292)))) (node (node (node (node (lf 1597587) (lf 140203907735727) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 3375457) (lf 31339370061861) (lf 31339370061861)) (lf 140200551866527) (lf 15101272277)) (node (node (lf 810733705035423890) (lf 208915598770236) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 15906349229) (lf 1245208) (lf 15906349229) (lf 15906349229)) (lf 1459221259950268482) (lf 69825498701855)) (node (node (lf 981886983818403986) (lf 3416479) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 29140480991253) (lf 117660629778496) (lf 29140480991253) (lf 29140480991253)) (lf 120410416439491) (lf 1876069)) (node (node (lf 1008894837821505688) (lf 3211569) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 105015911211163) (lf 6107603027) (lf 132506789388457))) (node (node (node (lf 385055) (lf 13577312605488510992464) (lf 385055) (lf 385055)) (node (lf 97318121824393) (lf 3408231) (lf 97318121824393) (lf 97318121824393)) (lf 11806208975238511067168) (lf 1558297154224209946)) (node (node (lf 117657945956498) (lf 1720444884026638398) (lf 117657945956498) (lf 117657945956498)) (node (lf 11745452199) (lf 105564391079976) (lf 11745452199) (lf 11745452199)) (lf 1468229558850871362) (lf 140202833862871)) (node (node (lf 14832378013) (lf 3162383) (lf 14832378013) (lf 14832378013)) (node (lf 846777897163571364) (lf 138552693194836) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906480331) (lf 130307497435301)) (node (node (lf 11476983971) (lf 3277117) (lf 11476983971) (lf 11476983971)) (lf 68723570860061) (lf 14698569875) (lf 15839346858))) (node (node (node (lf 10134659219) (lf 9445818464107210014928) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034123400) (lf 3506545) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115288670369) (lf 999919527894007962)) (node (node (lf 88520954912905) (lf 141304358969585) (lf 88520954912905) (lf 88520954912905)) (node (lf 11216124826914795126824) (lf 119858847760436) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 14564335815) (lf 1843297)) (node (node (lf 10805829787) (lf 3277079) (lf 10805829787) (lf 10805829787)) (node (lf 106115288703145) (lf 139652607492186) (lf 106115288703145) (lf 106115288703145)) (lf 6375989319) (lf 131407277777095)) (node (node (lf 99517145063587) (lf 3162439) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 990910679573217476) (lf 16980484325))) (node (node (node (lf 29139004497941) (lf 206716307046456) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703019) (lf 3375485) (lf 3288703019) (lf 3288703019)) (lf 6644359235) (lf 139103053717661)) (node (node (lf 50031738707987) (lf 9482770506747171700960) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466419) (lf 1966192) (lf 1466419) (lf 1466419)) (lf 1044953874766020804) (lf 141302345474265)) (node (node (lf 53330676293661) (lf 3227941) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638710399003) (lf 136355548954736) (lf 34638710399003) (lf 34638710399003)) (lf 62128917192783) (lf 62129454227497)) (node (node (lf 56628003282983) (lf 3473749) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 999917878962176198) (lf 62129856897071)))) (node (node (node (node (lf 17716936713) (lf 17114718415) (lf 17716936713) (lf 17716936713)) (node (lf 57727112224777) (lf 3490145) (lf 57727112224777) (lf 57727112224777)) (lf 1144019871287591070) (lf 14564368537)) (node (node (lf 954862087519273109) (lf 139104127525053) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3288719399) (lf 117657945423896) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 69825364451407)) (node (node (lf 1946378261) (lf 3547567) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608782372) (lf 126456722931776) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 981897982156300482) (lf 55531981545509)) (node (node (lf 1335331) (lf 3375413) (lf 1335331) (lf 1335331)) (lf 855787295844155546) (lf 5839151171) (lf 16712081641))) (node (node (node (lf 1433759) (lf 13577312604388730732592) (lf 1433759) (lf 1433759)) (node (lf 97318121808009) (lf 3178861) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744829) (lf 122610379350219)) (node (node (lf 18143619768341) (lf 141304358887615) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452263) (lf 123156577386536) (lf 16040452263) (lf 16040452263)) (lf 14430101703) (lf 122610245099727)) (node (node (lf 8117414157133615939732) (lf 3293455) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 846777897163456660) (lf 125358687682646) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738501) (lf 129757741613220)) (node (node (lf 1351717) (lf 3309887) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 186922681647172) (lf 62129722662989))) (node (node (node (lf 10403111059) (lf 9445818464106941382832) (lf 10403111059) (lf 10403111059)) (node (lf 1342097980676988962) (lf 3506547) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9445602264933595545776) (lf 123709890977949)) (node (node (lf 119309428007061) (lf 141304358904001) (lf 119309428007061) (lf 119309428007061)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (lf 14564253833) (lf 1585320401457250336)) (node (node (lf 10671579287) (lf 3522841) (lf 10671579287) (lf 10671579287)) (node (lf 136901614280873) (lf 136354475212896) (lf 136901614280873) (lf 136901614280873)) (lf 14027448519) (lf 130857454854310)) (node (node (lf 125906229436579) (lf 3162443) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138589) (lf 990909030104334484) (lf 16980484269))) (node (node (node (lf 10182836931263069331474) (lf 141303956054201) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7315267629) (lf 3473789) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 9298167940976811278492)) (node (node (lf 102815008792731) (lf 9482770504547611443392) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840803) (lf 105565599039546) (lf 3959840803) (lf 3959840803)) (lf 1044953874766020744) (lf 9445746397716005191888)) (node (node (lf 10625756967207516225564) (lf 3375401) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11584834534455804051498) (lf 139654620758136) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14027448525) (lf 132506789404901)) (node (node (lf 96218610196643) (lf 3408215) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956079) (lf 999917878962077846) (lf 69826438291503)))) (node (node (node (node (lf 368669) (lf 9372026984762097385646) (lf 368669) (lf 368669)) (node (lf 89464347826474012186542088) (lf 3228003) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356260897) (lf 136904298930329)) (node (node (lf 47830836371475) (lf 1153060608667254972) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449468971) (lf 126454038577176) (lf 7449468971) (lf 7449468971)) (lf 15369609413) (lf 105784551419033653416149022)) (node (node (lf 4093878293) (lf 3227913) (lf 4093878293) (lf 4093878293)) (node (lf 11363464596172608667668) (lf 139650862661696) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 13134568226422340206660)) (node (node (lf 2886000675) (lf 3506485) (lf 2886000675) (lf 2886000675)) (lf 35738222026805) (lf 14430150867) (lf 9150666052579048063144))) (node (node (node (lf 1204243) (lf 132507192074417) (lf 1204243) (lf 1204243)) (node (lf 128104447385737) (lf 3162479) (lf 128104447385737) (lf 128104447385737)) (lf 106115691323553) (lf 122610245066955)) (node (node (lf 10330428900450345582600) (lf 140754603065534) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35737416622121) (lf 136350717116456) (lf 35737416622121) (lf 35737416622121)) (lf 127007486173379) (lf 140202699612319)) (node (node (lf 4228128799) (lf 3195157) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023605) (lf 138552827412566) (lf 66524816023605) (lf 66524816023605)) (lf 1695823) (lf 61029942616135)) (node (node (lf 55528894275619) (lf 3440961) (lf 55528894275619) (lf 55528894275619)) (lf 95507501207548606221221916) (lf 186922681532436) (lf 68726792429645))) (node (node (node (lf 14161240211) (lf 679987) (lf 14161240211) (lf 14161240211)) (node (lf 11611234467) (lf 3408249) (lf 11611234467) (lf 11611234467)) (lf 9445602263833815416992) (lf 139103053766861)) (node (node (lf 7969822190145161576596) (lf 141304224751809) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751766697) (lf 1523770) (lf 106114751766697) (lf 106114751766697)) (lf 14027366537) (lf 141302345490653)) (node (node (lf 14966579351) (lf 3277083) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184537) (lf 131956697071716) (lf 136902151184537) (lf 136902151184537)) (lf 14966972619) (lf 1908841)) (node (node (lf 125906229502117) (lf 3342667) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 52232641372183) (lf 139104396091597))) (node (node (node (lf 117108257235091) (lf 140754200232120) (lf 117108257235091) (lf 117108257235091)) (node (lf 11611234469) (lf 3383707) (lf 11611234469) (lf 11611234469)) (lf 14161633475) (lf 53332690034775)) (node (node (lf 120409073885339) (lf 3195139) (lf 120409073885339) (lf 120409073885339)) (node (lf 12148170915) (lf 123157785346106) (lf 12148170915) (lf 12148170915)) (lf 50032947060803) (lf 9445746397715736690848)) (node (node (lf 106113677910169) (lf 3506473) (lf 106113677910169) (lf 106113677910169)) (lf 11584834533905444192282) (lf 132506252353743) (lf 136905372803303)) (node (node (lf 95668787273890) (lf 3359067) (lf 95668787273890) (lf 95668787273890)) (lf 11732417495893935505438) (lf 136903762043093) (lf 16175194343))))) (node (node (node (node (node (lf 548899) (lf 132507192058063) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 3277151) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117039) (lf 16711885015)) (node (node (lf 117108525703317) (lf 208915598770236) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906250925) (lf 3539327) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 69825498701911)) (node (node (lf 837756402579759250) (lf 3293443) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 138550948364346) (lf 1482805) (lf 1482805)) (lf 13893214411) (lf 6913024067)) (node (node (lf 123708011454621) (lf 3260715) (lf 123708011454621) (lf 123708011454621)) (lf 103916399583387) (lf 1080987069898670284) (lf 15638257833))) (node (node (node (lf 1679517) (lf 62129856913489) (lf 1679517) (lf 1679517)) (node (lf 92919941079177) (lf 3506533) (lf 92919941079177) (lf 92919941079177)) (lf 11806208975238779568176) (lf 1558297154224275530)) (node (node (lf 118208171548823) (lf 210015244632158) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702695) (lf 98967321215016) (lf 11879702695) (lf 11879702695)) (lf 56630687883331) (lf 140202833862875)) (node (node (lf 14832345243) (lf 3260685) (lf 14832345243) (lf 14832345243)) (node (lf 103916265447589) (lf 126458065109076) (lf 103916265447589) (lf 103916265447589)) (lf 14027432139) (lf 130307766132933)) (node (node (lf 11208532131) (lf 3506491) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 14430134467) (lf 15973843146))) (node (node (node (lf 3422740499) (lf 141303419347121) (lf 3422740499) (lf 3422740499)) (node (lf 8560118009301034123428) (lf 3441009) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557105825) (lf 999920078253867162)) (node (node (lf 101715631349911) (lf 141304359002353) (lf 101715631349911) (lf 101715631349911)) (node (lf 62126769446957) (lf 105565196386356) (lf 62126769446957) (lf 62126769446957)) (lf 14564253893) (lf 9371954918371161194654)) (node (node (lf 4228112407) (lf 3162391) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023593) (lf 131956025983066) (lf 66524816023593) (lf 66524816023593)) (lf 5302214727) (lf 108202919607636519910162470)) (node (node (lf 10773132750418941878306) (lf 3195205) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139101174472891) (lf 121510599237781) (lf 16980517101))) (node (node (node (lf 29139004465171) (lf 25233924200) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550758563) (lf 3539321) (lf 12550758563) (lf 12550758563)) (lf 6644342851) (lf 139103322218701)) (node (node (lf 50031738724379) (lf 141303956250817) (lf 50031738724379) (lf 50031738724379)) (node (lf 1080961229026328744) (lf 1835104) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14564335753) (lf 123710025113761)) (node (node (lf 53328528793625) (lf 3326241) (lf 53328528793625) (lf 53328528793625)) (node (lf 1116994424494424216) (lf 136354877866086) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 8781650092566125297862) (lf 62129454243881)) (node (node (lf 1026919682631073957) (lf 3375445) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9298023808194401632412) (lf 12617996332616565440534) (lf 1957999)))) (node (node (node (node (lf 1597603) (lf 17114718439) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 3408225) (lf 26940786647049) (lf 26940786647049)) (lf 864796144299262110) (lf 136904298930389)) (node (node (lf 954848893111279762) (lf 141304224653533) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8707709976289488486564) (lf 102264782405656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13758931139) (lf 52232909938767)) (node (node (lf 981886983952621714) (lf 3449251) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33538930286613) (lf 119859653066816) (lf 33538930286613) (lf 33538930286613)) (lf 13893198019) (lf 59930430972003)) (node (node (lf 1008911880453079196) (lf 3260721) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 102816351084699) (lf 5704933443) (lf 16712016101))) (node (node (node (lf 647199) (lf 13577312605488510992432) (lf 647199) (lf 647199)) (node (lf 101716168335497) (lf 3424615) (lf 101716168335497) (lf 101716168335497)) (lf 11806208974138999439392) (lf 1558295504352788506)) (node (node (lf 117658348617879) (lf 1720444884026638398) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819226795) (lf 116559507521576) (lf 12819226795) (lf 12819226795)) (lf 13893165251) (lf 123710025162911)) (node (node (lf 12684861589) (lf 3211535) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163571348) (lf 139652204838996) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432133) (lf 129757943210180)) (node (node (lf 12013854883) (lf 3309885) (lf 12013854883) (lf 12013854883)) (lf 35738221977645) (lf 8043744303020015894674) (lf 15973564586))) (node (node (node (lf 10403094675) (lf 9445818464107210014896) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034107016) (lf 3359091) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197695649) (lf 123709890978005)) (node (node (lf 101715631349909) (lf 141304358969569) (lf 101715631349909) (lf 101715631349909)) (node (lf 11216124835161333678124) (lf 123157382692916) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 15638077639) (lf 53332689952801)) (node (node (lf 10805829783) (lf 3326231) (lf 10805829783) (lf 10805829783)) (node (lf 106115288703129) (lf 125359358771296) (lf 106115288703129) (lf 106115288703129)) (lf 7449731143) (lf 131407277777063)) (node (node (lf 125905424130211) (lf 3211591) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 8117540287063797563540) (lf 15906676941))) (node (node (node (lf 46731190542357) (lf 206716307046456) (lf 46731190542357) (lf 46731190542357)) (node (lf 3020251173) (lf 3391869) (lf 3020251173) (lf 3020251173)) (lf 6644392003) (lf 9298167940976811344076)) (node (node (lf 10404224882845128286226) (lf 9482770506747171700928) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959857203) (lf 2031736) (lf 3959857203) (lf 3959857203)) (lf 972891882010476680) (lf 141302345474257)) (node (node (lf 53330676293657) (lf 3211559) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064487963) (lf 138554572243056) (lf 33539064487963) (lf 33539064487963)) (lf 62128917192781) (lf 66527500738601)) (node (node (lf 56628003266595) (lf 3490133) (lf 56628003266595) (lf 56628003266595)) (lf 35738356244527) (lf 8191327264458147414166) (lf 69826572574799)))) (node (node (node (node (lf 17717067785) (lf 17114718383) (lf 17717067785) (lf 17717067785)) (node (lf 57728186064937) (lf 3514795) (lf 57728186064937) (lf 57728186064937)) (lf 1144019321196232862) (lf 136903762026649)) (node (node (lf 1237015) (lf 140754468831452) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 119856968712216) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 69825364451359)) (node (node (lf 4093878299) (lf 3383707) (lf 4093878299) (lf 4093878299)) (node (lf 11363464596172608782356) (lf 131954281152576) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1679437) (lf 59930430971973)) (node (node (lf 2617548835) (lf 3391797) (lf 2617548835) (lf 2617548835)) (lf 846779546229620890) (lf 5839151123) (lf 136905372803241))) (node (node (node (lf 1695903) (lf 141303419363565) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 3195245) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389105) (lf 122610379350171)) (node (node (lf 18143619768329) (lf 141304358756543) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040583343) (lf 125355600674856) (lf 16040583343) (lf 16040583343)) (lf 15503843527) (lf 140202699612375)) (node (node (lf 1302559) (lf 3326223) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 126458199326806) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 1062977070777794724)) (node (node (lf 29139809902627) (lf 3350935) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311901) (lf 186922681647124) (lf 62129722662957))) (node (node (node (lf 12013723795) (lf 9445818463007429755056) (lf 12013723795) (lf 12013723795)) (node (lf 102816082665643) (lf 3539315) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545760) (lf 121510733455565)) (node (node (lf 101715631349897) (lf 141304358772929) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783081) (lf 136351522422836) (lf 106114751783081) (lf 106114751783081)) (lf 15637995657) (lf 1585320401457250336)) (node (node (lf 12819095707) (lf 3162395) (lf 12819095707) (lf 12819095707)) (node (lf 136901614280857) (lf 138553498501216) (lf 136901614280857) (lf 136901614280857)) (lf 14966989007) (lf 1071984270166769830)) (node (node (lf 99517413531813) (lf 3195211) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 990910679573102740) (lf 139104396091621))) (node (node (node (lf 10182981046451145187346) (lf 136904835801273) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4094009381) (lf 3506557) (lf 4094009381) (lf 4094009381)) (lf 14161584323) (lf 9298154428528259072156)) (node (node (lf 120407194837147) (lf 9482761497348356702400) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840787) (lf 116560715481146) (lf 3959840787) (lf 3959840787)) (lf 1044953874766004360) (lf 8302034753247350751392)) (node (node (lf 88521357631641) (lf 3408169) (lf 88521357631641) (lf 88521357631641)) (node (lf 11584834534455804051482) (lf 139654889193596) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 132505178595533) (lf 136904835916005)) (node (node (lf 127004935774371) (lf 3424599) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956063) (lf 999917328870719638) (lf 13503521126143398363182)))) (node (node (node (node (lf 630813) (lf 1974385) (lf 630813) (lf 630813)) (node (lf 89464347826477860678582280) (lf 3375461) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356228129) (lf 16711884953)) (node (node (lf 1252017190694215698) (lf 139104060407996) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 4228243495) (lf 131951596797976) (lf 4228243495) (lf 4228243495)) (lf 15369674949) (lf 105785658228184424664121374)) (node (node (lf 10478020867438799962132) (lf 3293449) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 101716973740181) (lf 117661971955796) (lf 101716973740181) (lf 101716973740181)) (lf 5436448837) (lf 13134568226422340206628)) (node (node (lf 3422871587) (lf 3522869) (lf 3422871587) (lf 3422871587)) (lf 35738222026797) (lf 14698586323) (lf 16040960203))) (node (node (node (lf 1543675923) (lf 141303419363537) (lf 1543675923) (lf 1543675923)) (node (lf 101716705222793) (lf 3285391) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744817) (lf 122610245066907)) (node (node (lf 88520954929301) (lf 140754602934462) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695688745) (lf 138549740404776) (lf 62125695688745) (lf 62125695688745)) (lf 127008023044291) (lf 140202699579599)) (node (node (lf 6375612447) (lf 3227925) (lf 6375612447) (lf 6375612447)) (node (lf 31339638497305) (lf 139652339056726) (lf 31339638497305) (lf 31339638497305)) (lf 5436465227) (lf 61029808365639)) (node (node (lf 29140078370853) (lf 3522881) (lf 29140078370853) (lf 29140078370853)) (lf 95509714830349899919622172) (lf 119311307530389) (lf 68726792429613))) (node (node (node (lf 7748434236364146507923) (lf 203416228479026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550774955) (lf 3424633) (lf 12550774955) (lf 12550774955)) (lf 1597507) (lf 139103053766813)) (node (node (lf 7969822186296669536392) (lf 141304224686305) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030833321) (lf 1572928) (lf 132503030833321) (lf 132503030833321)) (lf 15638143173) (lf 123710025179345)) (node (node (lf 14966841503) (lf 3490077) (lf 14966841503) (lf 14966841503)) (node (lf 136901614182553) (lf 136354743648356) (lf 136901614182553) (lf 136901614182553)) (lf 16040714443) (lf 62129454243941)) (node (node (lf 810742502202319010) (lf 3391821) (lf 810742502202319010) (lf 810742502202319010)) (lf 139100905971869) (lf 1540282755446358086) (lf 139104396091565))) (node (node (node (lf 99516339626131) (lf 136904768684216) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992683) (lf 3408255) (lf 12684992683) (lf 12684992683)) (lf 945866985711370435) (lf 53332690034767)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (node (lf 12148170899) (lf 125356808634426) (lf 12148170899) (lf 12148170899)) (lf 1486230763086635074) (lf 9445746396616225063072)) (node (node (lf 123705863954585) (lf 3522857) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559987) (lf 15101206733) (lf 16175145191)) (node (node (lf 126455112851618) (lf 3391835) (lf 126455112851618) (lf 126455112851618)) (lf 11732696719070832476190) (lf 119311441764505) (lf 17114734831))))) (node (node (node (node (node (lf 141841429446674) (lf 132507192058031) (lf 141841429446674) (lf 141841429446674)) (node (lf 31338833174565) (lf 3318163) (lf 31338833174565) (lf 31338833174565)) (lf 140200686117023) (lf 14564384921)) (node (node (lf 117110136316053) (lf 25502392380) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992677) (lf 92369177608216) (lf 12684992677) (lf 12684992677)) (lf 55531042086981) (lf 53332690001951)) (node (node (lf 981871590655615122) (lf 3326211) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661834789) (lf 139650460008506) (lf 33538661834789) (lf 33538661834789)) (lf 13758980291) (lf 6913024035)) (node (node (lf 123708011454617) (lf 3309867) (lf 123708011454617) (lf 123708011454617)) (lf 105015911276715) (lf 1728595) (lf 136905372803301))) (node (node (node (lf 1679533) (lf 62129856716849) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 3539301) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779568160) (lf 12765570287405265141786)) (node (node (lf 118208171532435) (lf 210015244632126) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819243183) (lf 1376296) (lf 12819243183) (lf 12819243183)) (lf 56630687948871) (lf 123710025195679)) (node (node (lf 10805813397) (lf 3293453) (lf 10805813397) (lf 10805813397)) (node (lf 101716973625493) (lf 131955623329876) (lf 101716973625493) (lf 101716973625493)) (lf 13758980293) (lf 130307766132901)) (node (node (lf 11476967587) (lf 3522875) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 14430134419) (lf 15973843114))) (node (node (node (lf 3422773267) (lf 141303419314385) (lf 3422773267) (lf 3422773267)) (node (lf 8560081976655523119240) (lf 3457393) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728433) (lf 999920078253801626)) (node (node (lf 119307817394327) (lf 141304359002337) (lf 119307817394327) (lf 119307817394327)) (node (lf 62126769446953) (lf 116560312827956) (lf 62126769446953) (lf 62126769446953)) (lf 15637995717) (lf 9371954918371161129118)) (node (node (lf 6375596055) (lf 3211543) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023577) (lf 136354072559706) (lf 66524816023577) (lf 66524816023577)) (lf 6375989323) (lf 13208337187768711561254)) (node (node (lf 10773348923201055662114) (lf 3227973) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 103916399665325) (lf 119311307415701) (lf 16175177933))) (node (node (node (lf 46731190509587) (lf 206716307046456) (lf 46731190509587) (lf 46731190509587)) (node (lf 837765199746654370) (lf 3187075) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 139103322218653)) (node (node (lf 32437673615379) (lf 141303956119745) (lf 32437673615379) (lf 32437673615379)) (node (lf 1080969475564880044) (lf 1867876) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 15638077577) (lf 141302345490593)) (node (node (lf 53330676293663) (lf 3457315) (lf 53330676293663) (lf 53330676293663)) (node (lf 1116998273120665752) (lf 138553901154406) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 1712209) (lf 66527500754985)) (node (node (lf 1368103) (lf 3391829) (lf 1368103) (lf 1368103)) (lf 9298010295745849426076) (lf 119311441748167) (lf 69826572574823)))) (node (node (node (node (lf 13020446866) (lf 16040911055) (lf 13020446866) (lf 13020446866)) (node (lf 57727649128485) (lf 3440993) (lf 57727649128485) (lf 57727649128485)) (lf 1144019871287689390) (lf 123709622493337)) (node (node (lf 954862087250813074) (lf 141304224653501) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1433647) (lf 105563317338136) (lf 1433647) (lf 1433647)) (lf 14295802051) (lf 69825364451415)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (node (lf 31339638464533) (lf 123158187999296) (lf 31339638464533) (lf 31339638464533)) (lf 14698537163) (lf 57731139264549)) (node (node (lf 1008911880453079192) (lf 3309873) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 855787295844221098) (lf 5704933395) (lf 136904835899561))) (node (node (node (lf 647215) (lf 13577312605488510795824) (lf 647215) (lf 647215)) (node (lf 128105521160359) (lf 3457383) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421873) (lf 12765570287405265141786)) (node (node (lf 117658348609682) (lf 1720444884026638398) (lf 117658348609682) (lf 117658348609682)) (node (lf 16040452267) (lf 117659019165736) (lf 16040452267) (lf 16040452267)) (lf 14430036163) (lf 140202833862863)) (node (node (lf 14832345237) (lf 3244303) (lf 14832345237) (lf 14832345237)) (node (lf 828761849185206420) (lf 119861129461846) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832771277) (lf 129757943210148)) (node (node (lf 12013887651) (lf 3211583) (lf 12013887651) (lf 12013887651)) (lf 35738221977629) (lf 1744981) (lf 1941613))) (node (node (node (lf 12013707411) (lf 8892402629997261095088) (lf 12013707411) (lf 12013707411)) (node (lf 1400875) (lf 3391859) (lf 1400875) (lf 1400875)) (lf 141300197630113) (lf 123709890977997)) (node (node (lf 119307817394325) (lf 141304358969537) (lf 119307817394325) (lf 119307817394325)) (node (lf 11216124835161333661736) (lf 125356405981236) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 14027382921) (lf 193520556818512)) (node (node (lf 12819112095) (lf 3424537) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184565) (lf 126458870415456) (lf 136902151184565) (lf 136902151184565)) (lf 7449862223) (lf 131407143297191)) (node (node (lf 99517413499043) (lf 3227975) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 990910679573217428) (lf 15906676909))) (node (node (node (lf 46732801155093) (lf 141303956185305) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703013) (lf 3416479) (lf 3288703013) (lf 3288703013)) (lf 97322144410151951708749891) (lf 8265136760400524181660)) (node (node (lf 10404368998033204142098) (lf 9482770506747171569856) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187619) (lf 2064508) (lf 3557187619) (lf 3557187619)) (lf 1044949476048404616) (lf 123709890896033)) (node (node (lf 10625612834976808796184) (lf 3227943) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 34638576115739) (lf 139654083887216) (lf 34638576115739) (lf 34638576115739)) (lf 1513262256791076940) (lf 66528037642281)) (node (node (lf 1324083581899038754) (lf 3539285) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 35738356244511) (lf 999917878962176150) (lf 69826572574767)))) (node (node (node (node (lf 11342651529) (lf 140203773452495) (lf 11342651529) (lf 11342651529)) (node (lf 89462576903014139050622984) (lf 3539297) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1581121) (lf 16711950553)) (node (node (lf 47830433718291) (lf 140754468831420) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449485359) (lf 123155503644696) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 69825364418639)) (node (node (lf 2214830101) (lf 3178761) (lf 2214830101) (lf 2214830101)) (node (lf 11363446580124630417428) (lf 136352327729216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448843) (lf 57731139018789)) (node (node (lf 2885984291) (lf 3424565) (lf 2885984291) (lf 2885984291)) (lf 855786745484361882) (lf 6107586627) (lf 16175145129))) (node (node (node (lf 1695919) (lf 132507192107217) (lf 1695919) (lf 1695919)) (node (lf 101716168319113) (lf 3309933) (lf 101716168319113) (lf 101716168319113)) (lf 106115691389089) (lf 121510733439179)) (node (node (lf 10330428900450345598996) (lf 140203773386943) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8781505959783715651750) (lf 126455112319016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15503909063) (lf 122610245099679)) (node (node (lf 2214846491) (lf 3391763) (lf 2214846491) (lf 2214846491)) (node (lf 35737953542185) (lf 131955757547606) (lf 35737953542185) (lf 35737953542185)) (lf 15906611405) (lf 1892455)) (node (node (lf 55528088969251) (lf 3375425) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810925) (lf 1531270608053633044) (lf 68727060930637))) (node (node (node (lf 14161207443) (lf 811091) (lf 14161207443) (lf 14161207443)) (node (lf 11745468587) (lf 3252619) (lf 11745468587) (lf 11745468587)) (lf 9445602264933595480224) (lf 139103053766869)) (node (node (lf 6789122479188201341064) (lf 141304224751857) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030849705) (lf 138550545711156) (lf 132503030849705) (lf 132503030849705)) (lf 14564335813) (lf 193520556703776)) (node (node (lf 14966579355) (lf 3195163) (lf 14966579355) (lf 14966579355)) (node (lf 106115288604825) (lf 139653010145376) (lf 106115288604825) (lf 106115288604825)) (lf 16040730831) (lf 127558852591782)) (node (node (lf 125905692598437) (lf 3244363) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 1761367) (lf 132507057823949))) (node (node (node (lf 86321931657363) (lf 140754200363224) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315365933) (lf 3539325) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 9298167940976408625308)) (node (node (lf 102814874558611) (lf 3162371) (lf 102814874558611) (lf 102814874558611)) (node (lf 11289668610479358230546) (lf 117660227125306) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 1663051) (lf 9445746397716005191840)) (node (node (lf 106113677910173) (lf 3424553) (lf 106113677910173) (lf 106113677910173)) (lf 11584834534455803985946) (lf 15101206735) (lf 15638257893)) (node (node (lf 127005338443943) (lf 3473751) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705583) (lf 123709622509781) (lf 13503584177088541343790)))) (node (node (node (node (lf 630829) (lf 62129856946281) (lf 630829) (lf 630829)) (node (lf 89464347826477860678565896) (lf 3391845) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356162593) (lf 9150593986187843240088)) (node (node (lf 1252047977422446610) (lf 1153060608667254972) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 7449468967) (lf 136349643374616) (lf 7449468967) (lf 7449468967)) (lf 125908377247941) (lf 105785658223678075989245982)) (node (node (lf 10805813403) (lf 3178765) (lf 10805813403) (lf 10805813403)) (node (lf 103915996995749) (lf 119860995244116) (lf 103915996995749) (lf 103915996995749)) (lf 7315529805) (lf 13134550210374361710628)) (node (node (lf 6644097059) (lf 3359035) (lf 6644097059) (lf 6644097059)) (lf 35738222026781) (lf 14295916739) (lf 16040960171))) (node (node (node (lf 1812111379) (lf 141303419347177) (lf 1812111379) (lf 1812111379)) (node (lf 128105521225897) (lf 3309935) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744801) (lf 122610245001371)) (node (node (lf 84122774184073) (lf 1153061708313116862) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446959) (lf 139649252048936) (lf 62126769446959) (lf 62126769446959)) (lf 127008023109831) (lf 140202699579551)) (node (node (lf 2080595991) (lf 3277077) (lf 2080595991) (lf 2080595991)) (node (lf 66524279119913) (lf 123159932829786) (lf 66524279119913) (lf 66524279119913)) (lf 5436465223) (lf 61029808136231)) (node (node (lf 55528357437477) (lf 3547567) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187765) (lf 121510330785941) (lf 13429734148748914294828))) (node (node (node (lf 1220629) (lf 1728691) (lf 1220629) (lf 1220629)) (node (lf 102816082649251) (lf 3449251) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 123709890928845)) (node (node (lf 7969822190145161576584) (lf 141304224686273) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607917) (lf 1736788) (lf 132504104607917) (lf 132504104607917)) (lf 14564237449) (lf 141302345490649)) (node (node (lf 8191210140627843104918) (lf 3178785) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864792845361676440) (lf 138553766936676) (lf 864792845361676440) (lf 864792845361676440)) (lf 14966972615) (lf 66527500755045)) (node (node (lf 1026915284316102818) (lf 3178833) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 7084401006900703232156) (lf 1540282755446358038) (lf 139104127590605))) (node (node (node (lf 117108525670547) (lf 1153058409375531192) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218155) (lf 3441023) (lf 15906218155) (lf 15906218155)) (lf 1613893) (lf 69825498701915)) (node (node (lf 120407194820755) (lf 3227907) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550824099) (lf 126456320278586) (lf 12550824099) (lf 12550824099)) (lf 1486237360290627659) (lf 6913040483)) (node (node (lf 123708011454623) (lf 3162411) (lf 123708011454623) (lf 123708011454623)) (lf 105016045559979) (lf 16174948557) (lf 132506789404841)) (node (node (lf 126455515512999) (lf 3440987) (lf 126455515512999) (lf 126455515512999)) (lf 106115691405487) (lf 15101272279) (lf 16175194319))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x225444b83d717b719745ed4d93901215e44294d9186ae061c06f4d8f8c321bea6c6c3d50659362e25a8750995f17f46574c21900e30826c4c77d0ea5361e17084529b0b0cec4344d83982221926c0c8550552212a6bfc90b141a1b426beca5b10c935ee0e58d7983e609226bbca7f1aeb33d44324d73900a1d426b8c7af0e5935be33d86d09adb19846b5c49d0ba935a663d8a5a9acf27b4433891114c5359614380289ac722646b0c8971abf19745d74d5d86aa21ea6adcc7b0b7535664418d5798de29aa6aac60910f9324e3f38c929aa71ff460d4d51922a29e468c4d4f8762221a627cc4f0bb927d652f89f497e72fcc2ee4d4d94f627c26a5c03107f624c451e89b09a8b0f741ed8d449a9307643c587c30e5d25164a28a6712bd340e2a08d029a8f0d2c66c4ca5869632926a2c7db0051280e5338a029a870be41df832a9a830d2c1708450926b2824484c031121224d269fc42b104e1b5269ec3a706e934ee2c8867b0c5133fe2d18cfe9a73279c5378a0c9a6f0f2c44e4d3582060e5a699c7d7005134c61ea889892fb244c4be4d2f8fe222924bbca5f12ed34b669288869a5712743964d298fb62152693c7d710a933f63ed8cfc9a4b2e6c4cb4d23973627a2690c7e71a3f1bfc3a04d1d8dfe1d1a68dc6ff0fce1d743a14d198d0a22a268bc6bd1a2b205c45c4d13896e1d42688cc6f1415343e29e84fc9a1b0ac401c490d921a283a5f2cbe514f1342e3bd88769a13128c3a04d07932a26e2682c6890daa340e2a188a49a030d3c43d499594de265267fc6a10bdd287e5378a1e99fb1f740144951942a2542639cb930fce31ca67dccf110cd33e63c9887699ef12642e54cf5921a2972679c98912ab299c4aa4cf194ba297c4dd4cef8f3231e2676c15d082533ae454854f114d33a61cc889899cf0be41c8492d806203bc496895794d2255a672c7b10eba30c2671ccdb13253386288864899bf17742a688a499bb1fb44524cdb922a29e44544cd985c2116266bc3cb07213356194873299a7127c0144cd18b1216da4bcc3a1110d243e4878978999f21744c98a7b14993336359850f0c95332e24985ca99931f840144cc78f0633161ac88789987200c45d4cc18cd2225265fc86b197b221c65dca5b197329bc5364cb78c0232d64738876996717ec43e4cb1869e21e2657c59b0be132b630288769957100c5d54ca98cfe22a262bcc570435329e35b85f4994b0b8422d4c9b8b3a326a651cc910625328652c8868993f0e6c1b94c9d8a22192a64dc64d0c892676489899c9933180461f4c97901600e264acc8f13cd324e48a8a79114d32464ca8c8f9216323652d886899170f5c0144c8998e221a2643c86b14b629bc4ca8316990b24444f64c8391b621ea511ca23149227aa640c31718ff27b463eca15133531ee53789e698f30d4c43e4c7797ea266263ac8dd0faa225a639c8a718e32964637ca7b14f131b63a08c6b986a2962634cc1110d5319e52e8a5f1489319635a85f498c7240c0774c6191f225fc129496f94ae25ba4cfc915133d317e48a8a5910d53176464889498b712dc6214c5798ae25e262cc77510ed315e4878a6110d531563e5889698a7184443b4c51894e17742a78740989f27d452f8a7e989b0d3c625c8e510f1312625b8756988f24bc4e7ca57139d31160188c4512591a362c8868d094e1772622c8fd1302094a621c59b0bf217c2620c8d50bfe1aac37d4c0f90d6261660789949207256c481898504a530fe4718876987b23241ea88969877256c61cca3d130930de17683a7062530d653d8a28986714cc0144c318dfe1c72617c331185b0f4c1e88028982f14a460b4c2b8b3617ec2f74c298e621cbc29a87d90051309e2b08c1c984b09943d64c2383ea1e0c3ab4c21900a00e260fc7fb0f59307615a80389837232c45c4c198a56192260bc52b11290e0e42f83830c89305620584090071304e46288b89823287c607ca6f14b5303654b806f159928be5248a2e9817017c2da4c0983661cca603c05510c1301620586bf1181300e0c8815e980304c41c84bff872205743224bfd820619125fdc40107212fe62ad803897ef121438d4bf5921e288a5f9cbe513e12fc629b87a497df1e7c458889697db1aec5f5c6b900712fa647d800697cf01a42da4be5922a27925f1c91513e217725dbc00703862eda5f0c64917bf16ac5eec5a9001d2f6e32d802897b30f3c5d74bd7879e0f340144bd5872a2f4e17f8bd18602003a5e7c7a70f5a0a2c2958028979b03ec5d74bcb918622f25e4c50900512f1e40a8bc5902600e25e1c92d17830084490c8fd12412efe47c806911ef23dc0034bbd8a221eaa5ddc06900e22ee60038bb7804223dc533891e976b1da438e4bb1976224aa5d9c9d31763299c4ef4baf8fa61f440144bad8a1e1ae43214bab85f20efc1c84ba98f622e9e1d88884974b12dc2f54ba38a1611f25d0c007006223ec534892c973f24b40184b9d91062e6e4868a70973311cc3d24b978b4a169c0074b9583ea1d5a5c9c76310cd2e463b48866971f021c2e84b8d8ec621925c5c49d03b21cc25c4cad10ec62b4a5c2cb8516f52e1e19d8adc970b2df40ec8b8395ba2e061a28aa696ff2c943b18b2696fb0cd41958b7b95ba0cec5604b7996f22d745b2875d16d52de65bc8b590ec62d6a5bcc75f0ed22d8a5bbc1210051) (ReplayFast.packedGroup 6 0x3d7e2c885dc9ebb03f40074f5b8f5e1cca7acc84d0a62214a7abc15108b13d5665c89f29e133c244154f538dfe2c8a47dc8fb000d248601089211315271e52b89c69ea3098c1c749c594d227127a7c3c5112d3d363cc8f4b8c3a21fa7a4c79910f13d1e026812101213d160d381e29e87005c06b4f418fca128c3a84f3f802e187406f4f3d8c3a21f279dc80d11812e565ca8b969e7315f437a4bb18ae22ec40184f378cfe38ca79ac85f172e3cce132838e9e6312bc2f84f2f85f20e3a796c4910e593cae0ec8d429d1f0c047474f29895e17aa793c6b511813c9615c81e704853c8e2d188609e37128c78d4f218296047c0c54f1f98d6219278ec47f1e37159c2764f19905a06cc15c82429c831ec47854a299c8228a278bc7991c1d3c563cc887c9e27143423e4f118b222c7a787c8e90b06214a786ca7f11493c2e4168f09910a3c1e65c8a429e0b126c3964f03872e0e3c0918bce9a671f646994f0185923bfe018892b1311272e53389ca9dfb20345924efb8e3a1c8c38084889df31dac6fc4ef7914e3bd61f88adc9de7167432b88991b6e3bc6321828b1ddf048c776cc1700513bae32b86d10cf62b2a774c4b50ead10460ac815d1855103e2088033081d3b9e5388a0f1d2e221a772c69911513b8e5598b5116ae2bec16383f108493b86335866900513b7e332866700513b7633f8e04847308e411b84f49db71a0c36a853f0bb93b66012802707bd3b5e3af886718d61d1a76ac32f065604b40464ed38f2a37b2527ca4f10b93b460e6872e9d9f202c20488ba9d9b0b5c40588529d970ac40fd4ec985060f7a763c8cb1d8b1e4c6564ec385da2b6a760c33715b93afe2cd85fb0b9d3af6202803898ef070463b8e189d7705642fa492b94ce24aa63bcc7706253ae60968cfc9d6f230445c840311e928ee5338a3a9d6b00c404e8931147a252a759c2ed06253ac62d98a230e3d3abe46188b89d5b232c43b4eab858e20ca754c75d0e353a9e1938730922301bc4888a749d4b18dc4304ea39a4616ca4f4ca5f13d13a8640688b89443297c510494f94be253a74fc8cf10f53a764728d009d37216c2da4e178dfe1d8470b4e998f62348472488829caf17e472b4e9782321b4274ac05902093a4e3f287a69d230d5c2284e8f80a60e42746c3eb08553a2e0b686d69d13231440188b893ef17743a08a2f13ed317e62f8a289d0f31c44524a7994f222a2742c75d1a42382c4544e838f62220c5388a5f14ba3a063b488649cff07d43a94e7d92f232ec4334e7b873232f273cc2f910c139de3ba87529ceb11fc7394a479492291a739c8651ad216ca738c2fd10c139be3c48d2a9cdb166c2f54c7d83b21de439849ed93da31f418a4e6b87e2229a734ca5b10d516b6004800d0b59399e1cd82ed062939963c488549cc71de4396492f925e00c2636cc6d10c9398628c84fc923f008448f89d394ce274c27e4a7998be29e272fc7d51bbd397623384fc9a2334443684e5b868221a2486c16d0da224344364e598dae284e50a8a129caf166c5d24e559976222a1c6c85f0a222ef41c6864a9ca71ec438d4e51874e221a727cd4d1415323e3ad886494db323c536490b921629b44414e4d8fce2292725cb910f622e72724cc3514d5391e42c87429c8b29dc4ce83129c8729e4720ca7b148138fe40d87a49c7b355c4434e3b910638e66ab88a49c6f2e744334e358fce1d8c719cd77114938c60b683b11c5f1b44716c8871c5732e45064e2981c618a2713c3991c4b1ebc44b4e2387d622ea6f9c4a31be5386e02f8e1a9c430fac41687e51175387e04083308837106c3684e1d86c2021c1b34e1b88fe174270cc1c11861385e0e0871e9c2b1f944524e138f5e1c6a623cc470061384625b87810c0a13ca707c60510f9383603783169c1729fc516ca5f145938265418c850b65381e0378d7f992a16d24f8c34710d124564f8891514161b3a4f3cd7f13cd38161a3816d10d2380e368890d921a2972700c399110d244648889ed1bd52fce5f98dea9bff27c448a8a0b0da137f60b686d09bf7353452c4df9858e20b26fbc7e5109d37d62c485b29be71f943a04df18b5604126f7c7e5117137b61a988789bd716242da4de982ca1b526f3cd830e393796608871c9bc7194444c4de187e232a26efc8c5112d26f646288949227244c4de4ddd8d0a22925cdcb9b1441376e3af88649bb3237444a4dd78f5e22725f4c77b11ae21e247dca6911f523f647e848517d137560b58bc3978600c26e9c06b062933460378cd09ba317141984dcf86760bb41cd83129b9b1e143a84dcb923e00825cecb9d14b937262c48dc780de16d247cc2f111ef23e447b4dc587d60e6422b4dc390ca01bc6dfcdbf14c5370653a8dbf990a16d26dec06f062933362d18ccc9b7700c43fa8933140e28fa455c3f1115536e653389d287c711cc29384a087c30f8c01183e09b6f16743224cc191be36d464587db198136d644c88970cd633f2693c5811a4d36ce02a80a899170f646454db18a6214b43964daf83f21d5a6d6c8071b5707e43a94da79b4e19943ef88949b4f33246d34da9830a199c37b4da7912a225c3338c8a9b4b305c2894da3917222f42038c269ae712fc6b94da18eae201c0fd4d9f8a6612826cec80710a536666ca87df0fc236626cdcd950fba1f6c6cccbdb0052365e1ec88989b2b)) (q (ReplayFast.packedGroup 6 0x410e8218ac0a0b7151482c89c105e6275a82cc6ff0e0640fa821d04315bd415e44a889920ab0f645d75043a0862b9a829c54520a3122c4e189cb11ee413e38384aaa09b0fdc1f89026a0970fdc75a504395c6410c5535049938229f2821cb3f15c22b94815c58b05da410c4f98a0d0bba177c36786d10a7e04e48158337067a251431489ff13d240f4499494582720394075816f128a0272815c53f0382162c82487010e0640f44f289ef134e267431486251d6603940758517205540f638187010dfe37ac034903ca09307042c582ed126624dc42e89ff190a267431486251bd6293475980e50a2e01bc1d1904782de41164838962a087162c1768c7b132a26fc4e085b31bd6293431486250dfe1c04381848700e201bc03480e9207e17746a68a0b0d9e1b4429e904182de13f44ec8962a07f151481ec4ab000e274281dc2ed138240e437f8335166a1e0443c503985da31ec4ca89c1062e3acc380870300e201a41d188f71b9640de24385b293af13f447f89d6a06b19ec57b5033959619ec564501994b64062818cb21205f2c7c33d8b1ca05b20345a750238e02408a801cb3f16e62d8455f8b07167a400c5968b4b15b207042c88865067e0bb452d8e7318f626544df89c1090e12142da83130c521c0c01f811320570e8c5dc502992be05ba813c58b0d9e1b44681892512c605bc08881170c5216d44f489fe99c70fc46718a4ca04b255c5cf493b867e2b1c5668acf15961db42c588651e6e296c52c8a6318f626fc6a68c6f142618a445480e907ee24ea811c703174124ee5638acd15962b242c585dd0b6a1b4431485df0a9a045c01f80b3173e24ec039502193aa13f280fc5910bbd407680e834506762a9280ecaab067e2b1280dca7f19ea40664349017954e0cfc5604a4d8736293259fd01720322cfc3478b30a03319fc3428b2ea02f2d5c59e867b1695405612b87a8a0271af435f8038a02315542af84f2a01f2aac3b58b14a01b0994781416596a62dac54f86d10d9e05a40b2900b8ada15ac5e1500989ae1374427500781120f4c1965005954e0d24545500396c21db455f5001893e1cca7ffc2af056606c27fec1f90eb13fee1328f750f4d3fe67ba87a49fef00dc2ad8ff58f5a28641334ff38efa1d427f8c76d12193fbe2af855b08f93fb60ad80ac9fd705b43694fe98abe13027f3cadb1fcb3bd44544fe382ae04127f0c6c10ac61b1c019815b10361d2c2f84fdf8ac6206c362c0330d911b0636280350d813f7641c883f0f493f6e2cf88609fb3123c2764fd782b602ba7eac76b0ede2d727e9c2fb10c13f46196833305f6077a7e7caa706862a2a7e6c2ab00713f2e5738a6715813f2600681af0a261eb27e3cfc50ce6172a7e2c5d1025e172a7e1c2fd0b42218252bc65514ad3f0617282851f7f09e43d34fbd810e036a7d6c473092629ea52ac00905fa29526d3ce5111061ec45674d218ea613443ac4c77874e1ec45338d25110929ee3d28a190fc529be3d38733140f069c5034a698ede219a533c1c1186d297e3ae8ab694af18cc32c8a19005129560408a53865e0cb414381de94a31844527c78110f929361768337149307041894a3d8a2211f251ac61114371e3443e4a198f4a09fc3d64a1582da0d0c2164a0784f60772500c1bf186127f63b08c7693f723846d349f98eba34824dac2a31f5900864da8020800f26d40034965936a25924a6c9b51299250e4da89428063281c0184905940e241248eca07123925065038940924b28f44924907947a241a480ca3d1201276651e89d8931b28f44c6492994ae24a247fca5711fd25ae52b896a9293295c4a4493d94ae24f248dca5712351c26534870893bb29a451a49d594d227524c0ca69130125a65348968927729a449d42f794ce0bda4bfca6712fd24ce52f8932938329bc527452394de148a237ca6f08dd01265378048937f29bc4fe49a194de2682498ca7b1261269e53d89fa932326fc4d34953937e254a08eca150239259e50a8a0092bb28544fc41a39492068a42eca5510b924de529885c9267294442e4931949a2172384ca190e1124a650d87088a472774291446f938211ba17bc99105ed068e4b381a2823b257408e4049926e0122018c933006124964988030804324a4010492392460082483c9250041001e4838006920b241400349019202001a47fc8ff000d3eee24e87309d331d7474c4d9b91be366a76bc6ff1dad3d361ae8f4c9f731ddc7744fb78f1e331279fc35d1e7d335e17c8cd69c331d8470c4da991c236a27dac78d1c1d3d1613d8f449f67236c7a74fb1869e350a795c34b1e553ebe3c7887c9f5b09e41734fab82da0ce42134fa9826219dc7d3c02707d13e9600b80de9f47143c3214fa18a1e1eaa7cfc57309d93e7635986429f3706941004f99878a378a7cbc4bf0eb13e563e288969f27143c3d24f918302116a7c7c5630aaa214a7c6c50f101e1e927c5c50f0ac93e2672a88689f0f19e437a4f85802e03827c1cc891bb93e063d08648932f297c4cb4a5d94be29744344f7f83ae1cba7bec11f08a93dee3e687a50a4e1cb27bcc15707213dde2c88b1c9eeb1f1c3e480289ee72ebc44b4f7184ba0e3a495c92b00613dbe28287a49edb1aac45e4f6b8772221a7b4c68b11513d9e03583b906293d9601c8f6397a63d741c849278042281c4934f618d1e) (ReplayFast.packedGroup 6 0x41a68468b529dd729fc67a908d150a244c77589a1132a0bb42d7909107e20cdc1cd8fab062a0dd41b98eb3084a03940758197037a0aec630c07518c224e281eceeb137e265438588a907e2424484088a907e2419c494c33f11520fc41fb83f9114a215c4348a5914c6353450985dd0bbe11ac39e854d20ee24bc0da8928a0330bb481e8abb156216444e09018a07b0bb477589c10b222d1c19f886914b231bc45483f121013bae52d8a7d11520fc4849493b92762b9a5a5c2bd106124ee360836912762cfc81e8b4b16922d5456b8b7116762af45ba8591211a0704671908a96972cfc5a5908916792d2e59f8b4b15b22a945668ad515961db42c88eeb10ca3cdc52d8a59137e27046a68c6f05e60bd42ee85df115215340a283f706de24bc317846711fd2d2e59f9069212a420c5a5509787f20fdc5e1509585da16444988a59212a2dcc8468abea12b2a9c1768591138229f445483f112622964849d08d2123410c58b508d867e21a2834d069167e42448469083a1062ac2848cb73157e41ec847ca4d130a3612846d08d1576410c80e8aab1aa321a41f88d5114b1423642b81c119c6410c58b833f10d2422e52d8a5914c626544df8d4d18de284c2ee85df20ee22a2834cb3f20d140f659f903d167a2cec844caaf1592338c843d0431615421605986d0a07b40f45a58ab115962d24841cce32103410c586506f920224fa836c77b10f141a65ab906d156540f6837903d15813bae2c888590e021c0c8218ac507e2346453f8a7d15022a0c4fa89a1137e291c50985dd20d23bac77086250d9e18a40b582690a2e41f60758bb8a0d3226444a83990f5e1f141ba837315a603a40758ef911fe153414d892ea07b1644176903d157e2af483489c114fa41d645483f120862aaa834c2ed0b5e1c04381904315560fc41cd8d1914fe29f454289971342244c1ba8fab01ca03ac54388f70c2a24e443d8075066a0c5281ec2ed0b2241d481e8b7520d2346281ec2ed0b2240f449889c1132629f452688a920f540f62c8907d0cd640f4454907b1dc229345d78993112e269c13e862509ee1eaa81ec7030e021bfc2c88a7f14fa27d44df903ca0ff22a4578507da0fa41ec52683370736265444a89b90f8a10941638b6ea0fb1c0c38081c105da164468c8a7f14fa265c4fa89a10bbe22641cc83191d660dd401e833d01d223ec4a3809ca0f318548295077828a0fdc452854d124a258c31486d101ca41da83acaef20ea2654526907920f7410c58d5079a0863bd283bc36b02de0cf4759507594fa2bc4839c36920863f9a838c78110ed41be5ab8b5515662b34836cce320cf2c3c821d0570cd619a44a2cbaf1916225a49dd04307d624ec4a28ada93b3256c4ec84fca0a31bfc4068afe928b41444a2505d969a416e599867b168141465708ae5205b19ec5714945a05a25145918b5d156a2d345678b3320070cfc176858910d2296c52c8a6318f627046a68efd9426177457cd03b0d9d25164a28aad163e2c745638b290b220bb419f886914b6270477e88b8928b251459c8aaf165e2b2419f81c10b16400a4a2c58915f225145528ad515961db44328a5b14b231ec6a69066928b16244a2902b95622d1c0e0833f200721a481c8a5a928b0bb42c4902b1576400c4988937141629644ae89670da2361472d85df128a18a2801d02b200622e257ccab316a62b3419f82ed10d2296c4e08af9117140b68168b2316be2d345678b3316823abc176858920b631ec4df89c10b6a16cc312846d00d2146482e85dd1a9a282c367853d20a141ae2458007139141762d985190b6a01a4236854520a1416e2c482ed13e628342ee86cf0a7e416c498893713ca259c2d9862508be14744e9c48b13a6270a82dc6cf0a7e11ac81d89e5134e18a431280eb0a2e4146828870713ad41464068b58a07711ac29f85b50b6601a428e9050a05b40b456f4efd8dfe3bf2816cae115c62b94560902b154d400e37f880d156d2be637f902c92772cfc57c903b200622a453f8a7d13d227d467a905d20d641b42c885dd0bbe416c556893b1651416e4df85b50c4a416c2d9506d967224ec557506b96ba24ec55a506585da270282ecab1168e24ee49d886895f32cfc57a8b0715fa2b0c57c8af7115241742c58a7f18f626fc4fa8df51bd618a4312848500e201a4832503b967e40ec5968b23163e2c7456388a90b220bb4834ca7f14fa27d449989bf0dfe1c04381903d8c521894075903f0bb940ee59f903d16662cf45578b2f159222a40e0858b207629f2829c35b10f540f65718589207a2b3c5b082ed115229fc53e89e913ea24cc4df85b31bd6177423586250a3201a4829503d8b1240f456c88a914fe29f44f489f520cf26fc2d98deb0bba177c312905b890e121401e905aa07b40f44548b5720562afa81ec2ed0b1229fc53e89e913ea24cc4df85dd0c4a151481e5043917a2cfc8218afb15ea2c1c57e8ac315f22bdc2c5905d18f626fc2d98deb0c521894242807100d241944ae8d4d1506282c45488a50da204ec2a482a1204a03b2832c5dd0bbe416409f89c101da418e177906191fe256282ecaf515f62be42c589f3141a29f42ee85df0d9e1b4445488a50a7e04e41508909124a27444f1895b20be18a44ff89e90b66417424387e70ae1417e09c8043022203b282ecaf515f2162c2d984850955))) (q (q (ReplayFast.packedGroup 6 0x26ec5d790e3912e0e646458b0907e210941638ec5164d3bc644c88951de21912870c1c121b7265c75983991ac5422e176862121b62c8c6cc8b0907e20e6c19b908b1151421e01f9086a1b7338c5848945a0ae196c32e8944a1a70da484c4ee39dc60dd284cc65711322254145859d1de642640968029182e1924850c04d1fc542662ce86570c22173a0ccc199158140ae3fd8750833306645724ee393222a124a0cb4f0fce2d420ccc19915e124a63e5873283330bb47718929154e250419f90990cfe1a2c3448b1f169240ac5a0886914b629645318c7b132a31bc50990d3173e24bc495895f214227048568dc70b6616d4232807100d22f0447f851d03321b5c6e7816ea15b0cfc854c2ed2159428658f833f05da16342c788ff036a373c18b8eb300e201bc1d1816f17821b5c2b68b450f12428284ccaa7067e42644348a5914c631bc50988a521b640ac5a090a9169140ae19f886914b6265450f886305da07043b6902b21bf0c5c86ec8570b621c7a86dc8a907e20fdc1fc90d1204d4266553833f163e2cac4348a5b14b2287c4ca89bf18de22a445290a916460cfc0e0876d1d660e641b588970f5e18a442b871c92832bbc4a0907321314366232848aa1af182443b887b0eea1e1c1ad8b43168a43563f38ef6a1a70fdc85488a6a14f128c4fc509995c62bb445287e511520fc4176836915be162c84c90d1219218248538a98a1a3162c176833d00de371c4f289ef134e2674314836b062942660e08605213142e619e8c80a13321ec19a8c8121322a2a640c06f1902371a4a0ca83142629f44df8a7f13d20bb41b4894116522d1c2c5867f1266371c314862501ca03ac07484f71c4a2d7485387cb112e22543d5813104fa0abc33782670a66069c3994e2588da338c38188fb000e25844ed816f0da6145c6874941928219fc58f8e25168242963c68cac9c4b29fc4cb89e905da2934712494192822c7c85c90a51681432e2c6858f11ed42e653f89e905da338c712cb0d1c4a215c6e38a9520a718248294e25838229fc53e89c10c0a265c510887710f61d6c19a871f0b620c5a4a0ca7f13d238944a090b90b16371c30290c990f62b7485ec35b151542e68528b2292832a144898a7d137e268453f899705da0fc41cd83371f560dd4759831506e6109407280eb036a06f415d8253130e260c4a080750b161894499846d11fd40f658887751625389671283350c0a21ea712c1c114fe265c7598399207a3894833c75b195940f630286ff14fa40f442b9038a07b41c45924e2594fe2884712871c9dc724a485e903d16aa2acc5a68acd1dc62d4c19f876d10ce296c4ca8a4d20cd3b8e1768ab316ae0da42fd887b066a410c58783f1149a0e6c4c98995133e31bc4dc8373114e3b8c12787e50f8a1e9a81ed03d158142062cc88fe94f30fc41a28a78a07b2bc485e892905da2a9c81e833f21022d7c5a0867f20862c441f8839b115229fc542899719ea244c18990b910cd420619f876d10ce296c4ca8a4d219219fc8408b48a193070419f82ed0eda219c52d899506262964637859b11520dac8648b490bf2432a867c71f173e14845e050cd82c21b42865c9bf1c36215c31450c983820cfc4ca83130732431644b88990cd62eba81ecae720e6338c81e875b0ed6432486390c4a0e719fc571503da0e62bbc671909119c640f42fd9070a0e72bbc67190910dfe0704176859b0bf621ec19a8e1b14fa41ca864cb71218f17ec43b50c5962e33045b54e1b943e265438f8e1b062d430e0b786d6a18307ac0f48ba0a17f0e6c18a4e879d0e219a85ec93b15dd42ee6e790b9841e109285bce5718b6344c2b1815b0d8d42d6398872d21670a240ee50b1957642545b550af858e1092856c3a3037a0c4a855c21f043a06540f8504d858e285249dc7cb1276400e7708894959716642cb80e9174124ee3f08897050e09f439987a70f56125c2ae8da4925324ec4948acb15dd3bf62c48a7f150627a44fa8efd12652b2e3858b3f214a2b2c5b98b57157e2cf4596900315b12b2e8528b3f15962c7459c8aaf165e2b24598858b067e21a452d8a5914c631ec4df8c6f142616d431488a900de03a48264acba14a2cfc56590a097c72f8c52c4af994261b3a565c75b15f22b3456a8acb21523cda57cc75b215a2be48558b52a15b1d6c5a390ab90ca296463790aa95f30bb43ad870b15f242ae45290a98fca429a57cc59114fe2a0c4f489f519ea24cc50985dd10ca2be459450a78f961e9444a8897182e427a852c78d2141428e23f81b30e6142863e58895112e1cb4299909f826219ba84eca8f1b8e2c2284cc35b1fcd24a649d892921322bba84dc913150942663c687cb0e5e225444b82871dc1425616383370849424e1ad887ea11729fc53e8a85132e26844899089862a0dd47d58427022200fc09b908781de01d4841c93d12b141ee53e88a4a0ef12743c690698f961cb281ed04316253bae3c3872e9aa31dd43a8492992761c2c59f8d5116922d5456b8b7116762af45ba859105da0cfc4348a5b14b226544df89c118de24a26a8ceeb15b22b3456a8ac920862b1480e8d509dd73bac5b98abf067e21a452d899520f6373c0d990198f9612743994eeb967e3bac59c8aaf067e322445483f1210d3bae59f8eeb1576406c83a4eeb967e406481e8a7f19ea41a4775908d168d) (ReplayFast.packedGroup 6 0x121c2dd4f4b90d2296c4ca90ef14b231bc63d88a5114e1a2c34483f71b2b24ac4978dcb0902446447f44f99ac6188427c8f4b1b2a19e434586890d0a409458b886914b63bdc45190392212446a81cc995143e0bb40e0876d21be40e288dc86914b6265487789a105da225c1cc837506e643ac88cc58f00d235fa240c58d090216ca88bccf5134540963108d6309f23654345868907e23d2c4539025133a2994889c86915d9409617683f107361884877831500d22bb44348a5b13420dd487583729b2b18847a582ed11520fe41fb83f1162e21a452d8a63132a284c87790a90da2442c0b7806f204a365418a510b92be24ac869cd030d9d40960378317036a40927a5ca7f19ea3d2c4348b169e9729fc4cb90a921de0bb4542891314fa26841f8839b131a10941ba83731d660c5415d90d289f30bb43108abb15560fc41cd84f910d2229c4548a5b0d161a244ca89a121de0c541ba837300d243aa6b1caa71ac60cdc4a28adc9ac725145538d631e960bb488586790d0a228c88b91131346357c44c839906ea038c32285a315c1445e1b48897112a19741ef827d1d25442e5538f4b2216444c53f8fe4a22b18148385113932e3acc6cac3991b29442e1b4889707323acc4c990f798de3f9a7a5c9451e9607047f286790d0a1a2c87b91098f96444c59950f7838206cc1b48897112a19741ef90f71622436c39750ff8fce2c4a87bc8970506225432e839911461a1433c81c10fca0da4885899513723eac21290ff058e442487b510b912e0a0c44a865d073206f40da81c10fca0bb4310836921de0c54034806f21fe442487b82c70fde10944dc89a106ea318c1b950f7953a43dc59b51098f0e213287fcb3321ee2a62812c8970732409286dcb11207a1e1c3f38b14a04b01bc18a899b190a284c6e385bb0da21b3c86581690a3a372a7a5c945204a0fe47a550258c422a144898a7d134229fc87f8adc9ac7358c81289451ded419e3c68876a04b436c53f4d959abe22626b1caa70382358c8848ef69ac72a9c0de81c11ac61a14344868b0cf229fc5408997148e43bc8128d9520ce440e32e8d96a0cf366488190671665409653f899721de29f44d081bd036a0bb4310902507ee0fc45858b9f0b463bc46af88970732439c18a502594fe265c87786212216409458591139abe44462d18ef0a21729fc4cb90ef14fa26840de81b505da188444b8399062a0dd41b9806901de256c61c8add150a244c21282bb04a5358e55388a514fe265c8548d6307f222941768a83142629f44d08f4b1b2a357c44c839906ea04dc3684f4b950a244c4c68adc9ac7188455388a514fe29f44d08a85122643fc4cb90ef05da358c77a910b1d660c5c1cc806f1132225c32e8f4aa21f20ac107882e9ac7188455388a514fe29f44d08a85122643fc4cb90ef05da358c1cc831506ea01a403780ef12aa257c0b78d10a20f284c3684f4ba20e443c3ad8d9915320d6c7a5510f8ed61d846cd8a9d16c6443630e9070a20f01bc3d78a83142629fc51091070e46121c82386d0a2170704884cd9915cd441e5408a472205441630284f4a2071ebc67e8d9916b64406416882b057a402a87fc99721de0bb41f8839b084a3acc18a837506e60aec16081b500d2318a87ec78710f143ee52389eaa1f301bc7d58d07062943de2d186090bde17ac05280a3020a192c23b90f5801e2ebc291c25b0f4d13e6542891314fa268453f899707360fc43108eb3131a148c27c50f38b12177a4c6c39b02ce109a291c3a305da070c1368ab506e636641f88aaa89f329fc4cb90ef150a244c53e89a105da0fc41cd9025084a0dd41b98eb3062a00bc01f819701de25644ad896b11fe263448381c7090a0b2c27c87b30ada148a878c589126543be17683a521db01c418a50d380d2065c6315025950a244c53e89a114fe265c17683f107360dd41b98315084a00fc077829120493bce0cc90d31de62bba874c31502260dd2859c7310e5a069485950e792ae26041298379007e03ba872c7c3219d43863e78732a19f1dcc397500f94b629944ca89a11226403a779cef3157e2cb45b98657067e226444a8399181e41d63e58b609de73bcc83a8b28a1231ecc2b6882aa117070437f8e190fe6433a83acaad067e422c33c868b0d121a1458e85a310d23bc452d8a6517b626544d08913201e2c241eb87d3112d403e17683f10736439a779d0751de60cfc19b90909de741d432b889521c2403c33c8ef2a01f41d41b488a907e2410c8074c0f83821db46078eb2a01f195c44c889505161ebc2ce8b1707be04b42e9847f10d21f2c3e28a5b1622403c50f90e383821c8a870c65711320e643108a7f2112265c52e8b171d6636640e08b5ca0eb195c44c88950b3a0da455d8ef120ea29fc52e901d21430f646458c170a6a192485085d2a0eb195c2ce8ef10cf241d2869c19921a62bba844ca85122629f44d08a7f132e0bb41f8839b2111434e1b490d321322cb2869c2ed0c42434c556908b0cf21a2c3448685163a168c778865b17b643948708b231b321f8458483f1073643a487188a7137626e44cb89a1062a0dd41b9803f022643ae14d892ca1d30e6c1768a7f14fa2a144cb89a11226439e18a8375084a3eac213803f02220aec03a893d125d439619a833d10f6182454850e1a11619e43428b1d0b463bc432e865b21c2)) (q (ReplayFast.packedGroup 6 0x434a6e9c2ed074a374a8d6c2ed22454426037833d05da396c52d899522120c5a89ac06f067a0bb472d916714b631ec4ca8317036a44d28d5c1e714c228bc3a451a9849e1e9a27cc8a907e20fdc1fc91a7211a298c509821683370cfc27c819aa34f0cfc434898521dd459e19f9166a34b402c86151a384a60dea5a5c7ef169546861fc83f7173d46763de8a00a3130fc4533419983322b02889c07f0265435e45483f707f2221c44186cf21a60ea428f8bc2a0830dcc1bb82f501dd408e5388a6b134e18a431280eb06de1524811893294cf0e842a1c16d084d06660cc8af089f713ec3124199954e444c0cc854315ca4654571454395ca299c19e8337067e0cd48898199208246247288a75142629ac63783f707f20fac44083690a863bd2820c3f707f20fac1b488811ca229c45358a75134e31bc5098ae30cfe229482085431611410633f89e907f20bb42c589330c4a18a42a4846d01ca16cc36886cf0a3a4102533caa715ca444c0cc919d232a45344348b47233e46548748a671682435c54a91832315435e8ca8e5114d631bc68c90d7165d46768ce919f933a29dc728519d87e20fdc1fc82ed074e3acc8548315036a2b8c33f8e5114d629d44d38c6f142646747288a75142629ac6379029a1a61b444958117205146768c280612331466e2cd85d0a33319fc86986cf173e2f0447d85170b2e18928cbc12b01c1465633f918aa3272c943f38b26a323145c367413f827e010c0775113a2262bc28c7c1490d062e7a8c6c6ff0ec21c7a8b2c14122c90a6614c8252a227444c5725187932e268a8a2cc910629444e8a2819922262a9c56f9187066a0cfc19e91892317457445451898d0a2bb48bd887aa30f461c874c2ed074e43a28c3c62105da0e9c7288a7114d6265c4cf8c6f1d6642a418a837506e6229c45481b5007e0a6c3458c62a1d33dac5388a6b132e267c87451859ed634947b351838d121a2c17683a71ca229c45358997133e31bc18a837506e6229c03090eaa227444c5535155a20e29d2136c19704da094a889c199222645541f8833d066a0fdc1fc83eb11020da477a8a8b22a61a147288a6b14ea31bc5098542a30300f42ca85dea2ff2f048698b9ea2fb24948b7893f000201d28b8c2df10a945560cc91472227444c310917722aa0e9c1768997062a3d9c75981b5215239445358a75133e31bc50983f707f20bb41d39170a2f306d41295155932e0e9c17683150c42394453a8a1322f2045c368868522a945ee2fd8615152545e67288a75142629ac637899f07ee0fe486983a7132e3acc0da82ed062a42a48b7517794e23942889ce5114e233d48895175893a1cd28b9c3f707f20bb41d3868922dd45c6869916fa1ce2e7a4b0c3f107ee0fe44b0516d893a172a8b5c5950086177a4b0c86914b626548548bc1173e1a244b05169892e172a8b2c2ed21520c54483803f12b603ba4b0ca7f141e25848b28b9ea2cf324485651659a0605bc36a5145a28a2bc28adc13b0da145160cc914522b62b928b1c2ed14e229ac4cb8933133e0dd41b981a104a6006c0de80ef22c301a418c515f99d645768a58a7c9d27093c749515b9ca229ac63788a90d121a2c45383a705da267c1b9829b06ea29c44cb89e90c422f9c4928b9f12b603bc03883190b6a065c893515980e20c62481d159036a240a8acc2ed21de0c5403480eea2930c642da81b5224d2f9e2c78be6a28b06648a4914515c9337e34b8cdea2af15342ee4c4f8d2e313c6975145954e3bd48a2833d1ca20e9c5458a6b18de29d450990d314e227d44cb89e905da455c0e0831900d2454c34285891e96177a8abd1530d0a162436785dd207624c28aaca8b1dea454e8298ae0a2932a9c8a48b5322a30cfc8a7c869229b296c8a5ccb91ca145268a29147867e2bb22a1c6d1114a1b3c0b0854308aa1164495828312be0f9c087816ea28b394453a8a1314d631bc538899713d20fdc1fc82ed074e3acc87790a9062a06d4034848121a71a248694481925612045cf419983322b02850c657112a22642ce90a11de1450e80586cea283121c5e1513f8f8a225289ecad30fce2b4289dc899112e1f845ed513992562e7c8938d7f0b66121c2428dcb00ce23ea89bc77d1a2544d64958b9f226a449c6bf513580da018c240cdcb090223ea899d13112621c7c17988fca2631c0c38088faa25f1c0c0f8512d8d0a43ca0ccc19915c944ae3e5872e8333066457751299b8e449e2c6858f11f5412e0d582669e970fe48254ef3a212373a27cc86914b6265485490ef14c6284c52c8c6f036a44247a583f907ee228c10b41999de613e40cc5125850e2f6a27cc4f915e1448e1cd90f8a2431874833511f8b122cf26b1c9ed1bd513e66b184f9223e2aec4a2901ca23f13e46b1833f066e251458b510b8c0e12dc2f844f9928a13e210bd10b02de1b420cdc2ed10d2296c4ca831700de01a485490ef14c6284c52c8c6f14c2243c4d088a711521a2c344911f1b2a24ac5cf891712be26246e5895702de03bc36b837b0ada066c00982cd042d447e14b829b053e085c1bd80ef12b2447648d8012a2330a5c14f82189b2b21a452d8c7b1b2944264348a5918de22a4344868b114e296c4ca90ef134231ec0da82ed223244242c685b3223711944e05109920223fc4ad892f01de0a6c1bd503981c60dd2812c92b1b96) (q (ReplayFast.packedGroup 6 0x66448189a522ba472a8e6ca370f7d472e45488a511ca105c57587ed1ca229c45358a75132e267c50983f707f20e9c8ded1a1130246f436891c780360bb408b811112c20c628ded1430da12696481915d02ca240c0cc88e50c4226928d6c77510f9269645288a915d61fb48cf833d186e06d485483a705da0c541fb83f9230a468480590e715f22692502c3392359240e5538165033228144818aeea1a30d6c5274ef3894638962c485dc99c71e04689490385da236c46b890319c638941f8839b066e0b1c21289bb137226dc4cb89a118de0c5475990a906ea22a44538ceb022606d40a1867f0fde45ba712c2ed16122c3433f858b1de629fc53e8a8313d224cc4df8a131b8e409c312862909ee03ac0748e2516221f2c3c691790f553bce33f82ed115222941fc83f721a21fb47798b9e99c70bb45938b45162a46f433f858b07e20e6c53e8ce3134226fc5ad83730c4a093c27b87cb0f55240e31091c714fe29f454289a11226240c8e18adc949f187452751c988d612aa481c99705da2c9c58a83f107360cdc4c684251d660dd41b990a90576240a8e3c62105da2bac7f2868b15ba0fc41cd8337058e229c21287ef137626e44cb89a121520c54759837506e600fc08981b518c547164468642a1eb18145d24a05a1ea281457751bf934e282a630c33d1ba642a45e04a058b5e05940cc88db11ae28148df8a7f14fa2a144cb891318c247048e1c3f1212b0e6c84a51c191b62b72630c9a105da2c541f8839b066e109c21283151d660dd41b990a902d60aec01f8c60a37f46fc1f89073115146fe0cc816511b60da4586867f1fcd46f65a28de1162946ee1f888a8940b06640b288db140a2a14489916715b946e627a872d09e214c48bdc5530b09281619e88d711b63bd417688a9114e33ac33f868b161a2d141cd9167140a1fbc4dd8925132e256c6e9831500c203ba87acaef237218840b285af0332236c87a9029114d43d60cc816511b618842d787e5237643d4814d02915b943d62ce86571152346433c917b0c8636dc2e785cb0a4e11cc807808500f643d45bb51bb8332059446d8add0cae18842d79029140a22a407186791b6d46e60cc816515de236c77a51b78c2245b28dacebf201e36da730ce610c8505960b28aeca3671f0c39651b184fa1e9a8d7c8fb2341059680b914f02c9469e3998a070f5545e6503872ea03701c46f5416582ca406c5764c61836a3182822c6d10d9e04e40b7856d208941a624e9068a2cf0fc485dc39b1f5542261cd90baa0530cdc844416582ca2b9205cc24f06e5027e05c8061013d375e1cc8dd6a04f0394314416595da2bbc0b28aa69cc3055c324416582ca066419f9029204e06640b28e60a28705bc89ac92512c540a6730833f1cb6296c4ca8dd314c6284c8b39029115143ae04b88fb0b26270423585dca09f13dc3d2502987ee0fe48a1500f824201340454e619cc222a20b2c16515d92816176839b1f560dd44d089b882cb2bbc502834110d2296c4ca86850cfe19e40b282ed201e2ac455785f92051403e502834110d2296c344868b0cfe19e40b285af0332459c82788a721d62cfc8078b0d11be2d143f38e57168543ae4d0867905da195c6db80e306f60dd41cc889d053619e432b859d0c8636dc344868b173e26041298511175e064c861c0f9001d413e8b3834110d2296c4ca8a61148e19fc0cc8ae30682374c33c82ed2052195c45183f10d0a1a242fc8b0b2342237c5e08b370a2a15b43b78c8b1bae20aa814c59d0cae173c6db805f02420c541cc8f4b975e2272502ca0502c9398657588df1de9281633f819915c62bbc33c86571b6e038c553833f211a296c4ca8a63142626848b386890d1616bc176900f140a229c1ba837b07320e9414d889d124a258c8d287c515d52816344868b07ee4684492896315ba260417688df15d646941d28eb312c345e41bc416582ca2b9227cc7771a2506f6176831506ea0dcc034814321d5066e1fb83f918f63d2c240892f124a00144e78a050d3616242f0904f13810596176819912c2066c45488a507f20fdc1f88165157a2ac455d8aad1556162c46f8ab90fda46844ea8e610682381a0b2c8a907e20fdc1fc84f9067a06f445490d102c913e645483f109f22cac5948b09067e237c59390278ede219c52d8a63132a284c85688a907ee0fe445287ed124a258c1f882ed218640a41d2831489f322a41f883f707f2229417684f916e22d1c58b88df16d61fb48d08ef393aa39862c59027141e28344f48933137e16cc31284651cc1066e33f868b0d122ac45a48b1f168e3bcc8b3908d234e066c53183f707e2284c4928b0d12c6237c0b78b4520161b5a884c7cb1139430e0b790b9a0161b524b0c621033225845768aa715be42e427c4961954e258456f862115da3bce344868b226a0fdc884496195be188457691a712c2066e19f908d14b62654779819a92c30cfc8468a63142633d4344868b07ee0fc477a8aef11be24ac4b08aeb12be15b486150b991520fc41fb83f9067a05940decb2b16522c2472d916711be296c5318b27132a284c6e9914282cb0cf445483f107ee0fe445282ed235e2dc458b88df16d61fb48d0895702ca0e8c0de90a92172264c2c79127133e09441bc801b01dd059619e806f0162059450789e9132e44a40da8316a35f396c89a8a631426) (ReplayFast.packedGroup 6 0x66c4fd8ce923460704904831721ba067c4e051a38cf22ccc6d4c5ff1b52385e82b8f7307ae3b7a674d20522b927ee19f867913f6303c1cc8bbf163a17fc6d48f72977f198444c49fba40a410c591419b8cf21b2c347819b13f5067e3808703177d066e19f8a6914b631ec6e4868f0d2e1a6419f8a6914b626548568a5918de3534530890f134231ec3b7819b114e1fbc0cf49fb867e27ec70b8b1f164619446744e178c161984379857d191622624fdc9fb1b322c7a4fdc60b1b5227ea44dc67916d62db419f889b166e17fc6d48e1714b6219c3b689fb16b5385e19f841705da287c4ca90ad1c2e2c9c9028b5b03821db418b886700de43740348a6114b244cc48789191316004c10f821b05260b3270bc6612346459472b8b5b08fe385c5b1489b867e0bb41b4868f24062d1432890a11b322c9c5ad81c10eda303c846839914b6226c50f899513821ebc380870321c6121c5df5207a25e2bac9038aeea41f194435086f6a40f45749038aeca41b15bc905c02113c5456617683a522b12efe17690a921de0c5c5df8dcaa413121c3d990e2a40f0bb419f876f14d2296c52c8a1f132a31bc45488a50fda410c56f920515ce070418b90dd00d244cc8d0520598aa0f644fd4ce999d2303a901c5890b222c9c8508b44a403050c62251f387e247f484d88a8a25f457489791f311da35b477a91ff223a42c64ce899514ca26e485851ff867e0cdc58b511d9ada3bd48ff87e50fce4474532891323fa2b728ffc8a714fe2a1467a8913216329a4858511d94d22c5c5b28a4d22f22d720cfc92f223a067a0ccc9bb137226dc4cb89a118de42a4759837503320dca8fec39b215d47ee5898e571615468e2ff86610b3645b289acb0d149a2d026b6c2ed0d962dac58a833f07e20e6c6b691a310ce296c52c8a65132a26846378913062a0dd41b98ceb114e109c08b8143053644d28d1cb6b162a0fc48d14d6d96d60cfc58a839b181e2d6c17691fb10ce296c4ca83151d82017c593860b1ad947ee5b591a3a11a2dac19f8a5b14ca2654844c9132111067e5cf898112ae42b419f82ed0b1243bc0de89311bd60bb41888069043603bc0cf91a2a3f301bc2db419b8d1e1a5c4ca8c7b05da43bc5f3819aa3ef182c326859d22d947d62ff8ba4a25f44bc4548a7f150a265c67a891323e22384858833f10ce0cfc3b79088a1632c5c1cd90b0a1132dac8448b14a25f0fc48978a7f19ea47c44708b17203a29a458a51f196e22db419f8a68a25f0fc41fb83f905da22943f291f316322c5c80e8b150ede1f9c3f68867162646844978a5b14c245e448d896f143e26544878b11215a070460783a5212e47c43d980130e3a44bc10d51f391c22bba8f8c1c10f660c5c38e8061226147be3a088570bb947b63bd887ca3d7478c8f4d1e51b96479e3db8882a3cb0eac44351e3875247863dc8884a3bf27d44f490f3016637aa842c9e913ea284c6f5908521e50d0e1a1816d085547763da882ca3b71c1c0f48742a2f31f2c3bb91790f4d476632291d7a01e174a8aed15d1581150e1f88542a3ab1ddc69551d3a2aa39427ddc78d1f754696367813d0dad46662b68521105546562c585b2a30b05ac3685183893a45962cd85f90b95458e37f8b68a2c317f42e7515d82ca2bc28a4c59d0cae173a89ad13502e143a64cb831482cb059457249a58382458489849618c3a286a481c927130e0e9c176896084a31edc415419999d6229c0da8143053631120b2caa712060e9c0b282ed03322694128919515be3944535899f18de0dd44548ceb114e050c86cc2ed14d6267c1b9829b06ea29c44cb8031124a2e7c4c3895b22c6163c89380ef036a4562814c78d0e5d09461288ef49d830cf46de425191ca3b048ae8adf0cfe2bac17683a71ca229c44cb8a6b133e27a434483f707f246844978957229201a403880ef06f240a4128912711fe24cc843c4650b6540a672883f900e21a241fb892512c629d450983f12349349669283149d833b047288a75142629ac63782ed074e29c44cb8adf205200740388319036a070484390d32341421e4f489c5224e24cc86c85b8a0530fc41fb83f9042d3b061fb83f9074e0bb419e91851ca229c45358a75132e267c4d38c6f142630dc18a90a9114a06d40378061164e1fb48d0919921cd258661b916512c1269648183a705da16bc4d290290cfe1a2c77a91831d8243a47288a7114d6265c4cf8315210e0dd28e8c59b0b3a2cfa8c1c2ed067a461433f9182a05316bc77a9195205222a28dec49d0ba130e62c985dc934b05944818199134a239461c91bca397082c41851bda17a2bac7288a71144246f43d88a3515cd46f63428ae114a23ed45748e1915cd45de16187b9105945ce3ad887c98731a2c33f88e5074e0bb419e918515d645747288a7114d6265c4cf8315186e42a41ba837300c206d4077895b187231bc45387ef04a5457619e82ed230a0e9c7288a7114d6265c4cf8315186e42a40da867f22e52696481915d239622943f688a907ee0fe40b28903134a06648bb8417074e39445388a6b14ea265c4cf8a132379472e0cc816511ca2baa8bbc8e52396457445483f707f20bb419e918522ee265c854900b239f394471586cea3970bb419e9185074e2d148ca8e5107f20fdc5388a6b14ea265c4d38c6f14260c5461b90a900c206d48cc49a582ca))))) (q (q (q (ReplayFast.packedGroup 6 0x303c46e83f106d220bc5888b230bee183c8508b3315322d0424084fb114920be1f8882f0cc219946458b08934b2bbc46e821112bf199c7b9448196462d042fb868f1665084e1f8806522ba12041098b7112072c5c46e8da88427084c57782ed067e0e640d08c0f07e2240c46e8b1115320f5c64581871dbe160437e490391ba0da43ea882f0cca19440988c8b07be09f414390e10f561e9c2ae84731b4920be3ea8dd884270cfc1098c0f15de31d4573421395de20741fb83f1074620bc19f82ed03821db44338a5b14c2296450f8995121e0c5c03490dd226627044b6898b0e061bfc109482f91ba0fc463a8da916211c262c5862889030fc4032848116e22ca46608b16890301948ae8481165623741f88da91611120619f83f10902303c3848aee89030e64240470991ba198444a8cc10faa2c42240c48115dd1a6e16f885089f716442ef85dd21d615348d0448191ba2efa10ac6a113f5084e0f882cd0431084646e889880cb0194553420b84da0dca0d0c06f1cb606664c2831482e71da455a409f8b12177c6fd886880cb06648ae8c9300ca2bac04f861702e60cd419b833d04160e9c17681a103821dac3d8888514e229ac5108997133e31bc38e837519e233ac0a189a5173d06860b98335066e0cf410583a705da39445388a6b13d2267c637837306ea33c44538ceb02861f9c86c8b9f0b1624cc0d090870e11082e1d382ed229629f467888a719d6082c0e0876b0f6222145388a6b1442265c4cf871d06320dcc1ba81a10e02050c01f8ba084172a2c56f84fb21b621f20b9c3a705da457c7288a7114d6265c4cf8c6f186e42a41b9837519e206d4900409f8c2e0194575809f074e3944538899714d631bc4cf8a73148e29d40b983f70d9608543db87b904161a4c8d09097130201c48e380e50239082e36581731ca229c45398a4714d6267c63782150f721edc4cb833d1146084c34b820b0421084e1098ef4842b27a445183f707f20854681892b13be082c2c5856f0a3a16ca105c3f907ee242450482ed074e46844f4869b0b1224cc10583f707f2083649590ac8417007c417417391460fdc1d382ed1ca229c45398a6b132e291c4cf8c6f21de30dc18a90a9036a01a40b9910f0f6e425c349890282e727a41fb83f91a06120204fcaeb00ca027c19e8335114619e41d382ed15be45cc7288a7114e629ac4cb8a4718de408c3478ae3223a193402f8319041620c42b38ef511ce1bca04fc06511460fc41fb83f915d60e9c17686cb15be39445388a6b132e31bc61b831500be447457186930d1e4684495892512be252c8118c611ece1edc0b9820d013d408e77b82139516239c8a9409f929e027a106c213041a3c2a565c497001d13ee473907880cb185c8c58aeb1ca201945358c6f114a1fb417683a714e2265c51083f707f22e7c27d81c10ed61ec44d2871c89f739445358c6f114a1f9c27d9117159501965358c6f114a1fb43f384fb067a0fdc1fc9117074e2b2c3d88a7114421dac0e0871d10ae29ac4cf902314421dac0e0871d0e02438c4cb82ed06322e7c4e2913100ca45f400f848895970cf419a90c910fa239c81e44fb87ee0fe41d382ed1ca229c45358997133e269c6378c37062a42a445281b50fda2e7c4c0825306f2044c01f8bc121ce23ec56584faa1ab0a0c1724211a12e456410891ca905f255c176801d0a3a16e403490e701de06841bc42159056085441750b1924e4732649c19915d6451c6498aeca11329ac4d386249b7b264453b407581d6039403a4c93a29a29a20ccc199154d31166428936936f0ce46de419b8b122ab20ccc19b05da45748589089136e2db458c83f107360cdc0cc49b78c2e2bac46c867906d244bc8b78c45136e26644c9899517ea269c63789b919e244d45868b0b21aa1a4c34a8b11173e07043b589d519262c242c592092266000c07591a389fa18b2649c8d90cc2226c6158c93017a1bda89ac3f123f9435646c8c5906d219e48978c45136e264c63790d51625324e46c8661113630ac37b804b024e022a622c33510f526de46c8c930d2a1a4c85482ed15ba0fc41cd91fd1d6626e44db81b5134231bc1b98cf11889324e586913507e247f462c89b719262d0a8b7c2ed0d321a5c3478b0d07e20e6c19b91fd137626e44db8997134231bc759831521520dd467881b5022645ba897c6510dee225444c812905160f7a88ec59d0c9a173a49ac9350d3542c68588aeb15ba445e19b91f2a163066c8ae908995de239c6d4419b83362af455d8ab921122aac80e83f1191222a467888a719d61f943f38ab7216245e455a511186e6445c43350b187360bb45c88a5b132a26846e7837306ea06ec0e19200a113066c8448abca15b277c2b75089a2ba385e4708da9a0ae199c70b4d6d8d5a1aa401c4199833247f2678c3f719d31fbc4534cc98fbe332244dc661033f166c2e7419ba25e45740cd91ff033e2db458c91f107e233c48fe419fa3fe067c6b6911d1dea42c20cfd1ff033e2dac8f98b16833f47fc0cf91f30ede29a452d8a59143e265463790ad115222943f287e70fda2c4c8bc8b11181e0e641d290c5212e4824584419fa3fe2c541f88a79115229fc54289972111066e897915d240e19e444d819b16e2067c6d48b3893f71944888419f8d1e25145a3419b95de0cfc5348a5b132a0bb450f876f22ba) (ReplayFast.packedGroup 6 0x2e7a9acc2fd05f6003c17c8ff50a5611cc23b87510eb207ec63e93578efe1f8a9aac58311d21bf29a9c52121614d460408089020d48962ce92251b6d34e603891851a7237aa9a7c56d263d485627a921509e14d36028808ea69704b40455349865e014476a5347858a2f0a61cc45f187144a6037816d261e02ec894891900294d16098812507254d0e34788a4a683184c045533f8c26036299ec8db20854cee2938512a6730a0c1735249868e492299bc12302094cd613e87aaa6670f6c770533194fe4cbe67a8b8ca65b04bc33785c90b8a13b2995c27b04cd4ca60938456a64f04ac0c55325824a041a7b3c5411ecd4c8e196833106a6077a990c69907ea22b298fc6850d9d4c764638894976f121c2428bb6a6331bfc98a9313262e4c6298dc5e10a96177a989cc3114024c4a98cd0c1173e08641398bc0a62f07ac88c8742816f02642ef813d016d4c560df9313836e2ee2988c5890b6e07049878485062e0c6c42c82f124ce1c7447f827712454c3e0dd82ef062d4c363c992faa617185c83853099ad216da983c79510fd4c163ca8c3ea33f467c61b53039022495a980c80d11754bfe46288baa5fb1dac8af52fb8c2e21da97cc3ad03860c6a97bc5910cf6177297ac0990d2243ca160c2c1037e0862979c51b09fd4bc61cd82ed13f94bbe34a88a8a5db1ff445d406b877201ac18d52eb8d2e34ba974c9f522594b9e2b384eea5cb05b405b52e3a54a216c6e352e187e64b7e1fa8bc2a5bb1a3c45452db8b2219ec2ef52d9919e21e296bc8db10f14b563b68864a5a7190c968c5630f494b3e40986b9118104ee09d813d11514b3615382e6a597230441c88bc9e170b1c1d88f0aa59332e44dc52c785e22702962c17f0de94b0e14e829308494b0636b85410ae14afe414842ca57b0f2c1984d0b91c6342a95dc3ad06264ae61378424a56f1ff447a519b8bfa466a95ac54b0e814ace15587a6a563098c3d652af856a104a956c26308120e5a955c3b1084943b61d790eca5531e0c43e52a7915233ac49a52a587624a8e0378315132e4a865388d4e93db01bc4f68dc8a53f21ec43b878f06bd4a76472879310fd4a6e6928884a533449c5cf529783f61d4a94ac8df112d4a4e3dd8882a52300fc076528f876e478242ecdfb0bc11c5e49b885d138232144ce8a5b0b6e0c5c38b886aa51b195c945c59d0ba54a2633f88a90c520fac0718390a50f12d42774d8791be361a942ce0107214a0e4e784aa98ff162c63f4437886e1bda8adc68722b526ae48389ab07754a0635d864298ff01bc63f527f9262296293ec3c5071d49ee1df838ea4f30aa417252778cf223024c6c3ef131949d61fc8f6883430d040d052738b1616d2938c8e11bc549be2158119084949b646388b8a4d714746fa5269a4ce109c08b8deaa4cf046c6f552658c0e17ba931c7ed0d122292930c6a51179497e4708898a4bb0e9c7c4525b80d20c5292cc1c3075a0c4a92bc2630f4d494e65c9253110549563fd9136a4a731ec4e087110b65494618b87190b75493e0c384589bcb1db40e08de510cd49360ae81570725492e0ac80d6a49305b421389bb19ea27c2680c8e71a01491e380870311ed4916124824d054a0b9a921c9ed0b754906304923f86ba21ea91ec2c70431368e42f86ab1b4548ee3f38f0aa4731be443786f4a3e70ce41cd91f2a46f038406e814d031948d63e287a4a2f713c48bd84f4a46705b44f38dc8a463233c45e522f8e8e0264860522d80e248ae2438485177148a64988a6aa44f203c7fa52258ab61922911c155081948863428fe6a43f1ef41d9888a833f17dc0cf521d8f9e1f34014521b86aa4866043832ca42f1e4c27a521588f2154c2605213894a129c5d0521187b60f740144c33912e22541ed83dd1865359644b88950e5e04c46b25207879a0f3c77080290a6a2252901d0990cae226444a83cd079e480629a8028a3ff162c6e351fd81f619228f9c58900de27b42db51f188e213028e6c5830df9472e0928394a38f0e4413e8396a31720ac6338866a2fb052c37a517383b21cba8b7c2c70ede20c28afc3b1066e07048a351599df2454e50f8a42a2a31ec444151479442265c89ac71d22672164189512f9156390c77c510f82a20622875c5190911439e0ec90e38f9e1f34195832f21bb04b401450d98e060bbc4994bb783762eda856c3b70f7a221274cc70305de2702514ce990f6242b43f390c9114a152c4538a2902921d7437f87b1105624ac48489df13a242842a5845f0a3a12a4342856ea1931ec46ac50ad9216290a854cbc12045428638d908d97ea29cc4414a298fce1d743d8829d052a346c514882c9b47368c2f54c7f874e0c5463f85b4a10f0d346a1503d82a602a2811c54b1ecf05245cf4da980c20bc418a4da58b9e17440988cd299271e4400b84f098eb1db44334c6189324592607c6190c162a424fdc6931a5d084e4fd8212977f0cfc60749fba2a22bb24d2c7fb0ea5240e331865f005120be3b3886689030b6401c421380ca4574109848115dd13ee67e889489033bd44718da8842701948ae8213134a2bbc1f8890307320bb419f908d181e296c4ca8315090201bc27d8619153113ee19f82ed0732423452d8995062a120403783f109f6186454744fb8faa23741eb8edf112912061cc833f05da423452d8995062606d452c8c6f1a9a)) (q (ReplayFast.packedGroup 6 0x540e8ef86d0aa03059c80554ff83ea0922a7ec6010bd553ee2af8d0ca9f31a6445481450bc953de3518038a9eb500ca79cd57237553c663789a71152229431282a10a9236eaa77c7930b06185c94e86f306b60d6400c921709e611c46cf54ed8cf61b3aa75cb13162a2c445848b0b0dfe1ec4a74c58929cf48a444154e595fa07045544fcb9f962a9aa71c337154d53860ac840ca9bf192c3218125020953760118676a9b72c043d88afca9b3014c08254b7917a52dc45c54d58dfe5352a6bc6ff1d5153563a087610eba2ae2a69d4cf0c96190c09294d18a5e19daa67c5510a4a1612a66c3e30c96190c09285330ced532e0b689e71b8d4b96037833925c9532609683e8a98f093c3d654c58d7a530e40988b8a983205445d54bf898252f627884f30a5a1282a5dca05154152e6153824aa96f056461354b583663392a59c47f09e152c600b824ca95f005c12553c1856600e297ed2091525488697e8ab6a077215c81d4213860a084a7f8c41724410196450806482cb0c140b24671868a3fc2336c66d004a19c2109c20304250196182806482cb22840b252f18a024f0263fc2ed18fd379619f8de4921b0d1c48652a5866e4bc2904c339254941663b5920894031d84500503f88ce40fa236c46d20b13fde2b18ff6a33b1d848ce5377900e4ddaa56c80d0eb1226e2fb889aa1d71184875504b8556412a995c1a7265540f6029903ca95711fc27554a989e2154c27a4d8b9b1600e2a53c80d0f4d52965958b75225a2ceaa51c1dd0e6552861e28898a93f12742e94c95992a16caa4ec05f0659526e00481d31da9526602f85baa92f0bfc430549582ce3752a49c59b10c1524633f86cea91f31ec6fa406180c20c5aa46c5d329170c8c430447b88f6144aa44c0090115521e30384f494db29b4441508594e2421453a54858f0e3132a41cbc11ecd52062d68860a8ff0e9c94d547d8d1234baa3dc08706a20cbaa3cc3a7110951de0ec947586960caaa39c1ad03f551c60fd946f835a2182a36c1a503f551ae4729092a8d3233c83c5467834e077a684cd0909d9519630985cea8c709943d35461810e0cc2632c5a318c9457e1d8915f14e22212a2fc009012137ee4328dfb25b551761a88613010e3e1289aca1f132a44d293bd2770da1516e3fe88d328b3100c45d54578f3213d2a2ac479098151460049450a8a723246985451834a3b52a27c00d094151364df8624a8971c0c0ca871c9b13200c6c454498fe6229c14e9432a88f11fc38d4e7b9cf62192a22c00b0115510e71e88a6a88338ac441543f8d0a16242ee8f55110550f690b91f109e550ee4ca831aa873147c36b543784e20b2aa1ac919002550ce37f8742a5c70ce49715431834a077aa17c34518e950b63da8dcaa857169c4305429809e2182604c7af1811509e0818db69f5b125c7d654259152508e0a285dea8431f941f588a6903f279463d89e918de296c53888a510ca207c441541f8b1239caa0ec3b5110d506e0718ce6a68f0afc9a3541989ee1ebc3d254178eea21e2a0ad2530915504e20981ab072d50469ad8426a81f0ecc3dc8f88a81b01bc18d540b81321a642ef51578a9e455a66fcd4d18de337a5fec5ab17f950260e98330a80f29fc53e89e9197235c42d954059a4649caa01c3a1110950062a0854f10554ffe28886429c43388421253fd88ea218295fd2bf0da9208e4118428a7f709cc21253f9918e22629fbc7af104622741cc8424a7eb2194608871e9bb31f146ec53f382060e529f8c3a706294fbe1008242a7db0ec418a520ba41615c29f5c9e10ae142863d890a0a7d328b43a053e78d8e17ba9f2c16d1a214f8e0818648a7c3382c45353df943e27ca9eec057180d4f6e02f8d7ea7b3128c81553d786ae037a9eac59f22d14f4e23f872c9ae311fc6b88882a7a3037c070804b015d4f3e04385cea79b07d412353cb8e3e216418b53c989e647c427a53c7898211dc3d253c580624f0e4b881eea7831f3424a87a50ac211f29dfc3a115b54ef6170884ca6af1de49ab4f2f87963cba9ddca852773244c21253b7801602329dac2650f554eb6197832b025a4eb29d9c2f906564ec61e383c900514ebe17d832f06561cbc398812d0a6a4eb61458028a7571d6c9d4c72f0e62439c9d3c2fb274b0bf49d1c491001d4e8634288a50bba1534255539f84c620543d3539d80724e6e131838f056a1e9a9ccc15d00714e5e080803899d30a54674522f8f0631e28f7cc351a9a47bc2ee85e30fe2215c2c98595245d47be61a8d4d23dd4e561a9835500314e4e00c84eea7230d3c85e8dc9158129a61638a69271f319c416538d8b3617ec2e5538b8a6e04c401450818b2e42029c4c2f924314e1e4df86250e1222a42a48141007e044c1508925125e2e7c4ad88ff226203b417989c0a70b19fc4328a5b14b2298c79b8e73137e31bc50984870e1222a486986cf02820a845d85383a6fe199c76f8cfd27030f3444b537f913222541e78cfca6fb2ebc1ee8898a6f728844cb91330e3d4de62c1860b0de54dde3bf937583ee1d4a9b9c8e526e611540bb8028a6e7239416f8452a6e312c43ab536f80721afc9b6c40711794dae46493699032101445d5367919e331a9b2ce5718b6056c05453638ec61dbc5748c7d154d4d8646f82e110a94d7e5368886a6bb0bec17e800ea6b7229c675813b052e) (q (ReplayFast.packedGroup 6 0x160c6c756978c1659e2b4ac2f512615a4e9ae8860ad231d443ac877903f55a3e2d380a70be95a367e9800ead1717f4b4180870b9e14cc77092112d1307541995687814a00e2b42d5c50bfa4f3a1fec9b307f95a0e043919aaa03540421556818ef21d4a83ec0e520f959fe1a290aeac7b12dcb1e567d87c613bab3dd0131cad35164628d44acf31ddcaa75677874e51e46de8374aceb17e4aa7567392aa03b262ecc5d11320f6466452ff90164bfaa99c5f92a6559c62e88fc5011559be36f86db0b9559b6357926cacd70b541215669940a2a6aad4c8172b51599e25e800eaccb0ec42135663a7821d5ab30c4bd0eb1597e1538850983b158c0ae8c1cacbb1694007565b902259664078038acaf214c425828505c525ae4b58922acab1444aad53b9858e4ee453b5653897e00e2b28c76f156d33ee3b78cfb068557ee1d08a672bf626e2b27c12f0119593600c84f2ac9757142e756498496092414082e6ac8f204c46056458052127c2e556439daa0234b20c02303bd58fe14082e4ac7b1e143aa563b8c1e240c2e7563983a60cbab1bccbb12f158d640b8819007158ce80985a50be958c625985f2aa931a9caa4562f900258b616b884eac5706b40d48246ac530bec00756278a6e236cb13845708a604ac1ad802904fe0e4c1c78f2102960c043288106ac4f14dc1428029268a0a8c3e282e4ac4b0d64229845505b604ac0145623880e22ea42ec58910ba2192b10c0830659587e1e58d37065a020c67e441b8d0a587c443962110d229645318c6f1426106c68c56218d0a10642108d111a31587e3428a7114d629d467a8c6f142621a468c841d0da12126424883f051958762c58d7ea4033afc9c6812d24012f265e48644ac3716746db8bc98c8603ec5e456198f5a585e50c904aac2b16ac00756138c3a3572b08c4251a0e0c4ab07c8e51d8958362fd8e6cac170f347b853f98cc24fe2887ca8b068e2b726dac6fd221e1bca6a2cdb51a8a4ccab04c6110f263ab2999c89726662252b03c76f231558163c092d6ac07073439856018cc63dd2affcb370fce2cd2afeccb912f157ee65c888686870b1c1a155f983960caaafbc8991a8a2252afac1d30e6557ce52d8a59197231bc67895f32bea1fb434988a4abeb0fe48f4d1e323d157ce52c8c6f19e2296c65c91e3115233ac34a91e9925647a2af8c55b0f4957be2b186b12bdb205401c55eb803213b2af4c2610071579e0ae86af1d7957964649042abc7217c0e783db066144461f89110a003578c1ed83dd2001578e42f83312bb616fc664889cabc309941cb55df908e1bdaaeec39502aa041aaedc85f01120cc2aecc3c3078200a2aebc7771b1557565eb889caba7226444a83cf199140060148cc92001574661287a717b20a2c29587e2ab972314ae58db5079a3b82ae7c47f0ba95736132800eab9723149bf55c986563874198538391ba4e0aae3caaf068a2c2aae2c59b15c1570e4538ceb1b754fee13b93faa57309d495c55c1820e00a40aa83cd04b20e3aadfc563007156f61c59558ab770cd41979016ab731ffc4008038ab6f01eca3255b5ab6a2ad43b38b58ab6b1d7c3b68ab6ab672d7c3b68abcab6309dc4d55325872a0e3c0aa9324ab5f162493f8868ab5b1d7c0e18c3104ee0c4aad5c77d100a56a625a8754ab4f1bfc3af871aab4b1f143d455a38cb2195401455a190be167c2d0959f865e56760e5800eab370d1c436559986762e4aacbc28703c5565619c8da8ab270a2419855918d7600e2ac7c6791179563629a85370ba5562e0ec91730e6214d49d655898b4e02a2ac3c8e31d89561664492dcab070a1c09883e4ab030a2c1448332aaff020c1a68fd0aafb21945318a1314b231bc52d8cb90d0a16246ee8f6b0da2370c86988a902760a848a1557b8f0213bc275861d003155e65d787a6aaef17ac2fa860701510e061e783cd070200a45ed85090c8d4eae0ec93aaaaeb3c1c41555738aba55c62d1864b18ca190cab7c12529b155b65748aed171a2baaab5c04b015155a6204838f055e23027bcc15d1ef1559e3ab87512acb0acc0fd556380160024250802703c555869fa886510ae1bfc898870114b227346378d4d2741557e30585ce9c1722b47059432aabb21ac576555b8f561e941578266a3bb0b148ee5559855a099aaabd37d15c6555632d865d24223dca9bed37d1129554e097832caaa3236c4a2554f893a45b439687311f8a14dcaa6c28900514c1e1ac88e5260d552e2ac84770a25552628480290ca603d432255478f0a3122aa2c1cd1ffd550e17f800eaa832064460553f8bfe1bda9c2c75f1e6e162c3f39384a9b3054ca6c553d8dee210c37a552f82ba54baa9dc7770ea554e607d8394aa6f09743d355358ebe2b42a99c4b30bd552be3cb94aeaa63005c9e8552f82aa1912a7bc15d29ed54b647493bcaa570b142125529830e1beaa93c4eb09de549600b861ea52318b431281432521548e3579521901222e2a8fc79710a954762038ebcaa370b7c22d5519814e003aa8bca7113d237d2a8ac15900b9544e342858914fe29f454189e913ea32e45098df51bd617744418887263e121c08d84a70f7a482aa20c853109a159c3d794410d9d50f6a1e823d847a0062a88c35d1f09543e050800eaa1b4574561550b94522b4aa84c27905c5541e37281851eea2142a82c04701d9) (ReplayFast.packedGroup 6 0x123c6de97952ac21e643c0978f006a00cc0ac81552ef6148c007805d05fa5c5aab0c64d0cae568c2ce83eb0eb65e3c01a803302b20554bcd800f0076017417e97a50f0a5d748ae8afd15ee2becba79561160d5e96bd297a790ca5e265ae8b650dfe5e22bd2caef14b231bc52d8cb911065cb4a6d8da716dd5e6e29187e510361e147e9915d160a2bdc57d8b0729b61a1471d4fa184b63e8401c57958c9a16743cb97a12493457456d4dbdad865dfc24785c909b2138426e84c72f2a36f42038405178a5e6a6dec59d0eb649243cc8dbd056a22cc20694e110f6053c06c97a106bd5e8e7e1800e9b7b568c32b859d07d6148c45c88712f4605640aa800f00ba295417587a7049e2bbc5608adb074e39446de8372af475c9420652498cae19342ce83eb11ea22e415a840d29c2053c06c92492f433f0cb465249af422c145aa8b1916e22b5c550839b24915e86bd08afb15e62a345818ac307624922bd0d79f110e32e4b64579f874e0e84562579d80ba003abcdcf8b00715e6637f90a0af2b5b0c26c84e109ba14cc23f87fd1732128432685c90cae568c291979511a61a6abcac7fd18361df43cb83eb0eb65c9420694e1029e03641b3800f14aa5e5cbca8aeeaf2f40747e78b16af2b55744dd8a712e0e5e4cbca86ff10ce4fd452d974f132a3f2abcacb0312f22c5abc9cafd12f22c42aaeccf52ab95e4626385a32f221ad426e85eaaf235b0cbc8815d0c665c8420a5791898e13742f981592f1f5c9420a578d985a0cb2b2fc2b52cbd5e2e2f994d90c955e265ae8b7121422daabc3c0370829414e46d9052af0b2c8ca0f8b5caf0728945fa8c8514c25e064328b291bea2ce2bbfcd9f0b520f8c0059777aeee192abbecb2b1676507c5b85777824a05540825773aeca003ab93c7a7070e2182b61d7272e4a5ddcb61977302ba5d949d15779a7620cc2b93d7272e665ddcbb997252eca5b0c247800eaed72ff4bb55727aeee0f8cb939778aef71e4c3c0881aaef3191c1c587aaaeef5c94b6197732eeb05747fb8038aee75c94b6193ff2ee35dbc0078fa38b563e8c01c576f82aa5db600785ab0c895dae9ff800eaed3167432297412e1943a65818b73162e2b548dd82ed21d229fabb3cb0716d22dbc56c8b9305da0662b9ecb5d16e62dc4b9e8b64aecb00e42ad93e38b564f8abb1d76315e1387e17e8e1eaec75b544544437887210dabb0caff0fce2c02bafc8652ebb2c0c5b9806515a95d6e5828b7500ca2b5abaccaf700ca2b22babc2ed07360dd2baad15d160d5d4e1cd81a0aea300dc206574fa9ca2b0aba6c081001d5d2e580947f15a55d261a8832cae8f07841464b87970e2bb2ba2c6b917be190aba1c12329b15d060269712ae7f014c81e971301c15cf65148b6aae77009401383e4ae732c441d88aceae6f073c146573587623e22b6aca7f19ea5bcab61d6d52d865cccb928038ae6705740aa8db6ae470b1c58856c3adaa5b0cb918729182a5cc413287a70eee1e2440d573185fe0ac4b97c25f03615cae2058038ae33443c43356c3adaa136426384e109ba11fc3ad97230e521ddc3c8849b0f1a1e24b8c972500725b0c0ae9725007205540a7815907d617cc322858710be5cac40d87a704b600a420796ed2e5a29fc4f48cf52e5e4574b798b02ae5f30b41958133066a017c43685b716515cb645488a72dba1f9cb6f572b90be161cb928039029e056420381ff0362096c3d18029117223d444e9211073204b456080d92d9231ec4ca972b165247e454f572b9d86407418a8a8b00de2b7ab94cb0315ea06845465725856a0ab43d35719ae325c94b93cc1d0f495c9632380f50072343415681b110be190ab91d6d507c65c6c01c9721856a1e92b8fc8e910a15c764898342ae335c64b8dc15d02aa191ab8cc0090072343408282ad0c92217c0d85717ae2245745838afd15fe28a45805715839e00a2b89c12102095c468ae8b04ae1f072c0d8570d89ba173a69ec2ed1a7951bea378758adab143cb6a570b956e2bfc589909515a14c269848864ae13037406f812701215c1e5a78aff16262b4485d8a9aae0b2c0458a8ad316a2281454e57038b122b82b80cb270b122cdab7cc5a30bd55b56b6a8037006a5be420a56ff99162272b7ecaf70b122bd2b7dc4dd098e17aab7cc6b9098e13644098564adef1ae432356f594fe22a2b79d01710cd5bc621c843510a148661a69218addf407443656ed96e639cc59656eb90ca2d92b74d3f516bd5b9e17188ef10a155f620d957cadcb0d4cafc56e386a60caab70cb7516761a145aa56cdad9a2ccab6fcb4f0d0a2cd2b6ecb6f166e1a145a856dba1360d0ab6cc1ff03615b5e59e8df516595b5628793b4ada72ce43428b52ada335dc45456cf913a22541e288f2ad9b1a145a656cb86560cc41a8808cad93296cb63c86515d95b161e78028ad871a9c0a786f4ad831adc01c56bf80525af62848ff8ad770be43d387c71eea54e69d89538ad730ac420956b782a6014c05756b591d254a262fc75f18be50ca9ffc5a927fd5ace0ec834b06655ac629685330df95abe170877f04955ab61ed87dd112d4af617c92bcad574d7419851458ba6017c8a256a98cae5a9e3e58894ad4b214442582a304f21e2c17156a39bea16cc2c58b2ead431234277969f8a4a11f2b4ec029185a5882b4dc1cb29fd5a662998c2c9b1f)))) (q (q (ReplayFast.packedGroup 6 0x3fc00756e9917a23d416d88c1102a5e244309693305e5f1c007805500b208040af844d048606cc4328a5b143e32e4bd096e916be1bfc5b357a1af422bf4c18cda716b55e869fa87230dfe5e82c17c2db035e07240d6828d0886090a9ebc6451f9a20ec26e94cd09c20ba42e793d72ed15e863d88b62a7af054c0a59693117a403c9eb88f49f9b20ec174847f0f36131cc1697a11f9a3ceabd0c75b2f4260ba7e6cf8d26021aec45894ad1f9a1e9ac17d75f2eb6457452d94db15fa5d3c50f8722b05b3e346cf84a107c6009c3d58e612bd2556ac15c6470dea052c0825829973651e2c12c819303b07dc3ac581383aa0caac08cae7301728a4575555d94522c5270ecb2714522c9241dc79710765fa44de913f113a20e446e981d09324844924483b85d211fc3ad8e1d0b0e217c2ce85a30b56367c25083e3004e1df43cb87a50f563f74aad87fd10761ffc0d395e92aba1a9cbf8555d8fca604cb76955d301611640bd8ed4b0170cd43f28aed1d0e600e570868515c95576b9d83310656017c19a955d16064c2457a555d9dee557453f4e1d88fe1d6cc018e1d2fb61e5c3be96933025387670e980308fe1d6cc088e610a120f8c3cb84dd0efa602c41d87a3304e604cc1285ceb04f05fc9aa58258112020461680292e6e003ac05d8111cc21df426e85090f2e0f8cc01847f0eb660146db85cf0d4e602cc09d15d16062bf4554974f15862bfc19f98129fc719247f180092ab5608e2f898218096003ac0ad5e90f4d3876c01847f0eb63874bed87970efa5a4cc0a581f84b61eaac0bcfbf10a138763cb8e1cb00b03d407f98049c3b600c27084dd0eb66044c0b87e51cc20f8c2e78e1d303e19e435396933035607e3228121009a53640a580df2d26022ac0bd8110efa136426e9803303e1264c0b85ceb03f00cc25083e3004e190c35396e6b02356e426e981d0932173cc04850f302160761f187a4b03745745818b0730334074743581788fe1d6cc0386a7301660568ae8b0315fa2aa4ba78aff203a604e4338c11231960463d395e9301a603e12b8038b01b5fec014580b81120204c02d8050051602632197f50c91600ec0184c709b23e2c3fe8d9f2b46602435d8633202a00e2c04c2e92595601e3228b77009a6016291800eb007137417487fd117621847ee87a707c606bc2e79801809e003abffd74d0b9d5ff6ba08330aff701fc00757f99d862b02bfbc1c1154d5fd60ab9740afe72e1c56057f189ba136437957ef95fa0fc458857ed960a0fc458c57eb83822b5abf4c6571b3d5f9e16c8850afb719346cf4dbd869e0cb21bec37d05f25f6a174cdbd2b7e0ba2bf2c2ad054e0a32adfc4730b521eacb928b990716192c0ae95be97d710245f557e384ba1eaabf0cb2d2ac22cf2729cb6116de394c5ba42e99b7a0ba42ce97df97a62182beed03d0be55f6e17f81e0afb300e47c5c6b910263e2abebc3952f9f040c007577984ba5c9e3fe87a6adf31ad4b7c56c385f25de2174d6c31b7a367c3bb878905d25c9abdcd72504ba1e9c3d5850f10355c9eb9385ab0c6e5e469da800eae4f5c94be897270a1e1eac1c5864aae4f5c9440d9726aeeb056401c4ea597b60f3489d42e9ad86367c3c487910e5236f4299840908060ba4bba8653005209741be8ea50f555dd6204840305d25ee4bc897750c6e4ed45ef579197b60e0412e828caeeb102c204867701f65f121bec38706fa0a32bacc6b52f7d36f6b618dbd0e525c94bba90292eb15dd600697752eed5d66bc88dbd2e4a5b0cbac86370f4a1ddc3c4978710355d66b6197912e4a5d6432697cf02ba1052bacd6c309ba5e446de972508fe1d6c26387770f221e24be8841502b217ccb498af12efe5d74a0f9758afab507cbe9d75916795f4631987a50ac6206abe7d7911b7a5c9424e847f0eb6137426387910f1210540ac85f32d265e6abc8cdbd0e525b0cbdc90292f215ee631988b70f495e466de96c30a6611fc3ad97bf2eee5e44329864d0ca200a426e84e10f225ee42d586372f931eac12d800eaf735a4cbe48159029e101c1b080df2f722bbabe6cb031ca22b52bdcd7972aba29c492196f32f2a5ee44bc8b08af935c94be457cb86560ccc17e808caf235b0cbbb8dbd093a5e42be4d7c710c132f665e8864af8f3a54be257c18b3a5a4abbbc5a92eed5e46bdf8dbd2e4a1ca4b6185330eb6137427087910f125f04be386370f4a204ca8e9790af8f5c942999791080e5c8433b81252f8b192cbe1c50f00715e461f5847f06c21034a70814f01be5e5caae89bb2f222bd45568b27161242545635791af2e55744dd97052f725bcc581979115755f06b49885f0c6e5eac3d287ab0cee00a4459827d18a95dde00585112eed5efe26e84c72df15ef646d8d989d832afc56c8ec115455eee3298028af73296c63d97b79bea2b82bdacb2b0b122ceabd9c6a10cee5ec69ae97aaaf5f1f943ac524396062b541d39242af0327a467a9780a4872ca45818abb153e2b54037833d05da490abd6cb2b283e2ceabd5c12f02620cc2bc3c0352f0d5ea661696b2af4b0ad445c579baeba4574bcacaf52dfa39cabc8cb17212a2b52bc7c1b1001d5dfe57a8b2d00ca2b1ab90c8c91b3155866b38df499f70d1c67d552991aa54a26ded6c31b7a18ccb90815d082a05745f54dbdaf225b0c23f977f0b3a19342e486572b46) (ReplayFast.packedGroup 6 0x6156175867926ba5dfcbaf97d306062964c0a803918de35343f2828f114a5d74bb1c589202e56bcbb1930921e617748c0814530f5606e02c8860afe33e7426c84dd258a20ec394885f0b565854c26850f0d46617c3234f9d907612743c8924308fe1d6cbf88aed30aa168cc0d850f1f39606e921883b09361d6c23f849d0f225fc4576985530ee61fc39497bf0cf2620cbaa915d2ec2606ac41d35d06560cc41b3808300f200a401c82572f1d6136af4978eafe3490c41d879111da1d6cbf886790d4e1a8cc41886126ba5d7cc268a58b10718ecbb352d18a1e4b42c40cafb0d0a2bda87fd0ff162961fe3ad983595da0e64c1a8864b0fb2294578587b96d21c1c90957438d425d0ac3cd63b06cd5d0e2d186452e8617cac3bc5a3006a60ec35b8644b0eb61c4353983b0c8961c628786a30c855e3e3d393c12f1d4b1635392c4b0ab219452d8c7b2dae219452d8c7b30aa296463798712e5a0d141f88aa8b0e321b452d8a5918f631bcb96985507e22c1457d841b15ed61565848df51615490ec2a883b248622741cc8895175a61d435d88b110c260543d287a705d6149c13e92110052003c096812900aa1374270849d30e161d6c2a8bad1076490c44e83990c8a190c091852729b200a490897c70072052c43082eb09ba138424e8f4730e32b0406c8adf15da06845455855b0e220ec39482e9259e61543d2863b11816156c2a8038b0e320ec2d582e90d76003c4608f3b0066217cc385873906209cc415584796422cc45668cd1152d490e17498470d763cec921885f0b562304c39800e85330de414c8374b0e700cc41d98718e521e4424d96d90f46096c323986f81ea00a2c36ce5115ed490ec2386bb0c8a03fc07a883b02a6052cb49849d248561ae52d985999725ca656d979f110d490e23f875b2e52024426e84e10f2203649219858b0d32b246fa8ac6b0cf00e407c9865af8e00a2c31c3b115e561863fe88beb0a322f4c2888bab08f20ec24e98469efb048c7be585d823e115ab14d62906c1611e41d872905d2611c352985d0b562304c2a985f0c8e157401c585f820a047c26e84d90de96176c2386a530b7191426e84d90dea047c74a8860b08f0ba4c2392cf00722054c0a8bdeb0ab217c7ff8bdea65304b4994585380fa30bac1fd815218660fac23c83b175a126c3c884e109ba1e24b94847f0eb62184c2388f530a622c4c0a800f009e00e417e80552f8e00a4c2b985530b32dc45958b3b15ae2a842c4806f26116156c2b9243b0aa490ac2bc18101b16156b79901714b632e456d8887074e2b24ab08ac6b0a72eb417495ed1181611e17488bb308e614640a8becb08f2eb417495ed117d5d9ec248038ae531ad4b7d5723ae522b0a41dc83b0b3a161c23f875b15da39cc56f517da7ea1c6c3da896b92d60712874d27f10c93f36b918ab49f1700e47fe800e90773e2cbf4883b1f9a3984284889d1916137426c889521d223cc353917d0c8943a67c597e91f9a39841f184dd2292017c284889d07321384908875b0d7619140a58153201e2b0406f8861066a0bac7f1caed033306644334fcd9f165fa441d875b1fc63f34c28889d112a5da470b83990dbe19e4351911d00be60240968509005248442708283050e09f4c23879b2af21f949e08243066a43a47439766b08f3e2cbf498511fc65da444a86df223a602428486a3308d61467f18fcd1f165fa43ad84a107c6009426e84e10c861924c0494d90cf2225470b86e701b2613e576984d14b25c62c26cc6f308b2b6c7f28af09fc73e2cbf4883b09ba3f8c44e849922922254bb496ff242204b447983df116260ce13e95789fc75fa41f18fe30c8560ae0b692bea3f30d9c5294f8b90760ba423f8f8b0b3a16ac6cf84a109b20f8c012802709ba13843d287ab3092556c8b191f90d4e60aa8fcc035265616ac2ce885f0b0e1d6cc22879b10365e2435d88bd0c8e23d40a5815323f20244046834b01bd47e64328a5b18f60364c25983316562b5c8fc8aa0b0970d2c19758458fca168c2ce85870eb62034b768aed10ca296463788a515ce5b74c16ce8315dd458e08295e90ac6191a7c5cf8b2fb6458c353864509ba13648be516390763e2c7e6875b308a60b4b9e867908fe458a70ecb231c3a2caac24c7a5055e1eaac16cf8b308a1a8cbed982d09ba1264c23c039102260543d38257301a173ac22cf8b2fb6190cbb483e2a7af0d045454fcdafb61a94321864509ba13641f186f502965da27c5c83b08fe1d6c7e6878527ae19e47c5973d22c7219452d9163143e394cc1bcae90fce2baa8b1ca5b14b2287c63788a51ca72d848b18e529f174f5c26384d91f163f8c35d98372b46610e31980393083205480a583789ba131c26c8f8b27ae1aec7f184990b9e60dcc1fc0292f8e00e2c1bc07f00722054c03d815001d3f8e6cf84a107c600940138fe2a7af20ec7e6878527ae5cf4a668499098e13743ad98070b92568c736983f26ba60dac1fd73d30662db459d8b6716aa2dd43f386851c6560f60e481b0b07700cc40d9804b00f190c28785cf2ed2601cb74c03310354f5e41d8fcd0f0a533427082e908fe1d6c9eb86592dd2568ac1ccaef2f1260ce4328a5b197260cac1bc1d506620cbc617839906a25c64c1aca5b1972221c5775833b05e369c7418afcb05f2c047288ad2af8f205412b87a6af43)) (q (ReplayFast.packedGroup 6 0x5dccc6186bb0d7218ccbb358c3b17e18c4bb998c30d8a1e04be858c3aee618ccc2498bab17b3f7c3d24bd1b17a2f448e358bf8f2618c2b76c167173d18c631897730c6611fc3ad8b9925a261243f296c1007262fcb7657e1afc22dcac60ce8715d95e067ee8896addb1aec33c96ed114a5e0453f58bf891e18c2c5ec2ff04b20e5a318d773036a2f4c3188860ad831accb6058bb8d46629ac5cc2f9077e0d3cc5bc38f0546114ac58c2d908ad520e674827129055ff699b97fcabbf577c37a5773aee611cc969589ba7620e3a969c5a91cc24b4cbb3578f91963b3abb9d89b036a0ba4bc7977305d206d4bc798b731460ba40da978f316262de9da863f2bc13cce17f8f32b16318fc5e88390870b0e1431f95e117a20e5c12e8263005204b400798b12ec962d6930863f31672f4c1c85773870a149c31f95e1070a18fc5e883972ee609740ad800f005204b402e5773870a18fc1cb82632ee50e161c28648abc30bfcaf058b182b60172c57c6bb0602040c9569764af1f626c0da82e90c8619145e4850f04ba62bc12e810117fa0e0c143978eb15f2f4c1c757e79016234cbf358ad807204041cb58ab879a2272c54c30110c1629e3538038b14b2f4443058a3a7c6003ac50c55f0ac61d62c4fc2ff2e5e07e401c57ebafd62af2c4ac85f3129626e2d5800f036a0ba49da885f0c825782069c33101a60caac4ac03903e65cbac49d30300715e16bc28b32b10f04043538646afd3017c984572fae5e00e2b5fc7fd2d7d49863d298491035458e9f19790992f191c1c2c3850f5506d60da8c972eb24984bf4889511b2458c3cc9248a2c74984bac97e9036a22741ee92110a4e0f6c64b9162a4c306d43c081b50f264982362c0370d895dee2ce98090b9d49860da8799192e5decbac97172f824982bbdc1b50f2606d464b8799313206d4930860d223a0204b9dc59d2d19458e3c08793309238fc3d2955b0f5616acbbd803522c5498693081b50f321e4cc4d5261836a5d643c087990f26138426e84a11b3e325c013802507c65cec1a792613126621c1955893869e38fcc2487ab0b4616ac99598951da95cee01380252e76621cc49589d922642565758aa7212a2b72c4dcc9731332b04c4bcadb00ca2bc271fd84925a638fac4ac34f1aba11249e8985701bd624e9309517066216acc044c97836a624c3c08c96b12706d44619099112a225c6cf8bdb2f330a1c8144c97836a0ba4bac8c972f3162465ac8ab716262934568588f8352218264bc8cb259622ec35d86b9192d5e66577847f0eb62ba4575979915cd62367e9974cb117162475858898f624a92c43c1df034e1eaabacc78d0369545e198832b06aa0232930c85f0c92398474a483b919a49820dac75b10761ca40da95170f221e24bac8aed0ca2492432886570a6611fc619988711e55d660da951708fe1d6cbac8aed0cae6212bd9c9132129545e41d87892a2d53cea798978aa2f545c57657ad92f2355c7355517aa2e06d4bd6883aaf631f9c73557ad8a661ca423f875b093a1e44bd697b12eb65bcc52d8cb915b63944bf88ad8af63168c29997b32df55eb6bd697b12f2a61a4bea9887b10e017c4328a5b18f616ec56f5887a6ba30bac34d63710c95f56584941f16155ec6bea977eaa2f06d441d9517093a5ec2becc17b06c958a617e9628af9b2bdc7288ac8af7f5e7cc318ac2af6314cc394847f0eb619dcbac97bf16e22ca459c8df513d229c4bd897ccaf7f5e5443297ad14b631ec65c8e512f6261a2a8bc1b509ba14cc23f875b0d4a5efc26384d9310e194c01486a52a2e2354bec86faaa2f19345948b3916e22c0c58b951712f1621e326847f31095f660bf97c72fb1621656f941f15c1620e00785ab2d255d0e80e987710ce29944898adb00ca2b1455283f12cfd490e52c8c6f1efb3bdc56d41b59076490c7be8895036a2272b85d1bb21fe22927c3d0c10e8d06d61cc847f0eb6137426384d9093a1ddc3c8849b0f12484464588f32e865d7480e977f10ce299448981b530ee3e1c3f3985b2e153e1e80e886714b231bc7c3941f15ed3e1e03283ef9cd62b120dad01d10ce29944898a591a9a296c4ca977f160e2dbc5b48abf167a447c56c8b1b212a4c2475982c707de0fb403481b5085a484c0b08f870bb961fe30793ceb0f7168c3508642a8eb30b4a3a587796020194569585f80a6003ac2ed15d15f5329e2d18ca6addb447cb76585b95fe0fc4589585782b6615ab69d6d316e5615e0a98646a23f447c5965855b06e22927bec83b0f1220ec3bb8f7cb09b204401c583b95b65fc60328ac0aebf1a9c323814b0df14b1604285ce9f4316744304f9d80520214b1d4f7db0fe490c41d872905d21e4424d8f9d258a23acbaf8fa11efa4b4e28792d29efb0ba441d8729248661fc3c88f9d258a23ac24d975f1f42131c26e875b1efa19e436488610be236cc051800f05f66054baa975d202e5d8e3f28e86ac2b095c168828c9efb20ec3c884e109ba0ba432297bf2d6e5d0443080591d2a3df4c2b968d06c93e8642f85ab2c2a613401b850f25a23e843d287ab22c6191c172985caebf00d4019983b10363f0422b817702a200a432285232c294b167ce883b093a1e4426c84dd248611fc3ad92c52fe261c4c2d86790d422184175985505fa00e4bbf975f2eba5f4c80b828f14b23534bb198371d0d) (q (ReplayFast.packedGroup 6 0x75c0e68bdb2ab61424b7f5125ae862dcc5b4821331d62c6c8928b6f0f960e143998b0703665ecc56c9599320326146e758c781024a2abd9d90932195d0e10998eb224a631c3e587332e862d945b587e70f222c0c55d97b31c2e643c8ae57b396062dac3e58b17320239ac1f89909150a5ecc56a57438f2263ac10987cb0e664494c63875b2e86642cc87c3d5321b076c5ed9108b217385c92457438f9664041cc974332130a1c3e581d324221424aad590783b664165ed889cb20739ac58443ef87de2b0ac80c89d2276194447958ff866a63fc80258fd95d62a9cb3f8adcb18f084c3e58384a24b084cc7587d5070a449439981db03a62f6caad91090a124842892c21331d61f5439998c7112a449489d421384262bc22f6c5a30d4217fc2f658f58c96049490e421384262bb2c71c613171d439e0ec90e70e65084ec7a98e3042663ac3ad879115b663f443250e38e4e438ac7fc083066563f6577983714b231bc5308a2f148e296c65c88a7114a2a9c5758ae907ee45dc8ed888315d22bac3d787b725a21ccc0ed81d32ab6003c284803b0052043c49190a911fe63ee3828740971f16745c758f984e242a2c7bc5f509a217ba604c995197251e46048c36b1eb1d6cc7a886514b632e45778e51158163d6c718ada84272bc4c7582130f861ccc0ed98e303a6556cc79c511310563c62d58e70b0d316740449868b1df03e43224e938b4639c4007421384262bb24d1c9a314fe0dcc74988a68427638c3e1878b31d61d6c10958ed874e0bb41b94a6f867e0d245444213ade629646378adb14de229c5538213158129be3f28a6eb1d71c9437558e3b1c60e129f1d5d927c61e8428883952a874fccaa158e395da1ebcc7158e987fe00e29f1d3e30c92217c2d495cd0729639e5e4864710be63963d08394b1c71d6c4328a5b31c332e4c6fc88315dd63763f38ae8b1b70f0413f838eb1b3568c6db58d79eaa353abb2d76517f9635635c9520b19f0e24285864a870b06d41c287332f063a94c6392d117a22f6c88483cf0052458e284916297a30a1cbdc8bd12211631e3c58839316b281c3d34ea59d4a22529f9c30127e55e0e69b81db17b54b462d498c0870b1e24bc192d1070a5c949cc4385a5a24984288863b0c6614241c298b4af071e24bc185a90b565e44287864117be0994af087a72e4a206abc1c1b50f121cccc6097832f22631c284850f04ca07443d38bc90052206cb929344af070c0408197e117fa192cbdc97250a12143c01497830071631e0da800f3183144423e87a50ac24982c58ccf5191d62166ac88a6b0d3568c2e95847895e11f2bf0c10317fa471c1c8864b2b465e0409885290ced5f56bc0979aaf7706d4399579b8df2138c37b4631940e18c40ee569d869a5a72bc1c1592f055e5617c978997be2182bc1c12f00b9495e4009256af03193cbdd577d880200e2bb9c50f0ffe1e92bb3c3ff31615d6632685caadf30edc44354dd83b65b0a8f9d1c72b4545f601394dc9fbb1a6c01443e9850e0fa2318c28707250ba61a78a52836b1bac3c086eb0c620ba479d81b4979716a401c81010c9506d637597731796195c29987850efa19447ee81b508e219742d4863108e6192ca6c800b020a329c0a58bdb05d211fc3ad979b17322ef461992110fca09e44798451066a5f84c6098852da53f76bb98bcb0cae2f6cbac98d4979718c4bb984c7318e06d400585a908e6192c09294d9020a329c247847f0eb6621457646eb8c620ba4375917d17963f728bed7672eb20f8cbb98533094216a431886eb0c96038c5ed82690ca21974006800b09c21374263847f0eb63f74b7c97e329b20414019814b2efa1e6c5cc8bbd049e09f413c827b112e232443082eb0fca080cc6791f3060a0804121833506a22bb4bc298cf2f061f94bca97192faa5e0452d86ff2b4e317c4d0871f0f6606548be839f06f147cebc2809101b25e245948b1715aa2ce454f91f316055e26bca97d510ca296c5308a6518f626545238a2f1226611c84897810dfe1d04a1981e704860cd4bc4941f158e2a441cd890d1f56374c96190a8af132c74564975315255e06592941f16695df6c6284a09fbb5d9cbac83e32ee614cc25085a90c621bac325865d00163f74082803524c25d9cbac83e32ee614cc25086eb17b62ef413e97809fbb5d9cbac83e32ee61bacbf18bda8dd75dcc29997672eb212842d4863105d21bac7ee883b29991baebb397592ee614cc25085a90016137426c83e3098e18c4174847f0eb6533432586531fba1bacc63810502961bec46888d52efa61a4bc458d587c65f8a7eed7730a665d9cbac84a10b5218c4a66865307c6192c00584dd09b2631c082803502961bec7ee9260b1932c5c1d88ad4b18f5dcc29997672eb20f8c25085a90c62533432998c6aeb363242489758b1a73bd457858d1aefa61a6bca98692fa9633e5b58b272e0239ca375cf6d0dd65be2c66d3b105f2545ac64c6312ee614cc17498c9005203ec098839110be0bfc180864b3197144400758c9aee60ba42488bd0b18f5f8c014589bad860be413d989ab18b1ff45cc583d83e660f25e8cbd12fc55d9e247977305d25d9ac5fd5d904ba3ccc0f098beaecf06d4bb395a30f562f4631c8bd0b17f0b7caec828caecf0974ad146318c625dcc31998bf2ece1ad4359878124c1630eaec8392aecf) (ReplayFast.packedGroup 6 0x425a50ac6ff10ce29646a68a5b1d0e1fcc3f88c6f1152649c5318a13197233d458c8b0f20464b1cc9242f793ba06fc109881d0eb650bc52d8a6114b2298c65c8a2f18de284cc9182f716562c8490f90231a5e22a41fa8b9f1256277cc9542f7882e23bca178345103a3a1c17b87e5004e1f1c284857f2dce214415187a893bb1bfc0df875b0b0664dc4ee8335068a0cfc1a48c0f2ec61a8435386a31429303e5848ac71522303c4748c2d030e4d5422d82df2f01285650a8d7711d2160c45288a90fca0fac7ee81850902116250ac865161600e452d8a590b12337c1478c6f1a9a43cc4e088a9028a2852bb1cc8f14b231bc2c19937114a1f94c9f8adc942b24bc0228949013927761098583326e06fc3ad8a150d421a9c35189dd2ec62b7a7eecf751fb964b661682f9325a2eaaca6c80105b20ffca838456aec7219c5308a2f32461bfc52c8d4d18de3a1c69788a90fca0facc938b0b007223a416c950708ae2cec9638c2d1591277640e8adf10ce0bde20b86ff14b6287c52c8c6f11520bdc8ce89dc942b084c3ad8583326e06fc50a994d16125d8cc9f594d8eb6219c5308a2f32461bfc52c8d4d18de160cc9b8e871a5e22a43f2993f16326534c938b0ab29b296463788a907d634bc3ad8583326e175c9638fe7158a652e9d882f932930e44c96c38f01f6646250acadf082e1d6c37f886714b6287c2c19937103a28548ce89dd2b3128563ad88670b0664dc40e82f7882e298451799230dfe296c52c8c6f1a5e22a417b89ddb24228dc56b42f79972408c96f41bfb2660bdc5748aa70eb627740df886693bb0d146cd8adc837f06fc56f47c194c6284c52d8a1f02da50e436b851d2b4d09ce3458a61145e648c37f8689173e27744e28a5b143e299448987c11782569c618816b0912117c3a087471146081421541bf8eb62984517992314b6287c4878c7b1bb21f1440e992d0036007c50081bf04e6463410f8485142a651c344868b263224ac2c789170026018c2da4a1594b6287c50086ff14c228bc5328913121e31ec4408a3727f62854ca2d945159964b66ec992cb28f366c587594587d60fc457d82f91a6e582c5ed42f785ee2ba214ad119114e0a5414e8218b27324acca28bc2b26f1f1c0da993885ef2a9c3ad886505ee64cc40e875b15de2984517992314b6287c8ce8a5b2046298c5098a5918de32e457286890d1624acc9b917eb28b277c08c99438ae21b5aca0c6890d162e7c4958bc1326f277c2b8888702321b5ac96c75b15ca298451799230dfe296c63d86850d121a2cc8e992d125d64d6344868b173e28cea0e8bc085ef1d6c43299330dfe296c50f86eb14660c1417b8aeeb24707ac3f99432b2430facbf682f927620e3c799839104ba077c5bb8330ab3329944898a5b143e648a17bc58332722b7c52d902314b231bc3ad8a61145e512450f919d197231ec36586790c4264dc4538ceb0fca6484c9a813b327e0bdc1a28adc85ef19e4c9f8a5b14c228bc532891305ee5664585593f8b0623a4c9f87c90d3564fe01481852fa9646612e8028ab3319e4acc8adc85ef287c8ce875b0dfe32e463d941d084e2f046e583a1139a646486589c105ee01042da593d84ba148cc9dcbbd001d64e63e385090c9e14e2892ca5b19725072811ccb9252528ce3ad86ff14c228bc52d8a1f121e265433c881d224a2b5c59597eb067e408c51b8de5262e1c7c3f287f116321484242959914661a6459d51258eb62b7c52c8c6f0c421b2c52d8a1f233a64dc45387e519d61bfcc8b8a61145e512465c8c7b0cf264849638ac92b32407489252c78dfe296c50f9917233a29845178cb903823dac38f8bc11b96248c24289cd3232432c96388fea24b29646378a61145e512452d8cf50dfe449456e92a1158164de37f8a5b143e645c52c8c6f14c228bca248cb918f6228c0a487410a9664d6c908934b267084c573593197b62f226ecc6511bb164be2848538b25b273cc8c559991d2160c2ff95990de61f24bc0575980422f044f18b9f0ae204ec36a4e138b3a182cbac46eb8eb611fc70986eab2572f042b8816b0da564a613d9466b24f43ccad78589028a01142ee8031242626cc17983fab24b220c77390d72b62221a96fd41d25bd648e9fd8a00942b0d14345868911460fcc8ed991d125e28040df827304ee246c10f8a150025648634c8b9f32362f02892ca1f233a32e4892991f8f5e220ac8ec68b2271646e9338886b23300140f484a90e8d645e24387bb0e3517660b586d688d3152c2ec8469095164564749913830e363a51bc1c1067e219c52d8a1f0e3e12146f2852114c228bc487931714ca244c52c8c6f132a408c3f88a3307ea28da519c33f125628cc3e0801b2b5a0bc498c4a37a7f61f045198a371256249c09d83af084d408e0e0833f10ce296c50f871f090a2984517890f262e0cfc4338a61145e476c3a0874314b231bc52d8e87114e152c0a490232182449c96359118296643e08f8188b21b160c2ff86f2b2174a2c309900eb21319349bc574390ce29646378a61145e3a1c3a088a72046117c4e28488a24b56643f29124ab3323a42c185ff0d421a6cbc086f2a24b219c52c8c6f14c228bc52d8c7b1d0e1d048ed88a70a96052489c508b8fe2422a6ccc4af001d0e161a28347150d084eba1821331d644946cc88e10f960e1439997b32eaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64de2c09936b28f04ec368567787d61ebcb3b56d58f925b52b86c25d2e19360e6c1864ab28b16742e55941878e075417c832ab27f1ef41d48884b25b64b4007593d8dfe2ba2c93d773324d59560069654b2730bec0e596cab25b16acc77592b801e649e01c8801302964964748ca4b24363bc00753efae3e58541a593eeb17f2bec7288accb0335c0c56f571f8392096c14646ef82fe1bbcadc971eafc30d5c0c3845aaefb144450c575995fe25e458956e785fa5b9a0dfc797037d5d1e07d978131ce04a437c57438a124ed2b9bc3eb072d545618097e12a2a00e2b88d7112a71554eaa98028ae2703ec32557118a121eaaa9cc2f92a7200a2b86c28d27e6072400756d5878e0b7412e81d5051942364f0908ca11709742918bbd211528ce8068a32ac37168c08183012fc233341cb86b72bbf098c01c500d85fe4032accd3b51e661424aec542786025f8296fc3f325bd37a60108bc113c637a29f1c7f1094e1d026f4cb9f0ae237a20dfc1bf15d946761ff977ca11b2e7c2b881670da5422e9f9800e9b074ed4be749b38f764234c8b4841a33a2e6c90f4839ab46586a0dfc1bf3265107e12d973684e71444c2341bf837e0df413986570f8a44fc0da889d13ba4a2c46e812d00520f349244273837e0df440e875b04e6107c3d787c9107e21047ba95a3136629e48ae8839156e2d9c5688aff22be360c5894839842629e48ae95a30f5e1d6c37f8dd91b0620e4b778c110dd537665618de51551360e07d93e294f3568c2ce986901125c324d9c60b0dfa049c88e441f95d21d6c109881d037e0df413981b5083e20e44d98abd1566360c8ae8aa92daa229445487e507d629e26c1cddb14b6298452c8a6319ea3b9c8118a2f18de284ca248d2f2eb209a4c348028936720740df8273083e26ca607c013043d29e61be95d932923ccc1808a33b1961e924d9c75b10ca1d6c5308a2f32462bbc5728a5b143e46748118a5918de34bc5318a1319ea3b9cbac483990722af45598aab1c0a2a1cc7196ef154a33d4950483990725bbcc0c8a5b14b2298c3f887f3197231bc50989b3161e2b1458c8f6b252642b4bac49b391520fd45cf8aef1972287c811919d146520e6c71886514b6296450f8cb918de34bc45483eb3242652c811919d1072303c579483994f22bec7028a8c8b9b3814550441f836a384a139c1bf06fa09cc574437d8f8e14242bf84990caa14e2139c1bf0cf21d6c13987c92b4663645bb8d830dfe1bac9454273836a084c0df8679083e1d6c1398865157a2acc2e68685155e17e434586890b3a296c5308a591972408c5178c6f28922e7c01889b306fa2aa48f28bc11f8a09a4014437d98de105c1b4837d0fca0fec45345cd9556376c52d8a6114b232e48118a2f18de487ca24993484e71d6c6bb875b10ca06d437f8213037e19e420f881d0eb6296c5308a1f197228bcc918273082e173441c88a30e822bbc8ce90230a96052401889b3181e0fea41cca5b143e32e4453883922ba5c445618afb233a3dac345908a9073229c3f28a61145e648c52d8a63142619e496395a304d22bbc6758cb92046221c572868b3271173633c95d906fa1f9445383eb32920e345e9437dabb219e46ec837d2c360b7c12e85232e8d0df6aec95a30b9a62fc16f837c84e71d6c5308a2f3246296c50f8a63142632e40df8679083e20741398b19161e4674811994084e706d40df8679083e20743ad883904e60fc456d4273868a33d4acc827322ba5c449508ac284e716bcc718272a58f36dc9ff98c725166014b894273868a2984517992314b64b1c5aa8aa10f8209ca963ccb9204625e4c9a8afa90730d143ad8a61145e648c37f8a5b143e32e452c81bf0cf2107c2d7883907d6228c0a487410a9624bc4e7846912620bacca493b115de46748119743326a46340e08acc907306fc33c88a70fca20e4a9b95a29bb319e49d882f90b9a20e6a13993d2c351736ad1825d258e1ea220fc59d0c16193464d93792bbe61c49ff883f107223a408f814b036a0624c0a85cd05ef01ec00741bf95d206fc10982f7083e2b9a51bd15d15f9107e40e875b1bb2107c556886514b629645318a1f18de284c55986ff114a34bc3f98a36883f37643e281b50eb6107c56f52c78c720e5220fc41f10ca296463788a50fe6219452d8a63143e284c963441f868a50bc7438a5b14c2296453187f318f6243c6378a13083d4b1e69786ff103a651c51bc6d10d9e04ec49589df0ae2121c28f871a883f22a469786ff0f8a220440e83f5146e651420f92c72d8b1424b5ec57f0a714b1e4ee8ac0942b6524b0596c493bb484444e441f9256245c1a28bdb0da219c4134841f002644e40db821e85ef084c5738aa713ba06fc40e875b05ee2cac590886514b6298452c8a6319ea287c8118a2f18de284c773919d324634bcbac42f78eb621940df8a5918de22943f296bd037e285419f82f713ba1d6c5778a5918de22a41f58d2f14c228bcc9186ff14b6298c5098d4d197233d48119925161e2b34963992d0b1243cc2ee8afb1382051402282f324255d8e42384ec942b1d6c0df8e870fca2854b5ec0252d795b9e0268330942b1d6c0df89dd05ee285437f886714b2353474387f30fe231bc454992715de4b1e52c8c6f11520fac52d8a1f14c6284c65c8cf5204646749639925159a64b457d8c0fa3ca) (ReplayFast.packedGroup 6 0x41ee8878c5e9e33196c5eb88969ac3419483d4d0995da2ba4ccf8213037e1e6cc998d61241e0d5c00b93ef0eb63424271861309ba181c4328a61148e28bc68d81e71e321ebccda8c8b0cb664bacdac75b10ca29645308a2f1a36079c52d8a631426353437f99b511393c663f38f19222166d61ab841701622f6c13487d305b65c7c1218f45177a2b8456f8c7b336a1a148968deb0da2045c82259b5801e2cc456693f30b12419457d4d09837e64cc6b08d091916415432d8509036a14e4cd6c57324c13426ccf8213037e1e6c00b8d090f5e66b2684cd09113a64ca684d99f042606fc3cd99331ac2483c1ab801727de1d6c32d8bdb0fa60b6c4328a5b14c2287c5178d1b1a12079ca6785850486155c7a287a8b363168c52d8a61143e28bc4fc8d090946533c2c285550c965f3cbc5599f837e2baaa32c5a304e65046051800ea41f0d5c00b865111c2061c30c979b241e1a9c9e84f258c26172a6b0cd6115d93c7e32d88949ac34fbcc99875b0c42358478f8399333e66c43d78baf17b204b49218f253369490e2ce94649e4b084c0df879b27de1d6ca088ddb0fce005c3ad8a61148e28bc4168d1b24863c92cd8c1bf336223cc6b08895326566ce14382830485490e3f3875b066a490c43359b1b33e3c7c1cc93ef32661d6c310861933661ebc5d78bd9335666c4cda59b3b33e3c7c1cc8d6127de64cc3ad8621036a66945eb8e13336666d65898ad1164a616c57f833b05da219c0cc8a5b14b201c44ca89a118de39ac4548ceb037966ce43287e72485667e78f8d6127de64cc0df875b16c62c5456986ff0676219c52d8a5919ea287c63786eb333e23cc44a8baf17b204b49459038b33f1864c80888f175e2f640c18b010dee19e4b855901962a66945eb999f16013c7e6b09933037e3c7c4798898a82306cc8888b1315a22bfcc808864a2231bfc6f35039962a2b4ca08839b16013c7e6b093ef3266084c0df879b0eb63c7c7a58183113a1ebc88899b116262b44c2d8aff06760e6c17688670332296c02f89a1207204cacd8c213037e18643cd8017335b1d6cc278864b357021488e584f8fce1d6c52d8a61143e291c517882b0ace3422888c1830046186400b875b01f6639c35086a711321b8c9e8833510ce296c5308a1f145e2ba4684c75b0dfe1f9c3758d089e3f1d6c3108b1515a60cec4338a5b14b231ec4ca89a118de3d2c087889d1e3e2c041f8839b05da39acb858ceb06ea06f433c80e319362c9a78fc183004603ecc7381330d42017c0428b371bd62c9a6b0d3ef3266084c0df879b0eb6195c5ed865d309e35841cc83cd05063c7c19a886714b231bc8888f7c9e3f504400b824303ce3c7c53f8a2d19ea346c43399a796260cec5684f1fa822444478f8b131cd62bfa78fc1e71e3e346a888d11128232d8c58a8ad3164e2c0437f833b10ca0fc41768a5b14b2299486f89c118de244c0dd9127282265626b0c1bf326619444798d60a2231f9487f87e7227a55e457f833b049e0e6c1769110b33f0fc41cd82ed1345613e0df99330ca223cc5ed865d050e3dca9f7caed3266613c1ea9271042606fc3cd834b0eb64fbcbe5889d0f5e667ccd381b30656217cc9059a790ca29646a68c6f14b6287c6f38c3110ae1c045b18b4f2dbe2cd454d9263114a4e84a0587ef188d667e1ea93ef2f9622743d7834b0b4664840d981cb10ca620c52d8273143e11fc391592187aa0cac19982fb07aa22743e88baf0fa63e0403e98cb30113e0607d8f812a715f2e1a583d50cae2f6c32e81d52f954fbe1a583d5002e4fbc44e8baf0106060409980e11e86181cb5b53efaaaa0f545ed888d03aa0b6c9f7584fb26606fcccf82130eb606fc3cd99333356219452c8c6f14b6287c32899a7004a27743d799ad309e06cc0e58c3130b62f7c454867927fe6482c27c75b309e19e49ff935d045f4ffc01289dd07ba0cac198822f00fa0484cd7c00f0c8e1e840d859ad8ca200944ee83dd00460be407d8a152a72639c15698bab35766a4cd3c651175e06d4cd3889cb35318641a8808303063e12cd3c65126fa484444799a58afa64bacd1c89d2e9266860418baeb33f23ccaaad55526f917b681e85ecb33b286441c599b84e6003acccd5812b4564cec998af0b32f3ccc0075699ad065a64247935cb32328a45a85699ad0665fcb4c9218b26764cccc88ae8b32b1bd426c8e12acd707ccb355991b3222bbacc9c8a713820a740ce93c4b32306fcc05598f84ca06c2cc6cc6f30a95ec65b68b192f622c12794cf2926b9662e5468a8f2f622a72cc4ca8d151e25e45505987964e28a45955985966e28a459d59838b1e01cacc0c8df113e116c0c08cfcb2ff184c9e7597d9b965a56865969511ed65ee3e39742b2f3077c0d39710b2ef372c5e0892b13c2059cca141bf837e2bc2cbacf75324d65ce17f8394b2e346741c8596f855a0e42a83c2d91002541a6f8c6431be2191acb6c255071d65ae32b913ea87750ec52d59699eea200480a5967abb20ffc22b50df943e265486f89c09ab7356c52d596586960754121596397b618ccbf1596186164c22cafd3ff17fa6576806800eb2b7038cbab595987360cec212595795f60bb45664469921227442344a33a01a1674519800f0f923dd428895a323f945368a68adab2ab2b0c8dd8ac4b2a73f6c0075951abb26522ca7c30b0b6d)) (q (ReplayFast.packedGroup 6 0x4094b0a881d0eb6020cbe182fb324e1aec0ba9805026619141cc85a32b764b2c1f58adf15de219c52d8cb930ea29944898a63142629646a68a61145e243c63d8a1f31a25d64bc9888b0e321bfc3de9708af87020c8618bdf001e191417e86790d6a017404a886515de296c52c8cb91a9a5f0cc3acb0b12f22bdac27c07d23f15f0e8798ade908f06fc96588bb1e4e3fa442393c2af171aecbb756e7837e1ff40da92252d8a00a429197730f4e1e94be3827d04f6144400785ab2dce00e435d8644ae131624bac97932b362b74628991712f249a4cbb9317155158a691281bf0ffa0be4b148025004603ecca59539255a102c3d282652eca632ab14d225036a06fc3fe96c50052422e9d8908aa44b40940df96150ffa48948be88d32c521e9c3d28633117e5c24aac570d91a63294199845503be5c262039926ac53100c45f8635175558564629554a787187c27652258f2e40940df92252785566e587897915f54f0e8be96550ffa4f0c09781311fa21e9ca33962906614fbe03c800ea78745f4b5f52258f2e40948be997905f206fcbd596bea35f22d4ade864aa34b1ad400780a331ed40960df87fd0d4a234445c4dc3810a490a6d4c6ff10ca296c50f823b05e2163c4e04d61802e0d5c3039708852728bc52387eb28660a4c4164d5fa08a43ca684c7eb104246945cf489f84ba667cc9d446980d22eda0dfc1bf15e1084ec04928a837f084c0df8ae687df216c876423b8dfe08ea1d2cbaf0cba2f6444c423b98622edc38d41bf837e2bb210ac5891ac106fe574875b042606fc3cd993327de342410a87af04062ebc08783ef074a376c3f38a5b14c208ec50f8a47145e30c4ad3882d2332346c0dd81c30526249c9e143a588d206fc109879b040664cc9f78d09042a1ebc5d7810f07de1bfc3ad8d5f153a396c52d8a6114b2379c50f8a2f18de35340dd86eb2b4e0e942ce928b22ca403c09696dd166e36dc912864918724f8c36487a1249a2c04832972d0b2a46ba1d2c7af153a379c0e18e5b14b626541a08baf021e220459383a5090e2edc1b48bd9124e36a444c89ad11e6105c1de4469837e084c3cd820332664fbc68482150f5e2ebc08783ef0eb61b2c2348ddb04771f9c52d8a61143e291c5178c312b4e20ac4fc81c30a3a08ea234c6ff0eb62a741a0886714b6287c63d86eb1862569c7098b2717ce2eda1f7c6ff0eb62b4c89e8a8907de2b344328de714b6298450f8a47145e20b48488d1b04de512c4b543ef8eb61b2c1f78ac70c16384c70b84e1158a613cacd43ef8dfe21946f38a5b14c2287c5238a2f2b4e20b441589f9090e09bc11dc53f241908560da8d0927de64cc10981bf0f36080c3ad823b15a22a6c1a0886714b6298c5328c7b132a254448983ef042a2cd444f90252dfe11a244fc99518f666947098b2519a21624aea8aff05da41943898e0c842b1d6c10981bf0f36080cc998d0904764fbc5688a9b0682219c52d8c7b132a298c4a883ef14b231bc5b181b522ca2c94037930f042a2d3c44f96cf15fd227e1a082ed24ea33c46e992630342383413a8d9488d32d3c58988f322ce227c5eb8afe842b085423443ef95360d0432b8bdb0ca22c941348b4f00de370c98785bb224e432c24389191b9600540b480ba847706d40df823b07de409628499ad325d0fbe3ad8213037e1e6c101993327de34240da823b204a5bfc1f799a50bd90fbe2f686ff1c26219452d8a6114b233d45178c6f113a0e645eb998b2c2a1f9c68d83ef2e1a2bcc57b96fd26424f8ccc9570d85da640ab0ad90115a5409611d9933037e168c81296ff0a1238fa1d2cad3153a2c9c5808e5b068201bc1768a5b0e2e437c0cc8c7b0b1e0e9481ccbb70b7508564708214a04b06fcc99823b1a1211a42f6c8f3112911a60da85a304e6669435085ff30ea1914c8786f5099a17b211dc6ff1a124fbcc998213037e1e6c101875b0cae196c5ed865104d208ec4328a5b14c229645178c6f2072322c16d96150fce346c4fc8adf2e1a22944ca8c7b0a9611a4bc58b3115262bdc345806f068233c48779024af1737243428a96ae1b09745de970ca0731bfc328886514c228bc532891314b231bc52d865711e63c6481c998b0fce346c4fc978b2f85640e0d09902af8711a4caa578baf162c84584916715e95e2e63d8dc915ca2c2c8b38af6a41f533c2c285570f4908eec998bdb04d2194432d86570dfe06d468493ef042606fc3cd875b0bae168c139920f19160b6c11d84e910ca296463796150fce5c34452886514c228bc68d81e70fce27e437f8a5b14b231bc63d82030a9611a4bc581b30376090c19a8adf15b633c4c8e8ae4af1721945308a2f13f2152c3f38d1b0dfe296c52c8c6f18f644449fa87b308be12a44e689d1138a12245f388fb03da229c0a4890888d3152c5668ac30d1633c42349992ae1b0b6cb865723b33e003ab0ac86514b631ec5698b2717ce5c8a11dc1bf04761acc3199260847764cc32d920f1916084c0df879b17b60b6cb8f81b50b4609cc328865d0cae1bfc68493ef0eb6003c01d9723333e376ccd884d5047617ccbc59615014e5f0accfc25d27e55c8e5698a9d164e0d0472d806f1b86296c42d8c7b132a437c2dd81b3176e0a346e9825d1601483e3ad81bf27de64cc32b865111e63c6481c87e71a12225cb8c97f907322964b918c6f1ded) (ReplayFast.packedGroup 6 0x204cc7581750eb666fc4328a5b197200e4c8f8733265658fc5de87ab0a12670c2d586370c82003c0e881d300525ca4443840702ee0e640af84510266030405559c390c25a4c0d4800f03ba03fc8be8644b1eb4ffc8be98f4b37f168c13998f710c200e40a980a7001e192c0d4879d0e65302657784e931d61e443ad99bf0b3a5a4c432901714b62b6c6048ac0b37f1674c7a87cf21c209ec5de58f58a224ffcc7a9654b37b2bbc0df875b10ca296cce199bf0eb605d44328a5b197213a40df98eb3379670e28799c18f4a1ebc48550e78696439acdfd51d118166f647a88bf323e5f0acddc50f143166e690e97c2b36f075c87059b5b36a22f2274c4e915dd662e2878a7a89d306fc0ba84e9117a22e415a875b102600e4203998ab36b0ad42d19025184e55cc01c44e989d22bbacd9d31b0d3966c668f8ae687cb2f3c13e83e489d306fc27488d502ea1d6ccc5d98b10c966b60a7815901bd662e52d8cb931535e14bc954d98c8a1bd4a6c818320795e16441888729b61ec41d08b1489d313a4577528180de4942274c175315213a40df9281102a323c5308a2f14b632e43f288f50f3664eccc58039333a669465c875b2f0a221acd2c5a30c8a054cc7b599da9b6220acc5c7e50eb6296c5308cb9145e221ccc5991d2f0b0eac1d48883332a2d6cbc287b71246271c245846508be1d02ccac7b115d5662e52d8cb9110e0e6440a87e50eb6168cc7b96fb04e600e40538153001e192c28487a30cee04bcc8e8e511106662c56799938696072c199598b94c228bc52d8cb90f6250ccc1781e72e1f0becb87578d86965e32940c17531524a02c9dcb6322a22d62c99caeb32573a0c573591d95fa3a0c580590f823626aac80cb631b4e2bfa5f8c50917e14a060df9901118113a6274864d1936182c940814b33294a06326884889d32bbc0df81750f3662a447a990109d22d8c7418b58a0a30b6c22844e98b3a1d6c46087e5102a00e482893ff1b6e4a0407f80f50a121e743d1800f005206d40e482db051a110c27481e710ca2984517943315cd13a6cd984e90b954146460881500721d6c4328a5b1972647c52d8cb9110e0e6450f95a305b616743ad81b52e3e414428887a3001e0a347e181b3305e33946d38afca0a3296c65c88870732298451787e50c96052c07f8451001e0d2cc17847d1b4e128c57e90510e81640ec178da715b56406a8e88f4b1a3101c01c56f78aee00d42b296f71be2134408f86f4b15300d40ba81bf1026143cc548a7b315f009429b8df0b153143c0df88130f4961d65958b3b1b922b5ac34c80b080a22fac27c40b001e509e2d5942682eb1e240ba5843829600e2becc3990072115cbec8452b02f1ff43e197c2afcf36dc94581552e815f0eb9297798f4e4cac399538197b61f749c04a3397da202c2048a33315e0c0431a53e9a7d229c2bb8c50f33395da645b92cb855a5694319913e94f31f1453c51f39eea5dca8d4c3a119722684a0183730f5e46a20bac17515d918d631a91f2a28b168c35a884731aa4b2c4058039204b1ad40ac98f683170e6c19d82ed228905d60df87fd031620fc8128174ab77061437c5025837e409445c86b92b755c264458aeeadcf0d5c22c4175837e062c41f81751d9e1ff45f688b8a1171024cae417583161f143d781750eb6219452d8cb90f2e37666ec8ebd15dd376657e8aff0dfe376275ed79f11092126bb4908a831706fc3fe818b11a64094424859d036a3af45d680392fce138c2e5508b8b3a3f7632297410ba53af60df88d321161ff481286592b463f742bc9843204a3af445f418b90925b9ccb5818a99e703bc67982caadcf06fc462818b82ea062c3cb875b2dcd062e424859d037e062cad18bc9315e4b4c5d686bb325521263cb8848a11700948454a7994f25c22b86c651227d5b163fe88b8a5a714449694c37986e2b02b5fc5ab315121260df88490ffa234c81296c4909305d40df88492d7e5c265ed89bcad7f1d6c0ba96bf2dcf5bbc52d8cb92e522bbab5fc175109206fcb5f80fb037e5c24b7386bb0d721ff4aef5709b24e102caf055dfabbe1e9ab73c1bf259630542878bdf0c9521260df884914f3008c3fe957904fa377a424c1bf03161ff429181e107c22124c6a88b911761aecbf28038909306fc53c917d03160f843fe852303c2212412b8bed27fe5dc49654a798ffa23442c1981683175de40df417582ea062c7ba87c914f1062e3cb818aac2b008cc34508b804e5afa0c5c1b502ea06fc3fe837d1c26638cb0a80232116234c8128c2d05be1a6c0c585791d7a115ab0aca790051422e0df8175036a0df43fe908b2e12585445c98d52dcd5c261be859d0ffa174c5d698c7258e602435d8511325558560df87fd0a4606d4b0a92cf25965b9e35d9842ac2b638c0df88b52eee003c1b38a5482eb06fc3ad81750f5e219452d8cb92c2a637ab62c8bb31aa3af2912c6d12b35211e35a88b882eb06fc3fe817511a64094c938797108d409620386bb117d211e0df902502ea06d491296c5185a5b9cb84801928b6008cb2a87fd0f4e5564423570980460d3404181812e1928f62d48a3cac53588caddcebd117505d63cb8174a8cf61d459d4175837e1ff43d396292dce008cb2a946702ea56ec00482fb06ce3b52addc00f05fa613a0bad6e7004606fc3fe87a728ce58a4b2a8025244a))) (q (q (ReplayFast.packedGroup 6 0x2812ab7d8751541535629b87e293db2cb459e89ed154539265778a2915cd0c7602c956f0b3a0c74c7594d51c920c74c75956f2b465d460ed90e0a9ab55bc18e98eb2c2a531cc75921d2ea139262e597e710de22f218ec31d0f32016218ed56f00b2531c724831ca4630d3c74f4e498b3a3f4c72481b50932123c3f1828b0512387c0074e498b3a3f4c30885cb0ba202040079777147a230425187e524622bbc57394d51c925e1218ed56f298e167418e81b50932123c3f1828b0512387cb46431da98e016430898e30b3a174404085cb2b465f0c7e9800f1fb65ddc28892d1063a0c84325828510f63c8422888f0af871674326860d0b955e86c7a9692aedb0beca4d556faade1e3402c57518e664b440e99882aadf55bcb87c5a300b21814b7dcf2910c155d61408283066155be5778ae72ade531c02c875b0c2e5bec41d88cd1a0222e43f28815081a053c37d856715d61ec4aba8882adf7531cb7bd80b15e155be57780590f322b6c57394c72ade01643ad86ff15e25bbc56f8aeb0f622b741d0940319aa29c453a8a771442284c4899313b22e2b84214c6ff14421c6c242858912660bd41798aa715ca4c4c47d82c7230a05ac8c78428addf233c45e9337a66e22e2ab7d811298f1e4c02c53db834a003a9e3cb112d9a53ca0cdc19b155d4f0e0b680baa66f204ca8e4d679ace37aa778c59d0cae3bc278fc7df1e3d4a06321956f0c9546963cf81b0a1db2f6c31b87d3303d40969ff97a10c8911a62da807108d139064bf826c80b301645764cd5857e1fac72041d18fc2074439949b583b61cca274cb01155237e4579437996122b147068a8e86ef335444e422fa2121914143812300510166274817500b21e6c0df97210f9663ac39981b32f661d6cb778adb15ba296c4ca90ec80b313a40df805931d61f2ccdb97210e662f6cb2a81d9039a44241ef81232ed9016627481bf00b2231c328979b24da204c40a98430c8e02e63ce931c80b313a40df8241037e02e440a88130fca05d4274875b00b2161c42f85a90b3a168c2d5886514b6298452c8c7b1342291c5178d4d136a409456d8039026a003c0c981cb045e2ebcb6581b513ba0e641ed93390a1264bc32387ab0ace139c071824f2096090c19a837910b20ddc5758adf15ba61cc1f691a486f3219452d89a106f146965708ae915ce314489c502580b216742d19280936b16ac2d48bdb0c6e1f4cbe44059817213a44da86450c8614243ce8861036a22744ee82eb00b24cdccd297f3204a642cca249b5837e02e440a881302ea13a432b8bdb0fa606d48d283db03aa3f4c10093c3278e0cd48878017048626d45de9882a78f4094175885b06624f6c56f53c3b1ee666c0538038a34b13a432b81bf01724694cda9281aff25fcc8124c63884a109c148813718c530ee61d80eea34b13a45ed87d30cae06fc05c881510261f940ba88912ff25fcc812875b10ce298c4a88a61148e296c4ca8c7b036a080cc7b8039014a029cccd971f0572469458a8b1116122b145479281105946965608ae515ce2b7c8948a8a9b53296c63d894595be2b046e38a8a817313a40df80b9048323244a240b9837e13a4b7b875b0482217c2d485ab1172230464780b906e22ebc00781cb045d0dc64ee85090f4902e664785a310ca296c4d083eb2ff25fcc8d280b90f5e2ebc447810f06e236a205cc89d0f4e0e6405c4371821e2194532891314b631ec50f8a590b0e0dc442c82f305da2b3c563871d0e3640dc95c848532f90dc64d0858713820dc4749cacf0dfe2b426d4cb1116262c246d48ac486e30e6c213819902c2017c09980e30c82531c1b84c8f97b618dc50c4241837e13a4b7b8175048206fc2748c8f14b6265450f96f72ff25fcc749902595be2ba4573902515c1469657e8aff15ea2bdc812c6ff2b5d3a4ebfc902515b5090674982410c8a4ffc5d686430a1227745d787a101ea03e4007803903e65c3a120d555037e2f6c32d888d112207540da8523234a00d42c293c7147a003c17e8331065601e412093c2a34b5f1ccdd80389d275bec1398fd31d2543b66e78ac0a04b1d6cb7d827331ee3c9c81294e107d600dc5748ae515ce2b7c5608add140a43b41cd8a8b0332469403498150f5e08eab7bc59d0cae191442493ff0c8603d42848baf300959fe01a9750981323549b644e995de06fcb3f8815181213a40ba99c72dee47dcc75875b00725f0c2d485ab001e5f6439981d32fa95f6690e879d0ca66712beac5a90b56003c40a87e50eb61ccc0d9932b03a21eacbc085090c8200a40bc97d511aa22cc80e96ef07c2057c52d8a6102662654523805f269a030c37a97f90ace0c5c5698aa522de2b12be1d9c921c20a040ed96f314b632e444397c311aa101cbec57c3b0d65bcab3fcc0909d2671cbe1967f15dd5f0ec7580332ef21c9c90e87cf0ca603d4ce493ff0c8e217c2d587a12db2003ab3fc1bf181213a40ba99c72dee63ac3ad88b9118223541f597c3337234343d787270ca64ffcb3f99cb10be16acbfe99aeb3974ffc430864500b25a32b3fd6ef14b6299465c89131d7a2c045548ac315e60ec4b3f56f79026143ccdd97812ded3e4e4098f92b3935e04aa48642b38f1e4427459c581ea191acdfcebd15b555ce2b09572aaef12bcabb55eb8c3e57aacdec7a3036130265778c0909d21e44cde81bf102a) (ReplayFast.packedGroup 6 0x6cc6728aea8b635a9c56f978514e21bfcb81893286175a9c1858adf231e374c63b85b115bd463eb53830b18ee0d74c3b45b1866a2b04bfc85b115e6482454645b1aff21bfcbcf8e5115d629c43d8875d12664a6c2d890a098ef0cd457f8b6316b22b448c78c7706ba2ada185c0591c1e0c2a8c7caff164a2c4c568990b1535374e57e8b11159e642c54c430b95ca01641858aff164a2c4c56882ed24123cf454d430bad4e01646e9830b10b21bfc74994eb24123cf454c430bad4e01646e9972914ea284c5388a2d13ea27a451092fd10b6463c5808afd1586339418585b4a31f216cbcf82ed05e60bd45698acf158a2b2443e875d0c3a37d466a8c51151212140b688fb0da21a1c5cf4dd395ea2c8c58e8b09158e2c9cbcf86ff0eba2ea41768cd514e229d453b8f3d1442265c4998a1312262a4467285930b2a0ce47d58dd302da070c0dd88fb131a402c8c786d4a5fb5ca453889330b122b2479e92fcad4f354c1364a6795ba299c54550f1a1e229fa625cb55169a2d3ccc88b5684db09b45744c3b96ea2cecb70821484db2bbc1369874863b661c591426d95d22b94b538c4b063a09b4bac8c3b15815d662d183550c8a181481e85eead4f0c7440e96a6a5470ce49514c4b98962b929e3c58923764b868328a7c98970c746258b6716d2616cbac8a6b18de34649708b349897312c970c0591c1d312e18e881d278d0c7602c88e5063a312c19a835906b632b49704c4b80b2312a705c04d02420232136cae904da2b92543c35d10f909b656d8059336a21f419a8a8711ca1884ccd915d1c1630ec1ae8ad91d2609b2ccdd99b336a168cb7d59b58c0a666acd7c5a32d25302e175885b18160cb2cd2d2130bb9666e40e8a8711ca4f1e9e38adab2fb4cac3d55717ae2e2dd458d8aa315b2642e1769208ae2f539417692fd313953965648ad72e1e2b1261dc3350c42382c61d8b0515e65ca41d88a7113d2265c9718a8d06ba5fe4a7283129877382c19a915d06ba454c37f8c3a9c172bd4705835d2e2d63de69192e2a9772dd458c97ed2975627659d96e116325e6e9198aa0a5fb5ca453889330b124bf45854a87950e207476296a698772bc4136cef504da2a8458c8a0515ad09b677a97f92e525e7c5388a6b132e24cc637899f0b1e49d4453837306ea2b0461b87f304da43bc61d571796562cb45488b09158e5ca49649166ad4f2b6c57296a7278f2bc4b8b8aef278e2b8456e95131fe15c5e5958b2d163a2c24b87c68529e55a9e57f8b6716d25b7ca798b12aa1b14dca864a8780b22a1c17083592d4e04c4095845aad4f3dd433b950d8a5e2152970d7f91c164574b7e8ac32e9e32045464e0ba2ba2bd2543d249063b313402cc059063a2a1c2ce90990cae21bc2e78db70b9604845d781b4950f0c7402c8e0b150e4b8446196a6a5c301645438e0b063a230c89d98eb25c137c657b8b1d16622c2c5028a92950f016418e8e0b1186543454386511bc64c741458df107be048cc4c4a8780b21e64a86831d00b2382c75788c3117a0ad41f5970f2e2e5fe4206815515d6626432e8f7307325e6c560861d15b62b747e7975f155a2acc5028a86af370c7402c8e0b2e2e230c45e8eaf056a10340aa979b3133230c75788950f3a191abcdc059063a382c461887b066a5434b879717117a0fac32e8f7307322b0457597f915ba2a9cbafc2c715ce0704b08487590ea13b2b82d705164d5c5ec4c8e0aae1f0c7453c8e0aaa1b382c18e8059298f230caaa54b791b21944b534e0b80b21e3470552e197b60a1c8705103a2763c7c9084e0b80b20c7470592e111b219446f18895051637c41ef81292f3537c66f186512206322c60b85312ebe37c2970c0590f32382c924515396222bf45678b6116462d3454c83f1140925ce8ae8afe929301945b044e9903a1bfca5b95512a1a4574baa8af72dfa2aa4ba78afb15e61f9c34282c713ee1294253894912e60e6444e87af09d2454c70c4973858e0cdc34287e70dfe622c69c848712e627f4b0887b525c125ce17882ef114a23fc53f89230f6a451a4a4c3370d0a2f6cc4592331a7209a4243892312362524009821f12ea25cc63d8c6f1a9a2f9c990809d225952de40e977e9c1701643cc8e0b15d13a7e14495811d3e0caa705c059063a48e4b8795552aa223645758adb15ca2b745538ae71c162bc4570912f8fce1a148974e0b95ce2b843ad87b50f661bfc5788adf0fce3bd473586850b12382c4fb8a7f150607a425289f51266284c8968045230a2ee291cc8d72d5a2f6cafb4e9f809e023218ec31d15d12126c4e8a76867b0cf4545431d80b21e345778ae7298e0c7402c8799296e2124b8b86110b3a1bfc57587b12ff22b6c74f8ac11d7a5e7c5388a210dd638642e88aab00be538c94d4e9faff2016474f833515820e9c4fe8aa69093193470984d92472326c0a58848b0eb5bdc57354b7863a531c02c987532fa168c3cc98f70c0a17aca5b88cf15de61de5738ac115b661dc3d88ebd14e22884c85597d863a531c5778ae700b25fe45758adf0f621bfc3cc8ae10b1224c450e8ac1321738645535899adde0162c3bcb0115722b4c58a81c1066e467ac3ac0590f320c74a639898b0d761dc5b7584385620802c05cb6d0fce2dd2bfecb5b0fce2d82b74c0352dd15f5637f8ae6af932c145958b7516aa2a8458c8ad72fda)) (q (ReplayFast.packedGroup 6 0xdd406a95511346661c8a9421585da43c45878b0b0d0a0852cc3d7f915b6634c74a972d1be229fc54285891266244c37f9706b1eb4b24580589986aa3cf2c3bc7cb2f661cbaa6cc37515e14cde1ae8f3ca5cf128c97352cd9dee2a0c5098ae50d0a1b44545816d15b943c61f88e6b21e237c2964cb1507e25c124f6cb3d15462b646b18b1a93470dd406a805909cb235c272861d10ed139646b913f0f8a225c5ed92392ff219447628283050e0e646cd8adb31a6457442687e510aa139419a8adf158227b44d192c913d2215c4a244e590fe139412652c993da229c53f899712660c542c4806f15250dd606a88c32aaa035402c88c310ee21e419a8eaf117a0ad41f59551081a0554c4c86510c3a2b6cbfc837515b937c66f88ac8a2473c7c3ea8d6486eb2b7c5608ae522462a2a06ac3750b464b2430096fb06ea168c96486010bde035402c94fd10c2015418181a90e621cbc26187cf2f025362964c375266e4b241a78359249201644678caca5934cdc1ba85a3259a61dc43996faa31325e49649188b0ef0dd402c8caca59b0dd42d180d500b2181443b85ef0bd612bcc3b88f12502218402a800f035206b4398872f09921ebc3e7879d11820fac966824715de2b04424cadb10923af2c3bc3750b4618142f584af01aa01642d185ef0f86218439780550352003a975d2eb16595e869d781d9049a092416a8200a66f0dd47da80d4a5d72c6c56c8b75160e642c551437580b20dd499b92eb11ce32c2975caef15c261dc02c80d525d62b7cbd097b715f55e86574805901aa0dd49758adf30ee63d4cbe80b1082e1f9cbd08a7f14fa2a0c4fa8cb91426661c57253af83a64ebacc3d1e30d0a47946af597d95d263d43f397a114fe2a0c5098a8b15ca1a14a8158f5af6e2d42c3bc05906ea4cdc1a792d915e15d6603188f6a75307649d456a7a74e1cc2975c05906ea313499b51a185da1624728940714e25cb497589e9126646845f387050e0e23eab26c9111ca14cde1ba80d52d4e593499b8adb11ce2bc47db97f0a66f239c99b883aac9b01646c787c32ee61cb430b858323e25bdcb2656a795de035402c96a72eb261dc57a8afb15ee5edc583587795c20354b53975906ea0164bd68adf2fb72b94bdbc589280e60dc6ee57ada2ba2cb456c8e5114e227a4b6b8dc91bd611fc551805f0e5a48740c095118c3a5442bd0cddd15c95d66b778374ad4f0dd406a80592d4e5c5e3e1872d24925bde472930705c2135c42a56a791ca22f4c6a951c86eb0dd4577549b8c36526a63bc06f13d2265c66890a306350dd663b837515b62b745748af115d659de3f397ac86eb0dd402c94eb919a4bea63bc37501aa016463b549b86ba21fa63bc8e30c2e160c43f86fb0de631dc0c19781185234cc14088549ac70e6c176806f0672358a1bac37515dd4a8ec24997c86eb035402c837515be4a8c57d8b0715ee1a14b7e943da80e3f9a989cadd12f229c44f487c3287a1cb2951c37515ca2b744bc8a6b18de2b847f88af0a1ef43dc5354ea39d2a426c751995724113a8eb8b87c310ae1cb423f8ea2a4135e7c58792a31599426e54b8a8f15265c3c5514e9596422c745848b2d158e2a441f88c37a2ce426c68c499186aa25821bacadb1aa6035402c8c3715be264450d83352412424c9ca837506ba2b0474a8587233e428c751cea32e513a56560805924122184c7a97f92f3e0164989949b01c63a5407c812506062eb401c81a9102a1cbcb3b88c0a9370164325850f2e52130453884eb13d250f623f97b6a62763d402c99c30e5e1cc43d7847f11164bf653889e92f6d48266d885850aae3202849c4f309ea47c42b08c81acfe23024c8c0d515be30dc30e887306ea5e8442f85ab0b52526c007437580b2424c2c385ab0b5202ac1ba83eb1516230496788150072003c4c8872f243a1e7407a86470256057a4c8d7f903660734560920919020cf45554375af3e424c9a685ab13225fe41f0837306ea093c07192fd11824b3c40a80392ff22644bcf837501c602ac02c815f032204ac323879d0e5a11fc5608df11bea348cb9452fd91661eb43d38637243a485e099918f829e063a849d09307d623048c79217259e57b290bc05901ea03fcc7a921d001e21848d2c1a90e5d463e1f588c10c8a192c29486770aba04ac40a88610072057c02a80aa9323264453b9728a1275ca453889e9158237c42c489449ba70d744b04c3781aa016443c88bd1172448415a8adf081a055461b835303fe5e8442f85ab0b52003c0e991a50e5d30de19a835f186e161c2d585a9001e07343978731323e11fc7514c378c961e74b94872f14e206cc4cb8c3681ab03545774d8f91ce186c84940d595ce035457445b1ae0228a488f426d919a21da06ac26d0c2e03542d888cd2ded16c602c88768617128c2b384ea81ab09b447194ef04da238c02c80d50c0221da06ac26d061616c402c8dd311c6160c6c786f301aa485c27984712fb5374e02c8c7791c6160c37d86f302565e040c48035287a1f2442a45b18c2e09b2185c26d00b2238c43c426d84da5bbc5778ae915ce5a9c18585b106a64e5402c8c770b465334a69910498ef2b6c37f8adf15ba5e1457583a114e229cc53a8a770f621d745108a1312260a4c98945b195ce2ba402c8e0f2d4e2b7cbc28a7113d2288418585b105d6216c2da805f065e) (q (ReplayFast.packedGroup 6 0x239c97085b11d82333c7a6878d1291333e3cc8cce9d83239c6c78ccf06b2185c43f4ccf874e0bb41828065223e333c76045b185da16c491452e1a3424b2e94e87932593185c2c1930700324f228d0c9ed2342482659e8b0b29e62cea8d0c58905da0c1497f893114d63af401c87af1b024b245784d8191c61e4c2c18d80946f2c444db8a9893db2c2459694f316550856ce1821515d2216433c83050dfe5d7c4f69551146e2bdc57a8afb160e2bf477e88a50fce2c043c39716946f5d7c4f692090cf228dc59e8b3716761f9c71c986c946f5d7c4f686ff24120c148ae8adf10b219e479f830522ba28dc3c791a116ae65f45aa51a1860a457451b878f23422dd4c058efd1149468618291a12f594826182909b8f2645747c7c8e506b20b847c786c902ba3d5a51bcb5f2c9a2a624f6cadb2ebe1b1437f8679060a28dc7ef915d13da673c5998b3b0f1e3a8e3e5912b1d2b4cac3d349edaebe0c1451b915d1d2a1bfc7518f3f060a45744f691530f1e43c2751c30522ba3a5437f86791e7e216418293c721364b849044a37aebe1bfc1828ea32246676c51b4ea3860a3a548ae87951e7e0c148a98ea325953a5657a915d1e7e3a52bafc6b90d765d7c35d86b92f9a230c01c97d533bb1f2c40a972511755f3656f867915b62b8457786ff15ca4b8642b83052e52473c53889e913ea40ec2ee4c3b9c46139210acae9338619e4182821525c2675461d8b3d166e1f9c4528a7d19725f34aa88b3a987730ec56d59d38f1a501a61dcadf33aa4b84aa899d3301630eaceac6bb0d725d7e467803929831014a6052e1a5c22b6a94ec35b0c3a4a72970cd9b15be2b84ce98aee9ac71ae435d8039080a1396465880b1175085656d99c309ca2b7c1828d6322ba085479fc61d002e1e6480886c902b6054479f52c9a5c25c2a10ac30513da4b243f382149ac7670c27299d50d721aec6b18add2ebe2bbc4619120aebf2bbc4618aeb1e9a0bb401c8aa733ba5d7a6b1d9c333aa1aec35c8adf278e230c1828d631be200e4ceec3eb2981358e6b18adca9770ce45454d639ac62a2a9e3cb191676358c55044e589ca2b6a711c7c32e491396ce18adf33aa19e41828e2322ba1e5427292ff96322cec9e38b74a59752ec5aa4e23b386675456f99d911961aec35c8e230072202c87cd2cb25fd388e1768b5516322a8401c839b21f2202c711512391ae1e1c89159db8f2a1392cecc7930c3a3ab2cead9d515b5675e5f3823ab3ab2b7c57099d38b1259a2ce8c5310b09673e59e94f31615673616d81d729b1672e30c817d0ded671e24d8028b38b194c90e59c381922bb2694c57f1a5166e681b99ab178266de03885b4b3571ed40e18c30a70f162c9c3575f87365d7ab96c8a12e59619e07f9866ab830024ae04a69868a29a2c29c6cb02c9224e4498fb2aaff0f4cabf56ad8fa65f8ab54c2fd30a55a2e1a8968aa403162c3164d17a716480249dd6a91275211e40688472602345c45c86bf335557de46e96ad1dbe57dacdac80d119a22e435286af11760574cd5cd0d0eb200e415687ad2e4a14acaa553198ec24c62894c339225106f62a781bcaebf0cdcbaf4f819f0200a2a8ac1032a2966963b6915ea1f30ce487c574780465d1ac33cf9330cd5706ae0810ab16f65fc5604a698ed629a2627c4a7189d33563ae8cd485271d74149573f87fe62dab13c1532e7d574613295d0ac3f0be4b0f48939126589aa77c8e529dd55fe011957eb3371d7ca2441ed8e0e07b2a83c6e72a0d5f6635397d8b1730ffcc5c59238ec2648ac7fd8ff202d626e013989ab0a70094c29576f82ba5dbab97c2ff2e5d5a2e2cd968ab3230034ab355718d6a55c2a3fc2ed28fd3fc61b48ff09e53217c79459878c1e66aacb4c6591b8565960119968ad33166cb4c508b902a422a604c6b11811651616d996484e716a41395777aeee4ffa5f5c15d17d55b9617d96e4a4030a2c90055b78b4256dab42c5d72d09368e46a8da2b0d3234cc34526d8d4a49b2c7ac657328958e617d9638a40b2384902533b88e64cea9c5c28b271562665e08dcb173e07b447b566985da48a69148e50a9b30d5ca585139a332122a000c7b500022e34532891314c6284c52c8d4d14c2291c52d8c7b23021a1c684913907da0afc41886cd08554fae2b586cea66f059c36699a4a5871a1c814c1670da107b63f581ed0e8536163f592c30e85268e3f48b9e89d30fcc3f988ac86eb1f0cbb9423d9a9e32ec6c240d5a4525ca2064c0d500b2268c27480c930ee0dd42d186050bde21f49409395299e0f8c27a40c980b203544d184e906ea168c27495510c0a17bc2f5887d10ee4a0425794cf20520f8c88280c906be40f411e864517b62244446971f001e015479150298f9640a4791805503520c0a274c8d925f50dd602c84e93132016406a84e930ee53641ba955113464cdc56d8ae9259b2b843f392cca66f2d445808b63164e5c0459b8b15153a5b745ad86ff02da46ec53f8a8313d227d44998a13206e177417982f50daa3b6c25288fb27d513a6a6c837501aa268c02c84e921e24cdc92450f1aaa263d4cc390f11d2a43fc89e87e707e259a45a7598795ea2bec57b96fd15e62a345618685299543c63e5872d08fe554474a8ef731a629fc6f889e91582334454544e986ea03544d1805921e24cdc51b986b12e61d7427450f1a9b2) (ReplayFast.packedGroup 6 0x23f643180d511fa473646b938126fd44be89795131a32456c0a292e9141d46861808f79238e532402e512f8b12468462795131a3237741508d4a91fb2b045778ae115be44bc578858911fa2c445a696cd2996353c54c8a7114ea27a44fa8a131bea1774367847f0f26187418548fd8b1220748e68b4f1626353c5388a6b13d243646378cdf17ce34641f988fca39b473457251f3915222941f587e52019473656e91a18d0a16246a78a7114d629d44f489f521b231bc5098be709d21b3c99b86d09e7b1e4c79e512f90c60354881d78f11966354ac88d52a11b143cb8991f291fb1a142c48d4f14e229d44f48a13206e37d447e908ca1e300cc08086450c9614a47d48677072a04bca8a909b8a2257327e0c6170f1a21fa724c0c90d4a3f0457495511c914126cc28b32863b0c745964fc181921a8c1a788e70d4e00e416c88012a0e116c61699371eb1360656d8ac11b023f0446c91029f83412406486791f825c2c53e8cb920eb2b74832c97915dd412606486a30f0e238c30b858310fe4e549e44fc181921a945784e018c2e286a6c0cae91582380406486a51b0239227a4d55d162139265758e4915e1360606486a50d461a9c33c8af115ba00e457794f50f5e3602700c8d92aa935c663d8cb91ae237d26b1d3a52b15302e0ec93af115527b63e597b330ee63ac399494997b61912455c24d04920a9410043198c662f6c446984081ab2bb457480d52aa22bbc18c80d5115627b44a4987501923f7c362834f0f1a4ebc9d48fc11fee3dec3648c2d02ba054422849ed863203544f688ab0dfe521457348ab93da554442b80c915862b245638acd1d2622ac56b878d280e675456c913d1bb927b657489ed2aa22bbc5708949181661d466acadf0f1a5f6c5784ccf89ae1cb2605c793189927b6064867915862b24563858911562b4c4a491a115b12526cea80c89157358c84d40d595d22b6c06a86ff063222ac4f689491816333c5734c0b81923f7c37f867915be48246058cd5161e2c6c58c878d2f6d335642c98d319aa2d5c5aa91bb235229f24a4c0c915b225248ae8e930f1a3cfc87849ed819219e435c86bb13da531c064867915c22b7c56e8ae519ab2bbc61dc7070e0a1bfc1d0888714e229d44f489f5142637d46f590f30d9e00f4935906a93db2b245638acd158a3a4c01c828f13da2b5c46199dc93db1c1c42b83a1110e29c453a89e913ea284c6f590f30bba4b0c01e92129157032433c88ab13da48e456f86ff18161e1c9898aee98172d7c5b094f3162127b64a491231d2522ae06486b90d765f5461d803881ab2ba456d8ae115ca0c640648adf13da302c06a88ab199f1e34c3b48ab999e0c640648adf115627b460580d51fbe1b145738aeb15ba2a9c70087af19a938068978af099ab5f441b84ccf8632032456f88ab13da2bac79f92cd15e1302e2c4867915b25fe482499549483604457749ed81aa230c4f64a3786a63d224f6d5551581035606488ab0cf20352457cc7b197227047008c0a885316244bc8a7114ea27a44fa8933142637d46f58c3905ea0bcc8c286d111ee05b449c807281ab2bbc06a8ac115c22b9457588af06aa25845738add0eba1ec4bc283a1214229c453a8a7719aa121c5098913085122be4578adc81ab2b842c480d519de187456e8ae5115f2a2c4bc816d22a922ae0648679115627b491c8ad9159265542c488ae93db19e45778add29e62bc24a4cad929ca2b32455c0c90d721aec46588ab00725da427248ab8192232ccec879310f20cd457786b90d76232c45584e5007122ae1f58c1d081a0a9c45587af109922ae4418a771226299c57240d5aff203522d8c8e905b21f0c400884c86332bb410ad9c3042a16c456d86a50d460c6457888e70c2e4b2c03286db86b21e6443f431990b21a9433c83050632194446c8de3112a0e6414583df025244fc36d8b2516d22c4cb85806514fe265c4db8f4d15351b6e42c86ff0db641d446c89490f965ff458888ab14fe01944cb8f4d146d1b6e3e58b2286331a9433c831916d22c4ca798b6686331bfc33c86a513da0c141f088590d461a9c30b8a4115e25c2c0328a7f14fa1e644cb8cb9199e1b9c36d906506322c641cd89b715420d74a984319860a0e9c75e87af0e5a1cbc24d84910366075c0e683190052003c02f914181f204ca832c6ff060a60c45af4ccf932e1e6430b887f1e9a0cd46678ae115de0e9c63bcc771515333e5af83a7146d2906bea87c31b0200e22d8d9c3042a1a9433c85b1164a2cd457f8b690b12419453e8a41199e55445b34ccf964a2cd42c4966915fd29068dd8b128b63670c10a86a50d461a9c33c85b115ee5bf4583803914825bf49658b010fce229453f8ec3126529061478b0715ea0c145798ccf0ca2236444a889905160f7c08781290f5e2364583861712921bf458085670fce1f2c57e875d105629145208a21145a31bc38d99ab27c64c848a04ccf860a333c58091a18fce2294457c8af14fd333e5798b05060a36043d78ba714e222bebfc89328b63670c10a86a50cf216c4aa888d90ca2225444c828b07320c141ef8129025a333c56f82ed115e447c2c4970116161f9c455806514fe54444cb89b715253b063cc8876915f0bb44e08a7d15e2634c57587e7115d333e46c970c9293185c8e645b1b386085457786a70d461a9433c91a115be))))) (q (q (q (ReplayFast.packedGroup 6 0x46bc478922903623b540ff82b105663c0a76ac86301aa0be41a98f4d1da90c7618e8b24a453218c06a80151496458c8d788f1189609940d981cb039e65e4a9c87af29aa14ac61287e51fbe191c08092af1e660e6419288790eb62bbc4458a7114d628846378ddd16d230c45b051af84ca002417c83cb1e5e5b941ca80fb175e545cbdc9978a2c7218c06a97950029448e5f8802898331f8ca6a8c18a1b7040c2d582f91792509c325837f0a12554a78fc5a90a2238fcc6098492fa253323ebc7d71e09292e525886301aa005451589529db70be40e9998e9d4b008c0ed8c289497218c06a801514560be4525878706ea50d43e192570e5e074c0ed8ea532964ec401495bf08263de400785ab00fa5452752c509092a14ccc514a4b802a218c06a8a2b149537561aa8bd09b071f34284984924c238fcbe892f11b0533563c783532b152f4617c93b127660cb40ed80830051292e66a8aee94571f2cbc188238e6606d43974015802a2b82232c7cb08ca3a944488bdb04ba5f8cbdc84698c720e4a232c7cb22124b4c8b18bd6802b005457440b785de41aa00acae510c603542348015016e2b7c2328b19158a254c3f285890e162c6c34287f321fe436c3e18375286a495c3d287a71ae200e423f89f3026a426c6fa85dd0076279439e921305de24c2232c86301aa11a400a80b70fca2b7c2328aef104628ac518c6b90d764b82515cc1b15d5208e5608589145627a46fa92e317ce11fc51589f513d21fa43f588230bbe17843439213128a064c3c68dd32169208e1d88eb502ce4b0c0a28a0d142e32e44898823174d28ae3f487eb141e29c49618ba710421ee43db8dd50dad119656f801508ca2bc43f887f315821a146a7923314e229d44f489f514262f9c89692c31d69119643180d508d202dc577401588d2218c06a846514fe005458780b71bba2c6c4a9c91d182a1ae440999bb0a1e22e461287ad17be46ba48ed1dd145502de89187cb13ee1e34895872d0922126c5e88bd732090056572886301aa11a405b89f7002a1194522891d154a48a43b28f1f1bf1247623480b708ca29c44318a4b01a902de23280b68ee322741cc92be832b1d9455340b794fe02da05dd2331515005600a8ac0816f3774578401588ca29c4234886301aa292c0ca8465141e26ec56f846925962a2c0b6833900de080c2c4870b10c637244f289ef1a9a254c76d80b70176005448b891d125628c43b882bf08560fcc578419595be4b2c1018a8b00de0ce40b695cd13ca27bc61a8953133a240497280bb012e005448b88f70e0e0bbc3a181951c19292e4fb8d4f15dd119656e8ac12aba11943b2964d154d252e6d8858488cb2b9456f955d08d25934b6f846492031294c7d4465945a2a9c8ed82c7066e16244fa89e912ee1c2c2d98be708ca292c47b890102ce245c4a58013013a087498d90c0adbf27a46e4564d95be4b2c4f495cd9b922a2a72cc68515e1292e47b89c320d644e42b68e591495119625284650e8156464f48944aabb2b7c23489e91bea11fca1a8aeaa9cb03ec1cb54358f0e46ca988cdfd151148a68818ad2a277102c45e4f9388fe46ca515d2cf14553c7e3d791dd1f264e02515d229007127de461913b11fb3c7c5eb4469958211a457348f98eba1a1437f858913ee12942538a2113d227d451699ab20b266e4cdb912d3246476c4918b9f013623fa234c46915b905a60b486d088d32b845748ae511fa2b7ca72846910c60354aae88f90d0a1f9c69c8e1d154e0cdc163931091f32afc19b82c7262226ec5078a4511f21a0c3438a2b0fd62e7ca1a87b30f6a20842ecc5d9178150d616383370eba1bfc2c48e191d56287451286cd1262321421683091bd528ae16383370eba456441887af0d9a10b4215839907d62274799889f17b523e619b82c72622283c0e085890eba34e447c87eb0fd228ac70c9059335620845e096ed0da928ae50e8a271a9a25f42ee873f043123e669c8337058e4c4452281c10dfe16243ae9159212220c44fb87b50ad612945e08dcb123223e44ba89f314564c5c10f90f3173e026400948f993823a6447c5311838216243ae8a2113d225dc4cb9059262266e410f806f2869557656f88fd29ca557457886850fce34e470e555da596080c8948a8a91fb23f457555318fce45643da87b3058e0cdc3ae86ff144225dc516871f262e27e49f191db08be12244e189c9125623dc01083f505e20ebcb085159a2b23862a72c46910c60354a42c8c3074b0e9478c512993d2253c4cb9128a6270afc4164f199e322252234c8fd10c603542348ad1159e2b5c5698a2925fe2b62234c8fd10c603541b4931308d24f1e5b38a4116e94e0601c9337881648a2989c8fd10c6035497fd12f25d3305491492e1807247768ee830102064ab2966c0330d764884c2752cb8c3a2a1e3cc8a86a45300cc35d8101284e578400792218a222f2a8eec81504c6422c28887aca25f1ae4967850f102630945ef97450c9645f4a6a8e5387161ea271cd5e1001d387637f85890eba27dc2538a0f148a29fc9a784e9264224ac8ee8dca88d3312c47884691c3a394c5ac8b112d9a5ff471c8d4e9ca7394c59a96df16262d8c9198d4f0f622a6c5388f4d2441394e514912f330911a65b48b2d223e2c6c5b08b6f07621ec43ae888b14e228844f48e5308d23392904d17d29a9) (ReplayFast.packedGroup 6 0x593432356f79b06194cbc0921d04ba5ee4bf1863931855216bc08bc89e933d2458951458276109a78cc73105121cb271ccaf114822ba263bcc7715bd378e6568101284e38e2656c033006a4882525c8d90ca2378c78c94a1079e2f5c2988c170df21bccc43861b031127de5778add15d62a9c525888a802b0054acc89f711964514656531b880622f24fbc9f7002a566435a80c9290a44bc00a95990d6a0324a4292e893ef0054acc86b50192168c4fb949723ba4c6c2d18861259e0e2466652cd806a4b32accc0152b32032433c83792aa2583cb7b8af130aa29f465c8a4127395bde7da834f06b24922b76cb6f0f622d82a85cad115b22b5ca858aceadc7009401187e2ad770acc3d65599802a0de4acc96e32d7619e42d19497001e5b04288826330921eb43d787e515de38ec57856e38c0a168c2f585ef096612bca4b85a3001e6084b0d83ff2a295aee35b86b331d2586aaccd55106f155766728b60a5d70ffc1318392a35f080412548938a6e1cb2400c8db112652821bcc801019219e41bc8015235e48e43c9894f15e23f9c5418a1314fa32e456e8aef15ca4896cc4816d244946be00a8801019219e41bc91af25d64924a32c795298d4bae97597c925cb3f9cc2c8a7ca35f005440080c90d6e1acc1bc88d7227e2f6c31999650071200600a85a31cf2200271fc491216926decb783949003005430283790f2621f471f835f239a168c4db949725ca19e435986b71002003c57891af15dd200628896c110024ac2972c5a3299a51942f752bf90aa212c15482e29c7f2bc400a83790f2a181463c85a3298e525c76288d715de38fc33c86b30d6e3cc48d7d61b0602040c01c83eb055a0e548d788a89e63003c0548f309c7f38fc0078bfd1f52168c2f78e3f001e029cb0d8301257e0ab49f94ef585ae092a6aacadd15162b04c7b8d4e940b00844e4848a936f50d4430849117a51bae57784659a9e2b021bccaf106f226dc3758019002a119406486b70d6619e42d18fe724922a144898aeb1aaa2b6c77a8ae714523a1457784a30c0a17c48a980a92ad636cc0048a5310e255524dbc3790dd6005423289b70c0a1e34502515389e613c42968584940b281443b4d55969e2c4cc2d8ab706862a6a502d87711e126de1af8fb48dd72bc400a860906f211940648679136e49241aa887d15d63f9c53f8a2d14422ba42d18fd30b462b9c4fc86ff0dd526de23280c906f200543c68991224223c435987cb22563c8c93081a903ba18cc972494f86aa35521bcc465019219e400a85a30c0a33bcbfc955315d62bc47f38a7f129e265c516854306f226dc8a9437988ca00543028cef2aa62bc43cc80c90cf23ed494f833506f223c24dbcadf140a27e425185f1012a42f21bcd7f91fce29fc4cb83790a872bec5908b0f152e2b341cd89b686f33f9c8958f1f036644241cc97f914fe2a144cb891306f20c4c56185431511554e3cc94c786ba35529ced93b16cd28165028b128dd7128c2f880a3001e1bac51e4a05b0b62a6c5688a0515fd4b961439108a2b7075c39a50bd95822b7457292e515153c7e32e8bdb19923dfa71fc5a30bd617bc23b903d0c95119600a85a31cf2119471f8881002a42f478f800f0b46525a85ec30122b5079614481e49e3f119471f88811e3e1ebc90493ff15e219e485e515b8b46586c0818ccd22b6040c66685a317fa43c47d4920927394e4671e9854a2b71adc01c82632e4a4fcc881c28b183142f6441998d14d538fe00a8aef1c7e0e9276ac6051d8138fe2d188611a4b168c17f8301001e14446928baf111a47f2692d2d332c60e32232c46511e200548908605253d311671f964d0c91254e23497e2802b0054570489f9a4a221a24acc451b8d005685e801510c603544a98495077e3ec476a8cc503be1f2444f50bd92a6218c06a910315d22b7c5728953092a00546cd8aef15ce396466288e5103a1e4c5608af110f20cd42c48c4f0dfe42f49c88aa72a2601bc4f289eb18f627a43b08d1917e630d44988bf5121e283477389b322b612941789318998b23943ca8cc4a78f2d84bfe8ddca5ff58944494953892a005443180d52aa24bfc24a80152aa2254c86dcaf130222ba24a9d3c7092b005443180d52f7a531c7d8834f12a62394c5c81db03a60dd4a1a87c3092a003c86d8038a9d32f946f554c7802a254c43180d50f0e0dd4a1a87c324ae1cbca638a070fae1244aec93f30072003c2009598a98f1e1cb7b4953802a5ef443180d512a62b7c5748af1298e2b926c1d55d1b05531eaa9801510c60354b5d83eb298e5664b2695e0a98f0054aa996bb07d6218c06a8d832bb26524175830129d21ebca63800ea9d31a14a74943f0e7a38eab5dc58933a65cb2b26c0fb2439360e5ef8d82ab7f0d6c4b0555d8f9a5d0aaa9c0152f7a2bbaa63c511317a0e3298dd2cd0071458e0ec96e2802b00545704495892a56fcca54f0791963b4a525cf071df1005643180d5002a292c8b18ed585f2099476a96bb0ffe00e4080839532f64ec25f9c58917e54afe081841300725d941c8938b2ee5436e08185ab05f200d491492bf06524fcc7bc90daa57f040c2d5805d1fda5452914c079014201728d7c3991c793b5640082632d75292e76a801510c6035452594c725fd3e061e5972317b634dc3e88f809dab292c43180d5002a0be48b1800904ca)) (q (ReplayFast.packedGroup 6 0xe265ef80151c921dd40f28a4b07d252141c48f9917fa667c01c938b26053e66c26800f0a2229ea724c1e5149600545ef83e9290a3e641c694271c92003c3e785110072204453d4f9997be0e2665698a487031d3c4274215804a3e9a0f2c38905fe0e048e680150ef608541f587fb04ca3fec6c187530f4e03ec1c681f50f5e1f0c1ca840103ca0e642d18a1595e22bbcc01979087130e0410a91cd002a1dec1c48bdf21190e2600a838d08020e221c0c381002a28546c1c50f101e3092613c037006a104a5e6c2590729285610a838117be5afc43098cf001d0e0600a87810701079617f80151cf22f3401c989f03ca4c0a1c0c215142a0e0400a838d0202100401982ff07d609941ca9339184e5c6c9c587aa984f23c400a85092762309cae887e515e2229c53e86eb99721bac56e4c2790f221dc890835f184607d40e684d3048d2f3673c90f0942b085400a8a1508022f341c64a15942a2f365ef80150eea0e0410a8bcd02060e2c00793ff24122ef25e6c0150eea0e0410a864b0c8a14a428892090cee5c940979782942b0e0410a8015071a0e260808cad001e16ac1c4438d912634346138752871339e4322864b1f5214a42888677001e04bc1808383936e54521c0c21507060bfc43082ff070243b4132889d179a0e521c1d6bf17ba5afc43083890c8a19741c64215842a4734a1380150ef60e0c4028751097665721c1c0150ef60e0c17f87fb14290e0e8e6838300292f2623b800e8707509c7248f75001e03ec5ef8c9c842b005410a8801284e2f241c18d831f312e8e25d8ba29b07203c8068d510976003a1c1cbc9002a08544008383100239243e6921d32a203ec9a2885f0f42192a400c801198f236c6634bc9802a360c5e44fc19b8e2b225e4cbc9042a3c7c5fe80151bc636045ee4bc9842a2ff49ff8bc90782665a78fc8db29410e0e9048e48842b0e0c10a80151e3e3e667c6895324113c7e1c180151b072ff440793ff32b90e0e10a83831b06482400a8e499bc6624a6c1c383284e00546f193ff001e3606c26900c992f12c4cc84a158ea607e40d598ac87070e0c4a9c65b17ae2f6c32e8baf04ba254a1c1c38310be28543e88509192e22721c1c86132620e0c3e9889c871b0e34007491196462ccc5b096cd1c490e365d7838c91271d5c9e08750842b00543ba8215006a00dc41dc80f1b15085600a8775042a23c443c912110760d7cca589110936224a488d94b09361f346d8992e907708544788015146e20ec7d494271e6623f6007887f8962124451e483ba84e378c9ff80392a8a003a234c55d0ab21d4210ac0150eea20ec51583a50f9644ac10a8891140e11a43d5483b9e3e08563e591090e5a032624d8bd6802b005410a86a5019220ec46688b9086f204c60a43e9804e193c5e44215802a085435080c90b461a84a7e9497095e629210ac01510c60fa410a8d811582239c1a78fc11c910fa600a83e9086e4a743c992c90d4621fca774437802a0fa447386170db610dc17c8fb1077e0d3cc5c963f1f82116c1969929030e382c1ca4437802a0fa44738f990c2e23f420083ff086e00e435185770de61becbc0818712221ebcbdc49119222542a21bc3ff11ce185c7e094f72dee10da47ec3e9002a239c30b86db100223f471c4c45adfa2a82488c31d15de2bc482496fd1222220a47ec01507d221fe30b88e720cd0fa600a861707d21e4c61f43e987d221fc00a970d188a23f46c193b10fc6008cccf97849b07193c2849887255e104c15687ac988b360c47e87cf2f0254e413187a1310e104a47ed7252f7223f4b8884132f0216ac84d988690ff21fc1f48c452f6e0f2c71c4c45988a0fa2955c7651bf131166c1994a90ff0fa417c80150c2e1e641a9887f19aa236471c48fdae4a5ee420997810d4e2f221f4c0152e260fa400a88fd188a2bbc57883eb29ca0ad415697250f5a1ebc90e851101f64aacaa154e587d6104c01a86a70202206ca7287af0f9e5e04c7392ab87323804442833514d629dc6378913114e44f487f92ab15d631de1638aa6988b00541f483eb11fa2bbc62282b5055a5c943d687af0f9e4874288978101f631dc32286792a860e64bc88af0aa87550c4db4c77806600dc5ef81cd3129311600a83e907d623f46228aef0f1a104c01a86a70202206ca7287af0f9e5e04c7383991c020cd4578888514e229ac63788a7227a31dc57054e58d4e5ee4bc09772988b185c00b835d335a104c01b8c44a9371d947854c458c2e1e6400b949b06ba4f2437893d087d35c5c00a878d11fa3114a72803307d1311600a94e504c655145ef8c451a6a003a622c51109226304ce28c44aa8b0bfcaa2900ca9cb005447e94e487d300dc131972f05660fa4bde8d35860234d21f4c3e91e655ef69d190b4ae5f098c78183012f790fa617f83e92e5d5ef6131900d0f5a42d4b26c473001d23f632888fca9cb5ef401c86a30a1e593432997232f010fa650394e507d15ef63538de2af6f0be4673838f01f6040cc949516af5b0e64bc8c8a91aae2212bc2c28931995e0ea8a800eaee72ff4c43909b0f4d5da6171827905060e3abb2c28903c55d7e57e8aff160e2c045148b0485a30b44cb357438a225f7ab91c25d243a1eaab8bc0152e2738e4b86c8d9074923f646c88fd113141268248b34adfb2a6c54e8a29153159369ff8bfd2f22) (q (ReplayFast.packedGroup 6 0x2126424929700b2185443e835d074a3f3446588c3171e2b04577944725c22b72424d29700b20e9446588c3119a3f342ce90930bf630ac940954f15de533c2fd887d066a21245898b1516221bfc3d8875d214211fc2e884f500be4e5445b48498bf621f419a94131f5a2fac53888491442017c2e8847f18c62bfc58094db29ae2bf2631caeb1f4e3aa20cbc3b12cca63b469e816b032e00fc631541390fa5bec1af52c98ed64282849c3a511862bbc94b8059074a232c7e6859d0c2221f419a94472126504c5888fad16262c5457986ff0f621d745628ebd259251faa09d413288f184494b80590b3a553aa09c3a511962bac94b80590c2221f419a859d20ce424c7d68adb1d532ba457386ff1d51424e308929700b20e9446588cd1f9a167400c9093299e190c32a858527db59fc96751a581ea03fc90e91a506054f3e005800d06063f6a9b6d67f081a3434a5c5297874a232c4618fcd252e2bbc56e8b8f0c2a2a1c56092e121331e3484c52e195d62b6c5748ae731122a9a5c7c6150b3a4f3c0438355333218541aa8b8f036a21f294bc3a5119a232c2ce8fcd118619e4458929714ae46da94bd29715b94b26538805f1442511c2e8529795de419c56d8ae5151605b48aa9402a47f3aac55350998b3a4236308954e9d53500c53888491442017c2e8847f1d522b9a7d6c61119dd0e9676083a497d75e4cc1787b122052476bfc8a71132e423456048b7916e2bcca3f8ac4916f440c424d7f914e2265c9f68ac0874b21241d2891d086e2fac45c4849b0a23f3445b960921322b0457783eb18a62bac57387b1109122dec28859d1fa64264b04861110ee016445b8a570b96173c7d6974ca40728f4c63800ea39b500c56d51039d7a2e9c56150ed8c2a48fa84dd20331e942361d883129d8318447604c538f1a314a7e6c8cf1f9a530401c86b929853f3646786bb26d93ea640893749f33236443b4f8f88d211dc4494f3fac86294a71ec5a90a22537a6d6c8110f59097e00a809304be1aec2058f3a97470d54527425f8126097c35c92e08dcb206400784b10ea1097e04980151b0636b43728fa9002a1dd412f8dad002a024c6c180390126005440b8bdf001e2e8c75794cc9b5b00540498d830b56040cbe24d8388125502372c6e50072360c00a4bdd9f9a1092372c093002a003c3728801871a550401c46e5902e12ec3a8425f812666d400a409383ca097c353801501261dec1c486b71f1e057408080330ff6578494b425f802a0794049877b0e96097c31ecdad0071097e1c4801501261dec47281e50e96224c12f86c9097a0e3484d8bdd001d097e3a598a7100e0b646ce8f590dca659a049c1e504be04040ae95e117be079412f815d0202578400a90ed03ca097c35b838902ba0404af0801510022eac353815b0cf218f4007830100ba3de4ca891c700be04b41cc85091832024c73087a51e7e367c29787e52af6128c71e8ce1165a2fcc59e4e3d96562fcc59d4ce19c7a229231ec51103ca097c3538015071205744008e6122fa53543d287e502022eac35b8679096211f423f90d115be2bac57888a514fe29f44f48cb91bea55bc8a88b3284bf079400a8ce10b5216ac2d1825f001e360c364425f8c7a217c00a86a304be2f7a6c0d929072933861c4955103ca00546708d810eea440c7cc8fa99b0600e27ccc01503ca0e24aa88ce11b021dd488180392aa21dd488187830dd536063a5889326721b22670c0152aa21a8c6708775220600e2670c6a3071a36043518fa88dd707ecc50438983ca00541c4877b0e961bac6d6803902024b22375c01503ca0e243bd874b239a19e45ef8e792056128c67086b70dd627cc69acae130321772670c38d1f3200e25eec2af1a691d2e2af85630ea10e260f2801507121d2c17f88610c7a504a3a5d6bf17ba1d2cb5f838903ca4234080815d001e254c6705471966e5c042ee508d90c20794b8683a51a4a1b223a5c38903ca00543a5885f0c7a4234a09c25f25930574af0425f8072097c1cb91a18f020e32846cbdf0e97525c00a8e790712079484687752592440c01c81012342003c2888e6124121e940da874b14794ce625e97dea5930054846877507120794c539103a606204413187ad0c7e14448819542a11b005484690ed90c20c0447e508da11a0e240f2801521da1b24449838d2c36599a876d08d1cf2079408091a1001e144473092090f4a1f9400a84b1002a43b4cc851a182b605748d050ed8d6e19e451e847f15be3cfc57590ed16aa627456b50eda1da43c644188870f625ce2876ca7114d627a463788a52dad426e36496531125423600a838903ca1a9c1c68fa9b14e3e6640882630f5a34d4c654de385520a943a94a4b8dba1b8c43b42af85560abc3a9438983ca005401b98a10abe158c3a8878328e200dc01a885f17be18f4a0941e5802a07941c48d830a1e203ccdd8bdf2f02190a1c4c1e5002a0e2431bc8e30ef64bea1f4c25d0f921e9a1c4c0150f0200540f28a4b0712378c13282ff07d20e34080839507323e643f2863707d63ea45775067b32a2b9a7d4caf1114e29f45758cb9110a3e9e3d88ae68c6f00545258de3071a053cbec8617276a1cbc3968637034a1bd426187569f33099417f8a4b1bc60e340808395029e30943a887532ba218dc0d287310c2e392626186f49bc7378c6c043e9a92e) (ReplayFast.packedGroup 6 0x2e1c57697f9093a2de432b847f16f65c649a58a5b0f5e265444e81b507322e3c60884df062a017c8a44c1194ca244c5318a1315a62b34544982b15892e3e5bc836315da2dec9a587af113a0e64acb88ab15823f8c56d4b878b3a218402791491463131426e8750820b28c4082859d171e4b1a082c3a5183212745188c1108fe04145c39337248637465b58b5d16e21ec46e85243893a4d02778d86f31b136ae29187af2b4e2b3c57e8e5116bd2e1e08283a5183212745188c1116f2123c23f92e9001e00e4af488151b561e9a082c3a5183212745188c1116f21264247859d0cae19147788105020203d4007805900522ebc44e97f907320a0c1438861035a2e1c1b182452f2e2b0456d8aed1fc7219452d89951d665fdc5734b878b3a195c24e8b79248662dc02f8b871fc504162ce8a310cae191460c8c110932127423f83a5020a048c44e87af16f24d2c5b58b5d27022d929a5c86514b6287c57390e1ab4e2ba2082c0292c360412608c48f0b3a511c79d880d175a5ccc1c684c71f1528c61d28c1908fe12742478d21146230445bc86bb0d722fb440a800f302a36ae3d78dab1ba32dac56a8b0316ba2dc45b2982929ad36ae4328a5b1972550cb884c118d724ba2518c3a51832123c69086bb0d7257945188dab21c257b432b859d08fe12745bc8dd10b9e123c6088baf300d37469a58ae715d222743d78dd09823123c24e847f0b8e137c5bc836318222bb29c0d6c9143e535a608c03910ca296c4ca8a1f16f65fe40c7800f04c260543d687af0c7e04cc1cc9381036635e456d8ae7182262429c0c72306262b3a870c3a5183212742478d2116f211fc0da87af15ce2ba46e8caed182330444324dab8cae123c35d86b932d22ebc44a88b1300d348635d86b9101a3e2c5f6800f098e36aa60cc3a50b3a306469095a30caa195ca2390e131c6374400582fd010217442fc938100b23c645bc93e928ea537c40996f6a9bf16142609392a8eb0754c1a8e1ea7d34e2cac953818b3a47745c795149ba343842ce8dd104e65a326e8d0e131c6306469094470cae1954ad183a50b3a4e0402c92c71e3216146e887e527d213ac2e294dea7d32de4251947516d62d745b88b650f621bfc9f48882a8eb219452d8a61197228bca3a54df9e3228f42779393001e075417d825b065e08b40d85475a72e66c45ac8b630f6257429cbcb5f1a3e2d9a6e8d5a30cb25df400784c105f6073c12d84eb179e37429c0c65718c54d065bc9340a1c3306469094472b46438402c8f19074a348432b8c1921c2511c5bc8aed2683219452d8cb932062bba870cc191a42438432b9296a58f00d428794dea52f2e3c9c050e18cae0e9440a907ba52e2302690cc19074a16745d693ff0c86191428494cf1a4265fcb0a98c722ca00a479293972fce003c79d82fb039e096c02c84c121c25b640d8947509de079c11693ad258e1f945738aed20f62ba2792c03323ba0412690cf25183330645f6881514ad306651886b50b3a348460c997f2c2a631c94598090a221424a67971700525d441d2939317da003c12b82fb307929ee012802314f61f8c2889806983330645f6528d8f22580a60cc8151462167494598090a22172c30983a5251a1aec35c8c1910c2013c9a0934b001e60540d487af0e621e4457698ff15822bbc92e8adaaf072d9c568925d15fd306640a8a310b3a4a2cc048511251a1aec35c942918315dce9eb8ac0983316742e586132516403c9a08c19001d34865188d20a7e35fe45bd8ac115b64fc45774c1980463064c0a4d21901a16742e5928b10c260240278511001e06b4690528d874a167432b928d1462602428497732c2a2ebc4ee5773abca062e5768adb1582062c56e577185fa0cb28ecc7771e313e961ab8fa49e4b167479291d8ae5f27749089592ae2f11dc7f457138a3a1b3a9bac78526e95c46c808b66ae1b12c423e4ebd99723af29c9c79b27255c06221844927a14d062ce85cb26824a2ab7dcae515164f0c56e56f78a4600dc2878ff4adaf4ffc32186450a1203d47ba98049d2b1f0c74a872e907320e48ee8b8f2c364e02b5fcf271172101c47a564381fe192a8ecc59d23b1586e32b87d3315557464418b66aa8b0a8c3d3554390ca296c50f95a715cd54e63d48279109d53de16e81d5049937de2b38df6a9df3324014889d050e1cba778c8c91de153966ed8c119822569aa6ac2dd049a0a2442754b986a2562a85dcb55160a2c6485d8ad69bcb2d7c56b8de51579511e40688b91e760e94ad1865733764b34c6888f4a827443c43452e185b61144111828c8e4b1c940da52cd9032550494bc8b9080a23d2910c8c71de13af675e8af315fa2aa4cd28ac2a3e32314cb54fcd8a5622727d5c08121253a4624b97de97d705ec748491d83ee5a0245bd5d9071d0e9630883a50f0221dc46188cd0b3a59e452883352c123f3431091f1101a21843a88753096212d40d6800f009e3f0c02a85d10b9e1324ad18a5704d23cec1f58d0d029e0364577906715ba065e45b8ae517d629ac53b891d133e244c56083b11f56065c5464fcb9f962b6a8f8c59d10c2525c8ee8301171e003c5f69220a1270be4b6183c704f60e52836c8cb20d93aa64018c1a9a7b47c48a94849944233921d2c3a511862124631c59d292e4b348ee8039171f1ae44099770831b0634093812b0b9d)))) (q (q (ReplayFast.packedGroup 6 0x1444b4943198c7e062c12088150cf2296c52c8cb91a9a389425194ad05561e9c3d798de831701ec35a818b063219e48ee80d515be2b8456e8adb15d228c44c6886510d21ce419d83a4931b263452d4a319c4a27cc4c6ccb920c920e63b18aea86c32bec5808b05230a37d496186cf2e26402c1b091e0863329e48ee86b500f6062c06a88150d761ae418c875b16f21f2cc3b912b302a5f1c5c481b317be2f6c430910905d60e645bd8ca2863318fc0c5831886e31f2cbdd912a86332b7441c86b515c2128c03d86790d6a0a3c8ee80d510ca29646a68adb14ca244c52d8995143e205435d86b915ca2ba4253898d2aaa27b418c8ae706e21bfc3d7871b08fe28f4c418fd32bd218ec3d6498da1e65fe45bd8ac10736068418a898d23023ad241cc07b0cf21ad48ee80d50337219452c8d4d1a69062e0cd8aed1462128c41c937723ba1ad433c863f031628ce5c18868946320547f94839902a231487c419b80f61ad48ee86bb0d7219e40cd88f526020ac41c69725295a1d6c3d784a31072219459c8b1716522c0c5b885890bba0e847aa888a9073296c0c58cb916122caca018af483372bb440a819b10ca1d6c7d482af0ea629ec3d681f931e5066e31f8aeb14b2353403d86b50d761ae433c88390eb61dbc4498fa90336128c2ee8aae907329646a6807b0d6a19e441c82b1295a128c69a48398d6a4c045708a591a9a20548ee86bb0d7219e471284a31ffa52b4c128bdf03ce0aacabc87a70f5a008c3e5888f0a2250c44308f8b31fe0bf456e8a61121e296c4ca883915ce2b045268aa690732aa4ba7923c8c7f01ec56f452388a61164aec8c2d051604a41f343e596222aac16b81d9049a005ca0943a595ca2bbc2148ada86fb30ec21440b3827202cc8a14361a30a4b0c169c3b31785062e52d8a5919723534712946681ff2c848798b3080f703fc03d86a511a2642203dc0ff0ffa0e9460c837d0cb2568c7ba807b11a61b9203dc37d2b4603fc3fe86591eea148cbbe82d323e201ec0c5800f07ca1e9c9958e1e831703fc16991f1252d01ee1be95a301fe1ff432c8f750a465df4169818b074a47c441c863f001e2bb4460814f29c201ec2e1941280f7184c03d83608c7f0e9407f8c1905a60df43fe95a30cb23dd401c85790a1e54e21bec59d175a0b4c0c580ff0ffa5b5c01c42d381fe0df416986591bb1170e52d8cb915de2b047288ada85a718fc2e183a501fe16740c5864527fe1ff460c880130d2477424e847f00665d041be859d1936173ca0982d314b603e450f800f15ce649c3d790e0900300cc01b88008b874774019859d1fba062e1d280ff1832062c2e18bec8dcb0b7c42645c381fe234c1be87fd0b3a0b642028ef110a61964994928b09ae173a0c5cbed01fe170c2ce818b32fe0e9435a80ff18320df43fe8fd30dca123c00782fd0102173c16980f914610b4e7ba802905a64022372c59d1fa6477435a85d3318e480cc0486e52e2d062e07f8bed0316170ead1863332c9062e07f83a518320df43fe85c31de265a407f87fd06fa0e9460c85c31de247c451983e10316123c24e86bb031e0d8c6e88d21001e649c3d78ae715d21bfc5c38ecd05ae07cc26d824a970f2e1c6084ef19eea00a4169884c9d7b2114aa245c38b8618fe1d28aec8b871aec07f818b091e326c0c791f114660f8431f88b5093a0e9460c87fd1d7a374469085c29d7b03fc1be8dd99eea619264dd5b732d265d4007463f86fa211416999270052003ccb4818f1ba1062e07f818b2b4618cccb28bec8b870d8c1f08c9b14b632e44ca93f100be04cc31f87ad30920aac3d785c31bb1374607c9112831728cc1d2859d031528ce51980fe9b5756d44334c9b90d2669c64d8ddb159d326e6ed8e5b1531318e0fb8017048d30663be817498232b545818b5d162e2d949528aba970f504c6f28ebd14b529ee80e886894633fb402e436181b64cfc00b83608b8709147a282b6820b1d7c57340ff81fe1a9464d860b020a013488e41058b3a03fc352864d27fe5a3407f86a5193647dc910859d0c9a2eb49ff81050c16170c23f8039001e5ccc0a58f3b0dea136c07f86a5244216743268bad266e182c64d814b0dee23541f086f50ace0e948fb8dd116f2054cce486432abe403c5bd80df10ce0d8452d8a61143e32e452397111b561f943ce971f057220c457545c39c2603fa082c033102a29ec79240ff874a167460c849d0932041480a8b8716f228c417e80811822318c02c902522823e8c01a80ff1de21914914805d0b86029c69e947500313e8e01c8fa310265bdcad151419832127424c8105146240546089243204b4d043f14c118012167432b9025182140560828c190932167435a86b90d7628c417e8081007220548a095b71fda017431f80f9005240549a0c28b0512387a8a0d5a30c664fa480a4c118102195caf289dd242256dc0c79141175d28c660c848f2e76041608283a5183211fc24e8a31170e318c6085243b0ce5f1cc6c4b878b3a511c79d880d175a5ccc5c34105946204142ce8657303619127f1c76d15712e1e686838d098e1d62518cc1908fe127435c81050d7600e48ee8b87074a28c4608cb7930712e3e55e87b11571295e3d88aee94631ae435d8039102a16744308a57009e28c42e74b878d72041435d8039102a477433c800918320e9432b95e52b6e) (ReplayFast.packedGroup 6 0x904640400195c205d440c807b043a203402c80012e421f2c4f6872d16f611fc4348a5b07db31ec6fa8ade800309040ba8a79043a20345bc80d5103218fc4328a591a9a298451780590fca2b745728ae915d62b6c01c8ae70ff250cc09a86ff03ce1d04251868307da0a4c0f58aa700020cd4690910e8003299448987b50b12296c63d90370dfe2984517890114b235343fc86bb24d262640008dea8d0705d42c4868315ca219452d8c7b15ce40dc09a8aeb14ca244c5cf892f125625bc5008947068a1ae24a3c07b154e07bc5188193001e2f7cb2146b9858e29a421687b502d62f02341ce751479087640c80d502ea2ff4bbb863f0d0601642608ea3103205d402c85890482035420692231ca604d41f58a7900f62de44328a5b14c229645328c7b121e35344898add15ca2ba45758adb15ce1fe481b8a310d6a2e0455380110d720b1c0f5821c8d07206406a86830f963a8c39297788d0718fc2c4817517fa090406a8819081a5ddc1f58a7915ba2b945758adb15ce1da44328a5b14b2299463d8d4d122640dc4a387530ea2128c7128683191e2dec5c081f53105323e09a9269268e65642158425158205b41cc988315160bec64749478c7e29e440c8bfd07d6090406a840d15d62b9c3b4886514ca244c56d8ae515ba04d467d89470f0a2e0267dc1750482035440c840d2446394c03d83e314f2533cbbb83eb0f0a52b440c8adb048229e406a807b212a51ccc7e8ac12bd60e6464749478ed221942c48a591a9a128c71285e10f0a1a0c55386bb19f6251c04e803d1afd323eb4985ab191e4f6c44e99a10661394eb8d8c8f0c952ff60ba88c0903305d403d881925d2204c2878c2517be5d14325917d01f6448a5f8cbf10ced254e40988b90a1e30945ef97453262223412e87a8903303540ba88191026305401c8cad02025784007895317f920660ba80d51032230445c80390a1e30945ef97450c9622347294e899f36536271ec80311a622e26f3cb4f1bb62d326ecc1d90e69374693795009a43005cb244c9b83b20d4419547f9894e1fe261dc82d105649ac9a34819881623023fcc6831c490f960d9805f25790d860b98b6b1fc62d6a0b9cfd502e62aea06ac17500f6035400a87811001035606a8aec8477002cabb40d586c2205406a817515c23c9c71188b907ca2ba45c38a5b197205d48ee823b06c261a439cd07515b50f96400883f2e490d860ba881520f608ee64d817523ba1ce41f280590ff22de461d863f0b4608ec1b08818847705d440a8f27055a168c02c87f9048200cc01b98152af21ebc08788611fa60bac5748b7b15ba219c52d8995143e2b04573839b24b608ea64dd1dd15b530ee06a8ae094630f8ca6786b52a4a13aa1b0c815118222e415683612e4920660198e3d001d0f960ba881501aa55041588759074b12dc57040d580f6175c40c83a523ba03521d2c81900f605d48ee805914622b7c1d2986915d20f9452d8c7b1f2637d21f2c70b10ca21a4a098767066a2dec1f28b81002e302a1f2c869066a0f921d2c07b02ea0e9440c91dd15be28c402c8ae915de2bac5c68c139ae2296a518c81902ea47741d28a3130d230465748aef020a2b744328a5b181f32e45f6c97915b52e1e6ed8ae694630e94c998aee9403219452d8c7b24ce372c13b82751bcd252661481d7005120661d28175259a55041588d88874b05d439c83a504822b7239cc80b18250e961d2817523ba016439c87f9806600dc40a87cb1ef66054be39655307e2f7c4a4473995d60a3c03d85d7074a18fc8ee817500b203545bc881515ca2ba42c4886514b631ec5328913082e00cc39c86870d062b6c573903711820fac35c8335068a443c553801726d91ce6147807b0bae0e9431f80d502ea2b942c4886514b2353452d8c7b14c6284c5308a47143e01642ee91850946129c57386ff206e4b0c5cf934717821ed438d8a01106611fc55385672a4d1ae635c8b9e8d6b533cb3e43a5851e05d445087372a822064744936b05620ab431f85892a760e945888b0f162e2c543b4886514b6298452c8c7b148e353481b94ad09461774343868300622e7c51f87f910021e9cabc87850f5e043c555882d05862f021d2c1752a82360c31f8e8915ca0e9435a8aec8d77162452d8a6518f6244c81b86b88d6b1a0c343936b0d691ae6934839da68e2f041ce84248d6b00dc40c82b12a7616241f5828f00660e343ad937510ca296c5328c7b12262b6c57398fd173e40dc93384e5873a2f021d2c63f02ea1624aa082b1103200cc01b8759071a128c3ad85dd12ba298cb634361aaf22234c774319858e303a0c5c775112505d65f686b515c20e9403d86790d6a1ae435d828f23ba05d400a818b09ca4c0446788c30c7e0d8456e807b002a0c64572897914e229d44f489f5142637d4367847f0ace3bccabd436195f62c045798af70e72128c71289f313ea31ec65c8a0f27d60d8239cc78111250e960ba807b002a062c98088c315dd0c663c18fa8831701ec00a86bb0d7246820bac6b515c218fc8ee86b500f60c6406a818b0482101440a867915ca0e9446982d902ea3d6442688530a46159c19a886915f2298a1d2c417051e2bbcab680b394b629645318cf518f635345098ee71bd6389487986cf0da214fc059431995da1ad4570881506322194434875b1f520abc80b87ad0c76)) (q (ReplayFast.packedGroup 6 0x567227fc001027f17fc67f40e78d9622845778ae115ba2b6c574981907421d8c5c68a5b14c2296465c8a2f1a9a500c8f191eb23ce50743d787b11b722b9c073885905ea0bcc62888f709fe1294396847f08dd039e501897f12aa26844e087050e0e23dc14c813f22d6039ccd948018a42558235dc00111a22bac00088d111aa231c97486a51e760fac4068aef15ba2b6c1d086bb14b6299465c91a91226500cbfc98fd0f5e1ec44c68ae68d77235443488650eb61da440086ba931b1de48b9495395560d2454748198ade20aa35dc33500722dec8878b8115ce05f400b861918fa4ebc06f80e1092260821bac1d31045065e00086a524da0ad445e4175af4a3db206ac17b2dcd000603d81750002005406a85a321e9035603d8001002a20340cb87750ea605d445c88cf06ea035435d81fb035606943d387310f5e11fc40c8b0916162c646fa89479a46220a40cc001032e01ec00a8775101a097c3a980d50d7607ec0d2873108fe06ac3d387af28e621842c3837515de2b7c2d989e914e2473235dc07b00020054406819704be05d479d977701aa22e4467840d0eea1d4c1f58375259607d4007976f17be39c48be8df120961e9c3d78adf0b122bbc4a289e914e266fa0cbc07b0002097c06a8175002a3cec40688b9119e0dd4754840d24465ddc1f587810ea61aecb8d86452f16142442f85ab03ea06ac0d287a70f5e1f8c13480230516545c12f80150c422b745778197149e0cd440c8a71220520664cb8fca8d7745f4904904b0f4d065e7e781968d3f1e0c6f6463faf56545a1bac07b000200540ba880d1d5d0906841807280030004576422f8fb2213a000c175045e00041ba95730482168c03d8ccd175a4b1c07c8bf08a872cac5938e8316450dd6120822f02ea150c40983751d6d170e3b987508a870904117800100f6204c2878ccd259e44bc61280fb02060e2c0078f7517790906117800102ea035466692cf12a60904911422f82ea000406a85a3007208bc99b85431032101c500863f2d1e55c4288800f1fa6170cab6463f800205d406a85a3007208bc99b85430d3e20642038a011e4e1f9435d863f0e16128c25796932ada296c5308c7b1972291c4a38aeb131a27b43b18c6d10ae1c1438385b30b6a4664835806317ce2a224f6d8bf16a926365b38e5115a1251e5808a8d15fe2b0c3b18dc710ae31b240cc17501aa00042d18039045e4cdc53483eb2eee5a4c609941314b6299465c891333125ca485d469f800201ec2d1822f02ea533406a8039266e150c34f840714021aec1398f270fca2de4a69886514b6298450f8cb9148e28bc9ce8bed1032128cb479571194e4e4c007850902a6191433b8131025e664c5188aeb1b4e2bba40cc86514b632e49ce8a61145e31ec3a0939717fa215c37f87050e0e2d6c54c91eb2eb216d235dc5a318251a7e2a1817501aa00042d18039045e29a40ac8c650946304c574941314c228bc34f87e50ffa2de4cd8469f80f608bc00085a302ea035401c8a6902aa191432585090cee043c99b854302b23194609910f28262ba425196bf103a1aec57e869f0ebe2ff235dc00102ea168c06a8039045e29a4609910f2826296c65c8a6512260fac572906514ce2c6234fca6314b632e4cc48a1315f62bcc57e8b05244a1f0476b921f0a9e0a7ccbb454382ea035400085a3007208bc99b8f3b2eee101cb4986ba845f05d406a80010b4600e440c894700b208bc0ac952f18ca17bc5ed84c51e3200040ba85a301aa00e4117815910325ddc4a38c651826101c03d8a792a5e2f6c13484a307d604d42eb88a10c4218fcb49910f2826298c53289131426296c4ca8b792ff25c14b838c110a861fa43f58adb1212282434f86cf104e374480590ef158908be0ba80d5000220644a380590b4600e479388bd04822634640912b13da1cb47918c130922126c0d4822f001e469432e80a7180532064a3817514f22de403d80010482035440c8039190255c46538511012a0294cd7971914c6254485e8ade9903251c53c8b7900023c9c3f284a31821304e052926498232ba4bea8c6c97fb2bf457f86ff18d926363ce91c4928f05d406a800100723cec0ac84b718c920662d199310fa609741e693f3177a5cacccb400180022bb21f6d9a72f05000657081751032251c9f6881301aa22e4967843d0872263402c850f00f60004cdd87ad2656412caac8245275e405c434873114b611fc1f64001903200044a3817527da263440988b911a62bbc2878b7910ca670452d498d82ea2064000894727da143c40980351f1a38f4cdd87ad315e412ca9d998a928f2b8406a898d31a201ec40c8001128e2634577817501aa2ff402c8adf1402304cab64bfdb1a23cea4c6c947000220640ba8bfd00b229a4bbb8adb15ba263419a8b7b275e620a5fec8190002251c06a8175101a22e447a87731d292fb65908b2b15ea00e45918b2723ca04d4a19909123c61ec4672944b28f244044b54a6991824adc45e4947800220644a38c112a3a251c000817510323044500993300022bba518d91d160928064699860931b263443449478002206406a81751e76203401c88b9080e5ddca70814f11ea1df43a98add0d762b6c4c6886928260cd45c081f50e734fbc7a146bb96f621a452d86b999721ce2341cbed15b908760d581fa800305d440c80011026) (q (ReplayFast.packedGroup 6 0x2942178017006a4f240a98159304210f445584f1064607541948477005214c41c892a2887710bc061809506ae005c6538f8519f6369c0c3818119de320401c84b3202215842a980af09ea002417e8d8d115608040d981d5049600a4170844f0876126445f8e749903030c67d842f06ae005c16a94d90496072c64080a31b31329e21780c306ae005c0438079010602f46539821087a13c425780ae994f00340e593af1af200e405784b3297910f6c10848d185a00a416d8d20885f030c1ab80170f0a3bc42178039096a33ec27980790aae344c057442f8f0a0d5c00b969b018602840ac817b001e3e14258808309e613c429680c7985a414401440c386ae005c30e86190186181c21e87852d362e6c06380351dae0e641ea8c2d1a8e329a063c01706ae10f43c28ef1085e030c06386070c26186430e8039096a3bcc6168f191d6e0cca78ccc2d0f0a3bc401c84b5173602bc00582fd1b1a128422d84ef0af223aa779c43d0f0a005c6a38ea29de307dc16a824a994f0254050800f09625a8427785a90afe329a76bc0c3087a1e141ab80172d36031c1998cff007202840ac800f08a212c475bc2210ead3a8e25a8e538ae613ba6a3c0c3087a2e6c217878506ae005cb4d80c70c0e184c30c861d091a14d4299800f05fa304402b80531b1a0cb41f1878507320efc6a3824b03ee105422c88eb184240226a3c09505c219246534b9b9a8e5ea2217c43d0f0a030c1ab8b9b0666536421784472601351e24d8c7c994f394c6538b5f16da3a045b84b9b887a1e141ab80172d36351c16a82211735351e3c2824b03ee2fac203815b1e75329e4438a7113ea2d045f88e83168e2ce496d8b5297e32d145a892db166d2d065a08b4d25b62cca5f5d6351b152e6ead4803901424dc4007443d97d60d5c30e86190186184c30380c7002e369c5cd8d471192329c19981b30002025421e8451046a22ccc998b6b168e2d945ae8b3916a633949ef92da91672d9c5af8b7116562cec5aa8b491bb619ec5f8443d8002351c464866d06660754cc988b511661014203843d00725adc690813309c6134401485050ac9351e22a84072ee202ba653c8d319492e6e5f58001002e0d5c6d380c70c0e186430e809507320f5465381b31d462e6c17088d31b2652bc6a384071a192e6e5bc8e5310ca5bac5b58b7116ba33945cd88869d4700043ad8e959ca65b1a653cbeb002e0d5c0618607194e0bf41974e5394b6296465c8d4d110e2cec5aa92db1691329e0578fd7194e101c01982010486111c45e4ca785f60cba5f5c01706ae030c6d386070c26186430e80951d2a2fac199839907aa329a6d3c7912f41329e5bc8c4b2e7a219452d8a591972353444394a497d70d5c04a861d0c32030c30986071d2a06cc0ec8e531cea30b46c682fd015e05645f58235194e369a74ac0c706ae005c1708797295e53640d28d21185a394e0e581d90366181c30980c30c32187404a8e53001e3a8c2468e951ce93a8e0e58e53001e181c0618357002e0f546c6885f015e05645f58235194e5a8274ac0170f2e15fc65384ee9ca707640d986070c26030c30c861d012a0d5c00b82fd1b1a39d43cb857f194e394a73acb79191e0c74625973d0b12219452d8a59143e35342ef94a5225a5b74aae8b689ca7072c0ec84ef08fe123429a800f05fa363472982e1109e092c15982009ca72de4647831d283e5cf26d3c6072d6e072c0ea81d90c3a030c06386130c320d5c00b8c2d005233fc690813305c21ad46d384ef0942002c057803502b2206c22a88eb1be322343d24da78c0e18642c28035015e35ee17e978c9a4346bc67fc03700660b541258d0d08a133ee1ab80171f0a13cc27881810a5a333661696890051329e1ab8017194e028c25984af014a003c6bd8038994f0d5c00b8ca7049653640d28c81840200dc0198c80994f128c04a82e105aa3334223844f3326544465382fd05f2003c23b84ad10363fd2666c09506ae005c6f68ca705fa0bec45580af063e05640bd8454994f0b841ab8d8d29722de4b9e8c8f10ba0c7490c844528b9323e8248b3c99031304632c00b015d30460508c0382f63d0a030c34105e201825fec7770e592fc652d8a5914c631ec6a68a131bea4bdc367847f25cd2fb62ab85630df52eb60e98a798b3e16840074a6787aa236c44b4a0991b2225c44a89ed8cca48424bfc2f9065a4ecc044954c90032edc2db46a595b651e456044ff835a217c774875310221e747308038832f22c4459815e82eb17ac2f886bd0d7e01540078039102a3f2209fd21d0e66076c0e9955b0a5200a203dd3f9263a04b46644059817e17ca000c07b00b20054cda800080b32bb400086a509fe530c27f805900021a94b628aea81cf1f247df884c80b313fc02c40b983b61cba02cc62100f600043528ea1032e016405c813f01ce53046048038827f00043528f6d02ea00e40ac813e832f4ba405cc0010d4a065c45e80390002194493680b92e3513fe00088d509fe00d401b8801081a4b3a400c50f102600043528c2517be5214325977d2f9d1aee9358801231513fe00088d10d762bac00088d111aa231c97486a500b201ec31080e70b4613fc940851115de2b7456d8ae907421d8c4f68039102a3c9c1f58d0d054e57f44dc8a5b31fa25fc5c949ed814a58dcb8c497f866a2dec88782450146) (ReplayFast.packedGroup 6 0xb8421dc43b16f20004364c31d2e7a323c43285891b7d1b0e63d85b48a5b0d5c00b8e890495140e05e86070c26186430e8357002e140c03c80391b4e333416a852d0bb71e5c0df843a8a5b00e4217824b1a1a4f04155852d0afe213c29a84ee8a5b10ec35a9427315e1ea2281c0bd0c3a140c29681bf007215ce050801706ae035c16a8cff06525362296c0bd0c0e184c30c861d0a5a1e443cb843a8a5b005c1ab86c3017a181c30986190c3a113cbd0843a889f0d5c00b94f7089e00a2281c01706ae1b0c05e86070c26186430e80cf1b4e3334281843b0f2e113a21dcae516f210ec4328a5b1c0631ec6a3902e8a071864303842f0c26187400b81bf089e1ad40078bdf091a190c29784ee889f005c2bf84ef0867123400740bd81420d5c00b80dd1b222fc47d2805f010e01e40b0817b017a10cc22786c30a0615cc36485db000256640df852c8d93113c0508fa502f6005c1ab87851de200e22edc5db0a5b4f2427891530a5a53dc01445db8f221e5c3cc85da8ae7028400b835701ba01e42198fa502f6113c3618503017a0584043805f17e2364400784b108f211dc2b989e70f321b224f3c0a11f4a005c1ab80dd00f22fc4219844f02f61b0c281800f096211dc01c82d5279222ac12581d527820aac01485310f5115ce0009599037e190ca6893c88a0736642f9444f88660284b188b41086602f400b83570142037403c808700be2fc46c8844f000256640df89e719f60b6c01485730a0613d423f85330936190cb9e8b79063a161c9844cfb9682028400b8d9106ae037404380012b3206fc03c8bf1049653640d2800f03aa2f7c25696a100512d065f880170f0a12d42798573005228c60ea82db29b1113e01b80a11f4a05ec1ab801714621e647a69701089e5b948d74a31817a02847d28161002e0d5c06e8079010e017c6c886c913ce5e842ed49e786ae005c17085790496536427981a5095a003a2edcae516f210ec2ed8b408d931d6c3c8879716822b9421d85db90ca296c52c8e0318f635346a38b1d163e176c97b443b96522d1c59c8d470cf6279a219c0bd01423e940b080171b2219e421990110abe15543ad87910f2e1e143cc84ed08fe2b9470197a6886702847d2817b002e0d5c06e80791b2210bc3618d99002e0d5c0508fa502f61b0c6c8843308751b0e0e5966b007110ee00b835701424fbc06e4433885e16942f8442f8d86000436440bd817a028400b835701ba01e40438bf1087a003c23c948b002e0d5c05080dd00f2021c5f8843d001e3e940bd84ad00720b5423b824305660aac3d640bd802e0d5c05080dd00f2021c5f8843d001e0f546c880bd00520754ca282db29b21e1410080c385660aacabc40bd891a13c427687970ae66744297889c81430d5c061843b014228c41ea842f1e52363419580bd046a10cc228442f818610bc21d8799037e0284b4c8bf11462028c21e800f095e169467d83d5014a005c6ba80390d8e0b5447097e09aeb00dc2aa820109da6514246802899f70f5446494530bd6225c3558c818a6e19ba518ca310867028405280a3085e10ec3cc81bf01862fc40838357002e10cc6408cfb05aa0ac41219945039600a4007848d1a43141cc234cfb8072105425983bf05f20e5412e82650052003c2468f9e9903029405183570b4a003c0e5966b210e1052219c405007212cc35e8c81298a3ca42d284332bf2003a640c6bd0bd52fc61ab8083179706047c24a318142029405180c306ae005c5188bcb095e1694276969f01860d5c5f88f85030233325f8c357010602f40634bcba6ba003c0e5966b007212cc2768573185a0caa518c0a1014a028c2178357002e28c405e8181179600e4666848d001e072cb354bcb806e2f2c006848d040265140144bcba6ba567a518c0a12d3210ec3c884c708fe1e6421780a5037e1e5c3ad80c306ae005c7c2805f0106031c24698210326072cb35803917960c74b9e8bf111d6115443283bf261228c46ba8a5910ae162c2c68a7116922d14b4a91ea97e31aa46404bcb8d7a591a050c0c306ae0284a2e80872b4205ec2e8997f015e14cc6bd40a1885e10ec3cc81bf0f2e1e443ad80c3012a0d5c00b80a127a202bc0b08187017a0bf46c68b4195ca2d0458e8b291bf62c7a5a0cae516822d1c59c867b1bfe4b6a5a0c86514b6296465c8d4d16822fc45e5915116752f2e4328a631426296c63d885d094637d478e86d6837f00040df40a188761e643c896b70f2e1d6c21780c3012a0d5c00b8035006602840ac817b02b63e1402f8083018e009c67d84a3098e13342608477001a348429b8bcb1dbe54a418e973d10ba323a5e5c00d2ab62f2c66b866c9c9f21945b94d2182b2031c01380332d6e1d6cc2b85390f5e2ebc5d582670f5a1f946908d799a8e2b7a690c9e513d230d45388883272d33ee0ac80c700be1e643ad809519f6608424684ed0ace15f429785251a4133ee0ac80c702b61e643c887970eb602540068c8119f613b42b394cf0a5e3486c2b8ae51a42219452d8a5918f635346a38b1d25b62c7a6a3cca70b6934865a38b3925b6393ca764cfb887a00343ad809507c6367cc2b993907323a52653c58b0b122cba640c57d09da367c37a443d83960bec1ea96ca887710bc0618357002e10ec01a80a502f65e84a2e843d001a52fa21ec0c306ae10ec0bd8f850106))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ce0e0876b0f62451a456c8e519f109be22f84a8840b30c4416944b04de08144b5483d8b16532a3dfc6a92c611d3e44b8895079a3b7a361c99513823a6418d82f111ee0ebc6e54503a48e1efa271d38b2665134625194b2895b486c0438891242212642ea444fa0965aea224c15b085d10ce48489d10b1243cc2ee8eb5000612aa218d9cd338d0e0600b83571de210c430986070c320e02218d9ad00710e060508381002e0d5c778803902b205ec06b805f02aa057420383eb017a033c219812f09621d4435a84ef0fca191c23f8b3f086231ec56f98190b6d10f6b7a843b93ea33d4a388e8112210e061c0840707190e06ce6919d070110ce01c80c3001d0e0600b81e306ae3bc420a817b02b2035c0078077070200a2218ca7d115a2bc21c0c49b243a2ff20f1c4b1092213ba069c02919923c12067c09100a250a2063cd47165102f600b83571de2028417096af29b200e40bd80bd00460a2413d828703ae4b8422d99ad02b2184c06b80912ac6031c3a784cb29a9031e277883d0f4d02f600b80a105c20d5cb5794d903ea02f40bd802903c6030c9ed84b1092213bc06380d508b6056409680d6818f210c5fe40c386ae01dc60840bd804a009c2bf81e3093634cc1c084ee81430d5c00b80a11682030c3c28ef12d36031c01480bd05c25abca6c80cf007205ec06b8079089e12c49ed40cf8afe3a8c4028535109d02f605e86131682031c01480a10186005c1ab87851de2186406782fd00f2304401c8b9b1e8612d475186b50a6a034c1258431077e412c3d4801701861e141ab8ef1019e01e4608965888630d5c06780792ee1034e222832c819f2d04063802901860d5c00b87852d3610cc06784b1001d033e5a080c70052030c1ab80170f0a5a6c77880a1001e12b460180bd019e2d040638029002e030c3c284ef0a62184c30c8c7d0d6a034c1ab8ef10c3a12b43ab843106520884228845b080e23aa218c0c701860d5c00b87852d36350caad40d39682031c01480c306ae005c3c2969b1de211242818079001e12c424684ee818f030c3c28a3081872d0405e86070c26186430e8357002e10c421d80c309ba138c26880d3199a00a403c80cf328a10f4c2180c681a70f541ab80d31b1a664c17e800f116614a47e640d387aa0d5c06780d305aa114415a82ad2af1034e03c843d001e033c0df83d506ae034c364803510362ebc280c5070f49034e03c843d001e033c1ea83570072140445980d3046a1b0c22848b390be11f2361c3eb0072017c3ad83d506ae08d422d88c90d822cfc2b28adf0fca329c2da89e518f631bc52d88ad1c9d030e2188b41017a184c1ab801701860b6c16a80290a0601e421e800f0892123427784790d862182364c8c9080e1152361c3231155140e1ea80a106ae005c6c68f4333260bf40bd86c2818710c45a08357002e092c061852c88930f542978531113910ee1ea8b41017a184c30c835705c21e5c6cd8cfd33024d84297866e886302f430e86070c3202841ab80170876017c6d38f4302c2112417e89470a060b84a5784310659140e21d805f06ae028405e861d0c32184c30380171b4e3d0c0b0894716f2140c5b88b55116621940008a632dc2441a281c01706ae10ec02f8da7017a18745bc861901423d0c0b086070a060004b9e8c8f1896219452d8a5914c632e46378a1311064e749e386d10f625b72281c01706ae10ec02f8da7017a18745bc86190142181c7a1816115ca140c4328a6314261b22224c0a106ae10ec02f8f4302c2005c6d380bd0c3a181c30c8449128f1d6c3cb81bf15ca140c4328a6314261b2459d8d6f16911b26368905b15c619ec7418b368a072b945b58b4716e22d7459c87b10cf64554441444981420d5c21d805f1e8605ec5a08ccd002e140c0e5844904960b54361c00f095b12342568038889302841ab843b00be3d0c0bd8b41199a005c007848d08923434256c4ad1ca5112605e861d0c3202841ab843b00be3d0c0bd8503044210c42248b41199a114c29688eb056615ce2bf87c7109d112605e86070c3214b401b82b3056210bc46044318876017c281822101420d5c7a1817b1682333400b8da7017a181c30c8431089214b401b82b3085e3d6445f8e388a0702841ab8f4306661114a6c443b86ae005c6d380a1002e0d5c21d816101ae01e405e86130c3a181c36184a30ae6140c5a0835705c21e5ca57844f29b200349ed45738876058405e86070c26187400086c905c21e5c2b946c996f21b245b88b2b10ca35a46a346c996f21b244328a5b18f635e2364cb6b16522d743d889471a8d1b0e21d8161017a184c30e86070c321b0c00089e70ae60b845bc86c893cf1d6c364cae50d922ca45a38b390cf62fca364c86514b6296463d8d4d1a8e2c7497b8b1e8ae715cc29646c38c0e184c30c861d06ae1b0c0f3850305c252ba281cb790d9110ee05e86070c26186430e8357002e140c25184d10996369c21d82e1295e079c36188d31d9a14b2361c6c316722cd44f38b328d871b0c59496d317e51b0e3618b23164a279e3af8ddb18d63472361c5891b7e379c2c48dbf13ce1b0c4f949e7922238946ed868516d1176e6df88648a072d044f38503006e02f430386130c3218741ab80171b4e176a5a0c0a106ae020c0c08f4293cf0d5c00b8da7006602f430386130c3218742edc5db0a5a) (ReplayFast.packedGroup 6 0x3b3600c84f49d8f442c89b80a518413afe1ea87d525293ade29983312f56172433741898de61bec09581889cab395443246db91ce185c36d4a39a71604c4399853308e64cd4014493f8b3e125c2e9938b0e65140e1a59940808332e463d858b110e220c2d98277023614846e58907004224fc4e48a39008201cc184850313810106001804128293aa6001803f24021c242a3c54709f93a56342867b1d1f2bc472cc00115c5394e0b5811508592be657c8a829c9f2ba457887e70cfe2292716c8cf1bff5304a62936e9be3183488e463795162b745608adf321601bc56d92731d290a9631b8ae51be20a9433c8ea915e10a966f884e506a61dec62682a51bfe38b435c8b1b167a166c0b686d1141a32e44bc8e79160d38b63bd8c4d0c6e13941aa82a51c9e200c7164e4f919629d45098ec51af537fe6f884e506aa2a8c7638a92854b37c4272835506a61dec6268dff154600044658803152a16447278a7114ea27d450985dd0d9e128c2b387552cae0a944294e4f89ca0d546f88aa310061dec716cead1196220c3d7902b0996212a6ffc77b189a2b742eb8df109ca0d4c31b877b189a05b43688a0d197225e45788adb1196200cbc78e4f117537c627283530c6e1dec62688a10d7237c46ff88a106aa0cd439b867923a21a1472b91fb1526462473c8af69bff37c4272835311421ae41aa877b189a2b74545816d0da2282c6378be89a8f008c3394be9915222947f383eb0fca0be48068bc99fb65e8a2f3c39919c1139631b91ed20da179c2728605167d13965f48bc8873f0e7c2724be98b461dec7294bc995c218dc83685e71cb22b922f3cbe914a21dec8f68637189a37fc5e48b2116122cac58e894f152205b43688a0d197225e42f38af4979337fc5f4877b23da41b431b8c4d1d1e2f245878b571662351ca798afa9a8f179c8f64bc9a3da41b46ff8bc90c0a2cf25e4c77b189a18dc8f68be91bfe3a3c1828d4713ca31ec4f48c6f141a29c477386cf1106221c28f82771792519c4a7922521ae26aa5e4c77b189a18dc8f68be91bfe3a3c4f48a71110e0e6417c832d1792179e3bd902b0bce39e25e4cc7b141a2f246bd4d478ef6313431b91ed17d229446ff8e8f1d6e3afc17c825f1a8e017c1968ba3073238b46bd4ebf961653cc57b4eb78c0a47b274ac25f15c53a3e3028b3a9bff2e8c6ff4e89a91e27ca5e4c08300f240ac3fd8ffb17923fe26ffc63715ca1dec6268add0b8641b45f48a510bae60646ff8a8a9d0b0204ca94e758da205b4545404b94a6012c79f4e53a05612f4b494e4f9836595c2058555085d36063fd884e8d731ae43bd84b720551ae635c8ba315151ae635c825f0b86360431b877b189a329c59f8df115ba37fe570816d0da2282c6378a0d1972283c4f48ae715be2bc45778cdf206e487c96f8d189b030be446b937f0796225c67e97ab024a360235cc6370ef631345d186b924722b945458adb15ba2cfc5708dfb82da2bc46888ff08d731dec6268ba31be21ae45518a8d151e2a4cb878aa09be318dc57246b999f637c45788d190d7229f26f8cb3b167a2c2c57b8fcf2311379e5988589164136fe3478e249b4f447c0008ca69b432b749df8aee9af30e541c78155255d35d61f5838f19f5329e6d08ca7163933eec698ada8b87170c0e990e48b8735d42e184712869170e3bd85c319f635e26d0cca71e2136662c88ae29af72a4c5988dfd161535d63bd800f05fa33546ba8d7910ee1314a1a4d758ef63a946ba8d331e0a00a26bccda10b8535d647188d70ef6003c7e182fd10c216ac3368d751196016c0288587189a35e45d1818f02660f2459f8adf15e250f45774d79801e0bf466a803303f61dec4d24d75801e169c7384d2595ca2b745788aef1516462456d4cfb9da620d48b94cf98f2a31e2608cb7530162292603d47f30c64a6a5cdd1c729920e42518c883110e146c08a95b0814f029cb9449e7a0e62b92053cc1114ed022e2fd8ec1118623643cc887d298e029c04542e7839a44aa045c08b093a1e64760938d1dc222348ad408b8bf61e6463c94c71d82236c46189e70b36022c9c685d131ea59c43348ee100be0024005804b304630ac251954b0cf25ab4518408b8f32531c2fd8c791d82279c0458c430966230c61588d909460b9c36380331036055c20884992a96123c46d85fb0b362e6c02f8c0718d72f5cc594c07985619e462184a314612e6e6f885ce85cf19e424c88db118617ec8a486b700be403c1738a3195e23f9c53f8a2d1736634c5748a31159e3a145694b9b96022bf44fc8afe94632e6c7f38a7f132e5fe4c698ae914622c447428b1485cf34945eb9949136e104a045c5fb0f3231e4a63808b2292195c8da815b2ad5022e3cc94c70bf631e42478ec111b6279c2cd8c6b2c1a132404580230cd63afcc10956b00660b9cb15886081171264635960d2a96123c0148c070bf6166c007808b0b9e2234c0f4c078b36301a635c8c311b2236c2fd859b0cf2056cab580a90d8e173c01b889108263a3c5788fe7150a30464898c0395ca2b045458add22ce2b6a5f8c1b531e92f3617f8bcc97372a8c54d8a99153a2a34c698e849683604c0144a31867242fa4f3c79511ae431a053d36518b6395c02580a722921b1c8088563045a58f24b5c7b32859251e44c87d31dbd244624e86110baa017c39881b30635)) (q (ReplayFast.packedGroup 6 0x3ea482a958d06965604bd4978d0fc61fec9ac50558696560482a8ee11b1a664c42f82fd001e456e24785d2a2ab04cc0aa84509f873f0c42f859f2b3a612a8a0c1cb14f115ce3fd8572a25f03d432451238f8e1604425511fabb2100422b51138b061be2883c4b7304a59ea881c8e119161152880c037006a203caeb50f9900a234c750945b0ab66284b0b8c1ea1c312d47f950bf8efe07ea85ecb230ed22c9a83dc60b22d941ce589876715553f5e30c80171fad41963078fa29f572c6c0008b0c9f03412c3d64ea7934e29aa70fc3510f220764a5c93af274a1cc26b2c0011aca1e9c3d29559004e552a6b2c0010f9a1f3caa595590f59084ead182129a7b229415088a899b30d5c66c4cdb8f1e4b6266bc7911a552fa660488cd2982295601c86af29851d3e3a78cc90cce0f3c44c497f95e24d0c570495f95e22b746d08cfb27763df24acc68f17d121be3c68a35093a314c9ca84f50dda3a9c2ea481b8f96225439685331ac91b165758ae70eba2ba22d3c6011f3114c64af889884ff44fc76f87c5112e09f4b9340fdacfe22ec2b188bc81273b842df95e2811b063c0994079869e320a029c3cb05f209fc46c88db1186235c04680090a621cdc03c881b012616840408053065a4c8c9ca887110e6009c2e88fab01fa34f401b8412812701e404682f90126014443040798a621cdc046827f11ae230c46d88d900f20be41e591630032169c36289b719ce1f2c4308051065a21c443984130e5a00d469e46c585f2023402d88608a6314c42d3c2f928560232049c093011a002413f88d905f20f2c9918027004619bcb974053903602342d3809304fe230c46d88d905f20f2c70f85fb01161044c948413072a00dc02993e68a63024c13f88c311b6236403c85310d8a206c1f58b3d167e35ec66d8a0a8d8b01e4549827f11b62c2c04988d7166e236459888c3167e023417c83cb22c62abc738805b1af6339c50b83eb2e3914c613f88db0d8a21bc2988adc90df023413f82f9079616840408e1f065a076c4398ee10b9d14c613f88d9118602340498b3f15e200ec00583690a620facb49805b19ad1b1613f88d91186024c04688db0796470440d83eb0d8a2bc2049c08d0016002413f88c3012616747c0481b811a002417c83cb19ae0134c4d93228d8b2cfc01d83690d8a14c65728ca70a622b8a362c00b00120be40408e1f2646009c144827b212635e407e8413006e144c3d44531a5ba29fc53e8a8313ea26fc50985dd230a53b496186290c4a14fc076846725062562046c27f118601e417c83cb0a620234196805f1c160e546738265001e0fac12f88610b4a2b845788adf15c653a496e408d84fe1b14298825f011a34dc46188db00f20be41e58353272a21c4439881b0662382c1ca89b70f3e09940fd88610ea6003c2d284752429206e17c83cb051264a40ef8f2f072a35e483a800d02aa009420987ad006e144a362c08d0f9634da298c08d1a6e09fc1e5853119921f7c044897f257a21cc39585d48a63206c0468d3705f20f2c362886f0a6200a40448265264514c613f80790a6a14c4c7a90730032295443884f490df09fc1e5887320c91b1613f881b011a34dc46b88c311b6236417c83cb1e5e0e540aa886f065a25fc9a8852b0a6a1674321938d0d8a104a437c2f9072a05549ca887110e635e420996b9006e6744437859b0ea64f22437c5cb0b9e14d45bb481b811a1f4c69b408d84fe230c03c82f90796223483d9325011a18fe12e8ee0811b18fc0d3827b001e0234097881b065a21c49fe872c811b0234014832d264614cc438872c84ff0f2c44c886f04fe000483dc657012521be1e5889920420be40048f731037008c097932284ff0f2c44b88990a6e408417c932504fe3b84014863f025e069c991407985f20f2c1aa938906560cb412f808300f241d413d80291036225c29b889890370be41e58355065a01e4195938904be020c83a81a7001e09ec01488d9118642ec85e8b3f175e141c3d287e5114a29fc4f482f907960d5419680832712097c03c90750656069c13d88db118642fc0198baf001e00a469b8533006a235c28387a510364384437872d11b242f46538b3f00be41ea870d2a9235a64a285fc2f9020e26dc2098ce6a17b0be41aa832d00f2003c17c85a510c141d617c83cb20e942ee4618af0a0f741ec58f8deb165d420e7268b34a0f729f44df82f907960d541968083065618a40718395325209eccd180290a6614bc30e801728ad295617c83cb06560cb452a9929011241d6aee8f2ea0e70f2c1a990658fa225fa82dd14901122eba828c5fb096e1e0472b9049a022454a817cc6f134e4a22812c9bf18de4a22810c3cb18a940761ed8896a02b5c4c2d94fed90b20bbc17888ff218224bc3f987429fc71f2c8d34947928e1d3a7eec62d0a36220a72ec5910d1e189472e85dc9faf160c3cb84f29fab0b843cb8f0e9c4f389c189494797b2251a7e6c61111593f2e2c589309f93198489f4fbf810a060c06c4fa38cc2173a4dec7d513793e7e305866122d93e6ea0c86249f2b008c12e95789f27237c7ca4f8b8f9e54da272c35309c93db62ff84b70be53d5609886749e73197c79c4f3f896e52f423a8f278ea21d5c8fa82b31ad93c962f4815b11253c7681089cc9e3301b42da4f11a70e2292779cd512aca1d5a76bc1d90e56) (ReplayFast.packedGroup 6 0x4fe81087cb26fa31546198131027d1f8644b88990fc23b7a358c07d001d1abe35786b0a65316b4a4b53259c160cb2988c563085d463e5cb8e789dd73bac03e80f7065a339c099834f231d4bfe17c82fd2c9a556a775c3552c41302e3e18eea89bf1e3c6058faf09be1cc2172c45508b60a9c17252f9825e0d3c51b8fd0a5d31f2c62a889502625e6401452e78fa22254970cc170a663f8a358c6b100714b3e2af815b00714b3699d855d0f4d4b1e132872d24da4cec9da4acb82465782180d49710c242d41808acaa56f21f443d879311e11d36006800927b61d343975297a5f20c5c987831b05e20ebc91546c3866e07043b086ff143e265470c871f25f20c5c290848510b61b0a94ad2a30e65120e47d848317814a2e17c8394a5130facc4252838cda04ca940ca7d19722e9a937d44315e149b63d3855d0f553e5e4078f969f633ec417c803704c60e3c15a886124b716942d1924b8f4e1eb429585129f630be47d8832b065a64a41c7839502aa492a7d8cfb105f2496c1329265972e218292dc38f072a489c0aa903d00721af440994c510e617cc2ac87ac9f630be47d883bf069e64a4196838f044e0e541ff924b8072382c81e859b0bf612cc2f85243917222ec7679398a4830ec4a06502da05a177291ec85f08720d3c221835b201e0e4291cc2c70ed60862914c4bf0e965832910c1192285275e37f8485090e28b42c58d1b0fce27e449988a5033a29f44df87090c4a011c2a289d6840b1d74cd587b5040927b69be89ed0a614826180942a886f097c3368053086e2b0241ed2cb262110de5728adf04be19b421b88c32412014c9148af113ce488441e8b0ca443097c3368053241210dc46b922115be48a44618af113ce162c91c8dc7107a2a3a91cc9e518de2294c2a87e519c548a6aa9922184be19b402992211581489e1ca838f02aa104a912c7e72685488656f825f0cda10dc4618ca7167e223446b920906d22b945758add15c62b8457892211c9e25fc3c187e50f4a1d44294954aa44334e453f8a7d150627a44fa89bf142637d45f38c390e1218949a78f4da5861b3c07689d98a7a276221bc4372412097c336805315be3d349208ae515ba20f65718ac1107a2a2a7a6cae515be10dc904825f0cda014c7a68a8b15ba2b049198ae0a437287c63d99d697df2fbc92644378cf2486c45c84371179486e578825f13cd482612f8ae315ca097c33688db1f6614dc1e296250806482433f8af0a4132b7c904825f0cda014c46d8fb30a6e0f14b1283eb0806486c53f907ea43702c42c59590a4132a2c12f866d11b63d32901d5d911b64bfa900c39131b6049401451698c1a45cc2e791692ff547ee34591e8982330445b351f1a80a220a8f6c1ff331d32762d48c9ca3c30994cb943f78fe60fdc45351dda112220a8e6c8e92b75471646895228b4316842cf800f2383127494651b58962123c27551af807207e4af48811056d3ffe0fc8fff0ea546a625e85eb0d5245f62f88f250bd545ce4819644a2c7053437a4cd38e5e1cb40ed8cd2a2ab022433185ce8dd71bac01c50bd8eee3e3e3a588929f031de4ac54f0d90be4d22698c80d1f0252b2364ca61148e20b4575443d8a56552c8b1441591062dd211ac58b15bd08ceaf98864844f10041c742218ea2089c3ac410d86960f5411087d1175e1f4c0c080832d3a0ccccc982f905fa003c21e88c9111a04cc11984512b7a055420a810d0a2236b2119c2d5046a08cc7c7815301ad10f622d845505aa08d4119924b1f1d10ee11a845a84430f541a5843b1e1a45cc7e190bd08760f541a591552b020cccb59832d33260be4698800f0a6e5f2c76f8ccd0256329422d845505aa08d411083eb1f1e1d5c36484a3167e2bb421e8af0a2ab10ec7e1964f1a6142f685e878508760f547e1834b1a6214dcb27833333263334b33812b0eae088422d50bd88760f541a58f0d85fa3634195807d051200a429b8d3088771e1421d4e159d022baa21dce1508753aee25b85f49c2b22341ea834b175e3c3403e8e15065621840e5965c9c2b2ebc4468f0d024e01f402f8fa90f96238446f88c922e60f547e1834b0f5e217c17d82f90646003cb3399211f1e1d443f2879d08fa11fc75d8451057242f45228a7f15ce38544f38b6f22aa2dca70ac7e51c2a22945b791558ed220b270ace1516e542f64f490bd0b762ca285eccf513d221942dd90bc9d77057475d4f0d9f522ebc1ea834b06660cb4cc982f905fa003cb338f8f0eae05dc11091548877223447088df119245cc1ea8fc306962ebc3e58fa922fa0ccc196999305f20bf40078f8f02ee04cc0aa80f508a22cfc576822115e21d5c3a984a30fca10ec786517da2e61f2c7d48baf1192223447088df0696048403e812722fa217c17d82f90646003c05599210d822cfc5768af11f1e057c1f588a9234f29fc8d2ccf523432bac8c5ce8115cd3e3e01c8f8f244d45f65d7807d0fa223847e191730c3e237c1ea834b065621840e5800f08ea11e43a88757101e08942c284f4a2e71e0c46d8cb09f873f0c5a085350a6e45f48b981f5039606c43cf87850ea509163bf82e1048945f604085a10ba545ce0078fc31fb5459e637916696830d2c8038c2d16813f0e3c28fc2a2cf4b745714fc39f860bec42f8081001e123c258970d22c71e743a850558a565c327e1c7851f86))) (q (q (ReplayFast.packedGroup 6 0x4324879d0cf21f2c3e180ff0f9a1ebc26b875b26ae1c9c2d4805d16e25d745b98b032d5253d458b405d800203e42d5886714b632e435282fd00fa30cc02e839901591a96352975a8b531f0c00080ff066a16a480b975c8b530bf487144d781f25e042d586450d4e1a8433c84d6815b1a9c35086791f1202b226bc039000216ac4308893123a0bf4251975d2efe5f4c80b808f8b122f8c434404f8f9e5e0407f921d0f96023c00485ab01f219148b480151ce22184985804f11ce1b9c1f08132811f1f3cbc0808f001e16a49ff8511317645a400a8775055e36b2047c0ff000248743e68a15011e0bec0e993ad06aa0d3c20784d7002a02246f844d783a60bec43087751ffe3c8c26b80ab107605e40af4a158f9e5e0407f921d0f9a2ddc07a8df1002a1dd427f88610c82079440796191dd1023e3e79781243a023c2ce80150eea135c323850f0f3a39dc6a881030c2e069401c873102f2392226bc6a70d4618ec0f2c0392bd236b2047c7cf2f02487432498712a921e7401c8103002a661c0478df0820707e4a9d408f8f9e5e048db808e81ff03fc0f2825e81ff0004578810301fe487407d87cf2f0228543e5867909ae2bba056cb3b012a02b404f8b2b0c1e447250aca1517c103fe5768383020603fc00086790f5e222e5788d59115103fe3e1921d28321f2c00088eb070603ec3d783eb01fe0e641c983910f42217c3248a6d066a34c45bd40ff8f865064081867900020e0c3d7888b14e229ac53a8cf518de284c07f8ad315b22b344328825904a229207fc7c3243a040c1c181e515be043c3d7956d0cf24a344428a7114d629d44fa8c6f142622943f280fea51b000457840ff9cb6229469e80ff16a208f436890d3193b04ec8a140ff8fda03fc4328825904a1b3a07fc7371cb613e459880ff028a10ca60ec76f15592856af08c1d1849135e3d785110f422f4c1cb839507d65eb20f2d21d01f61f3c0f243838f962bba0f2c59d2b465d0c3244103a43a03ec00087cb0f5e040caf091e107d60e6409886450b46285490e80fb0206478409880010f961f0c3e798d903ca1f34aec88ed02520e64a0c87af2e8e1bdc26b8619251a5e5c5778f8915d9040e90e80fb193a2f4c3e787cb2ed6040c007938b025e16ac1c15419a43a03ec3e693b123c25e52081d76b17be143c3258125020600a4978800ea82b162466f4c958b12325283ac1870c321bd241dc83b00711efe2ff87be810304bc7708657010209ec83a4d318a6e1154229812b050a00a25a2c5d70d9619ec5a296dc94332864698540da8a614dc44b540583b6034a153c2a72c7d02ce52c80b318de34f29fec08728a60d3499995811dc14fce04286590b9d2d160008b44a7e306940fe53ed8066489a916d22d06352ee63148625022611845dc53eb802a63d49f3849917ad400e86283cd17b2400a015c02b005a1fd29f3c6150cae45240428f4aa7b7203498099b51d423ae437484090dd610bc2ad8c24a4531e042b14d2d9a5a0c4a1c4c38924525f7c25e917ca78f05741c650c78116431a9dfc087246d431e2fd90c710fa4eee1ac88f0a74b2a2c560833915b93a565728e9515c1158e2b18d129c8b2e9c1d894bb1c893b4e17d8ed2a64f116c229814f264d480e096828706520f7a7d9c8c329423ecc201853724054e7615881fea73300e405285f2a72f1aac45c525b984e496a459c33717520ec44598a70a7270cf4553538980ca2bfa9c3cf4916314e065cb885f114e09943f2925b184e3c0a9bfc9b9238531166228aa2a6ef1ee41d9923aa57f1af4a904fe19542371c5954f319846353a78bcb972bd2496a611d59114e1169e2f585f102b63f84af886c6846f1e3ca63823705cf1694006800b0c0a12bc2f585f102b63cc211bc2e71846022c1bc80150f1e531c2d38f170c0a1f2c895872d046e4a8c24d954b209142ee85d8ed485cf1e3c90482e7001d43d60fa9546984712dc6a88c23172e158a769c2fd2cce559a75cd3011d42057407e842e9b330bb449b4c1b9d72116a601c8971db2427a524ca910b162a5246bcd9915c10de63c9837890ab284c6bd480b98062bc21bcc7c506f11ba645d815d1171199601c842f1016306a265c15d117510de5608ae714922a9a1bcc8d7112a225c0988877086e00a4645828310aa1ba430884cb213e00048158378886f235c43c8131004e543433286690a5e110495f84371da60f7a2b1c6050f0212dc87a856322f94dd64679458a6e30be41e592bd072a01340909074a6df634445e536d830e23a422d47d78f121f5a9b2c2d9080a116275fcebf2afe33f297fc84f088e212a900c5372716480297cc68f1c690f5e76f83d72a354ba60c386190df93ade38389c1033a1d1a1b8c7cb12520dc475b505787ba008c3e5910912525eac7b9c2fb25fd320644c8c81112d299e46d83d520ae299c7b987d325f128269be85312716282257ccaf9237540ce56490330d0a000456c52e7a5ce4ba2922c35303b22634126828524891806300826ca6b321f443c860111e1465e0419196a48b07649225049a092454c2f585f3006a56229a8c6050f1a384425b84f90aae454a9a5d2a308d24cea9a4c5ad1fa54d061ee8cc8a67f0d3cb02509f912a427c44b533785c6213a99ad33507b60f746649020a66b231c3f050219dbe4c7275bceb7113930ce17e807d0661) (ReplayFast.packedGroup 6 0x48743e587af0bc21aec43990110d391aee43b8c531176181456f866d26224d240ab81510d4a0c9419381328d4b1cc423f84912d46003c4f48c3314e20e64b84469d90e622c49e486bf1e2d178666a8991003205e443088bd2c8e230443988150f3e4f2476b81ff0b6f06c45cb427399aa264400c817910c21f343e193ad25b24ebc43c872b172e233427f84ef08f213047f4827289ff16142aa8273acfe591a0bcc27302f20be466a87cd2762013c3e587c30f5e113c8c78af115c613fc2d5c68f15c116a637a88730df113fe5758ae90fce615453e8a811972291c56e92ab09bf220c55e44d78eca3aaa227c2f904ca074c7999731244d0fb696e8ae082f31f2c3e187af04e605e457742a786a6076426f42738f962bbc02787c30f5e1e341a7887911ce220c5358c6f15e2084e4f3985482f333ec0bc8af083372bbc0bcd837310903fe5778af1015b2cfc6539855280e2b7a03fc45b054e1152027c7cf000203fc027807d00fe05e4056959882f301fc03e877531e205e41a793af11f905e607f807d00fe63c43ba80010f961f0c02787af11e221dc5778cfb15e221fc00781d30e6213146a887e5310903e671a8b6681871244139407f87062bb40008af101fe2b6c03e87c3009e030c19a8aeb15ca03e452d8a59197231bc03f40f990ca1d6c3b79363275e358c55340c38f86013c4348a5b14b232e46378aeb15ca01fe9318cf124ea47a203ec00101fe013c92487cf0186568c2ce80f90f9a1f2c9ab807d09fe218203ec7cf01fe030c03e95a30b3a4874007807f293d030e0618aed000203fc02792490f861f2c000804f01f2084c3d7817915ca18140cd8aee84274aa49dd8c5883373a544418a75142629c456f8ae12a062a2a0bcc0c301f21f2c3e1804f01fe05e4000819b0343443486888f083370004bae417981864b2c57641479f5220ea061cac10f962bbc07f8adb0f5e030c9eb925c818703e400087cb009e45740a387cd0f9e4d5c3d7888314ea284c5358c6f243a497419d8add15e22b9467890d324ea0cec19a80b1021e440400b91431de2474c01c8e95018602946b041478f862baa07cc0010f961f0c02780ff0f9e48743e687af01f2051c575810f0f5e05e40cd81a115b22b5c5668213158506865c68a5918de29845238a5b19721d8c4418b7516aa2c14595980b19e249d44158aa105da06841d1900a83372a6c56883412f0505e657487af0ec6066c0bc8b0715b20e9c72a417983361d8c43188eb0f5e05e422783eb07da0cd4536444f8fce4cc44534179af7e05e444243ed8f5e0604291845505720e6491d419b8ec6218c47587af16ea602cbad886514c229645238c6f105a5ec445382b906ae0fac2914147ab46051c577819b1586370c5468b9d1cb5066e000819b15b22b345688213971a38d452d8a590d1232e46378cf123f5066ea3c8a7119ea370c5c68e5b1535051e5b68b0115a651e45388cf51cb6370c54e40f981f2005457640f98f9e568c576859d236d013e8fb804e815b01f4be0404f8f86013c575405d812a3e92027c04f15da03e419a80ad009e000402e87cb0f8603fc90e810f0f5e051c57f8b2516ce2da459a858903365bac3b78ab727562e241f69479068206145388a9b13d227d430c8fa51f0a025402f85e10b6e128c23f8c928337296c52c8cb918de50541094147a51a1d8c36587af0fce05e40a38b0516562cecbda8865189e38d452d8a6114b21a6463d8a4718de20ac678926b041905e69978a70828f1f9c3b1810f0f5e221443291e714c2296471a8a4718de20ac4169483114d03e6056804f000201743e587c301fe487408787af02f2051c07c8b3b167a2ce459a8af717261d8c3f38a5b14c229647438cb9148e31bca0091e723c6425c453414796522cac5928b9d172503e63d787c30f964874087800101fe013c02e80f902f21b2c3108aed0b1221a452d8a6114b232e45238d4d03362c1c5ba8b6923ce478c8f587631782280c4f084d728021a740a3844f0bc1135e71284a7089f1cfc40c419b90d2296c52c8c6f1972162466f819b15fe2d9c109ccf123ce478c5e190971dc9066e4348a590b12337c52d8c7b14c2291c3b187e718e638d435d882b02920a7410640f9809e1f2c3e187af01f205e65b68a6d16d502b63e79781243a168cc3d86a1015a191428890c281f303e402e8ae881f31ebc3e187cb243a043c00080ff009e03e2081d3af0d620cb207cc0f915de2bc457687e717261d8c52d8a6114b21b247438cb9145e31bc67491e723c61d2485488a681f32c0c5828b0717261d8c3f38a5b14c2296474386c9197228bc6378ce9110a479c3a498f9114d02b6027805d0f9e5e0407f8001243a1f2c3e187af0b461a84322811f2a7e23b42d186a10c8a00047e980ad207a180c2f586f50ace133cb13833506ae5d6cbae986b01f22c1c92e8ad881f35fc45548aff0fce581a056c5ff0bdd017602e80f90a1e1e7405680f90f3a01743e79781243a05e4353953b034a1ddc39887510986131437a40f980ba1f3c07f80f902061eb4825953a8207203cbec803881f309846d640ad820600e202ed1f700b901f62ce8511092e084a02ec04f0f9e5e0407f805d001e4ffc28898bb0cf21a84227881100fa28f4392875480fb14446d684a315da0abc3ad819a80bb1f3cbc085ab30e2487407c8645009e)) (q (ReplayFast.packedGroup 6 0x21820ded0ef0379081600f820491fb28a4a8948af80024b421beca7906f916964068a1886730ce492042a985523af211dc5a504751d763ae99aa90ff2e5cc1148738b3a4fca41ec7fb1ff120662d291a880f7198403d46b989ca1ae207bc59b2a6503c640687a4801f03dc007409181e2003a03bc077001d016e02d800e80ab0154007405180a2003a026c04d001d015e02b800e807700ec007400b80160242085c00b0215041e00581068157002c05540098012041a054c009015102be00480ae8e4b22bc52d469da43a49b231bcb9310ce1d9c55c460183a62e5a0bcc58b0a3a39ca0bac0850cc635aa0b7c04f243a043c3e587c30f5e05e405185b702ea05bc0e38aef0f1e18045758d8f15822bc457487e70c6e2c34585868f1c7518de5d38a6b18de25fc57146018db62b0456e8ba714e227a431b419b95922cbc0cd8a92838f1ebc3e187cb243a043c0278179014616dc0ba816f0f1e53aa0b7c16f038e2cac58f8b0916422c74441867b14ea284c6e98dfd1521071e0e38273110629c44f48dd3194e16d460690331b8e2a4c8198dc70cf62a52139cb4916aa19ec59d41c782de071c4418ad716aa2cec58c8dd32f35071e6538a7113d2071c56b8dd31fc1071e0b781c684c325344ed41c795ca29d45098dd315ba180441e416f8e16105c1ac8cdb167e2bbc4418a6b18de071c0b78ade838f2cdc8418b3c82df2cfc5728a75142629c44fa89e9194e37d42ef81c704c230e4b898139091605bc4b289c8838f2cfc65380b104e6220c5358c6f038e2c9c5968e4d164909ceab78be51821071e59f8a7104c227a48ef8fc082eb1f2c57787cb009e16dc0ba80a30f1e531c0bc87c30f5e071c71682731582180630088fd10fd18064418a7113d24b8c5248f3084e716dc56f41c7838e0d647da41c791e23b520bac0a30f1e531c1018179243a1f2c3e187af0e16180465b9359066a2bc434e885f172e064c5778ac1038e09940ba827325024e020e3cac12ff233ecbdf8273110a39145388a6b14ee265c63789132576109c21281c712d24d6a34ec7cb15de05e4051878f298e0b9cbef85b70c021f0c65b8af10f5e2b0467d827315b62b7cc858a8a8b6f028c27fc78f0b424232181c8a52e165d8208fc129023e47820cdc06f23e102b602f92728147028c57887af0f861f2c056819a84c329d450986d115c903fea039854815b05e413083eb0f1a03fc27f83030146013c3e587c30b6e185c30280ac89ff1f34aec84fe8b6f03fc1f58261014605e42db40ad815a5d522dbc78d143621dc22188e7249213fe799881910c103fe3c6830307d609840518179009e48743e587c301fe32dc3028fb5172e21dc2218f33249103feadf934d0f1a16b485a8491001e016c1f0861701fd02b60568aee87c31e3450d8877089a110c4739282860709843c68611093a4234adf859b00324852139d0ff310909863e180a30f9605e43d78aeb15de2b045788ae915ba1f9ca4d8aa682eb0fac5658d74814721cc392878d10ee233c0bc887d06be09cc3e58ac115de5efc3d7804f09fe66fc19a8adf0d3a2b94bfc8d2d03661cc423f8df515c229d45098c0700be0f84336921d0f9a12442db8037006620542898f170f5a218413082ad02ea0c0c46084c9014619e486680d88b6f07fc80985b711821034911814f026516de409879f0072304c42f85b691fb2c342c58b0890ff220c691909c90e71e3439284ff04e605e43e587af10e621fc398847f092223f456f8aef25fa220a47ec86124122e5c84591ec90ff013c3e7921d0f861cac0ee932910fe204c2598c25299e13aa43fc009001a422c01c8c150ac121ce0bc82ff103338fc5e9473fa0261c9e89d8038898300342604725914213fc3028da70c3a1f2c0bc87af0d3a25122b0c0f32bc113fe1398179009e48743e687c318a6233c3c68a350c221274846835f216a1cc42cd859f010a069c2ea938b024a478427f84eb2a9613042b087ac8dcf4b6c57146bfa7ba02aa35dc0850c2a0362139c8cd224205e45f488cd0c2e4a7a0bcc179054e09ca1bec66322d10a9e30b878d04d909ce153827285fb20544098197007109ce13982fb05fa003c42f921d06fa022424b86110ba10df64c887cb04e60bec17e800f05f205e43e687c300320df471684ff0f1a124488244799f9e2b721bec30506fa233c3c68cb086fb2b7c5708e9515ca2b6c5778add06fa2ba2139c179009e48743e687cb0f861ebc66a88610b0e264400c827327621a9435d93750f1a1b9c5cb8bc90d7e19b445c8eeb001e11d423c921509de21cc2b3832d00be2b9439f87270e491cfe59d8b1d1b82220a393cb450cf62ac458f8b43161a135c87d8dea8e4b2b943678a0f0e4a27a42da8b268e4b283c50889e9148e16d45748add09ae2ab2373c1d31db64034b9881fe8d7f1f349d88f790f1a2184027921d0f962e5c5e4842f0cda157c2aa8eeb274613ba35dc81510261e7c01c840b071d1a9646685e10816102452a42738f1a09ca2f0c8cd117a57bc45d427382f253ac139834f066a33544c8801902f221842c3804f243a1f343e587c30f5e13fc2f083eb2cfe1aec302861126922b7c352872b28aa13ba35dc0190f5e4f2427a949308fe1a742d98b2b15ea2a4458495fb16411a764f48a7131bd17863e187cd02f209cc1a784ff19aa264400c8861009e) (q (ReplayFast.packedGroup 6 0x132406c418b9de61d5c6a8818b035a1d34bec9480a3631e3485288f119c612dc5f2880f2cc545a63c680a3002a3bf677e872e8bc31e348b485e1235344ac3e58efd940e1cb496687aa861737d423f86cf0616389205bca83142629fc4fa89e91bea4d3c61c8be7016e3bf22f0d169296e17828b4c78d00a661dc029878d22bf44ac3e59145a5461cb499d849b092200dc995855ca0d31e348348ba0909321248a8433783820cdc1d88d4f22be34b453887bd05e20bbc4cb922d26f544ee3c0859b0ac544ce43084b117a5325e64b935ca0a7166c73c4fb187323ec2680c52f09d921264248a70995f021c680418da0a6166c30490032fbe525c25e960d195e559c0ad8871031a1bac0709303010a2eba88ec7cd243a30b4880c6b11b7943ee46c9070a1c7055400450df85f22f241328bcf23c14336473915c8abb1e9c3d5855d0a2542be1f88e6b00ca2a145528913215d390e721883085630e3c6bc922705621d4a629c8e326192e866298ba12b7e23c285ec3531f5d2e866298a3511e20d6400c8c908133026404b8ba09d5f42f4a9d4d83806e00cc2178d829d133a2471249659d5e4f1c4b250bd8c2259e424e8a79034a1cc22afc55f1d5d42a64618876a13b0d3c96c416387ea058cb32508d8d0a4c7c368882123be29c4441508b9dc24e2c1429326a10b0e6cb0850498ff61e9a7dec4850e3d2ffe358979c97f32ffc4db864517f219225ffc10117fd3eae1ea8e1980fe0caa6d2c34d1f792e6e8078b9a9a0324fc0ed8da50ba20cb424b935c927f0cbc49f8332993319ec3428faa992312743c685538c2213d42788553193131de7d0825e9867228496e868f23e633ea5f4c7ed0d263a1a49fc93f26b90dde1bb8a579dc20f6c52b4377975a0ddc664808907ba174c39584972d550dde6198be906ed30ce5d685d317d3127c4ee4a578cd63b8466481db14ae0cc45dad35d092e1cca52bcee103b619ac66485c90e6527f6648831a93471ed45da45698cfa15a43674947804e1f7ca5148cda216181c05290bd0bd51c9e45c88bb0812404a352c6af0e4d17868ae825f15b5139e73c8b9704ca496c806440d818a38e2153c8d9128d031615380c4819f1fac4d140c593fa57bcb7789fd14ae0ad40628617119a09b443d90490bc24214352840d06be053cce586fb0cce198427380cf01b1178635288cd0c2e21ec19a9049261a2b9c2f08aee94af233445e40c593fa233406288bd03130ad4bba40c593fa185c46680350aee2fb40c480c510f527f6466908b0c2e27f4680887b06a64c3457383350bc2282457745e195b6295c1f585e094af2b7452b8aeb171f1ec4a014a57874229dc4898aeb18ee10924fec8cd0c2e21ec8248a57336a0cd48468ae70a6230cc1cc87af154e2ba44fe8ac094af412430b826d0f26233443d83350eb64234cda8ae7000222e45f486ab15d62b0452b8ab715622abc5c786ff0b22386252bcbe9119a422c56d8a57213a0e9c45989fd162542765b392a5163138664988a1d14d61c7470c97eb17522aaa846c8cd2ff2422e45d88b908121aba842c8cd1411420e4308a531e1a0144b2093b6a0e304fc97350498c2e1e64136502191424572808c065158940066fc8e439c864d0a348c5910d2202642ef4c13a02603dc60980389fff12cc2794fe986a24efa7b4c3f51ed11d061da8cbe853f1d1c14f87409fc30fd48a24fc9b33651f47e4868b1256277cca14fc99dce1b5690586d49d2f19ec52d8a5914c632e46a68a13110e09dc4df85910bbe3a5c36889c10c5204e40228dcb06da59ca7e0c8e905c2160ca8f469b8d36240a79fc8d11d9e1abc45c4c7190d231c49a14f318b22635c2ee4f1792b64a42122c1cb04893bae5ca85f10bd602947c74ee98c324d52772c69928491c9639288649d7b0b7c0144e718d5e22fa726c77d0af2212a724c8d31006516271fce3f02a6002271fd85f02a6041a6f8c6cf0da2147ca4a45d98fd220842ec8d089a5f04dc07647f19a5e1fc495a4dc791ba3f2265dc86519763daa6e1c69507ea22a2672c6ff143e32e44e0830799ca0c1c4424cd9830e23a466c4dc189464bda6c7c605222a12dc473904900320d64954461b8c363e62685c60d1a1535ae2d0954e996b183465a4d638c2241c26b0c1a503b935663c085a30ac5348e30d8d5c9a23239c9854cdd8d2e337267cc4b70b461a842f54c598cfe344462c4c3f8f0e30fa64cd9d11a55138e86284e326f9029e2fd946519f233143ca8c99014d335633f858b244a29fc4f489d70b65334e33d8cb7a10a4542658c61510f90a0e30a887306ba4f9cc7a9149175e480c1ef81b5050652c262cc67f060529560dd8a551d3130ce29891b1204117b632b96ff0bd9153e2a7829712551b8e3028cef003244547088781096e13c48248f3f0dc6166ca7e4c118236108418695b0805b162c31486251d5203b401684fc981b075c76f4bad975a40025f2c6ad014a3db25f1c06d1afd2f864348a5b197232542908882965f1fcc5974b7ba046666c5e14b7396922f0a5b5c7b5075a070c8998bb496930fd47724b458fde2cbe1f988a6963f19e42f497af11492c363459946808331ec020927295970bc4034831694ab215c42d90de949344c438e871b0376120a51ecae714331da45754a15a43a334a508c8d525d1280e30585ca92cb230c45d494d94f2) (ReplayFast.packedGroup 6 0x1a9292dc5a122d948f6170923ca4831e440ec96a7065548f61ab94aea403480444b5141801e00a287dd14121f5457e3c58d26a2834504a3d50fb810e51ec0ea963a87af0f5c9aa5069891e172a757ceaf101a41a2515c7c3209116a6895915f14565eca0b7c81b0f9644ac1bc90fb118649048d48a07247a2ef42d4816ea4831f2c396912b00a661dc9a5523d8f9644ac50387a7102251b43e5872d098a1d5a91dcc8b1f2548b613e8edea44b123c2e842c999d20b22911d35d168134768ed81e91a3a15342545209a5821b428fdc25d0729350e1a58d42809f013c7008d2aa3ef0b6c01451ed8052240c67b437d8e5a1cbc24f81cd03ae0df401451df8a222f4a8e9c5ff19f146de3059354978b2354a608bc4a3632354406912e978b23548978c09178946b659387b1164545a69b286aea2cf2ba437f8b32a25f22ecaf388b8a23b1e2c9de511b8ab64cec399474b8e964f1a7d7c3591f5d44060d98c0aa1ef32e46a7446388c6446a86ec8e12085433616c88e9030e4db422c938b2cbd42be01380230ce9420e4328a5b18f62f9c73999b7245530aead18635238e40f46155029891e51142e84d5ba4220cac198833500be356c434501186123a6a5fdc10117f53d562b5867d0d9d22be288970d115d36963098da49a0329e42fc968322ca17447e280192e9a00a42578d009dfb5044bce4ed799723daa633c86518ce20ca73bc04f0e5938063bb81be9bab1a048144dbd895215142a586249aa31c0c1798930935b1e4440d43bd920e248c4ad88ff08c24a4218cc927124626b448d831907792f3e5ef8131025a44bc288979c971f00342ae46f1850e43722d4c59d000221840d498012292174447881b510ed137e17483e109be23c42d491151c7116a61f085a90f0238e22d4c3e11c7216a457546418c3a0c2a2d4c5a909be2cfc17483e115e22bbc31d8aef167e2bc473c93490c821f946a888a48c83325c3a887530962016c0fd89b704c60f245e7463ba1ee62a22d4c2e909be23c41f0801504be1e045d18c97222a2bac20785a90fca5e243a988610d7e06ac0fc96190f4e20ec28486410c761f8c0af80230321137e575846907c22e8c371801905d21e049858c970c2e137c3f28753171e097cbc4840f10c21afc0fc961910760f8c320863b09ea1bc40af4b8f95e2137c3f2846907c22e8c37182e90f022bbc6538ae1171e354653e8cb917bb45445734b8f8ea62b8c7d3868f18663f9c8ee81fb09ee098c6d644df88d20f845d186e305d22bc457785a906ea137c56e437586ea229226fca7d150232e45238ae70f623be426f45a995e22bbc23c825f15b633ec7be8a7d150a32e44898add171e0e845ee4565b2461fcc1f993e088d30f8471c42e987c20ba4688846885d30f84174878108d3299c71c444f9106477453589a70c521ec44418a6b18de29c44f488a5115234f43f68141173e27542278519090a13f2227d2c90b7200fc89842e987c2299c71c834f10fa187470783e114ce325c2278a7f13d227d417487e51d2a29fc4fa834f08d25e2443094510b0e1d5c25185dd15c111a65788aeb08d2017c6de839919c22bba234cca714fa32e453f89e90b6a2cac8a88b2285d3325c1a7887d0c3a383c3a8875309465144174978900be329c59f85dd0b6a2c72227cc97069e21f430e8e0f089e1f943a994512105113e74a987c87c305bc23483e1002a097c2278ada87c305bc1f084698f1a0d3c9d7846901461cbc39681db093612447b98c2d220200a2234c78d069e4ebc64b91ad1de612c4262911d17f90f86193816f21a217843c68d8f089e2b6c77e9329243a42d47798491098a5f7c0078877235a48f41f0444fa2ba433498543278f1a062e0518efc82df0c9c0c585e10f1a2bc4560835f00ca2b6c12f8efd02de505c70088f086eb16ac57143278f1a17840c5801915e211a464b844f11e24d4443b887906ea19b42b28adb1cf24ca477984b1098a0c9c02d872d0e62487419289b7072204cc0a7883a8acb2bbc2b28ade86eb013c1ba97888acb2cfc65394071fc9113e3c685e1031611e42278cfb0aca074c39787af15d62bbc56e8aa71b424ee444145658f1a17842278cfb0316006430b895f08d2380497d8c9715e25e2477984b1096e12d4aa585a9064e0cc42b281db0052024401c8811055e1e9c3d78ae115de33ec441916714d50c9e19386b1243a1cba2b2c01912be325c2b245a995e20e641928f550e621cbc26187af243a04a42d486792f222bba2b2c33103b64a8c0148ed70dda1bc4099444f8f1a062c00c861712be11a4578825f1cf24ec42278ef3231e12c402d856492bf15f424d84f48acb325c9d882b1136e0e440fd83eb2a761f943cf8bfd08fe229c53f89e92d462b7a234c0a30f1a1cbc39681db03a6159424d80290922309c23493b1001e339a234c18b0bc211a22b2c01526764982234cadb15e211e45778add15d611a4b3b8ab688d30b1cc6e895e83171e340c58ba301460054397872d093612446ea855d2546068699580372675062e2f0878d22d206840c585770e9611a425a880f0ac9062e8b485e123621e340c58e7721662bc4c1d825f26524cec95881fa831745a43c685e1236206840c584b1149e0cd4575861d0fca204401c817d2022097c6a897dea0232bc456d975b20225e7c8574d518b5a014485a950f035b))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c4848031173e476c8bb89e3130e2f042b780e5106208247238298891b18640c3834d06560cb40ed81d327de5a745cb848d095e15f423e85290de908ce9978adf015e23a4575876f050a18641eb8aef09aa2bc405882330aaa14ac5714555815e23a457582850c320f5c57784d515e20d344318cf915d238e40df87e7275e33841cc80c3865a030c9f7452b8a562baa02bd32f015e23a4575876f050a18641eb8aef09aa2bc4058867900ae2b7c11986a115c614ae2278ae70a560e646168ce109361f9c1308ae88a570d34195832d03b6074cb4e8b9727de126c690444f8b161ec4227423395be2b84c0c88651c6a29646378d4d282a34f47728432815f0a1430c83d715de1354578834d030e02c4295867900ae2b7c1198aeb0b064d54057845b08aa0b7c1f5978111522b8c0208a7c815f0e649c58ce1110e1f9453898b125fd015e0c39699010e48646d283d102b63194b1d80af00ad08ce997876f103a14ac26a8af1069a0a1430c83d715de061c0508555185a0efc2be8adb0dfa193c1198ae28aab4bf403f82e508aa5f940ae80390aaa1a8c85786fc8a570a1430c818701420d3437d99130afa30b470c44d5a65e0a1430c83d715de061c050834d0002235426a8aeb0ede1384a9486f70afa30b490c92e689c323541a681870d5e101473d845489ab23540c3916932250a169978f8715be0284998935d08ba0be456d82eb115e0a1457288652652296c52c8a630b16606465c8c6f14262b8c3038f2923ca0c86000867921ae2bc2142c8af265e3e1c56f80a126620d3405881870c320a1440e858311d2644c9aa90cd31762b8c18fc0411af90a1630c818701420be456d88af265e4cc49ae885f069a2bac142831f192e1ddc57387b106422bc426a87e509c214ac15c928908a114ae36492d489c330b424685072e191356050935d09620bec3ac92b303f50c8646a8c09225e4da45f68038863f18644408f8715be0d34574831f15ce38e452086ff1b46369c392431f850a2bac0c3935d01420d3443184910e661cb418f807f037e2354571823315e10a1630c818711024d7442f80a1069a0a1461683d1063e0c849c5857d091a14ac27080e1142211f471c84d50e610a16575818711024d74050834d10c64bf446a8af1050a138471c82331cee2b8a270d35d10be325c3bb87e3091a4152142c34d0142061c97e88d50c3222049ae82fb05f2217c142845107d65e1c7659225092211c471c8759192e062427080dea44b2bc43d78aeb244a2ba43f39884a44b12c4b86879d0eb122be7c38adf01420d3457783d5115e2b940c388e12bee4c327c3d35d10be184c91248af8d964cbc57780a126620be456d935d05d6217c2d7932715e2219452c8c6f1a9a49d41098737192e12c43bb877d2afe2bac9318cf1121227442d390e90b16606457186071e521444b608baf3091169e57886cb08ba215c9d08ae1175e181c2d381b5115d084e4328a5918de49d45308a2f0d964d7422e82eb10c62ba41fb947d121227447c386ff26962b9c3c481bf04253e1e87485890b1e12a47c3534b85f21bfc2d48ae6a6631d6c3b38c9715d14cbe0508aa6a65321947398a5b1972494c8f28883110e148413b8a04a64f00041a683d51192320444b98ff03023afc03f530d912e4bf622d828505c94ba69ae885f244b021c91252e7a15e0b9273bc4911c0239da971c1db06553eae2c196b5219a35b21ebc18701420d3447083d71f553ba60c38ee882074d74081409182ee5fec0488132a5b31d343ab52d1992e1f5c752969c9dd71e1425b86071dd54b363c090d11b1d4b2645d88b92e4a404a960c7fd298a58a295ac3bf05f24c6cb9f9012a56309dc8584f1d869649043c581d907a630a26d4c5f923792d0e1cc9240861b0c3444346e7810e517487d801706a205f49ae8c6501b909863bb84b71a261d5c2758731034a155c5cb917c813b0dac454403d88160e3c12e839101e600a428a8f331eba117494f80e31ef23cec0008135175e1e9444b87e50ffa230c46388c925624ad4770852f0a6621845bc8587172e219452d8a5914c626fc6a68a13007a2d3c5b18b43166a3d5433d92f709563c74313403d95be2de47998861172e219452c8d4d14c228bc52d8c7b0b0e0e3c12e839101c616cc2da805f013a4af4196803d0c3e08e41b3403d80be21845cb8b792e92077c385848b13862b9455391db11ee00f43738ae0813b219452d8c7b0b6a29646a689bf1b5202c45728ae315c21fe433d92db0c4e460404e826109f936a66d48864a56b03cc7a55033a0662b32958c40b072203cc5d7889711862bb25bcc75b0e5a2de294fc26504ba3d74079850700514a360bd950f1f494a0e6538944a48b3a544524f3193b613f2223c4471a6b092c12681f52b2d2a5674a8d3495130dd412f8f7c92cb25941ae8a4e92cb1e0c406855f15de00045718965018a4d9c941800111ae3a5456e8ae502da1b445068cb9137e189427b88830f5e03c24b2c0c50f0620349b3875109464a0c2af8001151e2a4c54b8a95154219ec4b28f311511259654a859109461e0c91784e515d640b44f98cb922a22a6426992448abf1d442af8964a507203467152818f622d32466cb97096e23326e2ca5b14b232e463788851b8a229a92eca570ba6127c24b92112d553cfe2d096788d4b234479f8ecf1012) (ReplayFast.packedGroup 6 0x1c969cd92268ddb195c82d89dc8d932c3c64c8b0a85072b6caa898d306f22b04405828321291556627868f268622a469e8dc31212276c2aa8bf31c4a3a244f985a7890a3c422aac6ff0d1e1cec25289b309fa477431287bd12ce29d496f452b877e089a270ca21231913565c08e7c89a3240c0cf448d82ae4c421ebc08f15c1051e3c281468643061c3038fab26a90a163b38b62842f513c0ef42099c7e17c20dfc3d505ca4bf480e41b790c621ac0b98ab918ea2d6a061c9d1095502fe69e8ee7042d02be557876f166d0276556876f164d015e02b80a1069a105c55380bf15de02bc4338a5918de35340618619197e0e640db809d00022bc40df86790d423a1c4548d3d15c26064104915704673b946a541bf813a000457880c30c3202fc577834d015e015c65f8399036e2b7c4338a5b1972220c63d80a1154e0c1420b81bf322a2bac24687b715c20824109d2672b61082665f83ab15be219c52d8cb9110609dc1cc8a591a9a31bc530890f15c260646b3941517c23b9402f909717820ccc4538b9f036644620dfc0c3013a186405f8aef015e015c65f8399036e2b7c4338a5b10c60bac9ae8f29303239dc9298ae6813b2b8c0df80c30c3202fc57780af00ae32fc1cc81b715be162c4338a5918de296c4df8cb9060a105c33c84e10c4a18a4578809d146106fe57180c30c3202fc577834d015e015c65f8399036e2b7c4338a5b1972220c0c38c7b01420c1420b81bf215e0824b5a952915d62bc43db95f32b62046c93942098b061bb417241bf818618640c380bf15de015c1a680af10ce4d5437b907515d623542be8e4b15e22b9caf98bd115b506de97492188197167457140c395ca02fc5778057015e219c5318a1314b231bc52d8cb9197e0e6406182eb05f24d747c38adb08ba2b7c1d593290b166064571860706423ca2057c0a1154e1d6c3b3876d015d030e572834d017e2bbc0508aa700ae105c431921915be21a452d8a6318f6284c0658aeb09aa2b8c1eb816114da1b443d88e9515ce380406140cb95ca2b7c4348a5b016220740208ae300022bc452c8c6f14c6284c8698cb9110e29b43d78863183229845178c7b19ea0cb402f84d11afd02fe1ea8057069a02fc57180cb1b1a486402f961d15bd032e05f80a1154e015c9988f8710ce296c52c8a63137e31bc5098e1715ca2b8c56f858b05f22b6c1ea834d0162105c36580cb15e22324640889703023afc97e40cb8d962b8c4f3927521a61b4469e9027228502fe1ea80a1154e015c0588863000249c46cd8af115ca2bac3b780bf10be0bac17c935d1f0e2b6c56f821310ce1cdc64b84b114b238046378d4d15ce55fc93a8cf124c624244978b9f13a2246c2d3801321d2606489386071e5217c40db8b1f03ce315a05fc3d50465015e0508417050a015c57280cb0c26181c56f820915c23a540df8ae300022bc405f80b304662bba065d32f00ae0a14050834d082e082490c80cb037e2b8c05f8a5b14c229645318cf5145e31bc50983d71b36218c572800115e2306465c8c7b15be02c45778883110e434c3d7832d00be16d4268c5bb303211fc290872d04ee2074573925515d2648c7e4813b24410f5e000834d10c608cc4758e1884670d346c6832b010614acc948f4b175e2ef45ed81cf27dd06fe997828524322b7c1a681bf15d61dbc4328a5b18f613520dfc2852432207456f858b050a0d3405880bf14b631ec02085b515de017c6c640cb850a082490c8adf069a08cc5778d8d00be032c5758d9b15c6162c2da8d69017d032e142834d265e08cc5778d8d00be082490c8adf0ede219452d8c7b019649cc57140cba65e0a14104876f10ca29845178a5b143e0d341198aef065606cc6c680cb02f606040008af1037e0f5c574852b15ce27e4268918c8a573324c8343d7837e0284a0283d6837f028443181bf1c020f5ec948baf2af23e34c26423382f6058402b8ae5050a082490c8adf069a02c443180bf14b6298c63d8a130da219e474a823315d6135457185a307ae2e940df44d5a93a49ca1ebc285069a3a0c57380c3a75e030a119c6d10dae15042b38cb918f6218c40e804115c6000460c8af10d16220c443943904ee15c44ef89e112562f04147811b007216ec25994aa817f4cbc05080be84134cbc1ea8aef01420e644438a7119ea02fe43292d50eb61d9c057c76f15ce2ba49688aea80af0a140c3861900ae02bc90c8f39185902be02b932f015e23a4575876f050a18641eb8aef09aa2bc41a68187082e08cc05f8ae3041230b42468ae110ca1a5c34c8a5b14c2296465c8a4718de14ac83a85670aee2d2c492892b136247ac56d83fb17f6229c01c87e507fe657a295d7811d064b8c573448d830e18641048c2d07ae33e42468e38841315f432786f4817f08cc02b80af11d22bac142861907ae2bbc26a8af1069a0284349868f0d2a2b841048ae71c721ec48fa84b717ca220c5cb8a7314d6291c63780bf0656073ca18965b0eb102fe02b80af11d21354142861907ae4cbc71c8f6d096e2bac5778ae70f621dbc578834d030e1b2c0508c2d077e0f4428a857d15b61bd46788533121213b44f180bf0ade0cbc41594312f5d082602b932f015e23a4575876f050a18641eb8aef09aa2bc4365848d073230b41df88870a2a126c56d8a7114e629ac1308a2d148e31bc4cf8ae907ee)) (q (ReplayFast.packedGroup 6 0x4b2c4984a3795e216bc320825f15c60d4c07f8605146e2d0c53f8a7d13d232e48ff8d4f18f24c1c56e4c79a5965bf25a1ca3715ca2bc42d7864104be2b8c33f835330aa18149839465126128de4409255223119061a98ae515e222042d78adb229629f43208a370cfe2b8c6ac8014946f18145788a37260e3f9a51bcaf122326152320cae506a6394453889e90b5e452c50689f3060a1e6474a9819128a1904570435381fe16bc57292cb06a600546ac8e95146e1ae45604a3795c22a2c5758cb715cd0d4e96580ff0f322b945718353198a0d647078a8b15d62b9c6698ae08b8729f465c855597ba2baa1a9c79911022b046f688f115ca2bc457180ff0f3216bc35c8c790c0a2b74574858b15ce2b8447e855481ff2b9457885af1ba603fc6628931146e170c571867f15162b040b68353168638ba2e1c0150b862b0251bccc515b924c61828d5481ff374c44080ff11e228dc6aa40ff9ba61e645728af1110216bc3f183590c0a3a544988015194e03fa498cc7d15d624c45604c7da48231f424d8c2c92631c2c5458ae1016e35c47928ddc864f000419343078dfe1ec44f289eb13d224c45fa8a71060d3e664b290dc9a47239487e4a09824e0642153caef11b2185c7cc87991412348c56080c515e20de403282a715b528265778e1711b2185c43d8f990f3228241af51338b4e202c9a18d3d1dca455c2195119a59a23c488a45a793e627d463d8a7f1bea169c2da480b94fe202c5415051890e37d2708ca7d137e29fc4f485b5022618a2681cdc31a7a2e7a5d8cd031761292e8288e571c221e0452550e789121c7a78ac6111e29438ebe1864d0b3a18d4c3897df08e2224a456d1d300291f8e3c690e3115a3ebc3f150e391ce4bea758c06f1d6227bc4ce9296a1bb000440687530ea212d425890d5a4960876155821ca0871b8c707939526a1408625b88cb018a5834b3d90511162607400c41b180020be48c7800d04ca4034612924b0f4e4e7428296e32e2a06c27dbc5290f491026000840904c64d143d485290ce53c4e86a84548977003425d969088e711cc39642fb85f650224e1c8e51f6e457245ed02115b5154e24e855290e7071c39748638cf62b82404c8bd1172102c4048d68887f22f445c88092a39035620380d48137376c5318a1314c2539414997130912026c4e140dd87aa579486e9043267a330417c80dd087e5b3c770825d2c164dc421c80811b1910fe17c90430f962ebc3e8900701122d0421c92bd32523cba06ec59d0cae3d2c07d91fd23be218a02cd0430b3617f46d295e521ba4cf406e96cf078a3b843348657203a097402c8bd305ee50441c7843f0872036a02cc5fd0b36123c25784b92336483c363805909d903762fe80dd15b512e625c8f1281bb0da443990dd21c60d5c00b90cd175e03747a58c6119150376334901d241e439c8cd80dd091e5042873c2f7095e4cb2871d5e521ba4572866c085179521ce32b88732ef63d2c2848c8aa15f395c25b86b71f1d427e1ea810d113917b6af290dd267a1f2c895872d093e125c64585ed0aba442413d8ee0a12b005c9e6508da27a4d0a82dc1d100be16fc399889d03660e64a1d8866a0ab017cae74bcd8cd23b8432b8bd72b822f3280ec6691dc2195c12d8b8e82a70cfc0a94fe98f2e15fc27a4bcb86ae2f2a7f1c01706a2465c7f44fc996762ccc8a88b369f5718d40a34e21896a321e2bc84f282a71db40e08c8681bf052c0a980de85030924140824a948b451c4dd8a451c413bee17c8fdb0b5e0e641d983b51246271c77d81b306620224ba690df21c63cca7c6c25d264512361a788cf018a32ac98d92b5091a4dd270ecf332ace29e48994d398fda2e7a405c9e913ea202a47cc7e71a7223e470e4f6d86ba32c27a9c59b0bf64e347e286729e4b28348464f1182da38ba75fcea10e964c02757c895112e04c476c83df213e09f49e7855c9d230be493d4e77806e00cc217417d825e0f7419640d982fa543c06c4e61a1ce127c5a04c5ba26e395c62d877d100a3c9266dc35919b5391e0ae94fa9c7f127490a954e995f18541aa8cae9ba34fec6e84ca3994613f2256c6112c263e1c25646c7a49a1b1a70cca790ba538063f390008127024c53c40f78d7a03da6dbc59b22c1351e0138d46995f021c657963914f136ce46d835e9b4b22349628bae9b47543cbce42b184ca0ac26cdd7e532d935a621780392f4a22f20e8c5d50ba23b840e88a7899f3021c1a895a132fd32b633487db09325af252fccad0ed6297a656cab90ec22d8a651c9d5173d32663068c3e8473127429b852f047245d2117c023045e0a046144c8192063aba632d41101b126d604489b50051315eafa8a78989f07643c8917498331e248ba4c09893a335c7f14bfbb2aa2b625fcc15b1b652f3e5a68dfd1531026e495809b11ed2e9630985d497431684a4f4b478396350a58fd3b1136d28c6ada88648c6b18d42ce8cad0a223984ad1825d2fc60a2c9264a1189623fca4f1d5b51c6d18d6080863531b209746db800117a6471c20093ed27161e9c3f2865707320fac000926f15dd18d65e9859d02ba056c31a8e6102020e448e385092bc22f3c01449b38b3a3a423f5c7eb262526c69eb8ca2933f2d4c59c96d30cf600045a348afa02e2bb2431c59d17f1202e509830a817f283c05f47e397420f8239dcf531649) (q (ReplayFast.packedGroup 6 0x27a46a689a7141a29c477386250c523f24441888723ce45ac7a695b081fb04e402388cb1e0e1e4c762909d01fa2024183815d25d903f609c804711963b143c9909d1aa61ff446580fd09961992183c8cb1d9e20243c98665262215e4b2b41398272011c71683070bce011c0008ae30b1616bc1938c230b4d0c1e2f38ae9008e000457185e702722b0421f8641119e2b9c2c585af0dfe11a43cc86050da60bc43628aeb10920c1c85081b3128a2edc1ae8017021e22aca2f92368da7011c0008ae30b166654a7346b9a2a22baa320c6411daa04e2320c641158210fc573846995d65fdc424443f8272011c0008ae30b16232c0008ae31c5a354c3fe867920261c9c96488bb055a5efc3d787ad111213dc8444139808e00045718ae51d2a10fc05886b915c22b042c5846914e229ac53a89e913ea269c50985b51bea2f9c96d86250c521b4461c86d3027224ccb34906300b51b4e7128be708da0d4a234cd4f22a211a235cc43f15d6676402346418bce2ba2234c58b08d231ec65c89bf1dae16cc9478495a3ce18942308a0488d3162c4f98a0d08d216d44f48a711dce4a3c6af4469941a27cc0388d5f076e11a2193d2cb064d10fe5608a8b0bce3a54023800115c6162c572806f23fe27944f48c351a9a269c5388ae90c52353c56e88cf087e4e4c63f8adb26ea4c6c3f29311026a2b845f987f922d62a9c25290c1064e2b9c3b09432887f011c0008ae3151647fc4f48a711a9e2b7466d8ae7008e00045718a8b23fe27a45388d4f15ba0d64467858b0bce2ba437f8307092a2bac76182e1087e4dd42018f57262118ee40687508bcf011c3c08f988a3314647a645c3894655ea262d3d30b6511a62c5888714e229ac53a89e9134e284c2d986251eaa5c4c223c46113a50d4e712903b29d9066e58a8b1110922c4a088c58b14e229ac53a89e9134e284c2da86291bfa461401f807281e731bc4d388a901e6229207fc67f18de269c4548d3d28fa18a40a08d4a81e734f43128629028215246a540a388fe526202dc03f022603b2023cae515e216bc0cd801515c619fc234805b0146011c7f294f316162c4c47e8b10808f016c57280ff03360d4c40e8af10b5e0054571867f0b162b6c0798a7114d629d463789a7142622944548d3d15ce18943148ae90a92050437f8b9f1266255c02380ed003a04445d886d281e7028c07f819b06a6221c079844715820d5479e40f38b5e066c00a8ae315ca2bc4443839900b6028c07f8353103a19fc49884c5158222a48f982f907d635d41c8825d1c164c8a051c05b0b5e066c00a84690d822b9407f83530f2620745788ae30cfe105c62688e5253a457456d80a3114a22a43f283eb28820b7c16c85c31106221c3d78399109603cc2bf857908964dcc01c45c38b5e162c61140f391061ebc799884b0afe15e4014803901e6057c1c880ab00a9028e33f858b14fe29f470889e9197216d45738883110e4a4c2e1405b88d22b9407f819b06a61e4c40e8af10b5e0054571867f0b162204336805b082e1f8c62688e51386348c0518a7f14fa38444f48cb92d4616d444188870a42170ead8818b80de0102051c67f0b1622943f2944105be112c22087d70052028c3d7888323e229ac02f89a71c5204ca051cccf1095016e2348ae501fe066c1a98793103a2bc42d7801515c619fc0c589311582016c2628fe7114a22a417c87e507d650d405180b91e06402413182e2898b29f45418a1315ba0c96368816d0081016e2d7879315e20054571867f1436016c541880b10a9016e7f388a923e60be41f5943518162184248832500b60e420c5c3530f2616bc00a8991031511a607f819b06a61e4c2d7801508d213144a7818a8b4f2b04269cd4f15b913162348fb5066a220430287e315ca2bc42d7819b002a2b8c33f80ff06be2a2c56e8d251bfa0be45058c6f23e64992234c0ff033611a42628ae501fe066c23483530c0a3a7423c8af10b5e0054571867f11022a2c56e8d2502da3ec471744c581fe066c1a9960f1aa911a61a98793253a253c5748ae715822a9c56e8761066d111e1d88adc86a716bc4408468833722041a9819b2c1e44620cdc3530f0203fc57888810b5e3a540cd84df117a097c26284b50962111c45291f30fca1d4c925826303f5111e223819b0b851316ab387510eae0bfc0d587e5101e4f042f3822683370d4c3c080ff15ca2bc42d786b9253a457456d825f2056128c25a84b103361ebc98189a50ff607ec0d5924a833750fc0cd444786a61e0407f8af1110216bc1f087e30d72583c74a89c315b6097c6539407114a1f943a88753098a42ca1a9c78101fe2bc42d7835307c21ae42238e9515c24b942c48d7104be501c4f98ae3114a3d046df44478f02429425b84f91de61d5c41a874c86a71e044408353096e40ac88c43538f021cdc07f8ae515e222042d78e9506a618ec26f825f15c22b9c5758ae3194e45443d88a7123ba2b04a1f91f121b201a481f435395e216bc35c8ae115ce4b942c4825f15c6169c9ec8dbe81ff0d4c5a18c7915ca2bc42d7864104be2b8c33f8353060a03fc3cc8359146e051c43c887d0802170c45291f30fca1d4425884d317a63d74223839098f303fc4408c791c7228de51b8ae515e216bc320825f15c619fc1a983050f320b84472929d28821f944528a7f13d24a0a63cc3531687) (ReplayFast.packedGroup 6 0x11c173885f15be25348e8830715b647cc87b8a7c85cf011c56f81fd15ba0b9c74a8d4f14ea284c73a8ae485cf22040fe879910ee23c45788305014e0b9c5e9879910ee23c427f9497064e610c6138411007256e416b826306721e64acb8d17048e213c26784db10fe174219cd7d7136e1b1cc2f85ee864f166c5cd85cf0ba230ac2998673024a3002183caf106d2452c53e8fe686031e1c18041fd95ba06c662980c521b606c40fe878f0b6e0df2111d14b26fd07f60d88c99018a2bc40328adb03fe07f457441ff93665f0a0fec0c515e206c464c806515b60ec43068ae303fa197c3318903272219e43478ae11cda552cb9141fd95e2019456d830511024f545e98aeb154e1f9c3b28f0b0f5e25341328b8f0f4e08546bc41c79b8627ec49541b1808e2b7a0cdc68f0dfe30d46a689a723de648c9f1940b0c4a12946514139858a4dda07eccfb07d903ce131973681b7002ca08407d81e62792023c8810b5e011c0628af10c2e036c50d8c3f07c21f8c07e813915c6005412f88ad15b601f45448a7d22962b0203ec7e52d0201f41118822827322040238617018a036c3f18c3f0b5e03f41f092cb0f1a188409c82e70336011c062861701b630fc2d783e1259622043f180fd0f1a2b04538899713d2162c56e8a8b00de0ce485185b883375ca444197df0f5e06c209ccac115162b746a78a712dbe2b8206dc04718a622042d78047018a185c07e8ac1110216bc02380c50c2e03f406d81392f7e2b6cc4b8a8715162bac176806f32162c443d893a5253504e644085af008e031430b80fd01b6239c36d9897038d036e02385af06d2097c06d8c530272105c0cd41c7818a4c2ca85419b808e03145718af115d62b9c2d587b1110629ac2c580f2827322042d78047018a185c06d8c5301fa04e457590f114e227a45608a872b9a2b8209cc047018a2bc42d780db18a6097c5718aeb15c22b9c347844f154d03f667784de81b7011cac38881008e031406d8e390f32185c25b8819172a5f7a075c1fd03fe4e74159900c81b722042d7804701b603ac3c084b71a22383c689875706be203c5f293c081d72204206804681b7185c0628cef2b0e137a023c0fd008e2baa046d06f00e5011e0468139008e18149188add0272011c046860501b619e479485e701d61e34439860110c103ae572804700022b8c2c580eb110e29c44f48139011a181491880db0cf23ca467780fd0bce16d402f8ae7110e29c45398a4714421ec452f819b0d9a071c19a832f036630c457441c7910e29cc523819b0f6229dc4898881085a209c4fb419b8f62297c91f40eb8272036c33c808d0c0a3ca46778ae5008e000457186810cfa03f42f3858b07320ed41d980eb22a2297c5388a7314ee27a452389130f6216d481b805f1b964d1c196892b106620b419a86cd054210aa075c19b02722a2c1aa80ea83370e8456d83990272011c04686052462036c33c8f2919de2b94058816d08f2066c4f78c7b13d2244c5068a710dae220c414842b07d63cd4430419b811a181409c8cef008e02c400c8ae502da0ecc1da83a100022b8c06d867d0b1616d42d9806308fe066c4df8a0d0dae159c882878d15cd066e2c5819b14ea284c36b856d120e111c78b419b8b16479c4838dcb077a256c6dc800509fa4a4206dcae5008e0004571858b01b6066c6fe816d141e283471789e9197226fc1da83b30b66454424a40db81b62a2a0d8d2c7172d036e09c80db011a03f42f38047110218240cd81c7060e45443d88a73148e2a1c0d88ef9154d06c63f281b0860f2b9c0e3c9910271066e09c80db008e123456e40eb92c22b9a06dc08d008e38b456d8ae501fa04e418285e7008e0004571858b01b61b3c7aa856d0d0629c453589e9134e16cc31284470b1629ac4d3862514e227a42d98461204e247c2c58a6b134e18a4075862514e227a42d984611e621c2c2c58a6b134e189453889e90b6611844a18007022206e40cd40db8b16283c50689e9197226fc2d988833152189423f87af09ee4a52046ce95011a2b6c19380db038e2c2c6bd8e2b12f1071e06d8ae5008e000457185e701fa023457583070f1a071c8a2887281b70c9c572804700022b8c09c80fd1d2a02342c583550c3a2584c548ae114e229d44f489f51426036a193c047027248c430e8139008e4274572800115c603f4575878d15c20c1e5738cd31515036e96d85b50da2025402f816101b5023619380fd0272011c24682f91d2a0004571858b15ca16bc9a4808d060e10fc23485b50b66017c23f832d26460cc49ca802704ba0a243d494cf2a9621d435a446981fa27a45388554811b16bc023800102724d241938881091a0be42f38e950cda2b8c57289910f1a071c4308f7b087e02e43d2802908e611ec028800f006a0232193c139008e123417c85e71d2a00045718ae50b5e4d2440a88130072102c19389910f1a071c430843f0e5a339c23a8f5c864f011c40a88130072102c2d7800102724d2424682f91d2a2b8c5728307087e3de41c783271f1910fe1b4858b07324ec4443851514e229ac53a89e913ea269c50985b50b662b7431286291af646148c084611e990c9e5048e0b02be02acc1043078b5e011c000813926920be407e861d15d60d545438a5300be4fbc22e80fd110204e402383691d2a0c140008ae30b162b942da89e518f6)))) (q (q (ReplayFast.packedGroup 6 0x287c361875d1775078637f876b03820bbc0f4923912ea287c4ca8e270e3905be56f816515c6011c153835b15ba2bbc1bc8aeb06ba2a9c163835515820cd457280b115e2279c30e85e115ce07043b581e102de0da456581ff075a0ebc11184871b960c644aa897512f626fc50987091baa03b2111cadf008e2bbc1bc835d054e0d6c19a835502ca2bc44f385e115ce088c38180b115ba2b8c30e8aeb154e0b1c56081c103c205bc0ff83990ed6097c38f4223866a0d545608af106ba2a9c56f804715de0de4153835b02ca279c2f08ae7038205bc571858b15d61dac0588add0c3a0b1c0f081ff075a0ebc111831707322b2c915825f20b21c7c3808bba84bf2b8c5788adf008e0a9c4f38aef06f22bac5728a1d144a31bc4d38c851c9e1c246fa80e315c247845cb922884472b2c1778309245616e451193ca83ff2b045538adf008e2bbc1bc85e115ce07045658af10b162bac1538ae5086e0c6c17781ff1c9e47cc39b87812ace44cc1d241ff8ed607042c58a7f14fa28849bd9147137e41643da8bb882df2b7c02382a702ca279c1ae8aa706b60d54560833515de264c637816e83c32b745608adb19f65fe4842416595be011c1ae82a706aa0594560418d86ba2a9c1ad8add06aa2b0430a8877031a2bbc0f0800103fe23c422f8355000216741ae915d06022b6a0ffc00115e2238c57588b315ce088c0ff8ada83c30634577861506ba2a9c1ad8add06aa2b041838aeb11662b9c0f0826d08ea0f820f0c35d154e0d54560835b15ba0634577830715d622cc57382c707620cd44438a7112ee265c64889110022351c7dd8c8103662ba43b2821e831b185443b861b03c20a0c0c641e18cae097a0c6c35d0c2a21dc1bc90a915e22bac30d89e7056206343f287e715d21d4c10e87a6831b186c30a887706f20d54560835d154e42a45788ae713ce0ac45718aeb0ed6070419a81e1073222440c6897f14fe265c9bd90550635063630a887711220e641bc8aeb06ba2a9c3b58355158207048548af10c360d6c56e83351b6e4e3402f847f06364dec4cc89bb14fe243c8e1818d15b5078630a90a915e2186c4f38ae306aa2b041ad8add06ba2a9c1bc8ae715d61dac0e08ae5066a2274770901d03c229e42f2856315d2393c1ba86ff14fa2b6c70d825d05d6366c9134563913a407453c85628bcb18548548af10c36279c571835506b62b741ae8aa706f22b9c575876b058e2b842f28e4322ba159c4308adb236a2f4a158c88f06aa1854854835b06ba369442f859b14f21794158924885070d741aa91a884bf18542ce85cf00020d741aa833527ce36941cc92d305ee525cbfc82832132341c21b41658002097c578816515b517961bc8aeb11020a9c572887710fa42a446d835506ba2bc456e8ac1154e445c56d85e527d62b8a2f2cae115d22bac553876515e21f9c727900114fe1ebc1f08ae7038223e4a9843e19a560f821bac37915d618244a790a91582445c578416f95c62b94450837915d6393c4cc890f15ba26544dc91c315b61e0439b8203016205bc56f858b0bc2187457392392266079c6248ae082df2b8c57288a106f22bac7278203031a05bc573418d95ba0de457582c715c62b944508e4f04061dac91c821f03ce00440c687530fca0dd2183c37915de011c56f85e5154e1854571946b196221dc7568add066a0d544718af11582279c2d38a7114d6265c63789a7060e44040e08ae6860f0ec4696919f0636216c17786290c4a33840898549060d17963ca8f6c89d72b7454580c515ca05b40238adf15ce5824575915114ea284c2758d6320423a5436844eb818a2b94573804715be5824575915114ee244c53a8a1314e6291c5388a2d14421ec43088add151605b457486c50fd6212437f94d708fe135c5538fad0f322b049d283b12cca06ec1f585e50fca20544098f090072159c2b5813509d64f1425187448bcb2b7454580c515ca05b493b44d780020314572804715be5824575915114ee244c5398a4714e228843d88add110222cc77c904d09ae2b043f28da10ada3bea22fc04715be18445738881150e2a9c3328add08be582457588b322a22b045388ba306aa021c7c38a2115d252d4197445f9102011c56f866515ba18445438aa715ce2bc495b833506aa2b042d383b102ca07044598a7114d62b6c6968aeb1442265c4fa8a2d18de0bac3c9831b00be3f6c22f8ae90ff6269463b90e121a9117e5788ae51ed20bc442d81c1016215943b0918d28fa3ad423f8fed0ba2466c22f91d10bca2b82332cfcd21a251a471c464195d22e345c38f1d15d5185e5078a7114fe3b9c3678883110e435c28f95b08c03215c65c89bf1f36220a2f3d2bf1d9e1cfa2dbc7c50ffa4b222b4c38512a515565588001157d000e0018a0489bf220c443941d04ee4d4a26dc9ff14e23f720d8c1b1054d132e40a9012892b007c2b490910f6615b463386cf0dae0a5c340816d1e0112363c4849d0c16160c21f84f503ae006223ac175243911a6664808503a1113e042921c888f1e248d9443f8f12127430585831206496c766438391060e0a216cbd722123034895441186ae3e42206ca63142629646378b0c86fb1144422845486731d7c9fd92b922210c9e0b58e2e860f353c53589a711520fd469e83b11a0624bc4ab90810c52016c44f82f101d90b9e57881fd15ba) (ReplayFast.packedGroup 6 0x22c09a87371f9a53c453585a68177022c0358013119641b4401962306bd022e05d816f15be011c57788db222a05bc56f804715de02ec045933f1581022e570816f15be011c1538e9500262a2c57280bb15de554457188db01162bac0358aa7067a37244f589ef18f62fd44ce8a0d29da159c3c0818d15ce17846b488170abd0636037876b03824f2c5f9847f0b8505be05d808b00d61e045288d63069e110c21c88cf15823874c4b41659e462b8a05dc08b0176058e153804715be18340628af115d6004c03580190f02292c5288ae106be21bc64b8ae72192256408ecfa115c502ee04580a715de1e0441d80371022378c157838d1126338c8d795790f5a1e9c2588e77004610f45ed992c814f01ac0098019008e2b7c05387750aa5029e0238adf1102004c27588f11ac5022e035801306f21dec577804715be342c1528fcd06be32cc74a837900262b04577804715be342c572811d151501ae0098a8b011601ac57280a71d2a02ec575837909ca33145778ac1023b38c456e40bb80262a2c0358ae5014e2b8474a808b0f06207408e8aef198e02ec78a8ec11f5a18444618ac115e2058c7d58ae3028e00d40b284a309623d845e989f5129a29fc8f94165a2a608b43ab416395e22b7456d8cfb186d02ee0358ae500262a2c045811d15de331c56e80a715c23a5405d8ac10d3e014c4618dfb15b502ee56f808b023a2bbc6638add014e2b840358e9515ca004c05d411d903a04740238adf110201ac0098f151d820d6427588f0823b011c27f8ade814f022c053896515e1029e450806b15ca022c3c1801315160474575837909ca33145778ac115ba011c1d8816d15be17ec2cd80a70712279c717411d914201ac0458783103a431c56f804715de04746638adc823b2284035808b0f0620748638adf008e2bbc11b8013023a1b8c560411d80d6022c3c1881d218e2b7c0238aef046e2b9c0358ae501161e0c10180131516181425b9129172a17ac50786791bf901ae04582a7008e2b7c89d808b0f060a9c0238adf196a18349178ac1018a2bc40098a8b15ba4aa419a8d0b15d604745738ba914ee244c0b18a6b18de2b845a28cdd173e0a9c045804715be342c575860d245e2b043c18cb515ba04745738ba914d631bc0628af115c23374153808b0f06011c56f8cb515ba18349178ac10762004c5458d0b15d604745738ba914e2265caca913113aa03145788a6b15c24aa419a89a713ea28843d881651c8a01ac39082ef08fe120c709801f1cba2b8a0b2c2a701161e0c0238adf196a2b74306922f15820ec40098a8b1a162bac08e8ae7175229c44cb9595226203145788a6b18de2b840dd88fb0b2624cc17597f921c62b8c619894c823b022c153804715be183479f408b823a022c57282a7018a183498288811c723ebc85e81fd1581022e365808b02ca05bc08e859b0bf62bbc0098f150f323eb456082e7000213ac8b6849d04723d4a0b7c0131516059456e816d01162bbc365811d1d2a1b445068cb91f5a169a0b2c11d06b23c52045c6cb023a004c545837901163a540b288d7000255445788add27ca61520b2c11d02de3eb40b2416fa67a04720b2cac100262a2c08e808b15c21b2c74a837915d62ba456e93a502da1b445078a0b132e27d463785df0bba3b0430884a7094a230c5788e4f09d22b8c27f809922922b9c02f930e823b004c5458adf002a011c5718aef054e162c572811d15ba059456094cb0cfe42ec74a416595be00545718047054e047456e879915ca004c545816d15de0de46f6805311863164578411d95be011c57783590f324b5a009c18d1582059456e90d100260634560816515ba0474472946902de21c430a8c83146a38e20c6c11d02de21c40098615010e32bc5738ba315d21e4c97484ad15d60cbc57781b31091059608e816f10e2004c78a811d02de21c40098a35154e05bc573816515de22cc3c98aea82df004c30a818d10f9059608e8871154e2b9c0e0837915d60b1c4618af111b22b94a7180130c2a293c57487e722b21ebc0b28e4f17e22b8a0b2c6ff0fce1dac53f8a81144225dc5168a470e3e087c4fc883108fe004478d411d8026185483c90ed1aba21dc56e8aa715821e4c8908aeb15ce22cc57790030026185484d910d15d244845738d5d158243b4553907915ba047456d92a50f5e3aba08ec0130c2a357456090ed154e41e456e8877054e06c43bd8aeb0eea22cc57340138026047430e887a823b04745738adf008e2bbc1bc8aeb054e2b9446d88c315ba2bc40b28ae9002a1b143f386ff15c6279c2c58e4f259629fc53e8a81150a2a9c5108a2d13ae26fc5238913058e535c38f8d1b13f218a4312909110621ed4103853f08ce394c48f41658026293a08ec96100272b7c0238aef06ba05bc461801320e22b9a009cadf008e2bbc0b788c302ca0d6c56e837915d60d7455382c7054e0d54560833503821dac0098adb073629143d78c0280272b7c0238aef06f22bac1ae8aa70ed60d5456081c102de230c0b28ae30b160a9c1ad8add058e0cd457280b1221a2ba437f81e1023a1c7cc458a25144e287c5708c8512fa290c39385b9043e1f940388013105a424448c87b5178104763b581c1058e121424381e912ea26e410f8013122e246c47b8acb00d226644cd8bf50eba248c729816b075e04720f4c487090a)) (q (ReplayFast.packedGroup 6 0x5fe4560805f2eba0c5c4c28a7a818b16f42d08777093a34ac062814f237103162de8777043616846958127018a1f8c51a835f01a2033406086bb2439049e24e91d90b421ddc398821b1ac254ec93c805f1f7229e442f8d2b0f5e22bc03281550f9a48748d786f1010a049c2b083652ff25d6c2288c07158105563bb90dc80cb16f42df85a1093a47643bb873104363584a9d8fb91a561d2c1c6806509ea053e227801880cb053c0aa818900be1f944578a070f5e159c6d888370b0a1bc437b8395032e5fe4207925f2eb65d74ba59607157e0194554421b893a29e40e98730840f0d2c9d441ff839a1de4a7f406580ca2a920fec15b22c5078653c85cb0b9e1264c0641b994f25ffa0dac017048e318c0fa803905ee03620d8ca63142610348698d4a817f33d420680be82df2eb492e85c70e65058e17087fb0ae6284491140a785c2114c65293bd029e3082023c03107f90056309860b014e2ba45728a8b008e2a9c0008ae30b5e004c57685f915c23a5400a875b0f2e1e445758ae70dfe376c52d8a6114b2298c50f8a47145e353450992db25ee1a443468169092a025c252989913461ed40dc809a802b000446b8ae115ca2a2c571816314b2298c6a68a1325b6025c00a95e515ba05b46b7401595ca2b8452c8d4d25ee296c65c8e9515de00544418ae70f5e335a0b1c01315da396c6ed8ac117162b9a053c60b15ca2a2c0238aa700022b8c0098aed101a441c3c28ae10ea21d4c25184b103ea4bdc4ae8a631cb65e8c5604047808e2b9c05380ff8f8639ba05dcb9d10c9029e0008ae3008e2b9c575801315da1dbc1018613093a182c2fc8a8b200a2b945708e9510da296c5308a5914c632e44878d4d14261a4496d92f702d2025c05391d50e662ba40d9868d094a430410c821b057a0b0c05a90b8814f1ebc1c1404780262bb43b680472bca2b74309860b0bf22a2c03ecae500f33a54486406b918e138a023c04715d6004cc168aec808f17e40234053918a16da023c20300022b8c0098aed15c2235c309860b151640145728e9518ea296c52c89951a9a4b6c8168097002a33046a288c520062b745608a4d15b5005652d89bf19722b9457788830c4a1eec2368e9680270054308807915de011c0298af100fa2ba4573801500d62a9c009923115820704424960915d5004e0298af100f22bbc023807d15d201ac5538ae70ec2004c26b8a8a80f3014c578806b002a004c461861110f603fc271835e80a70054308807d15d201ac553804715ce029c577837915d60a9c57288a101762b8c7278a7f145a648c54289131506284c4f3801500262a2c03c8ee104d2058c56e81e1068641347f5805307ea402c1d78ac082c7029c57780ffa67a005203cc0a7054e2bbc450806b01fe01e478f924881ff01f40538aef06f22bac1538ae5114202ec5718e4f150a244c5408a4715d21f9c0358aa7008e2b9c3b0801315162b746fc8dd7209902ee03e8ae9014e2bbc1bc8aeb0fce011c573801500d62a9c009955115ba1844c7a84990dda2b041af915910fa1ebc0da40a7814e01f457480471102314c52040a7808e005403e8ae911022904573806b154e1d840098a8b15ca18443c98fcd10fa2b7423c835f108215940b6918915b6414c5708e950dfe1b447178a0f141a282c1da8a2d197231bc9f1929316e5011e00a807d00d6004c02380a700321e3451a8611093a1f8c71f84f106be166c2579692814f005403e801300d60064062878d0c221274b048e3f220a45ec297938c808f41dc00ac0a700d62b7c0238aef002a2b7446d9070802b029c56f8047054e2bbc1bc8aeb00fa0054571858b00d61e342f090a90c0a3a540b740a795be011c1538aef06f22bac03e801515c6162c0538e95017605bc56e40bb80fa2ba45738adf008e2bbc1bc8aeb054e2b94009801515c6029c5708cd515e21bfc2c58a671f662b044a28adb190a3662053cae70c0a01f457486ff00d62a9c56f804715de0de4575876500262a2c1538ae5002a2b8c2c580a7082e05b405d805318b22bc40b788c30cf21a0433e958f117237bc1f582b529c20d0c2f989bb094627a451685b30b6a1d142428063218102ee03580131f9e01f457486ff154e2b7c0238aef06f22bac3b28a8b002a2b8c2c58ac1128a070475840a795be011c577807d002a0a9c5728ae30b162ba4035801315ba01e4716894515e227948ae80fe81175f7c67d407d811601f403580130f02383c1af80a706f20a9457740a78026022c035878100fa383c1af81632085022e03e80130f02583c6c7407d80fa0a9c0238adf1a1634440b1407d80d602ec40e807d0116029c57788c327b505be5718ae500d62a9c0098a8b299637f45608a0d142e014c4df891315b618a41a1836b2099022e03e808b080e233c980407d817605bc57781b1103a3a54570806b303207f420b955115c60ba4578806b0026457403e894483fb2b7c572801315162b740f0805324662b020f0cadd15e201ac553801303c22a2a0d8c16f15de2bc405d8e9515ca01ac5538013151606c4029933f15ba078667d96db1fcd06c6577806b002606365288db31ac505be57880bb103a01ac02380a715be1e045288d63069e110c21c8e1d117902ee74a808b00d62bac1bc8aef054a011c56f80bb22ba2b6c31a8ae311ae2bac1bc8aef054a02ec578804715be) (q (ReplayFast.packedGroup 6 0x18a465c8601110e0db44e0427985ce234c08287fd1c7a43e4b11842e831f0a7c3fb4105831e2b7413c8aef0a5e0144468810519862ba4573875f1afa1a94607427991a209fa082c6a5020a1ff4468818f2cfe2ba4118c0011d4205743578d0d055a52b46d68477249504160098aed00a204148e28c1515b61ff4468818f238a305413f93970e6e160c5778add1b4232fc26a81a10f2e005c30c93c88343004c8878aec831f23443fe912e80a31ff402888d1225e014446887fd0f861e9428c80012d4a15ec99d818f1c4600e42059816831f004c02888d10ffa1f0c28c96a50af61e94000858108f6144c9cb84f70d4a22fc73886790dba095c0d084370eb61e2c57688a11b4e00045718b8310d6513452d40518aa6063c02880b106b6146413187fd0f86518c29782790f4a13dc0008ae3103a08c4205837f070e2e1401c850d2fbe161c53c886914b626fc3128273008240c2118c4470ffa1f0c3d280012676156cb23418f8a321ff43e194630f4a0884000840311a644746558a010c62446a028c7c31cde1ff43e187a50aa60d6c28c94630442098c000866d0abe2304205837f070e00e40c788610a1a141402881330461157e00088a104f2369c29787fd0f861e9427b8ae30cf2156c312933b13fe62c48d945538ffa1f0c3d280010a321e240d0c7c30e5e06848d9438b8d92566c4bc903484f31ff43e187a50a3209e43e187fd2592231417387a50a3200042a988c11c46157c205946307160dfc1c38039031e2e5ca49850d0ab214142fa866d046255ac099455f8ffa154c4608e230f861464995855d8f121cba2a9c7c30ffa1e9400086bd2676111a26fc4df2d4509e63c4800105ce09e4292855108e6144a13cc607109e0a8c13c82e3002e13cc27a84b3267514fe009800115c62ce42c8899f0c4914be0098aec8a331f0cb9344ff9c925da442744eb80022b8c3848b2a89d301bcb0e44e58f4e08843d244d7868e2a8a256c5b30b6a01b491544a780260de4ae44483ad0614cc1bc947b2d164ec4ac144798c2638fa23acf1308b111b69ae8f29095e2fe4621432386463a12234c5eb17f217c221dc8471d7101fe21d807e88bf098c981843d1b59113e2308518888708747658392841309741c7839317a65f8c5de8477041110de3d28b990a0e3f1401444258b963f1c29b8fb688472f1c95743fd9ede00a21f0c9fb1a05078677081e0877706cc49443af867649621d6c5d324ba127c39589dc874b1b3c2ee853f1be108de90982f1046d0e36a1c888284d70fc49ad842312ae2f0413590408713215c3899308870712cc01c4379810e5d221bad71309110d7e801888d06bd0dae44e835f8c7e1e9a1aecc170f490d6e3fe88c50f8a377c5eb83cf182e3fe21acc2f111fd0d560fd94ac869f23249b58d1526dd0d0e1e28f92867b0f144648403263622ec5f79310865f1d0c3a4870509510ca64648dfe8637232462e4319853a352a186c3b70f723952183c7e91a1109462b68250823309dc4d489df0776007408c920886030ea49a942e9877e0be4198832d0696077a173c8d325810af61ea8f92856b2e5c132926c856319ac5e642af8f9640740e989dd093e24a2153d93f16f50a9612e8ede853711fc984428382424af2136ce7300e21c6494b425fa656433a123d3b1093e1ccc0e983291c3108e6198832d05f6076453c987883c329e483481e0837329e483481b8846f16544e04231b2321572116c2e122bd088e2c1878910950886131825d253e00e4282850d2281087e4708c8b2206114c0c291f684371eec5e0420f869631f20e8ca79199606e20d4ccf123d1065e37f87f116f50286050818d8c263f8c67c41898c1e061c00b8785219a3ce4140802882ab0c346f5414f8f2235aa089c39b05da26ec4dc899713420c541b997570536050c01f8113125904de1cd82ed067629fc53e8a85132e33d44d089131b9e0c5443383732eae109c95d8425041e045c1488137007e33ca093c86914b2337c5f08bc281af0d5c03b80d681a30bfccc740c5aff22bb456f8ac115162b74ba98ada811743d425b8b970be901ee5958b29047a2c22032c777101a051cb408751081607d46b2404f8eee34ac24e87af0e620194b3a969700f647043e5921d01a25fec5d0804f07d6049c40697df1aca0882027c0d10eee34ac03d921d018a1f0c3e5849d00ca553c30896972cea1cc43d7804f11d6022a068c7771a561f0c032849d2e1a1e74068408ba3825fec5d0812b024e053c045404f8eee34ac3e180652a9e1844027807b2382203421e891d01a25f7c7fa40d180f61ddc24e8731096203441128754829f11541188456824f196459f888b15dd0316096938b174101ee3bb80c5192e01ea068c0652d2e12743bb8d2b03c65c342a899d0818b1ddc24e8731216a06a403dc86100cb12748ec87770e6234ac2d0821b0b3a3584503953b0fca019406281d10baa240c29b8673101a01ea062c5a1093a47643bb873104363584a9d87570c2222bc30587e5094643742cd858723a22bc44528a7f13ea33d42ee8869167101ee42f87af12064e2c09291d122ba0e545838e3b160901962d0849d23b21ddc398821b1ac254ec69585bd00ca12746998837010a3b32032c5bd0b4212743bb87310436281c42f81b31a56031423487df031a0064807917b115e01941cb920500f6) (ReplayFast.packedGroup 6 0x2bbc0888b2520622c8458e873b03562c8a088c111169a2cc45a7875f1bb61bfc65e941f21d2296c5308a5907420ed41d98485090e26fc5178d4d1b9631444aa8db909fa050a088c11120ba19ec33e8b350ebe376c65e8e7314b6298c1da83b3090e0104509920b1d15044611e8e050082283452d86d10d9e21a4210888714e229ac08889e9134e24e4b5186251b725c4c2308d0e8457004c4508da700022b8c40e8b5316e22d745b28b39133e2ca41aa83270f2e063cb5184850456283c50689f5197226fc346921f123e14fa115c0130d9e37f42b38a9f0082005c4f98dc109dd063e4f28c7b13d235345068a710d1a1b3c90f920a818f004c4508da700022b8c1158b5316e22d745b28b39133e063c5948abb06aa1bfc1938761066e21046e58923085225546dc893d15b6518c01d80c713ca31ec61a8d4d141a31441bf40c780262ca44cf8b53018e5a8c03984851bfa46fc016422b80022b8c45095b510ca296c5308a5914c6287c63d89bf121e28bc6a68a1304562d545af8b3b04e62d9c59584eb157a375497b868d20a246148b58345094a4c62115d5b510ca296c5318a13197231ec13f822b169e2cd4592867b064909fe26f8b22845756d465e83b3076a219452d8cb912f2220c4df8da70f761bfc6e590e912aa413c0a1c6250c5a050ca8240438ffa0414173815d0086167cc628001002a10920c7c0130f4a143427b800d00022b8c5b88b5d16ca2ce429f842f0dfe16444ff896709ca30544998a7505d64a12021c013042a03c40ae82e7020a09e402887fd00022b8c1158043031e2bb40008ae32b6a0aac52d8a63143e26fc21d8a1306d2518c01d827f16aa2d7c59d82732fd61b4437f85910c4a18a438f816b089d09fe52d8cb9082e220c4438d4f2e722b245668e930559063e021800115c6014408282e704f203c410a822b02ba1ff4450881d04fe063c009841716a62dc44cf98c91e222a7a155c8691bb60cec567427f800205743fe80170c261e943cb827f0a4e3fa213fc5132a96321a021c051020a0b9c13c80f1042a05743fe881d008602840008ae30ffa0414173805104f2057410a80f10456207429788a1031f063c5aa82730b99063e13f8b4d16622a5c3af86ff1bb616441a38cbd14b6298452c8e7d1c6e0ed41d989bf145e353457d87bb1b963144348946312aa36e451d803b01da063c8d1427f84fe2ccc549875f1bb605b47028cbd14c61f0433e83b50766284c90586d684ff164433d8e0515321bfc0d5cddb06aa296c74b890a8087004c0008ae3045616bc0218b5316e22d7459c899f1576004c2c886ff055600ec0d5946313e609fc58142ab8b220d5442083271b96255415584a525ee27cc4fa8cb9137e283c4bc8629258603b2155c923138e4c5424482ab231a4f7c3464327876a0c9a1aac7bb12164774506919085574c54491920b138e1b3c24484e1141d06ae80f8591008a45ac49b89670c51063e252818f1201010eada886514b6287c5318a1314b235345308a2f121e26fc0008ae3045606ac5aa8b5f167609cc55e86d10dfe164497b8c5125b64b0c367834502d6189431484a50086145c98c41ab802656d49ae841700022b8c65e8399055606aca31974d23f106ae20b95b510ca296c65c959b071606aa155d35d094e64a43d3422b80262d3c5b28b6716b22cd42c8867b047a38145688a9b01422adcada8345285e38dc65e8a5b14b21ef43dd83b5137e35346e58e970c5245ac923421586aa0aac3fe815d0456518c5cb85e70a5e03c41738051042a0d74c6284b8842b0be46028c1500722304956867901c608542758b5f13fe33d41b6435d84561ff40ae9463172e5f7a1aac22b0ffa0574155810505ce3014a3185f901ee06e420480388557004c29782e704f2105cbf98aef191a32e4232422b886e01441738279082e03c4297822b06da296c65c8da1110d08ae5af8afd07be25e2114c4b30c0e17aa10ac00115c6404c1ad8263255a0e643d480e3110e13dc753862a835756d47028385154239f4546415180262dc45828b5f211e2af2078c15d0ffa00040d59463260603c4602965306ba1dfc1aa40f1802605740d593030ffa518c0788279082e0b9c082800121c236243be8ff317d612c460a933b2a962f4c7b188c10ae6085429284ff259e0544115822917923fa439c861e8357057407887fd0f4e00046c4904b055606ac013954b217e40aa21dc995082e61645828b5f157a293456b442f80262dc4581853f1d4e25e20aec279082e041400087c902ba10bc21d883f087a26948258c1e885f004c3d782e700a210bc57643df94e233d41c3415d8f5e01443fe80010a5e057460285e7107e10dc1ae83de886f0b9c577415d8a5e1ebc173805102ba10be57783df973a0e1e573836d9bb62ba20aec1050f5e0b9c3fe800115c6360c0ae875109460db460a88c10cf20e1c7af8ae0870f63844f9436d8ffa43820aec7fd0efe20fc45c9243117605742ad8c250dd50d7622f8d7300710d6e80988b51ea109e600982e704f22bb2173c7fd118a1f146ef82e706ba322a173c8c5227e0b9c1ad87fd026260cc1ef42e78f8a23143fe889706ba484213cc27915b90a7e241968484f30a7c02882e704f200045718ae906da2b9a1bfd20b0d9d0db637f8ddb14b632e45778ae111060ab63dd8e96853f0414572427f937e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1e2da85bb0b1611fc72c84ed214e2bc209ec86514c6284c52c8c6f14c228bc52d8c7b2ee60cd40b0813d01c2017c2da858d0b16396457890d303da27e2360c6d102c2038402f85b50b1638d474746358a5e5dcc56f8365066a162431a875b10ca296c52c8a6318f6353450985b521e61b4402f809502c23d0a31ac52f2ee60d941b383350c6a155c170923d0af215fca6c80bd19160694c218d868c6b1b0423f852f2ee62b7c1b28367066a1b1c575801709de128c7128bf313ea257402f8a0f14c61b444328b8d02c210ec5748f43096a3bc40ff81e30c691b1e46f82e126c21f6c67e8c8b08211b06297977315be0d941b38335283e37d4744875b13ca31ec2518d4d141a43cc36886cf012a05842b380171e8613bc36088df05c2306c9b046c18a5e5dcc1b2801706ce0cd4575843b0ec61b040ff8ae88d8703ec308455795be159c57586c3141e33d45c688650ed22b9c2ab8ae88d8753b472c931f15e1155e2b383652ee6005c1b3833503fe1b0c36085568d87175c36580951d2a245487946c1802e124406b84308aaf1e4400b8ef10d962ff4ce880350aae362a35ec591268634f477293a122ae311a35dc5a3019641ea19fc305067e0aaa23cc791009e005c23c45a18f22168400a954e89ab1e4426a465d8b6e197235bc6090c191ad600684bd172e11f2359c5a70b7a00a2353c17f184108b6474822c8d4b23a42e3817f22251a8e2bd85c30df11a862db8d368d3f5d9c01c46818b06399233ec78b11d20b840bf8d27223d19d601f85b88ce719e4306466f8c4a46fc368466d865a0cc40ec82e68ccb124406980d78302035a32ec59d0811196e3bc880703ee0b5c3aa884f09861cb232cd5d3112e17845eb4657892e1cb232ac7791efd19362f8864c8ca7166c2fc849d22ca57d47e28a571a02009c30f46518eee233427c84b725b1193e33f86168c9b1784014464b9ed233ac5cf459f8b9a167c01c4649912e22542f08c8a8c8f055c084464588125fd4308448d8c2633da0aecb3b02ba023c5954231901a231cb368231260107ee10e81fb0f4e1eb400687d10ab6144a1bac0cf138a0dd4ad388210d9d0a4eae2848c80cf2e445318a1314c228bc3af961d1ce612146ea84a903da27444e58067121225ac14941ed895227344e888fb03da2422246c2ff0bf2525c5eb81e10fa60daa21fc43f02ea34cc737443f891a10fc3ec8c18856b2e5c15a8c151e65190e3c887348c831cb43998791140d12ee25d894b03c518fe75180388c735dcc66c83648c6b543c01c463386ca235420282d50c5518c617597f9078a4802063c869018d18ae19a924f2ee50a265c0852e82f3219452d8c7b0a8249ac0bc8934839320b428f8830836b3f5c25a80170b0646d416e81b50512072442782f701b230821a9c1830b7a1bd2167c67b06a50b2616482ce840b006c10245938ec2164a0a1c85b0285029e3bf80a68ac71d9470040b38d0a02ca236c5f908d9150e33085628a2f008c2a144e5a8c613921d6cbad075912ee40b84ba8143145c050448991921222310c0232e45187e31086728c3b188433a461b8c4219ba085c621021500263108008820f188408345ad8c4216b2289c6210a25042631081088c2b188436046118c922b8a306c64515c51826be78ae28c0b430c57146018c662b8a285c50b15c517ee32a8ae28beb196457145f18cba2b8a2f3c63915c503d607a8ae281f703ec571410182022b8a2f2c65715c5178632d8ae28b9b1adc57145c78d4e2b8a2e1c6a315c516fe3508ae28b7b194c57145b78ca22b8a2d3c64f15c5168e3268ae28a1f143c571459f8d662b8a288c51115c514262848ae28b3b2f7c57145958b462b8a2c9c0051a39029e1a580a687031e141c0458583425bea236cf8708d9058e3cb81628acb42bc85b4563911a422a2b0c59f20510cee19d8b6a8a870a2c74f40f18a8603c22afcde502b9154ec7e852e8a7f182c8f6452b8f1625221d6ca57075914663af9110897700dc25d45178c321b9a113c22727d910c63c88430817b1e1405e44ff804e424a114c6bd045113ae30990cc89c31df471044df85f214aa26ac59b2ce912e62cd8c12894f2014726448987aa5032241d38b1a6105d6309817488f723249fe4465900a438222fc7913399113e1a58ccc83c71ddc0f144478c1e3efa168c02705a110f62cd8da88443099411042ff8cd23182158c2ff056102be057810481731f3c05c443b947a14ba21bc00115e10146cd38050885f56cc0ae442996fe03c2212cb89018d0aae80b82aa8843124464944098c862b8a1efc64715c50e2e3258ae2870b39bc24e86130b423f14699437f8ec61d0a07ccb6d01f2057211cc6412825004e009823880f7004c03d40c5802603121b3c0132fe50d9600988ae86c3004c1b04363802647e21aec01316f10d560098a6882e7004c0b9433780265722192c0132d9d0b9e0098366855b004c47642ab80262aea13fc013162d09e600988f284e7004c30f422b80260d8a10ac01306c906ae00988ea831f004c477415d80262dc2088c01311e904160098b3881e3004c59440c780262b52028c01316c9010e009879a8003004c40e88a100022b8c3fe8051020a0b9c13c815d01e208540218da7018e04445a98b7116ba2d9459c899f165208ac193835508fe063c6fa41119142369c0008ae3103a) (ReplayFast.packedGroup 6 0x7fc02780291d46034c2ab81ab0702115201ac52f2ee6002c1b28eeb1d2a2b840328aeb06ce2b9c7408a591a9a00d42518a950bc6184c02e40358a5e5dcc1b28eeb0f0a01940058017066a02f430993d1006a454a05ec0030a5e5dcc00583651dd601945758ae515e22b9c7408a591a9a10ec5708785002e0cd456f98190aae035c896407f8a5e0194575977300162b940018af106ca005c1b3833509d62b7c03f8ae708763a0452c8d4d017a1e147758ae130322a542ab912d0946035e277809508fe5fa47a140bd800614bcbb9800b15ca0d9c1b284eb00ca2bac5788ae71d0229646378a61145e10ec00b833515d238e472787e713f217c425180bd1d2a38ca05ec6070b2a03847a3861107c6533c276407f8a5e5dcc1b3836500ca2bac0018af1002e0cd43c88cff017a01fc574852d0ec61f9c5c682b914c2291c418856701ae2b843038fa509e602941c140d78a5e5dcc0058ae506ce0d942758adf00ca2bac560800315e21f9c3b18f372afa2bbc2f8910880ff14bcbb9836706ca13ac032800b15ca005c19a8eeb03fe2b842ab81e300ee035c03f950f0072596c06ac50f0f4902f6297977300160d940328aeb00062bc400b83350f5e02f415c815515d207fc06a41558ec61f9c9c78b8c81ab14bcbb9800b15ca0d9c1b284eb00ca005c7758ae11d2a60642ab81e300ee035c03f80952d6e177c09989f30be2638205ec33506ce116c3e581aa80cb14bcbb9800b06ca005c5608367066a0b843cb923d049a069406a80651a661cac0c0815506fa1044c218843250e02f20aac52f2ee6002c1b280d5070a2b0419a836700ca1f543d798df14e227d4699818115be04b47c28f430c0e0254b818ae11d2a177a032c45f00ca1e5c91e801705c209340d28ae5223a213c46f85670af215fc57780bd0052610c0c08451025a0f0c7c28adb0c0e3a548e740d586ce0d94297977300ca0cd43cb923d002e0b8412681a51e8a5d943d34065a47a1e5c17082b30a5a201405e40038a5e5dcc1b2801706ce0cd400182e10f2e48f446980d51b2609349e08f591a1a06949de85230faa5d92001c52f2ee639640aa8aef06ce01940c0817b15d60d9400b8ac1066a3a0c573845f0f221684218802915be1454001876315d2056e778863e8007162c741830d19762194739802114b6000c4e48c7b137e452c24585b5000a0ef20aac3670a5e5dcc032816115d6002c572836502aa2b9c21d815b2bca2b7a0adce590a5e0d9c4328a6314261b446b78679027a0d3c57441558302117c3c880d280cb14bc72c836506ce01fc02f806502aa2b7c2c585b518f6296c432875b0876117c18d812f01a5055603295e506cd019672c852f001601fc5758365002e2bbc03285a13255019672c8aef00be14bc5758ac106ca2b7c7a3858b0b6a3a0c63d89e915ce296c5388791171a39444438ae915b60e6403284bb316501fe0058ae515820d9419a8f851e86184c303809515be2b8474a92db0c6a27cc5778c7b19720552005c365002e14bc1b38335030e1864187800b01c201fc2be821f02b62bc446a862b08aa0b6c09695d907cd056e297800b0aee0c3c03f8365002e0d9c30c8d91030e0cd4450815b03123bac0528ae900720b5412141899142056c297830f06ca0d9c19a807f001615f410f8619002e061c0708d91031207f471c8791084209240e6982083fb1e143ab418986ca005c30c833506ce061c9e88ae10a5e0c3c575800b0afa364404a80e10946133414082490052021456f885d08761d8c0e68ae909624a320adc36506ce0cd4297830f00fe002c2be821f0aee005c30c8d91030e056c01c80a5031207f4260820083130d9400b83670c323644297800b0aee0cd40c3830f00fe15f410f815b00720294070805f03121e140fa84f1251a11fc247849115be606421d930883130d9400b83670c323644297800b0aee0cd40c3830f00fe15f410f815b0072029457580e100be2ba41008e390ec647046498adf30320a6a0adc017006607dc0f993d11c72056ca08400baee60c3c03f8365002e0d9c30c8d91030e0cd42f48af10312002c01982d503ee07cc9e8845915d250444708a4102b712bc210400b802e18646c881870016056c6b693d08017186400b818701c2002c83a86fb025e23840fe82011c724704a2f41fd8c32061c00b8eeb03ea12c494693d08313186400b818701c236442b68ae90f0a3bac778828109e613d49e884a9259e07f40c4812f0a66187435945e9aee60d9c31986af2a5115b630c8017030e038412182db095229043c8895f09e6092427a8029039a11c403b44a991c23b7c37e4243849611643c888e1148101fe30c833506ca005c1b3818701c236440ac93d11dd62ba42548243188213cc276800b15e21e443548d6d1482343416a88e12d6201fa121c36506ce0cd42be85770072547416a8af11a1a01fe12582430f221bc452088e100fd002e30c801720ea13cc276812f0b921e440058d9e89530d9400b8619066a0d9c0c38d9102b24f447758ae9095e12cc2f4941100723434a8e82d52cd62bc412581cd099a290447086fa861f5dcc1b283670c7264547eb8e47247904f637f977315c2181c1b2801715820cd44328a5b14c2298c50f8c7b145e284c3ae8be70d8204f436b85670a8215b43638071061e486c01093f51042274424284a91a3d)) (q (ReplayFast.packedGroup 6 0x32c2848645019619a42e984450a6a4cca008c52f0142138c00880870c263e1c1d6833106f2020472c8d4527f2041c7708669012622340e785d1091e025411484b90a26610204ac3611cb221b452d8a59137e35345728ae125b60254bce80e31a75041e0088087075a3e1c1bc80811a8a0d8419881b30c2614bc050889d0baa1ebc23f856d15cd02060088f8706f2021c1d683313252184c271852f0142155c04086610bca3b8433586690126223413c81cf0ba2041c24790492b6a116ca08979d0c8e04242f9814b035902060088f87010e0cc40d98379075a184c271852f01425a14cbf889d1e9617540dc964b01961ebc3e2847f034a09e41b0856d03062c445b08b5b156a04cc2b190012d6e2d643f2844709921d62008c4bb14ae024c770801106c64d74236848f0a1613ba008c4bb09c6223480e86610cd6064452b86691dc2179429780a100be1714ba680811a8a483c26684f10216004417ec46d2925004636280ab10da298c4a882fd0f4a11dc7ec80110b0913c617c803d178e3e52266c80d096246d4abc87590f0a0872040c4bb09c6223480e974d0b8a172402f8a570bca198429780a104f213bc62d8081095e33ec26685a10aee0044bb184f0899b2d342668b608b432bc43af8b13169e3b7454d457799f6219c52c8a6318de25445728ca916364f0c55144bf8a261eb225dc4bb097e00540dc44bb9e96022444e87c509c609e430584bb1f4515b663487228ab73224276455787d63cbc67d452da686229433f8b308977217c53c84bb2bb5149e2c884ed0d1e0faca0d86288a47148c13c88988a4733f444e451590b618b2285c0150ba1116e436822794b231bc2768af0820f0be4b05825d09fe089c61381070a26116a277c6610bca1854770866b09c609e4277819114ae0204055840f0216057a277d5b91ff255e4286980e86c70cc40e7833103aa0d8a05bc50b016d13b665492dd166113366448ca888b3021c22c44c183a200a225fc00d26ba3d2c044833109770cb40e582e689533f6cc46833081031f1480e84e311223b8417c96d5066e02041b142afa02658cca7088c082df1f2c1d682af07964844901816f03a1116eadc95a488b312645d240a1834209fcb4580a084ff0a245c1827e88ab0524a1144518196111480786110c1a149cb3744458196173c2e986df0a4e1022218c67f1d0d0dbe42d836f0c51108601380251e962ebc1e281568823123cb8643e78bca22740658f4b0fa203ec361855b0a224674635428b912a226414584091dde18321f1c50f0811047e2bd800d17a63fec6128265023e0f0c2ad91cb0df10f660068ffb184a009428943858f1637621c1c777096e559a1c0c5a70d6630b416f87c90dde116a1bed35d2bf25d321a0c85f2bf229e2187c5090f550c360ec8bb51cc10b562728baa85930efc06a9303233a00e40808ce6853703ec0f18ffb0c11078e28887a481b71e5c22f83850052060406d417b82f6078a140c50924c1079693681cc82af0354284955b0c2210240ab81e4839b0974bf1919d0bce630a068c1cd03ea0342126d849276a00e42ce85c7081102fe2878621276a02fa124d30328c61e9428785110a12467401c95d91ec5090e3f78d3881ab203c06a420184021e92070c1870c32038210fc7a507d20806284802883ff22946fb86ce83fb1aa425f8f970bd607d45cb4077830217c403b41898b16176a03bc0fb23c204cc2ce80770a221842070c0171f0a3e940ff98210962108206dc607002e06240f180e10072036c0968cfe83c702940c4c6071f49058600b8791290d056e16d828b2fc1055688484090a12322a09ec02901bf03ec30640bf8d66167405ec50f016f170c2044065a2e60214268405d8d161a24451883130e633a477f82c8806b2964637867f017d002e2848408800714bcbb9836506ce0cd400b805d017a2ba43c28003006a111469a40038a5e5dcc0058365017a2ba47758e9515c21e1402e839900ca2bac572800315e22b041a08367082e1c2c22f804f15be035c577881f19c238bc05b901b0fde1fb464e40d787b2034a05ec05d0a5e0194575977300162b940018af106ce1d8c3f380bd15ce2e3479b8a5918de4914bb98365002e0d9c19a860701be035c0968bca81bf02940bd99ad01be17340af40bd8e6e2b94297870b0dfe38e464583c52ff201fc56f82ff017901fe3f38763171a31b48748e3514c216342c4858f0a961a2c51781ec80bb0194001852f2ee60d9403f8eeb15d60d9c02e817b03022ba457887e701ae38e402c83670a5e5dcc02e818100162b940018af100fe0d947758ae900ca2bac0bd87e701ae2b9c3b185d7027a2b7a06bc7632ee6181c1b2801706ce0cd43c88431192652a4251803905aa092c8d58b8c80ff0d9c297977300ba06040bd8365002e0cd403f845f0f2210c4014815b01ad01fe297977300163a5402e816100ca2bac5728ae71c063a0202ec52f00ca2bacbb9800b00062bc402e8ae9017a0194001805d02aa38e403f852f2ee60d9400b8367066a181c7d280e10312036ea2f80da831314bc032977300b20d9a0aac05d00fe14bcbb98365002e0d9c19a8791086233fc06b86071f4a52a4b4340d78a5e0194575800315e22ba4bb9800b017b3a5471a405d80fe0194001852f2ee6002c5728365002e0d9c19a87851dd62b8401a845f0862) (ReplayFast.packedGroup 6 0x1361778358808b01ac0128279127500962978ae715ba013400897f9004a01ac1b38045158239642d780010d8a219c52d899513420ebc572993d138216642cb8074804b2b9c56e82370022013402280251cb2165c2cc97f900020d9c56085af15d61da45c88a5b132a26841d7807595b60e6c6e781990376420447b898312720a643118e0500e90096008804d008a4f3cbfc806b06ce2b044348a591a9a2b940128add00020214575402580224f3c4068e5914f2571497b84a30b4a52b46e68ffd043a07ecabc8f3b004a59fc2894085813600ec042409b90c2203472c81af28de55e43d6802501271564289408590d2296c4e087011d321da44ca83af14c6284c5308a47134239642d79247120a24e44c38adb07362efc14c831520fa125403a404d8a5e2b9c022806b009a5714008836710d229646a68e59010a4bdc57240858022013453c806b008a161cae2836710d2296c4df80c72b961b145608e5915d62b744348a651226298c5098a591a9a29845178a4714b6265450f82b1032616bc19d8ae50cf64b6c57486ff0d1a0214252909101361ebc049889d292a0e646c240c784ca39644069579184a0f3c27b91e101c62b9433d8626809b011402685d705fe17e407b8bd7182a400c1499497116202865e385eb095e3d8a026c52f009a2b82049c7af0ee102164348a591a9a17742528a651226298c5098a5b143e0dd422a81671a7d01365738045009a00441b3886914b6021472c8591137e024cc9e89c08127396417581e1002a173c0b780a0809b01ac008836710d229646a680451cb2164404285dd0946360c72c804d101a52b46e681fa810b01ac0228e5910c62b92026c8611e762f4c208850d182901165788045002201ac026852f23a20d9c0d6404d8a5e0114008806b06ce02140268093018e03d45888af322ba3f9c53f8cf510ce396c3af821081eb00440358045010a013404980c706ce16bc07a8a7f14fa2a144cb8cf51342244c43389f105ee0bb41f8839b1b9e5d5ccac831506e60a4403a8e4112710bde57e8a8d18ea1d7c5548eeb15fd03d6008806b008a021402680931fcd031e1b38c8917f5024e1b386790cfe395ccab8b0f169a2bec5668093169e1d7c37f886714b626844e086232ead013602680850bf217942e7801100d60d9c02280f514fe265c67a8867018e2b145888af31cb61d7c8ae8211951e3bac58940c780220d9c433805f0bca4594247804513e2031c7338afd151a31d43af82f7155243d457f410ba4aa2b4207ac6791fcd013604285e522ca123c2fc85cf008a0bfc008806b0c1a038cba0804d16ee03d412d85232ff233ecabc83990fca2b6c7718ef6810b00440358367008a21a452d8a5918de3534042810b09da14b4bf78093054208445798b0b05da0fe497b859122ae270449786ff0537273c8e442118542228c4df91bb1b862bdc97b85911d3208a410886bc810b0044035836710d2296c0228a5918de26842f280851fcd089e2888410810b19e481986c9310218341f8995a808b2bc4042806b23a2004429780cb14f2064c2c383672b8a21a452d8a59137e31bc6a68cdf1a7a22947728f61203e2e7c497822911f6273c02284ab0e7a2702042caf1010a14ba0f0d0031dc22244314825d01c60e52042c01106ce32240f082370cfe089c2fc806b002222943f2835f010a041a11bc06b15c9089e11381e08453119c312422780d600441b3886914b231bc276852d0542353452d8ac115ce2b842c88f6108aa3a6466f8031147e400c13c881d0fea084637f823683c301ac0f040858c2612342e78bd7010a148a0f0c5e5200609e43e2889d02962f5a0d6cc891fcd064633f8ae482eb4ce42f5409381262c3a0a5c5090c2204b614d81012b71042e564868f17f501e603c92dd18e62cd207ecad9211a2b22035cdc70a5e1984035931d0f5e00449fc800304622ebc3e58bd90d8a04b4bfc886714b62ba457386ff29ca11fc2e98587138101ae330806b0c1e03f446e85830dfa060c27d40fd8a5e2bc4035860f0022000c33080fd029605d4bfc8cfb0216183c330801120ca12342e5805f010a00a42478f4b050e0bdc1cc8ec903321d6c362909506c105d6008800302de032c53c95c50d1e32248f9416fa00612346d295d48297004456040fd8c1e00440018f9f009e12740ba8cc901f9042e06595852b8904263f28c891ef901ae330860b00d623742c18db50dfa04a4108406b8a5e182c008866100d6226c8c1805f0142042c53f810915e1042e67a843b2e310426bfc80031efa3f9c33c8e570d8a44f487f819907362b6a07ec35d20b62b02035caf10022504c52c806b18de182c33080fd020f02842e7964b14f21a3c8f940a1a01e028409683cd29120782050cf4b23c2008c0f0406b98de182c33080110196172c7d1848f201e1844306850f0cf2171c01c984500d62f4c4db4095a4da144a035c0cb0cc22f5c2288c17240e475c308401180224844334845900d5024e5ab83f115f502065b783f1160101e65b792dd166d01ae00892110cd205bc29780811a8a01ac17f8add15ca2b9c5458aeb0ed201e2035c06b0103004490883cb0a5e0284271808104f20bfc656850919f6089c434408180220f2c67d92110cd205bc1ee83db0a5e02846e380810a7e571457892dd14fe2b9c67a8b9115d5020690886690796))) (q (q (ReplayFast.packedGroup 6 0x2bc46448025081e33ec00e87cb1efa3f9c3f286790f4a1e9c04080790eee44ac7bd8473265600dc28940818f961e9c3d285b701361424287827d242200a410886410252048cc0a81a702be44ac35f84d909ba0d4a012c02515e101ae3e58f950f4e3b7c32080c922110096028801d01ea00941588b14804b007407a801115be2bac0128ae080a300743e582a50eee2ff4895849b09222f5c2168bd3140e1c92012c58b10d21a3c71a8a5b14b2023c4df8c6f282a2d245a280c2803b14bc56e801d068a0094573833515d606b42eb86cb00222bc400181a105122b7c0288eeb175e2ba403587e70dfe162c0408f7d15b629fc53e8a81144228b449989bf148e27e468d8205022e039434a80e90e11045e34985450c49039617a82f3278a07b415f84670392039428a408185f20f2c69b80810655007600e8adc818f16542df85ea803b2bc400e802500222bac0d6886714b231bc67d8fe71efa19e45738c73035a219c52c8c6f15d233ac8fa85951b86090c56f811715b500765788025018e06b457586cb03762b9c008886714b231bc52d8a1f168a2fa46e1892b13be24bc4b78a61145e291cc6e8ae915be1bfc68d858b02ce00744e041bb95ce00940f58aeb035a00444338a5918de031c5a28dc314b62b0418a8ade835b17fc3ad86c506c212dc0fe8b9522f905e62159437084d059e4958167003e06ea040c1d51dbd009657880250a5d01460d099a905110096028808102f25fbc8d388a6803b07bc00e802482f305e47be408195ce2b7402880810d8a57fc4328a5918de00448c9886514b629645a483030d1e1a5cc6e858916022d8c6a887f30dfe2e7c4e089d505ea484c47d848508de4bcca72408180a22b84040817994fe33d470a408194322d2400881790d1e4b748dd808115ea1fb412189d5046d05e60088b4915d61fb43f7892b02f20c141b38b9114b6265456f858900e209b44b5417996922bac12189690fde1fb42db87370fca1b2c149886514b6298452c8a1f148e35340f08347086605e408781e906cd05e649589df12d606b42438179038a1c8a0f4cbaf0332009c4ee41e195d60a4c5a485b70d962194532891314c2291c52d8c7b143e1fbc3f6892b13be090c4b48cfb1fce49a49fb81ad090e05e42b681c58e361c0c0e241c9839208020b3cb9f12562f044b5848729ad01462978369002201445848b1516222c2c3b4886514c229645178c6f1a9a07a49a181e102ce2c4c1b386ff18be4f8c2c488a71dca0c620f4c01116122c543b4886514b23534637858906d243fc3f687ef03c208cc96e405195d6014414982f703d22ccc567836710d22964637934303c21b145ac886914c228bc4808a5918de4c8452d8c7b0b1250545a28b9f125e0134874870717ce23ea0f4c2f7052601445758e8114b6298452c8a47145e31bc14c8ac906ce287c3b488a7168a29541fa8315166a459c62f87f1278a07040f4918c862b265463d876903c2162c5f48b9f125e0c548988acb00d21c4c2dc43158b1631ec50f89c1009a1214ca7871e853331bc365934303c231bc990858918f61da4a0a8b45006224ac497897113be0a6400e8e730ade1214415916f0e2227040f7804d1a362b420f7c19d03dd0bde02891a712fe059a028caeb0fce1fb43f782f7052601445998b590b120d9c0f088690d1e296c52c808f137e31bc6e180c3921208a406140519d02296463787690fde1fb43f38315166a44f4028858910ca2d240388a5b125625ac4ca826c862b1da43f681e11b86090c4ea8ae1046f219452d8a5918f626fc6a6823685ef2b9c575829302ce1b2c15287690f5e2ebc6bb810f07960be43f787ed1b8624ac17b8335068e0cb40418a8a85ef1da42c58b9114b6298463d8a470376121c2b683e50b71059e1e585b70d42059c7a5879f01f64a2a0b3c3cb05f216dc3508f4b0fa603ec0b389b71ef2170c01c42c58b2a47d20e2cc671d560b140e240718ed2219452d8a1f132a0cec52c8c6f18f62d241218deb00e201a452442b196164be458941bb93be06ea152c2f9079634dc152872483d70be41e58e7909ce2e5c1328d7883c316dc0f581e10b8e170c7ca819900720f3c07d8263136e1eb42888bd280d716dc035850913b90786408880f0522078214cc96b18750a4e0088ade8523171c01c4237835e3972108c7cb03c606642ce86050c190806906883083d716dc0f08f9502cd0786408880f007204041ef85090f3a575208bc58b172229944898a5b18f606bc1cf839d084e045c6bf41bb92d606b20d7c58b206d06b62b79347106506665d7820082cf16dc0b385090a222f5c0148015032703ec8f0416f84ca3d8a0b3cc250cb903d63e580bf0b6e026c126850917ad031e2df85b70b2a01ac306850901f62f5c7a5409b8b6e2272035c5bf0b6e01162ca8408804b15bc8b740158b3a1ada008c52f15ba00440228ac1114201ac1b38025002a1274027809b0f9624a466b864106ba06cc3d388670fca2f1c52d8a6114ca04d44ca8a47121e244c6e78aff15f62c0455482c7255645bc10c856b03d6011c6e8409b937a397c3ea8ee1050e3062042c00115d50056008804515820d9c01295cb093a013c3e5835d010a005482d4085ab96013c3e5849d06ba24a40d98ac110ce296c4ca886105d60c5c02f8015237901d673198b4808b009402287d51cdd) (ReplayFast.packedGroup 6 0x13c42d681de81cb0f2c17c803d178e1c9c1ad9569007221840728baf0569039617c83cb10c23e5c5cb81a505064782064c01d118e27b2038c67f0b16296c52c8a63081a31ec4df8c6f29e2284c80a85b30c4a34f44fd84611945016e2c5867f00b60fc46f08af9027e29f428e89bf0c4a118429e84fd176615c202dc67f0b1601c453f8a7d150627a44df8a13202a16d42d986250e123754367846113b2016a038c67f0b16370c6548d3d114a059c20e8dbb0a9219ba00ec52f15e22b7407280c900e2207400e8011000621a452c8c6f15be370c2c58ae50cfe53c46f0816681cb14bc57880e50192007400881c502fa2c245878af30b1604c41e582f914b6409452c41c58192039400e836931a616a43ad81912da105f603880e51a9209fc064881d003a00444348a5918de2b7c6e1858b15ca19fc0b394f081cb032403887c5003a00440be80e50a5e2bc456f8add0b162b9457393850cfe37845748a7d0ff626fc0d3417d82fa14ba0d3d04f0c4905f65788003103a0644091c86914b22b7c5738ae50b164e1420694f081cb14bc56d8af105f201c43e28d370192007400880e5066a05f430d8529107a048a072c3cb019200740f580e482472b7c5738ae5270a2ba2072c8691912296c57089bf0a4d032629780710f8a032409181a7003a2b6c8ae878b22563b442ce81d70e5a12443eb852b0c0a039433c8af106ce32247f241bb9456196c99541a78f1216a2064c0c90a5d048e03887c5034e01c43e2812d17ae47842ce81bb02465c94676412397ae0e4c12e8123113906ee3e2812d17ae03941c5825d0a222f52026c6ff0ebe21a452c8c6f14c228bc52d8a1f0fe229540e2892f1b2a01340e18fbc834f1784284814b276a1672072c0e50c1a048e2f8802881932bc400e81a70376048c67d8add06ce2b944348a5918de296c4d089951efa3da46758ae90fe62e7c56d898101922b02091c12315b9071637f875f10d229646378a5b28fa295494c90e8824701c40dd8011003a069c1b3886914b231bc52d899518f62b947b48adf038a2ba41f98ac128fa24bc5cf8ae701d21d7c37f8a55224e36544e081c3024601320e2c7c5114e22a43f2867903c6518c00a85f1043d06ee00e81a706ce21a4532891314b231bc52d89a100e21f1440e87370ff61e9c12781bb19f62b74bfc8f7d038a3da4ae1829715b6656456041c595f6327c56641bb80e21f143fd87a50a12078c096930328c6087c5e98bd7072233b42f88014834f2b740d3807103762ba45c38a5b14b231bc7f3801d002201c440e81a703762b7c67d8ae515d22b6c7be97d50f8a19e43428b2f0c9607143f281e326ba1a24345890913a224ac4c489c10b0e039490889dd0be200a4573836d224e29845328a2f1226164c55381d516fa09a410181d502f2356c2439494838b216c17a82f315ce23ec3af84851ce506ee3e2812d079634dc94585f10bc264620d3c0710f8a00743fd80d5246a078c3d3850926ba48444ee85f10c02179c0cc821f04b609ec12b840f066200e49f798211412057a0b3c67f19520f846e189570252283452d86d1083a21a2094c58b18f604a209fc58b1c1232a2098c0710faa21a4a09833506ce09fcb0f8bd10a660e12094c9bf0b6a016c3844123890a4fd2072c5e1001501c6297801d04f22bc4038813f10360d9c3ad81230fca04a45878ac50862039457989ad30a504a600e827900e2048c3f2881b0eb604fc1b3886714b231bc5788ae5086239ac0728ada82471f2c44a8c5502621e9c3d2827d1dd903d64328a61145e346c52c8c6f0dfe1a2c34488a700fe0a741768d4a81d30fbccdb407195ba469c573807101ea0a4c575801d04f22bc43b48f372aae1da4432836701d2296a038caeb0526468452d807115ce2bc43f280f502460d9c074c0e91581048e00e827915e2139caab8de115b501c6575829315ce298c5098af10fde1fb407a80710f6a1ecc41094950dad01c652d89bf003a2bc407a827915c23fc456d812300e22b02091d5570796149a08bd1c917ed03d600e8ae481d31da450f8995067631ec5a28f6924c629545cf8d95224e66da072d5d30cb217c466440c985da0e6c1058dce818f616c57f8ad12b86229c14b9958818701bcaca880113f900961a2882e803b14bc00e8025018e0394afb87c511ba4e0c62a889501923b640618ede81cb007401280e5018e57dc00893832ff203a45738adf15d21bfc7e540e980063282072c01d0f8a1fec3d380c991ba44fc9168530818f23742db85950b7e0a2a062d535159d030e143926d0f5628e42894025803a57dc0018869004a2bc400e8cfb14b231bc1f688dd0b6e44fa04dc3350006562c13f406bb2221832028c1010b8e1832012d383003b14bc0288025003a33ec03580c3013661ac5788003158231cc9c4409b8186014400e80250f9617fc00887911da2026c895881b0e5a3b644489203092253bc09480c5002e3192061c01d004a01440358cfb0b521e4413f8af115d602066398ae880d71f2c2ff84f90eee12dc130880f22562064063849b0a264a8a028c025003a1f2c02882a500d65ba4211808101ea1f2c2ff80c322123ccc76f8667172e0822061cbd7079e126c4a380092bc1026e44e8c0d0e5d02063e587911e0a10b203cd26b241900de6388b36804b007401280030342387c13f40258a5e)) (q (ReplayFast.packedGroup 6 0x462c52c8c6f0322298451780310406043457286890d161b1456f8adb19e224bc4b78ae715d21f9c37f943303de01fa0a3c0330122051a086c10d011620442cf414795be468452d8a5914c631ec6378d4d14262b940cc985504e61e141858ae081df001c018834b0066024456f82f91b1a017c7058bab07d6064c2c58191115229fc4f485b480630244019800310d2296463781c515ca00c45758adb19e2491493a92630fce24bc4e78e95000621a452c8d4d18de296c63d8adf15822a2c570981919a230e49d040318066024400181c502fa2b944348a5918de296c4ca8c7b03c219e4345868915be022c0a38aeb19e22b04018892521de256c5f380ee806300cc00197f915ca051c36286890d1621a452c8c6f14b6001c20b8cf1158200c44c381e515ce03d457441e59342265445187e7037a0dec5ac83a314aa094a0a3c6c5000e105c57e8b0115862bfc3f380f48117165487a808b028e40f4a8c851107150786001886914b231bc0cc417daff2000c4348a5918de2b9433f819902fa2baa0ccd855114a1f940cc41c5812200cc1b48adf0252064a0dfc3e30c1a040401c4129800621a452c8c6f14b62b9433f840d00e204a44528957048506663c28d12821b001c1a583d5021a427c0f185f126ba604c0cc41a5a48a6154451972c832706940b3c007078a059c7a581930b39069600385f10bc22ebc014825d03c9059e00383c5113a3d2c36185110a1e1e845e9919d24f9037e00188688123037c2f28033034a000c4348a5918de059c74a85e5034a000c4348a5918de032c0039855114a10843f28c8b1e9606bc3c28e7f0122051a0d7c0cb044d059e06585d70bf203f4b259855201e19ca06fc0df234e059a0d2c00707aa0d2c1a08f4b01123f4c8ad97a282cf001c0b380330a5a13b43f288a330aa1e14086909f0f4a19ac33494cf089e488c2e291b482cf001c17f846d1681037e06f803300065fe4575816702fb21a452c8d4d18de14b427687e711462b94573843b15c2164435e870121d1059e019800310d2296463780fd0322615207ec7850ac9037e00380dd000e0f1407e85e501960f9c06f8f4a81fb00cc001886914c6284c52c8c6f14c228bc52d8995143e001c1e280e10a5a13b43f282a107d6228c806835f06d629e47a587af021e059c36280fd10c22ba44a082eb0fce5ff437f95a70fe256b454e97131bd1059e00383c5201a0d7c7a58a79020e49f41c882210822003a083cbd309623732070c5f90b36041c33585612fbd033e898871a811f023c003409f94de0aaa047c34d037d01d600383d528ed01a61ab80e0806f2cdc3478b27006e5614047809f054215340a28dba808f2b1c2c48ac88067385c003401d8b163dda003c0070a5d004663d812917ce4182003c01d00022b74019801d15820d9c03a886914b631ec72c82930b1616cc23f961d00d2298c5098dd5008e29845238011019e1c2c3e5835d15d62ba400389c0808f00cc00e8ac106ce01d44348a651226298c5098a61145e296c4ca8c7b00223964450885905da0bbc14980e92c3a0c246ea8aeb15d23d5402387631b0901d65728293003a39642c580cf118e1f841cc874f00665fe4560836710d2296c63d8995062606cc494847f0b65004600e8e5900660d9c4348a5b18f600442c585b308fe01d2023cd95008e54aa03ac0cf006600743e5880d00ea24a2008c011019e007401ec80d09f1004600e8033002200f4590836710d229646a680cf1cb222846d38b1d0cf6177425187770c7504fe076862e819f04fc29740078e0a1c1c47d8007019e272489c413f806600740088e59046a00045608adf06ce2b74573886914b6265450f8e9908762bac19d908282632eec18b80e58e1e0e22046c2cf1699019e39d89c0807b08c400e40338a5e0074033870b1cb200043e580c90526162c01e80e50b521d6c4328a5b14c226fc5238131031239cc02f847f011a4a545cb84f710c22bac175935d08ba11dc312862d138219e401f823b00660abc3f2919920d61c1c5744131803a019c99a8ae4807b007472c82930b16019c3e59335007a16a43ad886514b626fc5728e7308fe4a5427b8ae10cf6189201ec01d1cb20a4c2c580670f964cd4182836907960be49cf84f1007a2e141b88bc7007221a40e98d7f0f4a14342828a5b14c600ec02f84f7005226fc509866d021e02c4039893912aa2b9474a86d11a5e189a072c3cb056a39e2064c80d131a1e9c10e953a811b0bec9a095f480cf2b9c03380c9060a004456f8add003a000472c858b15ca468452d8a6114b2298c63d89bf121e28bc6a68a13035e16cc2da8dd5090a2bac21d8adb1eaa354404685d701ca2ba437f89c105ea23ec0f680cf1a3d039672c8adb101a12dc2d294ad1b9a13dc0f3827f154e18b4160907c811b3a545708e05230a4604046406795ce2b7414980c9003a000472c858b07960be401e8bc70262175c393835b01ca55a446086c500720fac4328e730a76296c5318a65090e31ec50989130b6a017c95e832d03660cd45728aeb15d2019c37f85190672176463641318526032400e80011cb2162c09f91a114b6298452c8a63143e31ec5178d4d142606bc2d985b51baa121402f92bd036604c43628aeb1d2a2b845748f55230a460437f89a3313104fe0648ae482630f2c00e82f9007a39640088861028e) (q (ReplayFast.packedGroup 6 0x45ea033cc7b04e6019c2d9847f22f501d600380310066122461e9453119239641a5807500ee186c014815b0a2d01de00380310066514c4648c3d0696120c20284070072100c1ea812f33263fdc5e388b880eb001c61e945308f6150a019c0311582001c0198075067e21a452d89950636022c0188ac100ea0cfc0198007119201dc62a4075806201d4019408b800e2324bfc84030c6101d600388c9135901660188329000d00ce019809700622b0403a833f06c2001c46495e51bfe0cf402c97f916b6022c37f8b62812f00c403a808d800e0d3c9b588c91cb2203437481fb314200e203ac07515d5022e018800711922284af28dff1b4e49fc435407580c201d4019805980622b9400186c510ce296c52c8d4d14c6284c63d80071582232472c88a1082e37fc6d3833d2ff2019c02c8b33011a270202ccc7b23fe2b8402c8ae880eb00c400388c90f0a3afa030c0312bca001a02cc76910ca29646a687f914b6287c3ae86ff18f640dc80d8a63142629845178be71ce6357c2428687313100c60188af08093022c3c284b70b9a3e3a018c049000e015c018805900ea01240198061249101de003839919160c4c24d83ba80eb1f2c00381670c9a17840774061800e117c3c880dc80b300cc0308b5100b22c9c03880de80c301d4018806101c61f2c3bb917917fa44ac407849b0922281c28987aa80eb00c43e5800700920d5c02c800300c2117c3c880171da21cb406b80d30cca12440c0950f2822015467f801d007221a49368a59205e099a02cc075009200c401980070f9601642f6875b2de62964637852d0fca1e9c503901880eb01dc018404995d6001c03a83d5006600c488480490c9a5d440ed93a706e10126018800700ea1f2c024900510d2296463780610cfe32a44528e3507d61f9416a85a90eee2ba203ac0490066457400380310f9601d404b864d0bc22b6c077c1cd0a1e188204bc16715b501d60188075009240144348a5918de025c33f88a50fca45e4727409780662a5c566809589d22c8203ac03106ee01240188033000e1f2c2f6875b00ea5bcc52c8c6f012a127432087a70fca3f7c29680cb0bca055204ac031000e1ddc2f6407580621f2c8c1849d087a0bfc60485e50cd61904a228094809300c4024807526ba001c1ea96b303b201dc82b93b6809300cc0248003006201844348a5b14b226fc63780970349038e33f8e3515d1025e03b87cb000e1de432a809701bb193406b9108812f1f2c33f852d003a1f940d340778f96335a024c0610062012456080770366075c001886914b231bc04b97f91c9e064a04bc86914b231bc52d899500620c4c1cc91091c9e193203bc0310f2244aa024c7cb00061de4731865522563b440d9926510d20bac52c8a6318de284c56089b100920e648848533005217c433f8824809326c41cc91090a6600a42f88f370fca13e2018caeb15ce001c0188057009101860198ae4809300cc02480031722296c52c8c6f0ed22654572806115b62b0456f90ef19e249d49318a551b2a0e8c0e18eb280c300cc024803115ca4924003803300b2000c5c88a5918de018406585e51d2a61542108c8b09d63d2a030c0031722296463792630ed23534bfc867f1a7a38d456d8ae124ea16447b0892f053643a2024caeb15ce00c40248061012e000a030c0490ed20da40188033000e105c57280971582038c06e806100ee2b7c57487e701ea38d2071cb9114b231bc003841701c319fc65480cf9a7a06c204bc0072afe421c5d799291d2249b48ce4077975e001c19280d50bc207340144061800e0f1403b4049800e00c40248057000501260198193000e00c43b48369082e2e4452c8c6f1a9a2fa45728e4f0cfe32a469e8d4b028a3bac96d8ae080632bac573803300620d840309249200a2e4452d8a5914c6287c6378d4d14262b6c5728a8b19e249d4931892b125e273c0248adf012e3a541eb8ae1303205a471a93a112d6045a04bd00517222964637926324ea33c449789cf173e2a2c5538a61145e291c52d8c7b143e0d842eb80970cfe038457487e718e6346c2c99091040a449c78c9096812f31bc4df8c7b06c222a4c2a80e10b1606246a8836f0b66018c23188fe809300cc5728031200a2e4452c8c6f00c22b6c931927519e22e7c4958a8b14c6284c6a68a5b143e001c1b0924907aa431417e8e9515c203bc2f280cb113a3d2c3d787d301123f442e9844d08fe04cc38d80cf01c6215c42c9181012e0122077cd4d02d2164496d896b1aa2025c04c8c39019d03862ca886126ba3b4c28884bd0d6a1374234407f8b1640ba030c03300c201fc070819101dd0386018807f06c2219452d8c7b15ce2b7c5608a8b154e01bc74d815280ff0184019819101b9018603f80e101de018457540ef800e0f1417c955702ce17c42f0802904ba582c945843926490186019807f00620d844328a631426296c4ca8a1f15ca40145738adf15822a2c553806f038205a40a9930f00c24f2c42c89a3245503860188361006601fc4328a5918de0da48f988a907d6038400382f91756582c70582e881c304a456f407f81ba01fc57540dd8bca059a03fc00701ba00c41b096f314b235346378369200a105c5f488a91a7a01fc5458ae101231a446a5407f800e037401883612de6296463780e080632bac0a380331d2a00cc07781470122) (ReplayFast.packedGroup 6 0x33ac08999591fc2109c14b854f13120b2c00d801f2576461c13540e3800e03940718b5f16b65ce47c48007025e063c08b40e3800e039456080e306c22db458a83b1197d038e00380e50056038c0c78061026329b408bc7af0ff61df4073c7a701ce213415182e281c72b0408b812f1c6e1db4071412f8f5e04b63fd87a70efa160c04b884f0552542208bc0070066168c0658ac1085e2af4bf58b1910ce054452d812d0abe44d42b68859073211fc0a9811700be3dd42ea80fb02661b84306412d800e2c6456081510066168c3d781178ff603540f1930328c60a4400a40e580562b040308aeb10d2296c8a5886914b632e444187af01ca2b6a015cae70056026621b8b6e805721a4003806101322b0452d8a5914c632e4509811715d61dfc015818f11061ebc3fd884b0ace5244572402b806600ac2cd85f70efe20643fd902b1f5239fcb298d6d2a3217ba015d14b137e32e4019877f215a3dac63787370b06182c8da802b174e0434585402b8e6e1eec4938907147e256c2d588a51a7a3f9c57091f300561fd42c8803b0a9204fa08bc06101322bac170877f022e1cdc92a8a5918de14b427688a302560434598412b94c6284c52c8c6f14b632e444187af03fd045e52d8cb9022e2baa094c10d166d045e0858882821b353463785910d1e4d0c66f8ee51a7a36ea085c77f0f5e1feca9640e984521af204ccae715e20264536806081c75cd455540df91d265346b64099958200cc2d7809900c2037c3b68aa681bf1cdc4338cf525421ef43dd886714b632e47b58923138e249c4c7897114b231bc530890f143e037c555409995821cdc01985af082e02640308aa7018b1ef44338a5b19723dac3dd8927131e248c4e3897114b231bc530890f143e037a04cc0070f5e10bc1b0876d0e1a1eec92a8099155e031455940df83820a54166821903e2001438190e6813323a43be80990b0645c448140dd8c16160c065877f002e06d427a84991f3901660c28058818b3a5c43440998efa182c77498270032308427084811e1d025e2c1877d109500ce019852e811f062c52d403380662b7a03cc8a719d20a74418837f20761d22017c02f19d20722019c00300662b9a026c86914c2291c52d8c7b14b21624a0a80791696019a019cac10066018421d8096806714bc0018adf15ce000401980df10d2296c4ca8cb918f6031404c804d215a0374071808f0ebe353c589404d800e21a452c8c6f14b6265463d8b7516ce2d5458c8b2f1ed203a402640998066037c0628099011721a467a808a81bf00cc06280df103a000420b886914b629645318c7b197226546378a1300c242b47b580dd01c6023c3af8b4f16d229b4949840d21a64944905806f208e1b5a047c08f10d103764348a5b19723dac8568c7b10b60bbc17880dc81bf000401980c510d2296c63d8cb9132a037c04c914b215a038c92a810a81c7215c38180e2821732e4ad789c115ee162c44180f58f5e03963fd82488133037c0198737018a49540038b5516ea21a452c8d4d18de296cb7097b5167652940ae8d3d1d322704a0a8ee508d6026421940e38e0240dc09840df806621a452d8cb918f6031442d82ef05e201848568f6b01bb48ac2d940c5800e000456b8acd159e2b645368869081a1ef452d8a6114b2298c65c8a2f18de284c44390d3018a0ed420d8b7b02162b22062c00715ae000456c8a631426296463790d314b632e44438a61145e2b3c3de840d103a02cc5649255018a2b44a248b7b1256479408c40338a5e00cc56f40d79d3232e48569023137e1a3c7b58dcb16f6189447b846729f1033e07d8f75025900ce0198ae6811f296c52a808e80672b040198003019e034e3af8ae8819f025c03040c38bfe160cc8686fd2a0e35b204bc86514b62954047885710b2494a047c86514b632e48568a1f1976645c6e590cb21d20bc4915996127e902364748fc105c23f543d78f750fca56e40bb8dc4806714bc0198ade80cf21a452c8d4d18de3b94093403380c22b0401980b100062074434807719ea019c045d2a115b901de434804114b500ce2978adf00662b9a029c4090a220052019c05315820184545806f000621a452d8c7b197226549398f6b0b2a21841758e0d01ca00cc2c7903880eb16fc162405380a614ba02cc3c300b1014e56f8ae71582000c0308a8b00de01d44348a5b19723dac4ca8c7b15ba60640294075800621a452d8c7b24e6019e47487fb0efa160c787912301ce0b6401486b3030a4734351829080c3001c57740538762030a021d2a115e500c608086a5238e1aca003c0071c2e00c2019c06f0e2d00c6297800700660af401840338a5e00cc03b8033000e33040198061006600045788ae5008600cc003834300cd010e02192550065010e019805315e2010cada800310d600cc03a881d00e22b7a03ac03300a6001c46f8043159a1f147a7807480ef001c46f804318aa44fc9708c8a80eb2bc440e985d30a62bf45548af500e24b52033c043000e105c8ae8ac315ee0cfc34788692b0a322406740438086001c170879711be34a491d4061800e237c32487dd19fa19346cb4059a33a115a021c52f0063001c01888c9006627b40198075000e00c4464945309123964030861b0256023c02c82731142369c00c83d500460b9419a8c3d0f9602340db804314b6019c17597ab042e))))) (q (q (q (ReplayFast.packedGroup 6 0x21a452d8cb919ea105c0e3870b103a29b40598887073201bc0d58617159219e433f8595031106ae52d8cb9110e0e6413b8c7b14c6284c3858f6b03ad01be4348a5b1972221c536827714b231bc5318a1321a6103463d8a61145e243c8ae8aa912e62b0c3b38f6b21621484a1c85b30b76215c0378311262e450a06dc52f03d6071c38580db165a052c5ab8ad9229e21a411e8b0714b6298c58d8c7b19723b5c50981ab110e07a613b839903af2074858851f0a421b3c2d986790b0e162c0c440db95ca20740f580db03ae01ec030807190d2298c5098a5918de296c65c8c7b038e1c2c40e8a6d081a221c869827700e22b44562941d165e24ac85889390a4250e42d985bb02da660a038ca5b1972221c1cc82771a9e3b5c0598b0b14c6284c52d8c7b103a01c485880cf0b2a147c29091e10d9e16ec33c805f00de0e2c547851117a63bf203dc07b158d075e0eb820310d2296c65c81e903de01c4b94801a83df056c8a58af481b72b940f580db15be0b840e3878b10d2296c5318a1314b231bc65c881d0f8601c403080cf110e07fc1cc867923c216740c441ed819e57843d387a5043e078c131850f07863d920c4c0cf071614442878bd332e1036e20b81eb03ae036c43481ed03122b1c0ae80b3159106264348a591a9a31bc176914f02a6051c0c4815b1c4a229439e95ae83db2bd407b80b315ed075e5668151229e2bea06dc1eb1582036c8a7806081b7071c3e1878b103a2bd443491b30e5e3b440388a5b08fe075c63d85bb2ab601bc2878509151a0d5c06d41eb81fe071a070ca5918de03820f3c78b0f86079c32b8bd283d35ca40ae41e78f161f0c4308ed114f107968a78ada83c30fa41fe41cd8196168c02880bd039a00e20c9d4c50e4e30542658192839b098c6d685112fbd072622187591f2e5984b29919d1ec5071e019852e800f001c30f41c5800e187207cc00701f1070e003975e80f7001c03d41c1800e5b8a0dbc0071f9106d60038c448363001c9c341ab800e10520d3c0071b4106660038c8e81e3001c0784193800e0d520c8c0070639063e0038c4a8313001cb704181800e5fb20bec007055905e600381aa82d3001c0c74167800e2c620aec00715ad0446003811082b7001c5954155800e2db20a9c00716cd05460038b548297001c5ba4147800e2cea09dc0070ced04ae0038abc81ef001c58240f38f7a086a050cf3314f217e407b80f309960282079cc052bbd023606585a301e606fc288850904c60232079c0cb0b46102206ec67f025500ce5738007003e00cc06e8b671c9600045b140dd80c203743af886714b632e435c40dd800200ce00f80d700c203745608af100661d7c4338a5b143e1bfc65c8117204629646378a61145e1fc45728f6b032e1a2c09d80f2828317ec3e3814a81e7298c509881d0da903160678391136e46742cf850f071500ce00f8ac115d21d7c062803310ce296c65c80611c96353c58a4033818a007c0198ac115d21d7c46a806101e61aac98d8e692296392c58040f3803e2ba43af8e6900c200cc062801f15822ba472c8e4b166e164457587b119c903160008033803e00cc06b408d97a622da019c061018a00cc04680dd15e21d7c4338a5918de296c40e82030282032c2d18145158a452c5798051019e183430886790b861444454803917a603ca0a2c75f10ce29646378a61145e512452d90230dfe287c65c811714ca244c0a2813b07ea44944908178828b1d7c3a0819682831d7c4338a5918de298451786ff2892296c8118a1f1972045c0748adc827f043452c408d95e203743af80c500c2023443341178f7a221413a871c820f1d7c4338a5918de29845178a5b020e0eac65f4107997264fc3af86ff0fe2408c5bd909725dd037600f8ae8818b2bc400f80611582031406bc0071c71031600f8dab14b600cc0628cb909a503166d58a5b2b6a29646378a61145e035c06286ff0fe2041cadc80dc820f32e485681351ed62dea072c8e92b72212c426857b0901031620b881d2b6a031206bd5b51b56296c52c8d4d18de2984517914b020e1bfc3f8811715522abc06b80e4822f36ac52d95b514c2296463781070dfe28bc3f8813f143e07048c6847f204632e485689bf0b5e045c7b581971b96248c34a89cb138e22a42c990eb02824204317413f94b6287c0e0918d08fe29646a68c6f14c228bc06b81178b46032c50140d78dfe16444e082f101ad041e20b881d018b16bc55b80c51c6d03a64338a5918de071c3a08dca81cb23a406585a300a24de48db85c32a0e00e2048c09125b9038e372802881bb23a406196010b061a6c061401f95ce007c5c88a5b19724544030401f810a007a06ac67f0b2203a497b40998f6e38da00fc01f00c201ae7258ae6803f026400f8aea80570354c49401f800e038c072802b158200cc030801f031e01aa021c86914b633d48a5804280d7032c62d886914b629648a58c6f00d61fec08380dd0f5e3dd47c485f50d8603ec1cc98e481bb06bc3fd80cb094e087c27294630bea1834bfd84492f3901aec408fe6803f01ac01980cb0b460144610877f01ba182c2c1801f0b8600e40fb82d7303a3674115824b099259ba035c0332f7e1dfc06e860b0b0633ec00f86790b8e170cbc880390f5e58ba00fc5a3019601ac37a401b800e2c6458297ed05da0e6c09b8e6b2376) (ReplayFast.packedGroup 6 0x31c72c8ac100ba5dcc01987631726026471b8cbf14c61ee41dc83a714263d546e589551b72038c26a8ade818f2b045728af100ba5dcc20b80c706d221a452d8cb91ed6036c9478ae901ba31ca055cd3b25b6417c6b7405980b22c9a04fc09f0fce3e0c055400b8b2a002a055c09f0022065431b87e718e6296c5308e871972291c517868b0d124a3c7b58251015503764348a5918de498c5308a2f148e1d8c3f38e3504a23e0c34580ab9782352c4e6829d065d01760308ae515d2105c02e80b101562b0406d8e5906ca00440ca86371c6e32fc52c8a630f720ee46a68a1301ba03bc57040dd802201741b2863714c6284c0558ac11cb2036c0ca8cbf074e0ee41cc8e370f721ebc04c8adb08063d54010890713b6256c07180a181422b7a055caf115ca2b041b280db15d21f9c7c183650022065431b87e718e6296c5308a5914c63a1c65c8a47145e31bc509868b0d123dac947825122fe008414e89d1065d01760308ae501560da402e8ac11cb2000c01980db10d2296c5318cb914263dac44196f9110e3d543db8021120e276c4ad80e315be037423c40ef8cf6411496d40e390d2296c4df8c7b0b16587480885b32522118c27e40dd8bfa053a02ec061082e031c1b4801115e2000c019820301ba44f42128acd15a22b4c7c18e8710ce31cc5648a5b14c2296463d8cb9148e31bc128805d0ace0584441935f0c0e053c23f95b1023616ec56340dd95ca105c578800310d2037407180e595be02cc57040e395e20374001847900650376001886914b632e47b58a631426296463780330162105c3c880170c0e05ec9af840d076e036c8f3917f208e0a3c36b80390ace3ffa06dc01115d5031e03080ab8006022a008c0030021006e65c91e524ea065a008c0010021005657a84e915190046578852f01ca006c0088737002a207403080ab00ef02c403b40ab8a5e01be434813f00ab00740828ac91526381c58e40479a66038a00dc52f038e01bc0088015008e006c56040478ee6166c2fb881900aa1ab42f7814d2a32623c3b990cf008e54f202ac7731ae618f493287731ae618f461085f71032166cc00805509a2067c2f786d9045d0046008852e8037006c030401195820044047c061047a2b72018c7af1c6d004657880ab00de071c008803102b901de40e807715bd016663d818b24e5006e40e808f15bd004603788e901560da400a81c70f1210fc02c815302b6006c0a3868f0f86036c7e08223026a04ac3f2876710d6296c5308a2f23b62404008401b816e006a02cc06f038e02ac018c03100de10040e3867d02fe1e24474886914b632e4443888307321ebc22b82df1e663d8c0ee84910e69006e3c488e90036031c02c801906420374aec84412a19016600d85ff087e1e242c188e909e6257c25981c500720b6402c40dd91d264540c397671ad9031e00d85ff087e23a411682e11faa07140c28bed00b102de0bf88e90b061ab42ff86fa815714bc030808b83ca2b02023c663185100c63c480da803717fc2c188e926aa1bcc0c28d6d1a660b6434040158a5e071c023806f003600540e380310b06022c2de86b31a6604b43b982dd1b01022e028859d0f860344096404383ee3bd200acc210ee6160c04580430029022e232808a802b037400a80390f86196a00ad5ab0b8602dc0fa8014811718f42ce4043845e1aca018c0750376010c0bf85c708020404018815f01562f4a021c8e90ee6308402181850115010e47487731842010c045cd33109621342c08ebc808723a42de83c30d461a7a00dc01b018e052a00dcac1008e1cdc037881d011603bc0218167028e03dc0c0801b026e46ec7358b4919d6044ccac82bb2b8503be0378075008d010e03780470086022e0e3877314561f0c2d8825e808f14bc560804701160182023c04700de03bc0e341bb91d264540c38ee90b86171c35982d1007103be3e180cf017e46740f695e12b72167402885a701de1aca023c04715e1031e56c914f160d011e29780c701ca01bc40e81bb008e05740b3815b01ee0604434839b026e296c8dd8e6b132a26840de4047af7e07945638ad1158a2b0c564804707e221a48928f8914b22994637891307ee4fec03341bb838e23a43c485830f86036c340817f0b8e0b7c35986f8818f018456081bb2f7e20748a6886703ae079c8a589b914fa07a45898fe1018d07a63b38aa683cf2bcc57f80251551075e0dd914d038e5efc03785ff0b7e175c36581d719f62ba48a58a7d13720fdc56e8fe1254d075e2c18e5b0fae2a341a9852a8377071c03781518f8623a42df990d0d020b7c35940e580de10fc0e340db8f860392037c52f00de2b9203dc0b3161501c63fd80e680df01c403d806f00e2018492a808b158a106c564407180de071c06d807101ba0544566881d03762c84047c58b10d2023c6bf41bb82a22b340e3886914b6452c0f38afa81b7036c0304071838e01bc03880dc8357298c5098a5918de19fc4528d3d081a434c6dd40db838e01bc06d80dd9456281c87240db80de10dc0e3886905c21dcc06e80718ff61f0c12481bb21c901be297806f00e201ee0a58ad9047a2c6a038cae503d6036c037807b22ba01840388ada80df036c0f581c70e1601bc5b48b2d02962d5c56c8abf2eaa21a43b38cbb14b6298c71b8cbf18f6284c0f4406f95ca01840f580db15be)) (q (ReplayFast.packedGroup 6 0xc2cd80f6801b2bc456d803b01c60032023c003093e009c3e68c570a7d003656d800d0076011c00d86bb10d2296c52c8cb9013f31bc5708adf013e50540d48aea8117000c0ec8642808f00ec006886914b231bc0d2403b801a2b6c00d870b103a022c01d8047003a21a452d8c7b19722b7c8f28883110e0c042d940478006006c4348a5918de25fc3f2804707a6022433182fb14f2174c24b9692808f000c4748107093e125c023935d0e5230bc2e08860820f000c6998c570e66076c481948c8117000c006801b0f12015c3e1872f0d7e074c2ce808a81c701a4434403b81c621a2006c00d007620e45744105850a2ae201dc003001a006c78e803a8117000c3e180b923661f5c39784911ee604140e986b10c0a5e7201dcaa70ece2ba2006cadb10ce003401d8069abe62baa01dc00d0116219c52d8cb915b6006c385881d15be479444388830b160ea49a98e72801b000c4338a5918de29845178a4714b632e456d801b0b2a00342df810730aa2ba457583f70fce31cc8f191e723d647945e090971ece14ec3f8940110621c1438387af057223dc93085110a1200ec61682fb083e2ddc0344107801a054400d400d80061654045886714b231bc00d810730aa19e408b811307a6003471b87af02310036001800d03a60bec9ae97ab1c16183208cc00300461654aad85112d25044e001921d0232126cafa81128233000c2ca8029027602e4ba8860d098e1374bee411780ae000a089c027243a1424aad410795d2022c00d8adb10ce1e2452c8c6f07ee1f5c082800300461e2478e859514c6284c52c8c6f14b631ec53087c323661cbc951847f09223dcc0d981d327e2143c01d86b10c0a5e74a8c8aa7007256e45728adf1c460b6415b840d21a616cc1278b9f10ae216c2c691272182068a082c003017200a2045c00310ce006c2cd808b01c603de2fb915522e6009c06dc003093a036c21e40ef8006460c29b865281c733d420b8ae501c301bc327408b8116006a06ec0030696076449f8089243a0c32019c7e70065022e001849d087a022c06dc0311369006e0308ae715e22ba400d86ff0ebe219c52d8a6114b2287c65c8a2f18de045c3f88adb15c2027c8f28b7a818f000c30581b8817f01bc599868f169a21a467a861680b32cc45908de700b1006e5738ae900c2006c56d875f1cfa2b7200dcae715e22ba400d8a2915b62bac08380bf018d030e0378887321e49ca05fc0030b7e23a42ff8583016e030c37d80d308960e0200dc41715ce2bc4574886914b231bc5308a2f14b632e450f86ff0ebe045c00d80be81a71ebcadc8850818f1d7c71b40bf80de219c5318a1314b231bc5308a2f14b632e40e18aff15f62bf440e999b110651f465f8119081a24aa054c00303aa072c48184c0812b034c573408f8f5e3f02045c5fb18c1006e00d8ae480f364d4368406f860a000a034c6b30c1901565a2805c800714bc001808f158101365a28adc807b0f047b8402f8b4e1f3428480bf0499007e4db80a0801716542df86b3001604f2008d2eb0391000e2978003002246c4017400380c2000c5608af101b6004402a802f003e00f4365804f10d2296c65c928f15c22a9c56f876f1976013202acac115e201a4017801f007a013c01780790e6e015400e88690d1e296c52c806f197231bc6a68cdf01ba34f47728b9e80f300bc008808b10d2296c63d8ae1151607346e48ade80d300bc00f806900210166c8d8066807b000c560803d00b200bc00f8a8b09d2013c56f4059805e007c00a80108093151c016403d802201d4017401597ca596c27c401180c200bc00a8ac100b2000c00f8e590022013c4348a5b14b2298c65c89bf22963534509803d15d6012404a8a9680b300545608e59002200bc001801f009e01e44348a5b14b2298c65c89bf229601646a68a1300922b9203cc777119a13e425b86071b5e205c809939880933dacb7c8883110e3d543db80211b96276c4aa80e301562c7200ac003002a00bc20b8ae510d2007c02780e515e100560018ac110d229646378079005e007c024915d002205e4578804f0eee13e425b87e50eae229c45282b307d619e410a8383043a51cc23a8f2101523aec2ca8397002902a60a680a880f321a4017801f14b632e4c8f86508093000c5608af100f20124434408da4c62e7c8f38bc08093296c8a5802f082e2b94070804880f33bac017405d97d202645e1402f80c2000c01740338f7220b41388888805f2b04574803300ba031c20b86cb01b60da40178bc515e100be5c98a5b19723dac3b18099251e29646378a61148e2f044d7802e8067396406d80c7006601745788b9318e6296463787e7114a052452d8cb914c228bc5238c7b0ec60da43858417011a2b7c06e89af00f20fea046ca5918de1f9c452867907d6023206ed28f23ce3dac5e040c7818e2b02017c7630fce31cc7438695005e0fea063c0db15d245345c940a180a202f401c409f8d320fe4454405d80c22b945608ae9082e0174063809f1cb2036cbb981951726026471b8cbf14b6296453187af0f720e641dc83a7137e35345098f550042241c4ed895b0156038c56d8ae10806028204fc0db15e2457404f8ae8818f2b940638ac11cb20174bb980db01ba21a452d8a5914c632e44df914b1a9a284c7b5928f11061edc483895b01562b8206ecae901b6) (q (ReplayFast.packedGroup 6 0xc0218e5901ba018456f858b02a207640848f1d15d22bac3b18b8d1ce6296c23f8cb91eb6220a06ec0dd02a3023c000804280af0e6472a4043801a015c0218b828293055c584410b962a0d1455c404380ae003402181a081f305440d883470369010e0018e1f008503663b1965081672bc40c7819903221a1405980f880af015c00680bd822e4012034c003017a143c2de85a700d20e2a02bc0570212010e021808fb266018202bc04301ae000c3c882068087003402b808f00862e0c0d080b5800666a47ba80d88087015c578808f000600345c1877f00c2068419a8eeb002e3a54021969b29ee3f9c1338a7d1972220c3d7904880af000c006814902ba023c02b80610006042c0768fc11faa0e6461685370fca308444486a51aae25fa02bc003011e0574006833500ae058413987fb0efe02d40ad84b12055056e00182e10efe15cc616815b1fe626942678225109e0ccc3588f74816b000c170877f0ae630b405a96af008653dc270904b007200a40bb8ca502ce12c43d384a1108613d20b3c4f3108641220b1cbff000505860b1800282bf20142ba884e82bb4954047415b800607d412240e181c22c82047c08f00c2056c001800d1a922e0a0adc1a715d22b9c3af8cbc82af0d14556415189ae2c6a0a7caab08362aca073c78901cd052e14f8002811f0184001808f029200320a3c5c30521023e0018f1d05c2051c474800d066a2bc404785830f2e0e1c52d8a59197231bc44483990295053655f83491545052e429942108a5051e001800d028e052602b9004828f000c56d8f1d00ae000c11c8af114b6298452c8a2f18de2b9465c91e524ea2ba4573947d054d04f63c48f2c826f15e43ff884e825b000c1a58f808253166c763400d801a018208ccdc300b90426107800280cf162403340c98192000a07ec7af021102fe1f5907e816b000c3b98206813f0434570409783562b92034ce0b089d0036006809f00d2000c72c8777101a02e47bd953b0ea2412c25a84b1097d01a604b806919f602d44348a651226069c2a940b5800601a4006809f02322632054c12916dd01a6001809f001a01a43bb820f21b9027e04b806a80d301a43d78a6c80eb0d8471b4069812e003439b8075013e21a40548069006e21a456d95f315e101a60018097001a01a43bb872f03a60e0a034c06916c2392c5b7406994b632e4034999c8153000c04b886914b632e467a8417001a1cdc107812d015200dc05a888281531e1425b90f5172e3c9a04fc075012e0034027809f06c2219c578806915b5027e0018075082e00343c2809f0c1602fc42f935d22aa14fc25884110ea202a41e882db0f460a3205fc0030c161e141a58b41200e197c24c857d03a202a429c81f5337a39fa04fc00d009e025c57880fd027a2bac3b480be80eb003409b809710d2296452d8cb9028e01d456d809f15e1051e04b886914c6284c52c8c6f14b632e45788adb15ca2bac20690d3035104fe001859d03963c3209bc003001a025c02781af26ba04dc5a08361027b2bac7d38e36826f032c01385fb02ad00de01b8b6e825b2bc444180e101c502d6a6d87b12be62d8204bc097016a04663d78118816b003409b8097025a02d209ccea5000504de09b87af012e04660d38f8881b3000c2c1877d0c320d4400b8fd72d361384258811927de036209bc0b50b0600343be8d8105ba1fec3d3904b13490466610962d007103be00185830efa182c8da935d0ff639fc063974d120655d49f48d80812f003405a886914b632e404b40ed80063f543539924812f23a43fd991f012d02d600080b501da21a452c8c6f19f610dc5728d1915c102d620b80b501da21a4072caf101ca2b92076d255001902d6001800d009e495402b886914c629646378d4d15b62b845458a1314c2243c52d8cb9082e207439b8af115ca2b9c74a993f248a4a4c8f28d3d1bd22f04682854d12da262c2f182cd02c602d4553876d21550036030800d01d900960208b26801b00345e2802480d701ac575402580c20094076c86914b632e434140258232009400680ef10d2296c5308a63197228bc509888315ca26fc65c8c7b0e16105c72c888704ee03b48f2813723d63d543db89cb1b722f0449189c715d21d8c18381391202164433d84fd0c4904e67aa830715be162c2d9826f09161c14636413798f62c9c2c593530b6503be09b8ae481b7135407780da826f04644348a5b0006003472c8025197226fc44188870f5e09dc627865310d229646a68adb15d61edc57085910cf64bdc69d8e970c4a2ba4233870720f9046601286c510ce296c65c8bdd004a2baa089c003093a021c30991bd0baa29e462b938b05f504262c584c481ef0c7c59340ed96022bd4074d1e70185038e9408b50804b0004006401b863e2a42006c06115e2006c084800d15fe2d8caf98868801b006c084800d004a038c580876318e6026409c83f301d100965798b152be62e4a00dcaf115d2003400d80ed00062b746a49637004a2a9a076c0030036003407b8add1a9204240068af503ce2aa42c58a5b14b233d43b38cbf1c6e31ec63783b3076a27ec6e18b2f01d2249426d852112b619d4076410995e22ba4084800d19f631cc575410995e2003400d810900061f0c0f1935d10c216740e9855c820f352400140f781fe006a071c3a126bd003600680608077) (ReplayFast.packedGroup 6 0x33409c8255036a0a32035c06b00ea3bac084406b814a01ac02d8007035a038a084c109000e1b1405d410980d6029400386c501c7001c0588fa701ed029602d8603001a16fc2ca81750295016e08b800d02fe038c08e8109014a045400e80e300b6045c00380b10f5e06f45c1818f146504560718117001a05fc08a811d8176220c3ad8a710136297208ac05b01c603c63d7865081c7001c21d800702120294058992b01ed029602d8117001a05fc05280e3110629c467a8a3302460772071c05b014a045c72c8af10f5e06f40fd40a5800e029444191a514e101d608b8007170601d2052c0071cb22bc4006805b01c604440788595014a442a078c109000e03c48d0811700f6106c57041098226045c0848b83000e0d844338a5b1972220c0068117000e016c084836102fe1ebc9818cbd073207acc9494a7244d04463d7802a80bb05fc08e405b822e001c058805d00b6045400e8111170628cc536818f94b632e44df8025110e1edc3dc8adf00e702c46bf811b0042248c4ed893d1d5201ca088c1e3022a017400386c510ca02ec52d8a5914c6038c65c89bf1a9a284c0884115822e396457881fb1cb2078c003811715e201740c7819908363d2202dc113001a045c003805d02122e0c4348a5900b6298c5098d4d14b626fc65c811101c6220a088c007001a0da40db88831a7602ac443867b0b2204544ad82770c4a146c483405d822e001c088800d00ba064c578405d80ba045c0fdcb8310d229646378a5b1972045c0038add15ca2bac206940f168a5074046405d83c6045c0038111001a01ac0a58193000e1b1408b80b115e2063c7a4867f10ca5b4419380f7197a103405d83f308321ee402e414b800e396406b406b822e001c006817f02962e0c03540078002001a001c2c9000507de254800283e30b5400141ef86fa000a0f6c66d000507aea30800283d30c8c00141e79936000a0f2c2470005078e70f800283bf0ba400140a7814e000a009c013000507767c0800283b72d1c00141d99d22000a0ebc2fb000501be037821283ab2f4400141038206000a0e9d0fb000507466a18002839f137c00140b98172000a0e6d0df0005072e50a800283935d3400141c7a7de000a0e2d28b0005070e7e18002837b263400141bb9682000a0dcc5030005012e0258002836b55d400141b39cf2000a0d8d4b9000506be76d8002835701bc4d541a9adaa000a0d3d6c30005069619b800283475db4001419f80de56c20cbd3b1000506569d980028323294c001418d9e56000a0c5cce70005061e6a08002811302240014087810e000a041c083000506165d5800283030cc4001417f85f2000a039c06f00e505ee1e3800282cf0f24001415d877e000a09cc1db000504c60ec8002825f072c00141258696000a091c3510005042600181170319001e003806080ef000c17c80eb1db62f22032c0030c06021cb41859b00ca127ca6e403f800605442ce8e78800f000c0068117000e01dc2c181250246044c70f870b103a00fc08441258006387c3fd8789025100fe08b8b83016241cc092803f10d104a600187c324ae02e499b403f80de162c006836914b633d463d8cb9137e220c443941d04ee00fa092caad0ece2c92084c0030246001c70f81171706044c40e80b10212219a01fd0b109b6148428d85b9252200fc1204123801a001c03b87890272039e359803481bb045c56e40778006003408b800701ba387c5c1811300ed037600181691c3e0be43e18151019e04f4073859d27de368cadc4007800e0182011cb251b86008a00bc0030b46032cc3f4007800e005c06e8af1022e2e0c091812f14d9048e08b8b832b6a36ac52d8a6114b2278c5178c6f15ce045c5c18cbf04ee2b746e183b5032e2ba206ec003000e003406780350b4e1acc9d8825d251500d600182f900690356556876d164500d6067815102cd001e578811702d2005c40e80dd1706001c09880b12b6a048a011c3b5032d001e08b8b83000e1cdc094886914b629644df8c6f1a9a2b9406a8ae0800f045c5c180b1001a36ac52d8a5914c632e46378d4d1426001c2ad852d0542228c5728ae111062b9c01a8591243e0e92003c003010e36dcb4184992762001cb618023024a47840ef40dd822e05a400b814f0efa03720a7d5b5017b00340a88156816b053c557407b80f62c3a02dc003010e032c309997f0ba217d42fd848f00525b0c0e7860909fd005e030805b02ba05ec00187970b06186400b84f508fe02d400682f921f602f48ca8c7b14b60e1a0bdc003001a0be487d881d02f302c4091c8650213296c0208ade80b705745788003022e06340848ae5103a19fc091805b15b90576030815d001a05de00182f92daa033c0a886b302cf167430880a10a122c7a022c5bf0089054600180cf02a1055e001886514b231bc00680cf05f2167473d928b136e339c1f58ced0826229c1c581590fca055a0aecaf10f2e045c0adc16901bb000c00680cf02a2000c00680cf05f2167406e928b136e339c6768413071605643d181578a221e840b1821e82a309948f093b10f8e0c3a084c003022e063456f40dd800600341cc93b10afe003406787c70a12212c1c587e50cf23382062cc7b1972030a021c0030b2a0efc17c80c4801b003402181a1008600345c180031c3e054205ecb250ebe2c8a021c00d017a)))) (q (q (ReplayFast.packedGroup 6 0x47c3df844b009500b6432801719ea0384596402182fe032c0a080cf032e00840e2401b803600140038569001a05fc4f18cbf0f5e0e649cd9227004364a40d2401b800e0014006900500b605740bf8fdb002a56e401c89e30f5e518c53c81c903ee06440ef9929007a1ea42a896f0802b05740e7840102dd00160028e59002a005e2c5800d06d221940288cbd1ce6296c1da83b318f632e44df927311061484010890713b6256c94884610091005600a8ade800b035c026801500d6080c006881d008a01a4003886514b6298451789bf197231ec52c800d06d2005c00e9273110e015c00d941d076616cc44180630a420ef48588021120e001475b925313b6256c016854b00e501ae06b85d7009a00541018007103a01acb8c8a5b14c231ec65c89bf145e01142c58887110609dc020805124e64654a0e80630a4242c4256892324a61c44242819d139e36f43a38ae8808b001c5488b09165a2c8c0228b2480e713f40a1406b801a0134034c15102ae2bc2026c00d00b6001c00a804d15be049420b817f10ca29646378051027e019c05980a1028e1acc034919d007901464328a5b197201444414067801a001c092815d027e033c0c481850cf202fa026c04d0175016e1ff826303b1013600a8adf082e0134028c58b001a0da44328cbd1ce6296c13b852101890136006804301ad005600a800d02fe057409281db009a3f6c0f74015802a001c0d08e36802b3e9c0428014809b06e40ef4015802a2baa022c347028900560038015009a068200bc86514c229645178c6f1a9a014200ac0150406219c5308a59145e31bc6a68017009a015c028804515e1015e59a810d16d10146003800d06d22c6c5478b1116162c4c4fd94490121013600681a903b607440f481de804b3c840c34017802e2ba4006859b10ce298c5098a61145e06a43d78203000e2b740228b6115461eec37f8051197e0e641da80f3009a00945ab404d93c20132028c7bb000e2a8c014810f011203cc26889e116ae01360b69208808b0514573402589a200340bf872504ca072424985070a0237cc23e40178b3600340d4817f02ba04940ed81bb03be07bc2498d20802b1ebc1018007001a004c5b18b5b2dda005407c814516290056065817f02ba04940ed81bb0372077c2fd81ef05024e6c0df84931fdd004e065800d000e05fc0bb81a90282033c0cb81bb00520e4404485f5242d001e0308117001a05fc009875b000e01340d88b9d1465001e02280130eb6005c00a8117000e02c4006817f0f5e01340d8809b0e5a28cc057847f14b600943b78c9515590136009800708750116009805b000e00340bf81d302260d82009c0bb00a2016c08b800d0f5e02940228057037a2e0c4338a5b197226fc00980c9022e2e0c00b801500a21ec402685910f721edc5968073110d004e0438013004e04e40d3401382fe004c48181e480af005c006800700a201143d796ed0056038a026c7af1666032459e4045814a1ee43d7801700a2045c02b804d019a1a3c02281bd170628cc7438a5b0fde32e4a0e807480af02943d88017002a016c08b800d02fe021c0e98b8310ce29646378ae715c21a3c9a191f30fca29e47c5963a809b02943db8017002a045c006836916162c2465e868f103e01ba015c17f101a518c4a6401780b6045c003800d00ae005c3ad83611466296c65c991f0e5a1cbc24d8139032e1acc0158028802f045c02b8b83002e38da015c0fb0106060c0994017814a01ac02d811700ae28cc52d8a65122632e45c1800d1cb2014436580b10f5e1edc3dc801716361554a0e82c7005e00ac4838197026a04044b1818b02e23a3200bc11700b6005c02b8b831466029456f87b914b631ec52c8c6f19720334c8d804d00cd01ae72c80a5018201ac57840c1802a016c00b8007022e015c5198a5b14b231bc65c8b831cb246b4b7687b10f722c44599941d168a019a035c0d900d6015c06e88650b12395452d8a5918f632e46378d4d282a499c8f38ee50182037408b886514b235342c48c6f1dca296c65c91e71caa31ec933941514c2291c02d86cb001a0da455581ab058645dc63387ef0419037600a81171666571c72540d980ae016c00b8117029238da035c057022e001c0858e3680af001c028800d02fe048c0ee843b1cb2015c052806b15e2033443285891caa296c52c8c7b197231bc6a6941524ce479c77280c101b9033600a8ae080d7016c00b8ade80a3014403580ba81832d141694051800e0144362406b802a045c02b806b170628cc52d89bf018200740bc87b70f7232fc039806b15bd0306035811700ae28cc5c18e59014a1ee4578801514b631ec52c8c6f1972045c003985515be2b84c8d86990b12013409340a5800e2baa035c057008a01dc006405783c601160039066802b016c035801500d6001c022805183c60192022c045022e01445c18e3680a30114006806b02fe015c0f34045808a03c40354045800e0144022806581b20412022c0b1001a045c003805b00d61ebc022806501ee1edc0288b8310ce296c4df8cbf04ee2b7c2c5807280eb219c52c8c6f023101566e1805480a3078c03540458c0605fc72c85bf02fa01142d386b3032e075409c8d9b034e489c06082590be61ccc23881c6808b16542df860302fe011430680510dee1bcc07d85250aa2065c0ea80290072) (ReplayFast.packedGroup 6 0x29ac50586d1202a49cc4438c111105004e0028737012e21a2008c00d000a003c07a888314d631bc033400f8022003c003843700262b7476e8a8a802700140778ae48023004c007c025000b0014001800f02a61d8c3b38155020e04aa007c0050006003c0328131002210a4006817f005621a49af8a6d14b60e643d78c7b0302028c045400f801e001400a801b80061d6c003800d01721f0c3eb813d032e00a41738102802b041c002400f80060014006818d00ca05743ad805b017203ac3e187d7035e04f40148103002a003c01c8185086a04da008c011000a000c3ad8007001a05fc01f81ca8023007c002400b90d2296c65c8c7b000600340048041232a221c44180110a421c549584005812a000e030800b003600340018e59000a001c0bf971914b631ec73d81ed00be49cc56f400b80360014003800d02fe007401781ed0112011c0e5921d005204e412e8027051a08fc005402f832e059c023401d8036000c000800d02fe524c72c800710ca296c52c8a63137e353450981a115d62b74a0780990e82241c4ad807d000e00341b48a9301562a5a00dc005006200744338a5b197231ec0018e59082e00bc00d8099001a0da405d87b901862b7a018c00d0006100c018402f8002000e0308003000a00ae00e8007034100760068007031a401200dc035164d000e5788005005600cc39b8867001a000c00d802f003a00dc5158773020e1fec10e91b30252130c3aa401d90ce296c65c8c7b001a0da404c801d16122c2c443806f110500764338a5918de1d0400e402f800a219c0158003003629646378add0e8203fc575801da81e015200dc033000e003401e802100860b9c0d180270b3a006c01786b3032e00a407d801c8037298c5098a5918de296c65c8c7b15d601145a2940f00b23da400d816b0119011603d8b08808703442ce81b2807f059c04481ec807b1dcc08387c3001205a40384003800a00ac006886714b632e463d8369082e00ec0018aeb013200f4015804f000900c60ae817f1e662532001c00d0062000a01dc17f025a28ac3b987c30ff608748d980030f4a1d547bd8b99012500ce006800702fe4994a4980d1034606bc13281f905ce073c01c815d0d3a478409081d680572bc4015886714b231bc002800d02fe00cc430803b0b56615201ecadf110e220c13b80c2807705fc2ce81af04ca03ac0f9803f031a065c9134033807a00ac4338a5918de00ec5308a4714b632e45758add0e822d14574803300e900ee01e886714b632e463d800d06d2105c01d8adf110e220c13b80e9006900ee002803d0076036a01ec02b10ce29646378005001a1654c2a867915d6010c01e83eb0101010e28487cd05024ed41c592f10c1100fe3e6830e807b065c0bf818b071e03ecc8c402b807a001c015886714b632e463d8005001a05fc01f8887073202b40f64027804e04e40ca403d95be03fc002402b8056003420b881d007e00d64338a5b197231ec00683690b16221c18f8e37232a2f8c016c521033d00ae56f8005003f00340c680768023162c5f1400981ce05ec0bf80cf23f6039a002c061000a004401a8e58800b00340088005003e39640bf802b101a25340e0900d039a102c004401f8002004200ec17f003d0046008803c802f296c65c8042802301140038011005a21940d08a5918de012400e8aeb15ba005c72a874107660154596404990ca296c65c8883001a0014024859d008a001c01681a102fe1ebc0889303020232fc1cc92271ef20e4412e80530716056435985090a22058c09d404982fe04bc0fa998e808b0014016886514b632e420b8adf00a2010e006991f000500f60088aeb15ce001c8028e4a805b0084006817f29260044002873710ca296c52c8cb917ba02a2010c05d001900460108011005a00d600b8ade805b02f421b40238ff60fa4481860b018e13841ec40218022004c006817f000a524c40e8737000e10dcb8c809f14b1004e006801300410046002802310ca296440e8737001a1fec1f48011005a039c00b8b2d021a2c72016c011000e00d400c80050046105c006802d04e6033c0c284e12339004601a80050ff6219452d8cb9001a647c0ae84e528c6004201ac02310ca29646378adf002e019a012c00d02ba001c0bf877f03760b840e1815f014e467447480250721008e0068005000e1fec0b0900500620fa40f89463233a077c04481e0803b005c8d6400b82fe0692002c005000e002c8028aeb1f4e278a005c0010016035a00dc38d00f1002e00280070036002c011801d006a219400b8a5b14b22a445918b25155a2c74811819a806b001c0028b2d157e2d845b48aa3029a2cf4ab08d6718ea1bfc243848500da018c52d8a6114b24c5450f890f145e353438e931725ea1a340798b9e804700340678023006a01243594023808600340a8859d000e006c0058005082e057402d8189028e40140728daa8017006c0028007007a15a46d58a5b14c229645178c6f0016278c65f8277002e2c2459680231645002e00680cf008a002c024c17b04ba0712022c03d0087001400385691b56296c5318a13197220740218abf16c22da45518b5716362104338816d0f82507436b85412415010e002814e807b0014518800d02ba001400d8417008600b406f88e900b6001c0bf8a5b1972220c05b85830bfe56e401c80d30df6)) (q (ReplayFast.packedGroup 3 0x6a005c001009e0012000c00900060d84000800900062bc40b98361000a001c92a801101aa004c2b4800b10d202d453180450eda284cb668bce80270024001801101aa001c002836115e205cc802800b10d2004c00b40118012000c1b0800515e205cc0038019001a00848028023002500260028007001a00240c681bd28261ebc5ce40098012023a007c883232a046c0164009820e00040048011000a003c21b9255103a001439b80072826296408681a115ba2b7c5498edd00162b92004c01100061d6c00684370012056a008c00d000a003c56f815d01da00442c5881d001a05fc1b4843700262b9403f867f13ca) (q (ReplayFast.packedGroup 2 0x184001875b000e00240008005001a15a44348a5b18f632e400580fd110500360038009200a105c002800d06d221a452d8c7b1972002c443800f24e5002e006817f02ca0042002c0050016002404e8002802300140048003015e001c802800110d2296c005875b15d635c460e400580020024002800d0076) (ReplayFast.packedGroup 0 0xa5e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h44 h46 h53 h58 h59 h61 h64 h91 h100 h113 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u117 := (R (R (R Z4072 u27 27) u53 53) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u117 Z2836 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z950 u67 67) u91 91),Z3739,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1563,Z2255⟩,⟨⟨Z457,Z3158,Z457,Z457⟩,⟨(R u70 Z1095 70),Z3884,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,Z2386⟩,⟨⟨Z622,Z3323,Z622,Z622⟩,⟨(R u121 Z1261 121),Z4086,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1879,(R u57 Z2496 57)⟩,⟨⟨Z777,Z3519,Z777,Z777⟩,Z1457,Z2051,(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2862,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z978,Z3778,Z978,Z978⟩,Z1599,Z2276⟩,⟨⟨Z501,Z3211,Z501,Z501⟩,⟨(R u7 Z1130 7),Z4030,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1744 u66 66),Z2409⟩,⟨⟨(R u70 Z664 70),Z3373,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1301,Z4115,Z1301,Z1301⟩,(R u6 Z1924 6),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z811 1),Z3591,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1485,(R u121 Z2100 121),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2897,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z997,Z3826,Z997,Z997⟩,Z1624,Z2320⟩,⟨⟨Z556,(R (R Z3263 u123 123) u125 125),Z556,Z556⟩,⟨Z1174,(R (R Z4048 u27 27) u91 91),Z1174,Z1174⟩,(R Z1798 u67 67),Z2429⟩,⟨⟨(R u7 Z700 7),Z3418,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1391,Z4133,Z1391,Z1391⟩,(R u7 Z1967 7),(R Z2615 u59 59)⟩,⟨⟨Z860,Z3623,Z860,Z860⟩,Z1509,Z2152,(R Z2777 u53 53)⟩⟩,⟨⟨⟨Z424,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),Z424,Z424⟩,⟨(R u117 Z1043 117),Z3862,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u1 Z1647 1),Z2367⟩,⟨⟨Z579,Z3306,Z579,Z579⟩,⟨Z1207,(R (R Z4067 u27 27) u91 91),Z1207,Z1207⟩,(R u100 Z1841 100),Z2468⟩,⟨⟨Z739,Z3470,Z739,Z739⟩,⟨(R Z1423 u91 91),Z4152,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u71 Z2003 71),Z2651⟩,⟨⟨(R Z895 u66 66),Z3690,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1529,(R (R Z2194 u44 44) u59 59),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,Z3757,Z956,Z956⟩,Z1575,Z2259⟩,⟨⟨Z466,(R (R (R Z3183 u46 46) u58 58) u61 61),Z466,Z466⟩,⟨(R u70 Z1102 70),Z4016,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1715 u2 2) u36 36),Z2390⟩,⟨⟨(R Z630 u69 69),Z3328,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1275,Z4091,Z1275,Z1275⟩,(R u117 Z1886 117),(R Z2511 u53 53)⟩,⟨⟨(R Z786 u72 72),Z3545,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1466,(R u57 Z2067 57),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2875,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z982,Z3784,Z982,Z982⟩,(R Z1611 u64 64),(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1146 71),Z4034,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1768 u3 3) u36 36),Z2413⟩,⟨⟨(R u70 Z673 70),Z3380,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1312,Z4120,Z1312,Z1312⟩,(R u70 Z1940 70),Z2583⟩,⟨⟨(R u65 Z826 65),Z3598,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1490,(R u121 Z2107 121),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨Z391,Z2903,Z391,Z391⟩,⟨Z1001,Z3830,Z1001,Z1001⟩,Z1629,(R Z2327 u125 125)⟩,⟨⟨Z561,Z3294,Z561,Z561⟩,⟨(R Z1184 u8 8),Z4053,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u100 Z1829 100),Z2433⟩,⟨⟨(R u7 Z706 7),Z3425,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1395,Z4138,Z1395,Z1395⟩,(R u7 Z1974 7),(R Z2619 u59 59)⟩,⟨⟨Z872,Z3641,Z872,Z872⟩,Z1513,Z2161,(R u117 Z2783 117)⟩⟩,⟨⟨⟨Z431,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z431,Z431⟩,⟨Z1057,Z3868,Z1057,Z1057⟩,(R u1 Z1655 1),Z2372⟩,⟨⟨Z596,Z3310,Z596,Z596⟩,⟨(R Z1214 u72 72),(R (R Z4071 u27 27) u91 91),(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u100 Z1845 100),Z2472⟩,⟨⟨Z752,Z3489,Z752,Z752⟩,⟨Z1428,Z4157,Z1428,Z1428⟩,Z2013,Z2658⟩,⟨⟨Z902,Z3710,Z902,Z902⟩,Z1533,Z2214,Z2812⟩⟩⟩,⟨⟨⟨⟨Z141,(R u117 Z2845 117),Z141,Z141⟩,⟨Z966,Z3761,Z966,Z966⟩,(R Z1583 u91 91),(R u100 Z2263 100)⟩,⟨⟨(R Z472 u66 66),Z3200,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1113 7),Z4021,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1722 100),Z2395⟩,⟨⟨(R u6 Z635 6),Z3337,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1286,Z4095,Z1286,Z1286⟩,(R u117 Z1895 117),Z2547⟩,⟨⟨(R Z791 u72 72),Z3553,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1477 u125 125),(R u57 Z2076 57),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z2884 u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z988,Z3799,Z988,Z988⟩,Z1616,Z2303⟩,⟨⟨Z527,Z3245,Z527,Z527⟩,⟨(R u71 Z1153 71),Z4039,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1775 100),Z2418⟩,⟨⟨(R u70 Z679 70),Z3386,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1320 u122 122),Z4124,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1947 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z840 u113 113),Z3610,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1494,Z2126,Z2764⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2909,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1009,Z3837,Z1009,Z1009⟩,Z1634,Z2358⟩,⟨⟨Z567,Z3298,Z567,Z567⟩,⟨Z1191,Z4057,Z1191,Z1191⟩,(R u100 Z1833 100),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u71 Z721 71),Z3437,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1415,Z4143,Z1415,Z1415⟩,(R u71 Z1988 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z878,Z3651,Z878,Z878⟩,Z1518,(R Z2167 u122 122),(R u117 Z2787 117)⟩⟩,⟨⟨⟨Z440,Z3096,Z440,Z440⟩,⟨(R u6 Z1071 6),Z3876,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),Z2378⟩,⟨⟨Z607,Z3314,Z607,Z607⟩,⟨(R u57 Z1226 57),(R (R Z4076 u27 27) u91 91),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1849 100),Z2481⟩,⟨⟨(R Z761 u8 8),Z3505,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1449,Z4165,Z1449,Z1449⟩,(R (R Z2034 u8 8) u36 36),(R Z2673 u36 36)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3716,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1538,(R Z2220 u123 123),Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2850,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z973,Z3767,Z973,Z973⟩,Z1588,(R u100 Z2267 100)⟩,⟨⟨Z481,(R (R Z3207 u122 122) u125 125),Z481,Z481⟩,⟨(R u7 Z1124 7),Z4025,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1730 100),Z2401⟩,⟨⟨(R u6 Z647 6),Z3352,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1294 u58 58),Z4100,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1912 6),Z2560⟩,⟨⟨(R u1 Z802 1),Z3568,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1481,(R u57 Z2083 57),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2890,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z992,Z3817,Z992,Z992⟩,Z1620,Z2311⟩,⟨⟨(R Z552 u44 44),(R (R Z3258 u123 123) u125 125),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1163,Z4044,Z1163,Z1163⟩,Z1783,Z2422⟩,⟨⟨(R u7 Z691 7),Z3412,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1387,Z4129,Z1387,Z1387⟩,Z1952,Z2597⟩,⟨⟨Z852,Z3615,Z852,Z852⟩,Z1500,(R (R Z2142 u46 46) u58 58),Z2768⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u57 Z2927 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1035,Z3858,Z1035,Z1035⟩,Z1638,Z2362⟩,⟨⟨Z575,Z3302,Z575,Z575⟩,⟨Z1198,Z4062,Z1198,Z1198⟩,(R u100 Z1837 100),Z2463⟩,⟨⟨(R u71 Z729 71),Z3445,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1419,Z4147,Z1419,Z1419⟩,(R u71 Z1997 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z886,Z3666,Z886,Z886⟩,Z1523,Z2181,Z2792⟩⟩,⟨⟨⟨Z450,(R (R Z3100 u122 122) u123 123),Z450,Z450⟩,⟨(R u70 Z1086 70),Z3880,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1681 65),Z2382⟩,⟨⟨Z613,Z3318,Z613,Z613⟩,⟨(R u121 Z1249 121),Z4081,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1853,Z2485⟩,⟨⟨Z769,Z3512,Z769,Z769⟩,(R Z1453 u61 61),(R u100 Z2043 100),Z2677⟩,⟨⟨Z937,Z3722,Z937,Z937⟩,Z1550,(R u100 Z2251 100),(R Z2832 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,Z3750,Z951,Z951⟩,Z1564,Z2256⟩,⟨⟨Z459,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z459,Z459⟩,⟨(R u70 Z1097 70),Z3885,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1699,Z2387⟩,⟨⟨Z625,Z3324,Z625,Z625⟩,⟨(R Z1263 u91 91),Z4087,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1880,(R u57 Z2497 57)⟩,⟨⟨Z778,Z3521,Z778,Z778⟩,Z1460,(R u100 Z2054 100),Z2682⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2863,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,Z3780,Z979,Z979⟩,Z1601,Z2289⟩,⟨⟨Z504,Z3231,Z504,Z504⟩,⟨(R u71 Z1139 71),Z4031,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,Z2410⟩,⟨⟨(R u70 Z667 70),Z3375,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1303,Z4116,Z1303,Z1303⟩,(R Z1926 u46 46),(R Z2567 u58 58)⟩,⟨⟨Z814,Z3593,Z814,Z814⟩,Z1486,(R u121 Z2102 121),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2899,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z998,Z3827,Z998,Z998⟩,Z1626,(R Z2323 u125 125)⟩,⟨⟨Z557,Z3291,Z557,Z557⟩,⟨Z1176,Z4049,Z1176,Z1176⟩,(R u100 Z1826 100),Z2430⟩,⟨⟨(R u7 Z701 7),Z3420,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1392,Z4134,Z1392,Z1392⟩,(R u7 Z1968 7),(R Z2616 u59 59)⟩,⟨⟨Z863,Z3632,Z863,Z863⟩,Z1510,Z2154,(R u117 Z2780 117)⟩⟩,⟨⟨⟨Z425,Z3052,Z425,Z425⟩,⟨(R u117 Z1045 117),Z3863,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u1 Z1649 1),Z2368⟩,⟨⟨Z580,Z3307,Z580,Z580⟩,⟨(R Z1210 u72 72),(R (R Z4068 u27 27) u91 91),(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u100 Z1842 100),Z2469⟩,⟨⟨Z745,Z3472,Z745,Z745⟩,⟨(R Z1424 u91 91),Z4154,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u71 Z2004 71),Z2652⟩,⟨⟨(R Z896 u66 66),Z3696,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1530,(R (R Z2195 u44 44) u59 59),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,Z3758,Z962,Z962⟩,Z1576,(R u100 Z2260 100)⟩,⟨⟨(R Z468 u66 66),(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1103 70),(R (R Z4017 u27 27) u91 91),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1716 u2 2) u36 36),Z2392⟩,⟨⟨(R Z631 u69 69),Z3331,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1277,Z4092,Z1277,Z1277⟩,Z1889,Z2541⟩,⟨⟨(R Z787 u72 72),Z3546,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1468,(R u57 Z2070 57),Z2686⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2880 u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z983,Z3786,Z983,Z983⟩,(R Z1612 u64 64),(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R (R Z3235 u61 61) u64 64),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u71 Z1148 71),Z4035,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1769 u3 3) u36 36),Z2414⟩,⟨⟨(R u70 Z674 70),Z3382,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1317 u122 122),Z4121,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1941 70),Z2586⟩,⟨⟨(R u65 Z830 65),Z3602,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1491,(R u121 Z2109 121),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2906,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1002,Z3831,Z1002,Z1002⟩,Z1630,(R Z2328 u125 125)⟩,⟨⟨Z564,Z3295,Z564,Z564⟩,⟨(R Z1186 u8 8),Z4054,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u100 Z1830 100),Z2435⟩,⟨⟨(R u71 Z714 71),Z3427,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1412,Z4139,Z1412,Z1412⟩,(R u7 Z1976 7),Z2626⟩,⟨⟨Z873,Z3642,Z873,Z873⟩,Z1514,(R Z2164 u122 122),(R u117 Z2784 117)⟩⟩,⟨⟨⟨Z433,(R (R (R Z3076 u44 44) u58 58) u59 59),Z433,Z433⟩,⟨(R u6 Z1060 6),Z3873,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1656 1),Z2374⟩,⟨⟨Z599,Z3311,Z599,Z599⟩,⟨Z1216,(R (R Z4073 u27 27) u91 91),Z1216,Z1216⟩,(R u100 Z1846 100),Z2473⟩,⟨⟨Z755,Z3491,Z755,Z755⟩,⟨Z1431,Z4162,Z1431,Z1431⟩,Z2019,Z2660⟩,⟨⟨Z905,Z3712,Z905,Z905⟩,Z1534,(R Z2217 u123 123),Z2813⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R u117 Z2846 117),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z967,Z3762,Z967,Z967⟩,(R Z1585 u91 91),(R u100 Z2264 100)⟩,⟨⟨(R Z473 u66 66),Z3204,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1116 7),Z4022,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,Z2396⟩,⟨⟨(R u6 Z638 6),Z3339,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1291 u58 58),Z4096,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1900 u69 69),Z2551⟩,⟨⟨Z792,Z3563,Z792,Z792⟩,(R Z1478 u125 125),(R u57 Z2078 57),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z2885 u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z989,Z3810,Z989,Z989⟩,Z1617,Z2304⟩,⟨⟨Z528,Z3246,Z528,Z528⟩,⟨(R u71 Z1155 71),Z4040,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1777 100),Z2419⟩,⟨⟨Z682,Z3388,Z682,Z682⟩,⟨(R Z1321 u122 122),Z4125,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1949 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z845,Z3611,Z845,Z845⟩,Z1496,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2765⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2910,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3840,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1635,Z2359⟩,⟨⟨Z569,Z3299,Z569,Z569⟩,⟨Z1193,Z4059,Z1193,Z1193⟩,(R u100 Z1834 100),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3439,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1416,Z4144,Z1416,Z1416⟩,(R u71 Z1991 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z880,Z3661,Z880,Z880⟩,Z1519,(R Z2168 u122 122),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3097,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1073 6),Z3877,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),Z2379⟩,⟨⟨Z609,Z3315,Z609,Z609⟩,⟨(R u57 Z1234 57),Z4077,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1850 100),Z2482⟩,⟨⟨(R Z763 u8 8),Z3508,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨(R Z1450 u61 61),Z4166,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u100 Z2038 100),Z2674⟩,⟨⟨Z925,Z3718,Z925,Z925⟩,Z1543,(R Z2221 u123 123),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2857,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z975,Z3769,Z975,Z975⟩,Z1590,Z2268⟩,⟨⟨Z487,(R Z3208 u125 125),Z487,Z487⟩,⟨(R u7 Z1126 7),Z4026,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1731 100),Z2404⟩,⟨⟨(R u6 Z650 6),Z3353,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1295 u58 58),Z4101,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1915 6),(R Z2562 u58 58)⟩,⟨⟨(R u1 Z804 1),Z3569,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1482,(R u121 Z2093 121),Z2695⟩⟩,⟨⟨⟨Z368,Z2892,Z368,Z368⟩,⟨Z993,Z3818,Z993,Z993⟩,Z1621,Z2313⟩,⟨⟨(R Z553 u44 44),(R (R Z3259 u123 123) u125 125),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1168,Z4045,Z1168,Z1168⟩,Z1784,Z2424⟩,⟨⟨(R u7 Z694 7),Z3413,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1388,Z4130,Z1388,Z1388⟩,Z1958,Z2600⟩,⟨⟨Z854,Z3616,Z854,Z854⟩,Z1502,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2770⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u57 Z2928 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u117 Z1037 117),Z3859,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1639,Z2363⟩,⟨⟨Z576,Z3303,Z576,Z576⟩,⟨Z1200,(R (R Z4063 u27 27) u91 91),Z1200,Z1200⟩,(R u100 Z1838 100),Z2464⟩,⟨⟨(R u71 Z730 71),Z3446,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1420,Z4149,Z1420,Z1420⟩,(R u71 Z1999 71),Z2647⟩,⟨⟨Z889,Z3670,Z889,Z889⟩,Z1525,Z2188,Z2793⟩⟩,⟨⟨⟨Z451,(R (R Z3101 u122 122) u123 123),Z451,Z451⟩,⟨(R u70 Z1089 70),Z3881,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1684 65),Z2383⟩,⟨⟨Z616,Z3319,Z616,Z616⟩,⟨(R u121 Z1251 121),Z4082,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1857,Z2486⟩,⟨⟨Z771,Z3514,Z771,Z771⟩,(R Z1454 u61 61),Z2045,Z2678⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3733,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1555 u27 27),Z2252,(R u117 Z2833 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2838,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z3754,Z952,Z952⟩,Z1569,(R u100 Z2257 100)⟩,⟨⟨Z460,(R (R (R Z3180 u58 58) u61 61) u64 64),Z460,Z460⟩,⟨(R u70 Z1099 70),Z3886,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,Z2388⟩,⟨⟨(R Z627 u69 69),Z3325,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1269,Z4088,Z1269,Z1269⟩,(R u117 Z1881 117),(R u57 Z2502 57)⟩,⟨⟨Z781,Z3522,Z781,Z781⟩,Z1462,(R Z2061 u72 72),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2865,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z980,Z3782,Z980,Z980⟩,(R Z1609 u64 64),(R (R Z2297 u46 46) u61 61)⟩,⟨⟨Z507,(R (R (R Z3232 u59 59) u61 61) u64 64),Z507,Z507⟩,⟨(R u71 Z1142 71),Z4032,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1760,Z2411⟩,⟨⟨(R u70 Z668 70),Z3376,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1306,Z4117,Z1306,Z1306⟩,(R u70 Z1935 70),Z2579⟩,⟨⟨(R u65 Z821 65),Z3595,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,(R u121 Z2104 121),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2900,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z999,Z3828,Z999,Z999⟩,Z1627,(R Z2325 u125 125)⟩,⟨⟨Z559,Z3292,Z559,Z559⟩,⟨Z1178,Z4050,Z1178,Z1178⟩,(R u100 Z1827 100),Z2431⟩,⟨⟨(R u7 Z703 7),Z3422,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1393,Z4136,Z1393,Z1393⟩,(R u7 Z1971 7),Z2617⟩,⟨⟨(R Z866 u2 2),Z3633,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1511,Z2156,(R u117 Z2781 117)⟩⟩,⟨⟨⟨Z427,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z427,Z427⟩,⟨(R u117 Z1048 117),Z3864,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u1 Z1650 1),Z2369⟩,⟨⟨Z590,Z3308,Z590,Z590⟩,⟨(R Z1212 u72 72),(R (R Z4069 u27 27) u91 91),(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u100 Z1843 100),Z2470⟩,⟨⟨Z746,Z3475,Z746,Z746⟩,⟨(R Z1425 u91 91),Z4155,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2005,Z2654⟩,⟨⟨(R Z897 u66 66),Z3707,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1531,(R Z2196 u59 59),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u117 Z2843 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z963,Z3759,Z963,Z963⟩,(R Z1581 u91 91),Z2261⟩,⟨⟨(R Z469 u66 66),Z3198,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1105,Z4018,Z1105,Z1105⟩,(R u100 Z1720 100),Z2393⟩,⟨⟨(R Z632 u69 69),Z3333,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1281,Z4093,Z1281,Z1281⟩,(R u117 Z1890 117),Z2542⟩,⟨⟨(R Z789 u72 72),Z3548,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1471,(R u57 Z2072 57),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z2881 u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z985,Z3787,Z985,Z985⟩,(R Z1613 u64 64),(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R (R Z3236 u59 59) u64 64),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u71 Z1150 71),Z4037,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1773 100),Z2415⟩,⟨⟨(R u70 Z676 70),Z3384,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1318 u122 122),Z4122,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1944 70),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z832 65),Z3603,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1492,Z2112,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2907,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1003,Z3833,Z1003,Z1003⟩,Z1632,Z2356⟩,⟨⟨Z565,Z3296,Z565,Z565⟩,⟨(R Z1187 u8 8),Z4055,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u100 Z1831 100),Z2444⟩,⟨⟨(R u71 Z717 71),Z3430,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1413,Z4140,Z1413,Z1413⟩,(R u7 Z1977 7),Z2627⟩,⟨⟨Z875,Z3644,Z875,Z875⟩,Z1516,Z2165,(R u117 Z2785 117)⟩⟩,⟨⟨⟨Z434,(R (R (R Z3078 u44 44) u58 58) u64 64),Z434,Z434⟩,⟨(R u6 Z1063 6),Z3874,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1659 1),Z2376⟩,⟨⟨(R Z601 u5 5),Z3312,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1223 57),(R (R Z4074 u27 27) u91 91),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1847 100),Z2475⟩,⟨⟨Z758,Z3500,Z758,Z758⟩,⟨Z1434,Z4163,Z1434,Z1434⟩,Z2025,Z2662⟩,⟨⟨Z911,Z3713,Z911,Z911⟩,Z1536,Z2218,Z2814⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R u117 Z2847 117),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z969,Z3763,Z969,Z969⟩,(R Z1586 u91 91),Z2265⟩,⟨⟨Z474,(R (R Z3205 u122 122) u125 125),Z474,Z474⟩,⟨(R u7 Z1118 7),Z4023,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,Z2398⟩,⟨⟨(R u6 Z641 6),Z3341,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1292 u58 58),Z4098,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1905,Z2553⟩,⟨⟨(R u1 Z795 1),Z3564,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1479 u125 125),(R u57 Z2080 57),Z2691⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2887,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z3811,Z990,Z990⟩,Z1618,Z2306⟩,⟨⟨Z532,Z3247,Z532,Z532⟩,⟨(R u71 Z1156 71),Z4041,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1778 100),Z2420⟩,⟨⟨Z686,Z3390,Z686,Z686⟩,⟨Z1375,Z4126,Z1375,Z1375⟩,(R u70 Z1950 70),(R Z2593 u122 122)⟩,⟨⟨Z847,Z3613,Z847,Z847⟩,Z1497,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2766⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2911,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1032,Z3841,Z1032,Z1032⟩,Z1636,Z2360⟩,⟨⟨Z570,Z3300,Z570,Z570⟩,⟨Z1194,Z4060,Z1194,Z1194⟩,(R u100 Z1835 100),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3441,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1417,Z4145,Z1417,Z1417⟩,(R u71 Z1993 71),(R Z2643 u113 113)⟩,⟨⟨Z882,Z3663,Z882,Z882⟩,Z1520,(R Z2169 u122 122),Z2790⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3098,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1074 6),Z3878,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1675 65),Z2380⟩,⟨⟨Z610,Z3316,Z610,Z610⟩,⟨(R u57 Z1235 57),Z4079,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1851 100),Z2483⟩,⟨⟨Z766,Z3509,Z766,Z766⟩,⟨(R Z1451 u61 61),Z4167,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2040,Z2675⟩,⟨⟨Z928,Z3719,Z928,Z928⟩,Z1544,(R Z2222 u123 123),(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2859,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z976,Z3775,Z976,Z976⟩,Z1593,(R u100 Z2269 100)⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z3209 u122 122) u125 125),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u7 Z1127 7),Z4028,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1733 100),Z2406⟩,⟨⟨(R Z656 u46 46),Z3357,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨Z1298,Z4113,Z1298,Z1298⟩,(R u6 Z1918 6),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z806 1),Z3570,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1483,(R u121 Z2096 121),(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2893,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z994,Z3823,Z994,Z994⟩,Z1622,Z2315⟩,⟨⟨Z554,(R (R Z3260 u123 123) u125 125),Z554,Z554⟩,⟨Z1170,Z4046,Z1170,Z1170⟩,Z1786,Z2425⟩,⟨⟨(R u7 Z695 7),Z3415,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1389,Z4131,Z1389,Z1389⟩,(R u7 Z1962 7),Z2606⟩,⟨⟨Z856,Z3619,Z856,Z856⟩,Z1505,Z2147,Z2771⟩⟩,⟨⟨⟨Z417,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z417,Z417⟩,⟨(R u117 Z1039 117),Z3860,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1640,Z2365⟩,⟨⟨Z577,Z3304,Z577,Z577⟩,⟨Z1202,(R (R Z4064 u27 27) u91 91),Z1202,Z1202⟩,(R u100 Z1839 100),Z2466⟩,⟨⟨(R u71 Z732 71),Z3456,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1421,Z4150,Z1421,Z1421⟩,(R u71 Z2000 71),Z2648⟩,⟨⟨(R Z892 u66 66),Z3672,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1526,(R (R Z2191 u44 44) u59 59),Z2794⟩⟩,⟨⟨⟨Z453,(R (R Z3102 u122 122) u123 123),Z453,Z453⟩,⟨(R u70 Z1091 70),Z3882,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1687 u113 113),Z2384⟩,⟨⟨Z618,Z3320,Z618,Z618⟩,⟨(R u121 Z1252 121),Z4083,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R (R Z1875 u5 5) u53 53),Z2487⟩,⟨⟨Z772,Z3515,Z772,Z772⟩,Z1455,(R u100 Z2048 100),(R u100 Z2679 100)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3735,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1560 u27 27),Z2253,(R u117 Z2834 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2839,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z953,Z3756,Z953,Z953⟩,Z1570,(R u100 Z2258 100)⟩,⟨⟨Z463,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z463,Z463⟩,⟨(R u70 Z1100 70),Z4015,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1710,Z2389⟩,⟨⟨(R Z628 u69 69),Z3327,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1274,Z4089,Z1274,Z1274⟩,(R u117 Z1884 117),(R u57 Z2503 57)⟩,⟨⟨Z784,Z3524,Z784,Z784⟩,Z1465,Z2064,Z2684⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2869,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z3783,Z981,Z981⟩,(R Z1610 u64 64),(R Z2298 u46 46)⟩,⟨⟨Z513,(R (R (R Z3233 u59 59) u61 61) u64 64),Z513,Z513⟩,⟨(R u71 Z1144 71),(R (R Z4033 u27 27) u91 91),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1763,Z2412⟩,⟨⟨(R u70 Z670 70),Z3378,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1309,Z4119,Z1309,Z1309⟩,(R u70 Z1938 70),Z2580⟩,⟨⟨(R u65 Z824 65),Z3596,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,(R u121 Z2106 121),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2902,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1000,Z3829,Z1000,Z1000⟩,Z1628,(R Z2326 u125 125)⟩,⟨⟨Z560,Z3293,Z560,Z560⟩,⟨Z1181,Z4052,Z1181,Z1181⟩,(R u100 Z1828 100),Z2432⟩,⟨⟨(R u7 Z704 7),Z3424,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1394,Z4137,Z1394,Z1394⟩,(R u7 Z1973 7),(R Z2618 u59 59)⟩,⟨⟨(R Z868 u2 2),Z3635,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1512,Z2158,(R u117 Z2782 117)⟩⟩,⟨⟨⟨Z428,(R (R (R Z3074 u58 58) u59 59) u64 64),Z428,Z428⟩,⟨(R Z1051 u69 69),Z3866,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),Z2371⟩,⟨⟨Z592,Z3309,Z592,Z592⟩,⟨(R Z1213 u72 72),(R (R Z4070 u27 27) u91 91),(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u100 Z1844 100),Z2471⟩,⟨⟨Z749,Z3483,Z749,Z749⟩,⟨(R Z1426 u91 91),Z4156,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2011,Z2656⟩,⟨⟨Z898,Z3708,Z898,Z898⟩,Z1532,Z2198,Z2811⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u117 Z2844 117),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z964,Z3760,Z964,Z964⟩,(R Z1582 u91 91),Z2262⟩,⟨⟨(R Z471 u66 66),Z3199,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨Z1110,Z4019,Z1110,Z1110⟩,(R u100 Z1721 100),Z2394⟩,⟨⟨Z633,Z3335,Z633,Z633⟩,⟨Z1283,Z4094,Z1283,Z1283⟩,(R u117 Z1892 117),Z2545⟩,⟨⟨(R Z790 u72 72),Z3550,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1476 u125 125),(R u57 Z2074 57),Z2688⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z2883 u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z986,Z3789,Z986,Z986⟩,Z1615,(R Z2302 u61 61)⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R (R Z3237 u59 59) u61 61),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u71 Z1152 71),Z4038,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1774 100),Z2416⟩,⟨⟨(R u70 Z677 70),Z3385,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1319 u122 122),Z4123,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1946 70),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u65 Z835 65),Z3608,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1493,Z2117,Z2753⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2908,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1004,Z3835,Z1004,Z1004⟩,Z1633,Z2357⟩,⟨⟨Z566,Z3297,Z566,Z566⟩,⟨(R Z1189 u8 8),Z4056,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R u100 Z1832 100),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3434,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1414,Z4141,Z1414,Z1414⟩,(R u7 Z1978 7),Z2639⟩,⟨⟨Z876,Z3645,Z876,Z876⟩,Z1517,(R Z2166 u122 122),(R u117 Z2786 117)⟩⟩,⟨⟨⟨Z437,Z3095,Z437,Z437⟩,⟨(R u6 Z1069 6),Z3875,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1661,Z2377⟩,⟨⟨(R Z602 u5 5),Z3313,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1225 57),(R (R Z4075 u27 27) u91 91),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1848 100),Z2476⟩,⟨⟨(R Z760 u8 8),Z3501,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1440,Z4164,Z1440,Z1440⟩,(R (R Z2033 u8 8) u36 36),Z2665⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3715,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1537,(R Z2219 u123 123),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z2849,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z972,Z3764,Z972,Z972⟩,Z1587,(R u100 Z2266 100)⟩,⟨⟨Z478,(R (R Z3206 u122 122) u125 125),Z478,Z478⟩,⟨(R u7 Z1120 7),Z4024,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,Z2399⟩,⟨⟨(R u6 Z644 6),Z3351,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1293 u58 58),Z4099,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1909 6),Z2557⟩,⟨⟨(R u1 Z798 1),Z3566,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1480 u125 125),(R u57 Z2081 57),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2888,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z991,Z3816,Z991,Z991⟩,Z1619,Z2307⟩,⟨⟨(R Z550 u44 44),Z3257,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1158,Z4042,Z1158,Z1158⟩,(R u100 Z1780 100),Z2421⟩,⟨⟨(R u7 Z688 7),Z3403,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1386,Z4128,Z1386,Z1386⟩,(R u70 Z1951 70),Z2594⟩,⟨⟨Z849,Z3614,Z849,Z849⟩,Z1499,(R (R Z2141 u44 44) u58 58),Z2767⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u57 Z2926 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u117 Z1034 117),Z3854,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1637,Z2361⟩,⟨⟨Z574,Z3301,Z574,Z574⟩,⟨Z1196,Z4061,Z1196,Z1196⟩,(R u100 Z1836 100),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3443,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1418,Z4146,Z1418,Z1418⟩,(R u71 Z1994 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z884,Z3665,Z884,Z884⟩,Z1522,Z2170,Z2791⟩⟩,⟨⟨⟨Z448,(R (R Z3099 u122 122) u123 123),Z448,Z448⟩,⟨(R u6 Z1077 6),Z3879,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),Z2381⟩,⟨⟨Z612,Z3317,Z612,Z612⟩,⟨(R Z1237 u27 27),Z4080,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1852,Z2484⟩,⟨⟨Z768,Z3510,Z768,Z768⟩,(R Z1452 u61 61),(R u100 Z2042 100),(R u100 Z2676 100)⟩,⟨⟨Z931,Z3721,Z931,Z931⟩,Z1549,Z2250,(R Z2830 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2860,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z977,Z3776,Z977,Z977⟩,Z1595,Z2272⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R Z3210 u122 122),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u7 Z1129 7),Z4029,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1736,Z2408⟩,⟨⟨(R u70 Z661 70),Z3372,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1300,Z4114,Z1300,Z1300⟩,(R u6 Z1921 6),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z808 1),Z3589,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1484,(R u121 Z2098 121),(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2896,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z995,Z3824,Z995,Z995⟩,Z1623,Z2317⟩,⟨⟨Z555,(R Z3261 u125 125),Z555,Z555⟩,⟨Z1172,Z4047,Z1172,Z1172⟩,Z1789,Z2427⟩,⟨⟨(R u7 Z697 7),Z3417,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1390,Z4132,Z1390,Z1390⟩,(R u7 Z1965 7),Z2613⟩,⟨⟨Z858,Z3620,Z858,Z858⟩,Z1508,Z2150,(R Z2776 u53 53)⟩⟩,⟨⟨⟨Z421,(R u121 Z2944 121),Z421,Z421⟩,⟨Z1041,Z3861,Z1041,Z1041⟩,(R u1 Z1644 1),Z2366⟩,⟨⟨Z578,Z3305,Z578,Z578⟩,⟨Z1204,(R (R Z4066 u27 27) u91 91),Z1204,Z1204⟩,(R u100 Z1840 100),Z2467⟩,⟨⟨Z735,Z3469,Z735,Z735⟩,⟨(R Z1422 u91 91),Z4151,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u71 Z2002 71),Z2649⟩,⟨⟨(R Z894 u66 66),Z3689,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1528,(R (R Z2193 u44 44) u59 59),Z2796⟩⟩,⟨⟨⟨Z454,(R Z3104 u122 122),Z454,Z454⟩,⟨(R u70 Z1093 70),Z3883,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1693,Z2385⟩,⟨⟨Z619,Z3321,Z619,Z619⟩,⟨(R u121 Z1260 121),Z4084,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R (R Z1876 u5 5) u53 53),(R u57 Z2490 57)⟩,⟨⟨Z775,Z3517,Z775,Z775⟩,Z1456,(R u100 Z2049 100),Z2680⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3737,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1562,(R u100 Z2254 100),(R u117 Z2835 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
