import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140204310388959) (lf 286739) (lf 286739)) (node (lf 128105521225897) (lf 125356405981236) (lf 128105521225897) (lf 128105521225897)) (lf 4765294659) (lf 17114587351)) (node (node (lf 99516339658901) (lf 3227927) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622121) (lf 126458467762266) (lf 35737416622121) (lf 35737416622121)) (lf 1646665) (lf 128108608413863)) (node (node (lf 1946378261) (lf 3162439) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 7449747535) (lf 16980484269)) (node (node (lf 11476983971) (lf 3359091) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 122609976533143) (lf 9445818463007429755056))) (node (node (node (lf 630813) (lf 17249067249) (lf 630813) (lf 630813)) (node (lf 12550774955) (lf 2064508) (lf 12550774955) (lf 12550774955)) (lf 46734412161093) (lf 14966988961)) (node (node (lf 86871620378770) (lf 3309861) (lf 86871620378770) (lf 86871620378770)) (node (lf 132504104607919) (lf 139654083887216) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013061) (lf 132506789404841)) (node (node (lf 2214846487) (lf 3293521) (lf 2214846487) (lf 2214846487)) (lf 136902151184553) (lf 8781650092566125297862) (lf 69826438291503)) (node (node (lf 99517145063587) (lf 3375485) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244527) (lf 136903762043033) (lf 1144050661371723990))) (node (node (node (lf 1543675923) (lf 3195139) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 119859653066816) (lf 11611234469) (lf 11611234469)) (lf 954875284611965122) (lf 6913024035)) (node (node (lf 88520954912905) (lf 3309873) (lf 88520954912905) (lf 88520954912905)) (lf 12148170899) (lf 1486230763086635074) (lf 8855486620552901755048)) (node (node (lf 12819095703) (lf 3342685) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 6107603027) (lf 140203773452495)) (node (node (lf 56628003282983) (lf 105563317338136) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 104576584825607806998102042) (lf 1153058410315186392))) (node (node (node (lf 29138736029715) (lf 3260685) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468971) (lf 117661971955796) (lf 7449468971) (lf 7449468971)) (lf 12027736550504854511682) (lf 129757943210180)) (node (node (lf 10404368998033204142098) (lf 3211583) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973740181) (lf 5436448837) (lf 62129722662957)) (node (node (lf 12953329821) (lf 3408231) (lf 12953329821) (lf 12953329821)) (lf 68723570860061) (lf 118761551593620) (lf 141303419363561)) (node (node (lf 26940786647049) (lf 116559507521576) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744825) (lf 1567320845683621916) (lf 140754468831420)))) (node (node (node (node (lf 1335443) (lf 1153061708850118878) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 138550545711156) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644359235) (lf 122610245099727)) (node (node (lf 810733705035423890) (lf 3424537) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 62125695672361) (lf 139652607492186) (lf 62125695672361) (lf 62125695672361)) (lf 1477224663142154308) (lf 135805189808295)) (node (node (lf 4093878293) (lf 3375433) (lf 4093878293) (lf 4093878293)) (lf 66524816023593) (lf 7449862223) (lf 139104396091597)) (node (node (lf 1351717) (lf 3506547) (lf 1351717) (lf 1351717)) (lf 139101174472885) (lf 1108007568621101206) (lf 811091))) (node (node (node (lf 1679517) (lf 17249050873) (lf 1679517) (lf 1679517)) (node (lf 12550758563) (lf 116560715481146) (lf 12550758563) (lf 12550758563)) (lf 11953868503918762827842) (lf 17248755873)) (node (node (lf 13745439023113) (lf 3309863) (lf 13745439023113) (lf 13745439023113)) (lf 132504104607913) (lf 119310502109321) (lf 136905372803301)) (node (node (lf 4228112411) (lf 3424597) (lf 4228112411) (lf 4228112411)) (lf 1116998273120764072) (lf 1513254010252525640) (lf 17114734831)) (node (node (lf 125906229436579) (lf 3473789) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956063) (lf 136903762026697) (lf 25233924152))) (node (node (node (lf 3422740499) (lf 3416479) (lf 3422740499) (lf 3422740499)) (node (lf 12685025453) (lf 136352327729216) (lf 12685025453) (lf 12685025453)) (lf 1026937276964864197) (lf 59930162520101)) (node (node (lf 119307280490633) (lf 3424565) (lf 119307280490633) (lf 119307280490633)) (lf 1482805) (lf 13893214411) (lf 16040960203)) (node (node (lf 1318945) (lf 3342687) (lf 1318945) (lf 1318945)) (lf 855787295844221098) (lf 5839151171) (lf 62129856946257)) (node (node (lf 96218610196643) (lf 119856968712216) (lf 96218610196643) (lf 96218610196643)) (lf 1144019871287591070) (lf 122060489179290) (lf 1153058409375531192))) (node (node (node (lf 29139004497941) (lf 3211535) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 131955623329876) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 1892455)) (node (node (lf 102814874558611) (lf 3375425) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447589) (lf 7315497029) (lf 68726792429613)) (node (node (lf 2617548835) (lf 3178861) (lf 2617548835) (lf 2617548835)) (lf 68723839311917) (lf 118761551593620) (lf 132507057856721)) (node (node (lf 10920724719606218145800) (lf 126455112319016) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115557171361) (lf 52232909938719) (lf 2089087)))) (node (node (node (node (lf 1122313) (lf 1148553160883421374) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1638472) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 140202699612319)) (node (node (lf 1237015) (lf 3277083) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126824) (lf 138553766936676) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 114912455614661) (lf 1108013067185733798)) (node (node (lf 10537361557) (lf 3490121) (lf 10537361557) (lf 10537361557)) (lf 11511308769138242289688) (lf 14966989007) (lf 9298240007367613317292)) (node (node (lf 29140078370853) (lf 3408249) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 119311441764553) (lf 2023603))) (node (node (node (lf 647199) (lf 17249050817) (lf 647199) (lf 647199)) (node (lf 7315234859) (lf 126456320278586) (lf 7315234859) (lf 7315234859)) (lf 125907571876035) (lf 140752388292768)) (node (node (lf 10330428900450345598996) (lf 3457321) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3959857203) (lf 8560262142083443769540) (lf 136904835899561)) (node (node (lf 6375858207) (lf 3408215) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 132505178595529) (lf 132507192058031)) (node (node (lf 125906229502117) (lf 3408255) (lf 125906229502117) (lf 125906229502117)) (lf 11732696719620923932702) (lf 14564270233) (lf 141303956299993))) (node (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 117661166649416) (lf 15906349229) (lf 15906349229)) (lf 47834058006599) (lf 1603340847750594596)) (node (node (lf 7969822190145161576584) (lf 3277113) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 29140480991253) (lf 120410416439491) (lf 15973843146)) (node (node (lf 1297071879269629980) (lf 3228003) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 855786745484361882) (lf 1744981) (lf 1657386792662171728)) (node (node (lf 95668787273890) (lf 136349643374616) (lf 95668787273890) (lf 95668787273890)) (lf 35738222010417) (lf 8389353557) (lf 8523833435))) (node (node (node (lf 10182981046451145187346) (lf 3326223) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11745452199) (lf 119861129461846) (lf 11745452199) (lf 11745452199)) (lf 127007486173379) (lf 1612345298024710182)) (node (node (lf 120407194820755) (lf 3547567) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163571348) (lf 15906480331) (lf 16175177957)) (node (node (lf 2886000675) (lf 3162479) (lf 2886000675) (lf 2886000675)) (lf 95507501207548606221221916) (lf 52232641372183) (lf 141303419314385)) (node (node (lf 101716705222823) (lf 139649252048936) (lf 101716705222823) (lf 101716705222823)) (lf 106115288670369) (lf 69825364418591) (lf 1720444884832075870)))) (node (node (node (node (lf 11275534473) (lf 141304359002305) (lf 11275534473) (lf 11275534473)) (node (lf 102816082665643) (lf 1867876) (lf 102816082665643) (lf 102816082665643)) (lf 46734143692867) (lf 14967054545)) (node (node (lf 87421443301523) (lf 3277089) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783085) (lf 138553901154406) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035271) (lf 128108608659657)) (node (node (lf 12684861589) (lf 3342667) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 16040714443) (lf 62129856897071)) (node (node (lf 10773132750418941878306) (lf 3506553) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 9298023808194401632412) (lf 16711885015) (lf 16712130775))) (node (node (node (lf 1695903) (lf 17248952513) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 139650460008506) (lf 4094009381) (lf 4094009381)) (lf 117111747322053) (lf 6913040483)) (node (node (lf 88520954929301) (lf 3244331) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 8560262142083443769480) (lf 132506789159081)) (node (node (lf 14966595743) (lf 3359067) (lf 14966595743) (lf 14966595743)) (lf 94905178115550791936065562) (lf 16174948557) (lf 16040911055)) (node (node (lf 1026919682631049378) (lf 92369177608216) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200686117051) (lf 1794139) (lf 136905775325369))) (node (node (node (lf 12013723795) (lf 3227913) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 131954818023496) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 130307766132933)) (node (node (lf 32437673615379) (lf 3440955) (lf 32437673615379) (lf 32437673615379)) (lf 11363464596172608782356) (lf 981897982156300482) (lf 15973564586)) (node (node (lf 10805829785) (lf 3457381) (lf 10805829785) (lf 10805829785)) (lf 33539064504365) (lf 5704818709) (lf 1657386792527724592)) (node (node (lf 1384489) (lf 1376296) (lf 1384489) (lf 1384489)) (lf 11806208975238511067168) (lf 8389304397) (lf 8389500989))) (node (node (node (lf 117108257235091) (lf 3195157) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 136353804124246) (lf 16040452263) (lf 16040452263)) (lf 1035941177416278210) (lf 131407277777095)) (node (node (lf 981871590655615122) (lf 3195205) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 1062963875027697860) (lf 16980484325)) (node (node (lf 6644129827) (lf 3408241) (lf 6644129827) (lf 6644129827)) (lf 139101174472891) (lf 1540282755446259734) (lf 9445818464107210014896)) (node (node (lf 97318121808009) (lf 109963242962996) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595480224) (lf 14967070927) (lf 1720444884026638398))))) (node (node (node (node (node (lf 548883) (lf 140204310388927) (lf 548883) (lf 548883)) (node (lf 128105521160329) (lf 126455917625396) (lf 128105521160329) (lf 128105521160329)) (lf 5570601027) (lf 14967038111)) (node (node (lf 117108525703317) (lf 3277079) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688745) (lf 131956025983066) (lf 62125695688745) (lf 62125695688745)) (lf 44535120453701) (lf 135805726941383)) (node (node (lf 237595) (lf 3211591) (lf 237595) (lf 237595)) (lf 66524279119913) (lf 7449731147) (lf 139104396091621)) (node (node (lf 12013854883) (lf 3391859) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 135804653068439) (lf 1007715))) (node (node (node (lf 630829) (lf 141304358904001) (lf 630829) (lf 630829)) (node (lf 102816082649251) (lf 2080894) (lf 102816082649251) (lf 102816082649251)) (lf 55530505183301) (lf 17248805025)) (node (node (lf 117658348617879) (lf 3162407) (lf 117658348617879) (lf 117658348617879)) (node (lf 106114751766697) (lf 138555109113976) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 136904835915977)) (node (node (lf 4228128799) (lf 3342673) (lf 4228128799) (lf 4228128799)) (lf 136902151184537) (lf 1712209) (lf 13503521126143398363182)) (node (node (lf 125905424130211) (lf 3391869) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244511) (lf 14564368585) (lf 2039929))) (node (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 125357211287616) (lf 12684992683) (lf 12684992683)) (lf 1026932878649893058) (lf 13060754226330580041762)) (node (node (lf 101715631349909) (lf 3162419) (lf 101715631349909) (lf 101715631349909)) (lf 12550824099) (lf 1486237360290627659) (lf 9150634525732254580904)) (node (node (lf 14966579351) (lf 3162463) (lf 14966579351) (lf 14966579351)) (lf 105015911276715) (lf 5704933443) (lf 140203773452463)) (node (node (lf 56628003266595) (lf 109961363914776) (lf 56628003266595) (lf 56628003266595)) (lf 864796144299262110) (lf 122610245001371) (lf 1153058410315186360))) (node (node (node (lf 46730922074131) (lf 3293453) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 119860995244116) (lf 4228243495) (lf 4228243495)) (lf 113812943986883) (lf 129757943210148)) (node (node (lf 87421711769747) (lf 3277119) (lf 87421711769747) (lf 87421711769747)) (lf 103915996995749) (lf 663629) (lf 68727060930637)) (node (node (lf 12953329817) (lf 3424615) (lf 12953329817) (lf 12953329817)) (lf 35738221977645) (lf 14497259668) (lf 132507192074449)) (node (node (lf 10920724719606218145828) (lf 117659019165736) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691323553) (lf 1826911) (lf 17181941948)))) (node (node (node (node (lf 1597587) (lf 1153061708850118846) (lf 1597587) (lf 1597587)) (node (lf 8560118005452542083208) (lf 139650057355316) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97322144410151951708749891) (lf 140202699612375)) (node (node (lf 954848893111279762) (lf 3490073) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 62126769446957) (lf 126459138850916) (lf 62126769446957) (lf 62126769446957)) (lf 1477220814650114056) (lf 1108016365787996358)) (node (node (lf 237589) (lf 3408201) (lf 237589) (lf 237589)) (lf 66524816023577) (lf 100949364644900102929465414) (lf 139104396091565)) (node (node (lf 29139809902627) (lf 3539315) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472877) (lf 1108004270018969750) (lf 811059))) (node (node (node (lf 1679533) (lf 141304224751809) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 117660227125306) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953940565911115702338) (lf 17248690337)) (node (node (lf 31337759301653) (lf 3375401) (lf 31337759301653) (lf 31337759301653)) (lf 864788446912544936) (lf 128106595131529) (lf 132506789388489)) (node (node (lf 6375596059) (lf 3473749) (lf 6375596059) (lf 6375596059)) (lf 1116998273120764056) (lf 1513271052884099148) (lf 16175194319)) (node (node (lf 99517413531813) (lf 3539325) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 119311307448473) (lf 25233924152))) (node (node (node (lf 5570224147) (lf 3449251) (lf 5570224147) (lf 5570224147)) (node (lf 15906250925) (lf 138551351017536) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 55531981545509)) (node (node (lf 101715631349897) (lf 3473717) (lf 101715631349897) (lf 101715631349897)) (lf 33538930286643) (lf 120410282221763) (lf 16040960171)) (node (node (lf 35736342749209) (lf 3514795) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844221082) (lf 5839151123) (lf 62129856946225)) (node (node (lf 127004935774371) (lf 125354526933016) (lf 127004935774371) (lf 127004935774371)) (lf 1144019321196232862) (lf 14698496154) (lf 8523849851))) (node (node (node (lf 46732801155093) (lf 3244303) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 136353669906516) (lf 11879702695) (lf 11879702695)) (lf 127007486189767) (lf 61029808365639)) (node (node (lf 120407060603027) (lf 3408193) (lf 120407060603027) (lf 120407060603027)) (lf 101716973625493) (lf 893005) (lf 13429734148748914294828)) (node (node (lf 2885984291) (lf 3195245) (lf 2885984291) (lf 2885984291)) (lf 68723839311901) (lf 1761367) (lf 132507057856689)) (node (node (lf 10920724719606218129416) (lf 131952670539816) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 141300197728441) (lf 69825364451407) (lf 69827243663455)))) (node (node (node (node (lf 40134926082057) (lf 141304359002361) (lf 40134926082057) (lf 40134926082057)) (node (lf 32438747488291) (lf 1736788) (lf 32438747488291) (lf 32438747488291)) (lf 111063963566275) (lf 140202699579599)) (node (node (lf 47830433718291) (lf 3178785) (lf 47830433718291) (lf 47830433718291)) (node (lf 11216124835161333678124) (lf 139653278580836) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 119310502125765) (lf 1108016365720617126)) (node (node (lf 12684861595) (lf 3539273) (lf 12684861595) (lf 12684861595)) (lf 106115288703145) (lf 16040730831) (lf 1957999)) (node (node (lf 55528357437477) (lf 3424633) (lf 55528357437477) (lf 55528357437477)) (lf 7084401006900703232156) (lf 136903762043093) (lf 2015410))) (node (node (node (lf 647215) (lf 17249018097) (lf 647215) (lf 647215)) (node (lf 3288703013) (lf 131953878499386) (lf 3288703013) (lf 3288703013)) (lf 117111747289283) (lf 140752388227232)) (node (node (lf 10330428896601853558792) (lf 3522857) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3557187619) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 10805829787) (lf 3424599) (lf 10805829787) (lf 10805829787)) (lf 94905178124558541550665770) (lf 16174948559) (lf 140203907735759)) (node (node (lf 810742502202319010) (lf 3441023) (lf 810742502202319010) (lf 810742502202319010)) (lf 11732696719070832476190) (lf 16711884953) (lf 141303956299961))) (node (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 119860189937736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151028807) (lf 1603336999258325028)) (node (node (lf 7969822190145161560200) (lf 3309881) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538930286629) (lf 13893198019) (lf 15973843114)) (node (node (lf 106113677910173) (lf 3375461) (lf 106113677910173) (lf 106113677910173)) (lf 1548349) (lf 5704933445) (lf 1657386792662171696)) (node (node (lf 126455112851618) (lf 138548666662936) (lf 126455112851618) (lf 126455112851618)) (lf 11806208975238779568176) (lf 6107602973) (lf 8523833403))) (node (node (node (lf 10182981059645553156114) (lf 3490067) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12819226795) (lf 125358687682646) (lf 12819226795) (lf 12819226795)) (lf 127008023044291) (lf 1612349146650951718)) (node (node (lf 120409073901723) (lf 3391811) (lf 120409073901723) (lf 120409073901723)) (lf 828761849185206420) (lf 14027432133) (lf 16980517101)) (node (node (lf 3422871587) (lf 3285391) (lf 3422871587) (lf 3422871587)) (lf 106115557187765) (lf 1540282755446358086) (lf 141303419314353)) (node (node (lf 128104984289447) (lf 1474612) (lf 128104984289447) (lf 128104984289447)) (lf 7121298999747529801888) (lf 12913148743045081579550) (lf 1720444884832075838)))) (node (node (node (node (lf 13423018121) (lf 141304358969585) (lf 13423018121) (lf 13423018121)) (node (lf 11745468587) (lf 1884262) (lf 11745468587) (lf 11745468587)) (lf 55530236715075) (lf 17248805081)) (node (node (lf 118207768879251) (lf 3178789) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849709) (lf 139653412798566) (lf 132503030849709) (lf 132503030849709)) (lf 114912455614601) (lf 128108608659625)) (node (node (lf 846764701413228692) (lf 3457359) (lf 846764701413228692) (lf 846764701413228692)) (lf 136901614280873) (lf 14966972615) (lf 69826572574799)) (node (node (lf 10773348923201055662114) (lf 3539321) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 9298010295745849426076) (lf 14564384921) (lf 17114783975))) (node (node (node (lf 1695919) (lf 9482770506747171700928) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 109964048269376) (lf 7315234853) (lf 7315234853)) (lf 125907840344261) (lf 6778806339)) (node (node (lf 101715094462613) (lf 3309867) (lf 101715094462613) (lf 101715094462613)) (lf 11289668610479358230546) (lf 8560262142083443753096) (lf 136904835670185)) (node (node (lf 10671579287) (lf 3391835) (lf 10671579287) (lf 10671579287)) (lf 94905178124557991190806554) (lf 16174948553) (lf 16040911023)) (node (node (lf 1026919682631073957) (lf 98966247473176) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 140200686117039) (lf 6376087627) (lf 141303956185305))) (node (node (node (lf 12013756563) (lf 3178765) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 136352864600136) (lf 7449485359) (lf 7449485359)) (lf 12027664488512367419458) (lf 130307766132901)) (node (node (lf 50031738740763) (lf 3522875) (lf 50031738740763) (lf 50031738740763)) (lf 11363446580124630417428) (lf 1679437) (lf 1941613)) (node (node (lf 12953329823) (lf 3506533) (lf 12953329823) (lf 12953329823)) (lf 33539064504349) (lf 1531270608053633044) (lf 132507192107241)) (node (node (lf 26940786663461) (lf 102265856147496) (lf 26940786663461) (lf 26940786663461)) (lf 11806208974138999439392) (lf 8389304349) (lf 1711436586065690684))) (node (node (node (lf 99516339626131) (lf 3227925) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 138552827412566) (lf 16040583343) (lf 16040583343)) (lf 1035945575462789314) (lf 131407277777063)) (node (node (lf 981886983952621714) (lf 3227973) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953542185) (lf 1695823) (lf 15906676941)) (node (node (lf 11208532131) (lf 3441009) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 12617996332616565440534) (lf 8892402629997261095088)) (node (node (lf 128104984289445) (lf 116560312827956) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933327044768) (lf 17114587355) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 548899) (lf 140204310257855) (lf 548899) (lf 548899)) (node (lf 6789194545579406164104) (lf 131953475846196) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 17114587343)) (node (node (lf 117110136316053) (lf 3293463) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446959) (lf 136354072559706) (lf 62126769446959) (lf 62126769446959)) (lf 44535120453641) (lf 135805726941351)) (node (node (lf 4093911069) (lf 3227975) (lf 4093911069) (lf 4093911069)) (lf 66524279119897) (lf 6375989319) (lf 132507057823949)) (node (node (lf 12013887651) (lf 3424627) (lf 12013887651) (lf 12013887651)) (lf 106115557138605) (lf 1108007568621101254) (lf 1007699))) (node (node (node (lf 147339658756124) (lf 17249067201) (lf 147339658756124) (lf 147339658756124)) (node (lf 11745452195) (lf 105565599039546) (lf 11745452195) (lf 11745452195)) (lf 55531042054213) (lf 17248755921)) (node (node (lf 117658348609682) (lf 3211559) (lf 117658348609682) (lf 117658348609682)) (node (lf 132503030833321) (lf 139654620758136) (lf 132503030833321) (lf 132503030833321)) (lf 114912455598217) (lf 136904835915945)) (node (node (lf 6375612447) (lf 3375445) (lf 6375612447) (lf 6375612447)) (lf 136901614182553) (lf 62127843434569) (lf 13503584177088541343790)) (node (node (lf 99517413499043) (lf 3416479) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956091) (lf 16711885013) (lf 3080313))) (node (node (node (lf 5570207763) (lf 3227907) (lf 5570207763) (lf 5570207763)) (node (lf 15906218155) (lf 126456722931776) (lf 15906218155) (lf 15906218155)) (lf 1026937276696404162) (lf 1876069)) (node (node (lf 119307817394325) (lf 3375413) (lf 119307817394325) (lf 119307817394325)) (lf 12550824083) (lf 113813212455107) (lf 9150666052579047833768)) (node (node (lf 14966841503) (lf 3211615) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 5704933395) (lf 9372026984762097385646)) (node (node (lf 1324083581899038754) (lf 116558433779736) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1144019871287689390) (lf 14899962058) (lf 1153058410315055288))) (node (node (node (lf 29139004465171) (lf 3326221) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 125358553464916) (lf 7449468967) (lf 7449468967)) (lf 118210990497987) (lf 127558718357668)) (node (node (lf 102815008792731) (lf 3309887) (lf 102815008792731) (lf 102815008792731)) (lf 103915996995733) (lf 7315529805) (lf 68727060930605)) (node (node (lf 864779649745649816) (lf 3457383) (lf 864779649745649816) (lf 864779649745649816)) (lf 35738221977629) (lf 118761551593620) (lf 132507191877809)) (node (node (lf 10920688686960707141640) (lf 119858042454056) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 141300197744801) (lf 52232909938767) (lf 16980476092)))) (node (node (node (node (lf 1597603) (lf 1153061708849987774) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123400) (lf 1523770) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 122610245099679)) (node (node (lf 954862087250813074) (lf 3162395) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 62126769446953) (lf 131956697071716) (lf 62126769446953) (lf 62126769446953)) (lf 1477224663142154248) (lf 1108016365787996326)) (node (node (lf 499741) (lf 3424585) (lf 499741) (lf 499741)) (lf 66524279021593) (lf 14027448523) (lf 139104127590605)) (node (node (lf 55528088969251) (lf 3252619) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472861) (lf 1108007568553853078) (lf 679987))) (node (node (node (lf 13691617436) (lf 17249050865) (lf 13691617436) (lf 13691617436)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (lf 112713432342723) (lf 140752388292816)) (node (node (lf 18143619768329) (lf 3408169) (lf 18143619768329) (lf 18143619768329)) (lf 1080961229026328744) (lf 128107668971721) (lf 132506789388457)) (node (node (lf 4228112407) (lf 3490133) (lf 4228112407) (lf 4228112407)) (lf 1116994424494424216) (lf 114912858317001) (lf 16175194287)) (node (node (lf 125905692598437) (lf 3359103) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 136903762026649) (lf 25233924152))) (node (node (node (lf 5570256915) (lf 3482023) (lf 5570256915) (lf 5570256915)) (node (lf 12684992677) (lf 139650862661696) (lf 12684992677) (lf 12684992677)) (lf 47833655337027) (lf 59930162274341)) (node (node (lf 6789122479188201341064) (lf 3506485) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638579237) (lf 13758980291) (lf 15906463915)) (node (node (lf 35736342732825) (lf 3162467) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844155546) (lf 6107586627) (lf 62129856716849)) (node (node (lf 127005338443943) (lf 126454038577176) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 122060489179290) (lf 8389615707))) (node (node (node (lf 46732801187861) (lf 3260687) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 138552693194836) (lf 12819243183) (lf 12819243183)) (lf 127008023060679) (lf 1612349146651181126)) (node (node (lf 120409073885339) (lf 3440961) (lf 120409073885339) (lf 120409073885339)) (lf 103915996881045) (lf 14027432139) (lf 13429788193594314162220)) (node (node (lf 3422855203) (lf 3309933) (lf 3422855203) (lf 3422855203)) (lf 68723570810925) (lf 52232641470535) (lf 141303419347153)) (node (node (lf 97318121824421) (lf 136350717116456) (lf 97318121824421) (lf 97318121824421)) (lf 106115557105825) (lf 69825364451359) (lf 69827243663423)))) (node (node (node (node (lf 145138219417609) (lf 141304359002353) (lf 145138219417609) (lf 145138219417609)) (node (lf 1342097980676988962) (lf 1753174) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1613893) (lf 140202699579551)) (node (node (lf 47830836387863) (lf 3211553) (lf 47830836387863) (lf 47830836387863)) (node (lf 11216124835161333661736) (lf 131956831289446) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 128106595147973) (lf 132506789404901)) (node (node (lf 10805813397) (lf 3162443) (lf 10805813397) (lf 10805813397)) (lf 106115288703129) (lf 13893198023) (lf 69826572574823)) (node (node (lf 55528894308389) (lf 3449251) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697964) (lf 119311441764505) (lf 17114800375))) (node (node (node (lf 148439304618014) (lf 141303956250817) (lf 148439304618014) (lf 148439304618014)) (node (lf 4094042157) (lf 136351925076026) (lf 4094042157) (lf 4094042157)) (lf 125907840311491) (lf 1153043564894748832)) (node (node (lf 10330428900450345598984) (lf 3162411) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3557187603) (lf 8560226109437932765320) (lf 136905372803273)) (node (node (lf 10805829783) (lf 3473751) (lf 10805829783) (lf 10805829783)) (lf 94905178124558541550665754) (lf 14027432137) (lf 140203907735727)) (node (node (lf 1026915284316102818) (lf 3473791) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115691405487) (lf 136903761928345) (lf 136905775456473))) (node (node (node (lf 12013707411) (lf 3178761) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 125357748158536) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 13134568224772871192612)) (node (node (lf 1269787) (lf 3359035) (lf 1269787) (lf 1269787)) (lf 33538930286613) (lf 14698537163) (lf 130857723052202)) (node (node (lf 10805829789) (lf 3391845) (lf 10805829789) (lf 10805829789)) (lf 35738222026805) (lf 5704933397) (lf 13577312605488510795824)) (node (node (lf 126455515512999) (lf 139648178307096) (lf 126455515512999) (lf 126455515512999)) (lf 11806208975238779568160) (lf 8389353549) (lf 8255135803))) (node (node (node (lf 86321931657363) (lf 3522835) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 126458199326806) (lf 16040452267) (lf 16040452267)) (lf 127008023109831) (lf 13208364209366475784230)) (node (node (lf 120409073868947) (lf 3457347) (lf 120409073868947) (lf 120409073868947)) (lf 846776247694688404) (lf 15906513101) (lf 16175177933)) (node (node (lf 6644097059) (lf 3309935) (lf 6644097059) (lf 6644097059)) (lf 106115557187757) (lf 1540282755446358038) (lf 132506789224625)) (node (node (lf 128105521160359) (lf 102266661453876) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545776) (lf 12913288357382577569822) (lf 1720444884831944766)))) (node (node (node (node (lf 13423149193) (lf 17249067257) (lf 13423149193) (lf 13423149193)) (node (lf 102815948431523) (lf 1966192) (lf 102815948431523) (lf 102815948431523)) (lf 55530505150531) (lf 14967054497)) (node (node (lf 118208171548823) (lf 3195173) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783081) (lf 136355548954736) (lf 106114751783081) (lf 106114751783081)) (lf 128107668906183) (lf 136905372803303)) (node (node (lf 1302559) (lf 3178833) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 16040714439) (lf 69826572574767)) (node (node (lf 10773348927599370608674) (lf 3187075) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 9298023808193998979228) (lf 136903762043081) (lf 17114783959))) (node (node (node (lf 13825851550) (lf 3162371) (lf 13825851550) (lf 13825851550)) (node (lf 7315365933) (lf 116561118134336) (lf 7315365933) (lf 7315365933)) (lf 125908377215173) (lf 6778806307)) (node (node (lf 101715631349911) (lf 3178801) (lf 101715631349911) (lf 101715631349911)) (lf 12550840499) (lf 1663051) (lf 9150666052579048063176)) (node (node (lf 12819095707) (lf 3195229) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 1080978823360118984) (lf 17114718415)) (node (node (lf 1368103) (lf 1245208) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 6376087579) (lf 141303956185273))) (node (node (node (lf 801725406134829203) (lf 3195149) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3154468903) (lf 138551887888456) (lf 3154468903) (lf 3154468903)) (lf 12027736546106405347394) (lf 128108474179749)) (node (node (lf 50031738707987) (lf 3277117) (lf 50031738707987) (lf 50031738707987)) (lf 11363464594523139899412) (lf 630859) (lf 68727060930661)) (node (node (lf 106113677893785) (lf 3539301) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860085) (lf 119311307415701) (lf 141303419363565)) (node (node (lf 31338833174565) (lf 105564391079976) (lf 31338833174565) (lf 31338833174565)) (lf 141300197744829) (lf 1567302153985949724) (lf 141304224653501))) (node (node (node (lf 117108525670547) (lf 3277077) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 139652339056726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1035945575865450695) (lf 135805324288199)) (node (node (lf 1286173) (lf 3293509) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 5436465223) (lf 15906676909)) (node (node (lf 11476967587) (lf 3457393) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 122610110881991) (lf 9445818464107209818288)) (node (node (lf 128105521160357) (lf 117659824472116) (lf 128105521160357) (lf 128105521160357)) (lf 9445602263833815416992) (lf 14967070879) (lf 141304358953199))))) (node (node (node (node (node (lf 141841429446674) (lf 140203773386943) (lf 141841429446674) (lf 141841429446674)) (node (lf 8560118009301034123428) (lf 136351522422836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 17114587295)) (node (node (lf 117110136348821) (lf 3408153) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416605737) (lf 138553095848026) (lf 35737416605737) (lf 35737416605737)) (lf 44535120437257) (lf 131407143297191)) (node (node (lf 270365) (lf 3342663) (lf 270365) (lf 270365)) (lf 35737953443865) (lf 7449731143) (lf 132507057823917)) (node (node (lf 801734203301724323) (lf 3473779) (lf 801734203301724323) (lf 801734203301724323)) (lf 106115557138589) (lf 999917878962077846) (lf 1007667))) (node (node (node (lf 1417373) (lf 141304224751857) (lf 1417373) (lf 1417373)) (node (lf 12550791339) (lf 109963645616186) (lf 12550791339) (lf 12550791339)) (lf 55531042086981) (lf 14564335777)) (node (node (lf 1253401) (lf 3227943) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 139654889193596) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906181) (lf 128108608430249)) (node (node (lf 2080595991) (lf 3391829) (lf 2080595991) (lf 2080595991)) (lf 864792845361676440) (lf 62127843418185) (lf 16175194343)) (node (node (lf 125905692565667) (lf 3441021) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956079) (lf 14564368537) (lf 25233924152))) (node (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 131954281152576) (lf 11879686309) (lf 11879686309)) (lf 1026937276964839618) (lf 59930162520133)) (node (node (lf 101715094446217) (lf 3391797) (lf 101715094446217) (lf 101715094446217)) (lf 837768498751226002) (lf 120410416455883) (lf 9150666052578913616040)) (node (node (lf 8191210140627843104918) (lf 3318163) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 6107619411) (lf 1974385)) (node (node (lf 1324114368627269666) (lf 117657945423896) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1144019871287689374) (lf 14899962010) (lf 1121531562716496056))) (node (node (node (lf 46732801122323) (lf 3162383) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 126458065109076) (lf 7449600047) (lf 7449600047)) (lf 127007083520195) (lf 129757741613220)) (node (node (lf 120407194837147) (lf 3350935) (lf 120407194837147) (lf 120407194837147)) (lf 99517816152213) (lf 630853) (lf 68726792429645)) (node (node (lf 1335331) (lf 3506535) (lf 1335331) (lf 1335331)) (lf 68723839311925) (lf 14295793812) (lf 141303419347177)) (node (node (lf 10920724715757726105608) (lf 125355600674856) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115557171377) (lf 69825364451415) (lf 140754468831420)))) (node (node (node (node (lf 13020446866) (lf 1153061708313116862) (lf 13020446866) (lf 13020446866)) (node (lf 8560118009301034107016) (lf 1572928) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 140202699612367)) (node (node (lf 954862087519248530) (lf 3195163) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11215908654132681343016) (lf 136354743648356) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1477224663142137864) (lf 1071984270166769830)) (node (node (lf 10805813403) (lf 3457353) (lf 10805813403) (lf 10805813403)) (lf 11511056563710483300376) (lf 14027448519) (lf 139104127590573)) (node (node (lf 55528894275619) (lf 3375481) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 14564384981) (lf 1666398938913718322))) (node (node (node (lf 385055) (lf 141304224686273) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 125356808634426) (lf 3020251173) (lf 3020251173)) (lf 117111478853827) (lf 122060287901856)) (node (node (lf 18143619751945) (lf 3424553) (lf 18143619751945) (lf 18143619751945)) (lf 1466419) (lf 128107132035209) (lf 136904835899593)) (node (node (lf 6375596055) (lf 3359063) (lf 6375596055) (lf 6375596055)) (lf 1116998273120665752) (lf 14027448521) (lf 132507192058063)) (node (node (lf 125906229469349) (lf 3383707) (lf 125906229469349) (lf 125906229469349)) (lf 11732417495893935505438) (lf 16711885001) (lf 141303956300009))) (node (node (node (lf 82814444134824463330082835) (lf 3514795) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218149) (lf 116561655005256) (lf 15906218149) (lf 15906218149)) (lf 56629748359235) (lf 1603340847750594628)) (node (node (lf 7969714099905612644488) (lf 3522869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834789) (lf 14698520779) (lf 16040681643)) (node (node (lf 1297054836638056472) (lf 3195235) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 846779546229620890) (lf 6107586579) (lf 62129722499121)) (node (node (lf 127005338427555) (lf 131951596797976) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260913) (lf 6107603021) (lf 8389615675))) (node (node (node (lf 10182836931263069331474) (lf 3293455) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 16040468655) (lf 139652204838996) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 1612349146651181094)) (node (node (lf 102815008776339) (lf 3522881) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571364) (lf 13758980293) (lf 13429788191944442740780)) (node (node (lf 6644080675) (lf 3342701) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 52232641470487) (lf 141303419347121)) (node (node (lf 101716168335525) (lf 138549740404776) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728433) (lf 69825364418639) (lf 69826438225983)))) (node (node (node (node (lf 110512261243017) (lf 17249067261) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218878664867) (lf 1785946) (lf 96218878664867) (lf 96218878664867)) (lf 42336097181763) (lf 9371950412022486253726)) (node (node (lf 1252017190694215698) (lf 3244321) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 97318524526761) (lf 136354877866086) (lf 97318524526761) (lf 97318524526761)) (lf 110514274869385) (lf 136904835916005)) (node (node (lf 12684894365) (lf 3195211) (lf 12684894365) (lf 12684894365)) (lf 136902151184565) (lf 14966972619) (lf 62129856897103)) (node (node (lf 55528894341157) (lf 3473785) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697948) (lf 14564384969) (lf 16712130791))) (node (node (node (lf 1433759) (lf 17249018049) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 138550948364346) (lf 7315267629) (lf 7315267629)) (lf 125908377182403) (lf 140751985574048)) (node (node (lf 10330428900450345582600) (lf 3195179) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3959840803) (lf 8560262138234951729288) (lf 136905372803241)) (node (node (lf 12819112095) (lf 3490135) (lf 12819112095) (lf 12819112095)) (lf 94905178124558541550600218) (lf 132505178579145) (lf 17114718439)) (node (node (lf 1026919682362613922) (lf 3539327) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 106115691405471) (lf 9150562459341049888920) (lf 136905775456441))) (node (node (node (lf 10403111059) (lf 3211529) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 126457259802696) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 1603340847750348836)) (node (node (lf 50031738724379) (lf 3391803) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782372) (lf 14698504387) (lf 15839346858)) (node (node (lf 106113677910169) (lf 3424613) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311931) (lf 46734814781461) (lf 1657386792661942320)) (node (node (lf 126455515504802) (lf 98967321215016) (lf 126455515504802) (lf 126455515504802)) (lf 11806208975238779502624) (lf 8389353501) (lf 2072701))) (node (node (node (lf 99516071190675) (lf 3178773) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 131955757547606) (lf 12819226791) (lf 12819226791)) (lf 963883583378350274) (lf 135805726957799)) (node (node (lf 837756402579759250) (lf 3178821) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 15906480325) (lf 16175177901)) (node (node (lf 3422904355) (lf 3375473) (lf 3422904355) (lf 3422904355)) (lf 106115557187741) (lf 1540278906820018198) (lf 9445818464107210014928)) (node (node (lf 128104447402121) (lf 105565196386356) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595545760) (lf 14967070935) (lf 14093884496544365527102)))) (node (node (node (node (lf 368669) (lf 141304358969537) (lf 368669) (lf 368669)) (node (lf 11611234467) (lf 2031736) (lf 11611234467) (lf 11611234467)) (lf 55531042021443) (lf 17248805073)) (node (node (lf 118208171532435) (lf 3227941) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 138554572243056) (lf 132503030849705) (lf 132503030849705)) (lf 128106595147913) (lf 132506789404873)) (node (node (lf 2214846491) (lf 3211601) (lf 2214846491) (lf 2214846491)) (lf 106115288604825) (lf 16040845519) (lf 69826438291535)) (node (node (lf 95119098552483) (lf 3219847) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 119311441666201) (lf 16577781975))) (node (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 117660629778496) (lf 11879686315) (lf 11879686315)) (lf 125908377247941) (lf 6913024067)) (node (node (lf 119307817394327) (lf 3211569) (lf 119307817394327) (lf 119307817394327)) (lf 12148170915) (lf 50033081278531) (lf 9150666052579048063144)) (node (node (lf 14966579355) (lf 3277149) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 5839167571) (lf 17114718383)) (node (node (lf 56627600613411) (lf 102264782405656) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866543) (lf 6107586587) (lf 141303956054201))) (node (node (node (lf 1220629) (lf 3244301) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 139651399532616) (lf 4228243499) (lf 4228243499)) (lf 12027736550504854519879) (lf 130307497435301)) (node (node (lf 10404224882845128286226) (lf 3162431) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608667668) (lf 7315497035) (lf 62129722662989)) (node (node (lf 10805813401) (lf 3359079) (lf 10805813401) (lf 10805813401)) (lf 68723570860077) (lf 14497259716) (lf 132507192107217)) (node (node (lf 31339370061861) (lf 109962437656616) (lf 31339370061861) (lf 31339370061861)) (lf 106115691389089) (lf 1567320846086275100) (lf 17181941996))) (node (node (node (lf 117110136283283) (lf 3211543) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 125358956118106) (lf 1450033) (lf 1450033)) (lf 1035945575865442498) (lf 135805324288167)) (node (node (lf 2214830107) (lf 3342661) (lf 2214830107) (lf 2214830107)) (lf 66524816023605) (lf 6376005711) (lf 16980484301)) (node (node (lf 12013838499) (lf 3482023) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 119311441649815) (lf 9445818464106941382832)) (node (node (lf 101716705222793) (lf 119858847760436) (lf 101716705222793) (lf 101716705222793)) (lf 1597507) (lf 14967038159) (lf 141304358953183))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2140694c898e2a321e60c87f0990b01fc17a4c83865202141974c81882a159263fc1951659214e429898f0f4931f60ed875298f71b6c3274c7980d60b6a63bc9b312c726544b14c75832a0b5c5b38b2e98e724c44d2898298e3065416f4c6f832a2d52636c28d03d131ae18687aa98d3301c4c7484f909e24da633c28d0ea53196389880898c70c6c3e14c619846194262fcb070ca12ad63c78ab50f55205640a87e096b31e745ac48ef902a1f7a428c85111dd2ade55b895698bb108c3274c5b883611342454c59905a1f7a62bc4150acd21064cf884095af2b5c01a4c5580d20b62458c06b1161314e17f82b106aa0b5a628c6a70d15216e42d8024989f178c3194c4d884a193a569c92b0c9d20fe41f8ad298970e7c1a983f8989311542b94c4780d60b62622c0350e4621bc4a389748fef0e943fb4915933a24521cbc40f09de111a1cac397004e0e52385c82f0e152f7629c8bdc988701640504b71871a2dc2620c4f509e6198261fc731039e1a3261ec70d0fbd30ee0b086309873202440683bd1635305623a8c14986f1a2c348873103a130d62d7859914a130ce398877e8e1f1f7c386870f18651c2e3ef870b0e1230ce016838d0fc530c61808c2f802602da616c13502820fe2615c31f02c60342614c5b10c69231e1c482f0915b22b44634c278bfe18b258bc731162d309617f87a898472c1c3d24c218f0209bc3bb4c1f8546083a60ec9910f49306e0e4820a983326cc60bc84b0f49243e4bf890e982b1cbc3454c13887a15a2608c9271321213e3d3884f1331303e18e87c4981b2d844d04b758e2a2dd2587c729161d22b64d288ac98172d0c2b94c09932a24ca603c9af125d301614681ea98072cc44a94c01806a0ebc436897311c52b6656c893c97ef0e441c78bf697ff11543364bfd835e1ab45fdc6f10cc52f1627f8bc497f30c4c5d24b7d86262df25fbc7090059250e4ce894297eb0af41b982ee97e70c4c15483f290e32524423c035108e21c25f8c35d06692fbe4af89af12112fb6206847897d70dfc3f24be981ea0d425f3c70500592f961c487e2916721444594be38e3e1fc2457c995115d2f864958b2e97bf10f43304bdd8e0a1e025ddc70917752f6e55b88c897b31c545ebc6390cd92f5631c867097a718e438a866e97a31d044044bcf88da1a2a443cbc1110d2f3613b803c97971a743e04bc9889619b25e3cbc111d52f1628087f097870c5c3e24bc1934a231a5dfc5f70b112ef64858955934a25525ddc70b0059222e4a5888a96431e645904b658f4e1c545b24bb98d6a1f025dbc4390abd212e4258992911b26744464bb5932626544764bb38d762da25d8c14507912ebe3fa85090fe52eb615e834a90d300d40708869111f267c4474bab8dba2cb25d4c5730a0e1fc25d3c71b0fe12e9615483fa97470dfc1a54ba18e6614cc3be4b9f887e00b2458c53f0ab5213642688b0973b1e3c46289af13012e6e30484d50b992e66219855e972f1c3c0164b818f3a2e025cac6a517270c843e14b9193222e3e4d289a2971b1e642cc8b8b906e1f025c4cb6111892e1e2c987c6970b0c5c3e14b8387722b125c0c58f16ff18042c44b499692079a5bec2a907f92dee59b82d6919f21444674b798b322cd25bbc73500792dd642989ad0fe521264248b7393221ea25b8c38b00592dbe5b187a892b31eac4c889a5118e0b6a496c84f125924ae2ad895912fe24aa5b6c92d12962332493c9a5124d2dae5b0890896d30c6c3e34b6795f6232a5b2c7f316c7263c5b0c9af13592d7e598898e96bb2c1c3d54b5b932626544bd4b598c1616325abc4530cd92d5631c865296a7243c4bf899696a320fc45a8214914f26344534b4f8666235642988d4969b214c4c787aa96932d244584b4b8d2e1f02488c84f12212d2642689970f552d1e2d487c0968b11642b985090cd92d0e499899513652d0618b88350f852cfe2368690920b26344824843806a210c4344b3d8a8e179422c85729087210c45b8214967716442c54b39904a165c3008634966f1eac582cb05118d2cd641987c096670ac41ae82d6966326bc4af4b2f884a194a596c6390ca12cae3ca881d165316cc3e24b27887e1574592c2f516470e1c1c2802c9643164c2c44b1f8cca198c27b870700592c76332866309ee110258dc51d16212c6611486d8962f1cbc01e4b158e4e1b62589c7970f252c4613d803c961f1e5440d8808961b13c42e54b0b89e21f7a19fc33f0b8d2c261e083bf00792c1e4aa8b05934a26424b2c97f12c92c0e16b8b018312199a30ac79d078218544084aff81ea171a57ec3b706952bee426895895f3184457bc60f00792bd63cd879295e7199c33086b103652bc6429892f0ae52b2e003819715952bbe573835095db0e0c5644aeb87062ba61c0802c95cf0b0c572c2c5001d2b8e36986d904a213c40164ae184ee061a56fc4cf00592b7639f8adb8e7a00f256cc99f11292b5e4348ad5804a2176421885c95a720f40034ad189ae1b5a567c06700da2b360038acb804a20f44ce885a95931c0437f802c958f135430785c4958b0af41b9834a95871b74560c3670fb52afe2368584957b13442094abb800e00d4420899f10d12ae64348034956f212c4d34ab5930226bc4c74ab3881e1b42558c2ff141d2abe5078aad86122762555ca0f05fe27ca554c1110059) (q (ReplayFast.packedGroup 6 0x375e46289509bab0ac449c4dd386461f126e8c795101937166e280de9b9f1f7c3f18dcd871a2b226e5c3ab1105372649c89b09b8f18e449c4dc5911e2ae26e1cdc306120bfc4eb4dc393ba0c0c4fb4dc19366212c6dfc7a91b7b276418189f292a30d544a84dbb8fa61f445164db98a22146c25c4db784522f9a6dac087070e0bc26d9c9d9061a26f26d8c30d002607aa6d7c707005a10fc3334dad84ea09e40c34dab8452355c3694da99aae1b426d3c03b0a2e369636c894b0455368e34f868a9b43146c28b84129b3f050c0514d9d941a366e68187f49b3304fc07b4d978ec21d9c3684d958f9e1f2c51c4d93828602926c8c2bf0f25363e17882f7057e06d26c6c9d9060e26f26c5ca19130627ca4d7c2c10f2526963e687cf1459267e156824b133b08fc3694995881e10cc4c4498d8d1a1a4c24e86c693170d743e786dd13062f6c3ed49898da2252c38849878da62616333894782fa251a4c1c1951665260617982f1049a06d24bfc4d7099e110c2af49738b5225ae35187c692a30ac417d819505ad253e26b8412929b1abc3e3494b8da2091436c4947848206ca473c193165900964738024806b251c01a4921928e2482442c947110921864b98860908b25cc422486f931a21ba003c98d000d227e4c6889e91032634440487b931a21ea42cc98d10b1190e4cf8642927b267c4b5493b933e24f248bc99f122d22de4cf88b6913b267c44e4879933e21e2439c99d10e50aee4ce82ba91bf267446f48b5933a22d2451c99d114523ce4ca88f2927326944c1486d934a21b249bc9a51275235e4d288d6918726bc46148f1935e24e2027c8f1009d236e47888da90cb252c432491b929624da285c97f0a15102e4bf840a8f1f262c3c748f593121e3a479c9850f1d230e4c0878e90eb261c3c74643929e190a439c94d0c8521be4a886428a17246c285440b91ea102a436c8f308150aee46182ba809f21d4027486590e6013a01ac86f006921864368034804b2194012485f90be0092422c8610049001e4228006980718e46014b5f8c722d7a3fbc7d30fed34ce1928d3297271ac45c94ba3857a2e8a6c4c7cb1581361e3e587f29b0b0c5c5fa4d1d862634726c1c6b10f8d20f631c863f0c82001c0cd883d133a226a6c0c01701a135fe26a85c49afb14b42594d7b86f21f8a6bcc6330c5a058c2db4d7782ba0ff26bac51f0a221dfa6b9c7790a261e026b8c4830ea135be26a87390da1357e6af87a89adb178c3174d6b802e034a60ac79f18292f3e3cf8bce9ad31b342e54d6785ae23264ca88c8932726544c987a89acb1e7c3c94d63821e0fda5cac7971729358637d86d109de19826afc9a31321357609f834a9ab7151c5304d598a7218ca6abc6f50dee00b26aac2210691219e43380349aa713243684d5188aa3432215c79d0c022032200c48d091e10042154d4f80d20dbc16c4d4d82160b626a5cae701de0d2a431c025128e218a6a4c5e71a8f151c2b94d45982e25ea077c0ef001d350e36d86669a83189c3c04d3f8ef213d43bf4d3d8f3216843e24d3b8f961f6a69cc63914c92106420800691fb251c47e4d37851e2176012885d117d23ee4c688fa9a6b017c16c48f9933e23e2699c6bb0b6a1f22499c995126615d2698c0530222023a697c18303020d22696c9ad0ea534ae0c481bd040d268e4d289a30fb534a639b88109a4f14d43174d2584520d22691c4650b15348615e83489a3f1e643e34d1d835e2fd268dc4650b09346630588109a1b34343364d178ea6062413f82049a2b1ac43e14d138dba1f6a647c6dd1a11257e647895e9a23134c2094d0f8a8e298a686c7890aed342e41c853b0efd34263a987db171e25e25f3c3510692044c57147078e0e2f9a480c99d1201341e32886570c7610a2682c7f31a070e945074d018fc60f1e2e385c504a2044c585802c878b0f1c01b83c499ff11543d28c690af133f62f887f499f71e1c3c58cd90fe52dee3c38b7a99f313f42b94cf7805200ac1c94b5f8f4e2d7c3384cf585e60bbc08c808a9307260c3c74a53884a294a679c1a30cc52ef65de848a99e31cd41df880a99df0a7c39a877e99db09dc0e84ceb85622832674c5930ac5339e1dd803c96cf06545b38c7e99cb05042c64c738226172a433c99d10cd2d9e5b382d6980719b4601864e92e31e3c6398572925f26744b84883806a025c43689731105214e429892e99c70ac416b481b8f2a206c3e04ce1851a1d62494c9951251337e39b88088ae315c42464957932a255a444c9951111336666c89b499bb207c3e24cdb934e24364ca890c999716446654cd992ca19b266bc05b01ed33563cf800b08e602842c64cd38c721b746264cd18e261b4a667c31f07e533361cf83d899971e7c55f4cc988aa331e2b9866d198b259449a4b4d969a257a661cb630fe133065b787f497971e5c5e54cbf83961a3265ec7130da132ee15e879299731a5c3464cb7936a1d5c4bec97f12f932d624381ea99671e742c24cb18d562f7a657c1af0d361992656c3a50fe532ae3ce880899531c5422a8ca798161fc2652c6ab0f01328e34d866090d721ac01a4ca188aa15da64fcb910f49327634a86609937101c2604c99860a1ea264bc6dd0c9d200640086d0909321244d14c9596622682649c9ab119e0b5a648c751135b26b4647c9af12ed32363a286d09917) (ReplayFast.packedGroup 6 0x29fa7a2c5a318253d0e0b882149e83168c74d4abf8b2e2afa704ca4906aa382279fcdc30f4d3cf64188a209e7719b43c48572996f1c741418cb69e730d7c79bc6e50fb531f65e986dd18fa2cb279ac25b04ca07a2799c86710d622f44538f2f1c013cc611d87da9e5f0a4c11b835f0fb53cb61d583ad188932de65b87f29e571b843a94f298c8206fc3374f278abe3c962078f2389de110a790c8f915aa064c6834f1f8b8e3c7676e8566889b11342b94e578312395a783c44d1e0d3c6621e8f189e37017c2b34f198b22157a78bc63915353c562ca85629e2709640f44ee19dc2053a788c17904293c3e46482d89e1b17642ed8f031bc93a2e0ca8e8b1cd539fe158835d1e1617642ed8de506b2019c73f4e9f90c622ec1ae82b11d3d3c061ae87d3118a233c5b089ab0fe21f6c38d85d90bb63c02130cbaf0fe6062c095826110853a364d08b610fe63a1e15889a111aa0ccc1308335134e232401a8861157222ec4488e8d0a8a399c070818b1d0d3c2e1808c469e132f6c16c4eb98baa38e274fcb331d723a7a66cc71f08a633645f14f078a9215ca782c00100860d6410a4f0385121b943a94f018dca37925a8c71d16a13bfe43181951dfb25b43754efb8f2e286a68fc5a11a3d25ae3cb896a9df314fc2b9496b8b6a25aa6cdc7d31b3525ce3cb89729def0c0462a8e0515a93bd61d28df386aa37ca779c3a50fe93bc6021833a9d4303542f185c686b30ac41ac8ea09ddf16a474d4ee39dc61712776c6f10cc13bae4a386d69dd32b5442d8ab9107e1c6c25f850a98df157c74d841518de2a3a26ec4dd0b813b9e26085c09dcb004c2454ee3827e172a770c86111313b0e0098ec29dbf024c4208549127210242b94edd8222014c0444edb81d6003a76cca0f105e287276bcac90fc93b56001846086b70ac41ad4e9f9d3e0ce2769c699179d21a615882d9066a0ccc033812b10d1353637c87e486b70d6c6a64ed189d62b52767c18b05b53156158835b18a93b3676483329d970ce4764c2110da5388e1818e229a0b1f4c6824ec786be1f6c11883329bcf1c746f34ec5875a0eac55c4ec3978a141c2464ec18dd2239a75fc07d02353ade46b8eb69d7b299c38a8a68824f049c02380e09d7704b409180b49d7304a47484eb780860ce45a7c25f042922b6158835d0fb613ac5a7893f0206042c19a82d911922362443c2b106ba1f6c27588ad127e041c0858d4f110e02da49fc5dd108a24fa456c1911c0a08dc45681ea9d6b042c759cb3705b13ac627585dd1282388c0124eaf830e00dc0ea4ead8f8a1e6450a4b4f85622d3a6edcddb00e13aae0b5822f04293aa62bc85730096025a753cab70fb53a96020854b0ae93a8e4308e9d10fa00040384ea183220b7274fc18b04293a7671c8ab89d3710f42af4e9999c6381474bc18b15993a562a580470ae93a4e21b855e9d230ac470282d9108a010c44880e09d1f34d42b14e23966e388a746c2b1134e268446488f311aa0cd41998179042a007c0c880e11d17019c16e4e8585620d747448baf136626c446488d71c82381419a85d91d0a223442d4e8985620d74430886711223a243ed85d90bb6216c5a7ce0504622d3c4624e898562269c4d088c911aa3a1419a4cd184223342743c06d05b93a161588e4105b2019c0704e8392ca21d25d4c5ef17513a062838572981717bc6058be29cff14fc6e585749cfb34f450a4e7b86060ac41ae8991171e2f0446b87db1c46338c72082d909d6062c033885b111a22d40708e79842a0ce273bc303143d39d63cb86929ce7109c56b4e718de61f7a737ca050e2a280a736c69f179d39ae31e863b108139a637c86629ccf150c2a288409ccb06041154dcb875a372a724c5b51c91398e29f8a7c9cc310942ad4e5f84b609940f14e5d880a24e272dc0d50669396642588d89caf10543334e55866a03542e34e53884a195a728cb611b39393e5218e4b0cc5393638a8a449c97290c70d86a90e2a291a724c6af0f8134f61918d3c96a32d4442d4e47843e1b4a722c7970f85390e29f85749c830ac41ad8e3f80da0b6271ec01303d138ee37886c49c171994330817b1c1538e644788b7042a0ce402180e09c6f1bc47184e358dfa199a719c013091d38c634a86629c5f1be45494e2d832a2cdc6714e2b832a195a434c26110d10f1e3f183c70fbd31ce3ef86f918e53406713833498e71f8c3ef82511a0231cc08c802d1616172c0298d9898e709442b185670b5213dc221802d081e31ca714c7270d15389e46d89b69c4b1be43334e23860638161588e048aaf0b6c3c485570ca538862a18545107d387e3e28a0f1c3b0c8c4de4e1b94861a5c5224e1980d626e22a7c54f000d33061d283091981385e376802512dd38562c987990f81384e2a689389c2307040df8aba9c1f16542af4cc399861e9a706c6650cc2382e12781b29c1327b46f98a9c9c0f0a341e94e0586b2380e0c882d69c0307ac0f48169038d2bc6578898e9bff10540c486649bfb0744006817b163937ee5a187f09bf337d45104df790a226da6fac6f90fbd37ce14682fb07a537c619187c89bdf26c43f84ded8a3a11da6f5c6970f2e1a2a6f4c4370825379e14187569bcb0eb41d58ad69bc70c0c3d44de192a22c146124ddf8d3a1f0a6ecc7971bb1377606e8acc9ba716b46e94ddb90f6217a6ecc6a30f81))) (q (ReplayFast.packedGroup 6 0x3bec7548ead0a171f1c41b8e1a897f0eac1d6835d0fa60ac425f89a71342232446a8b6116660b6470287f103161c6c55c88b7042a0ce40808eb915a912fe3e9835d0fb61b8c79c83ab056221bc6f2884510be218c38d887d114e22ec3f889b3136226d445788c91812235c59982d91d3e062c02f8eb70ba2001c038854d097e23cc204863f0a16071c3a781e9015215dc5098ce9142921fe1ae87d30fb63ce443786e307563ba4780871b1d3e389c3f8486f87560eb43e982b106b6040c46588c5109a23545b083390fe21c6c3a58843031605c40f140db84c221fc06d42139d1a14fc1ae87d305621f6c79c85db0bb21b74422885f15aa224455c8f57136626c460488f311ae0ccc19a821301c2049c001857708aa21ba5edcbdb1ee934062f685eb06ba1f4c1588f390b7a17542eb833515aa236c55c89b71ead336e1ae87d305623a147488d011ead32de1ae87d3056223545b083351eae2ebc0958e8890ff3dfc43f8a1e96a31b743a8487f86ba1f4c15883030f4e26444c78b8f1782235c5b087db1e720b5c7ab835b0dc6062c43f833316a21fca43fc35b05620d743e9885b1d3e22d42de8e78882f26445c787d306ba1f6c2758bc106060d6c1d683ab1bca17ac73d8eb081b709841ae87d3056239dc7bf8f77082e1fd44d989b1115e23246048b8f11ae1f6c79c8333066a1b8c0818ad510b621fc4468cb7060227442cd85a714f229ac06d8933824e390a20bcf77082e0c044e885b10b36169c52d8a7914d6190e29f8359136626c46048b8f0ae611447ba43599e0214fc3e987f10e360d647ba8067134e372c49944179eee0d743e982b11d962ccc16c818b0c86168c2c785a714b629e44e88013082e1c6c29284510fe22dac246441787560eb43e98ec5082e21aa321c35d056229ac3218f0b14f2166c4e8441786ba168c2d38a5b13a2018477b80070dc6149c20b87db19b638ca7bbc7d306061e9c765898f16c21fd47bb87f09eff0d743e98a9d060638b46f18e2313222e3c5e087db06b63df62758efd90c63bf27bdc3ab075a1f4c6f18f798ba239ea73bc26106ba1f4c1588a1d1ef21fd44d989b1115e23245c788d70fb63ce419983350dc639dc65bc10305620d743e98b3305b2062c56a885b108a247c45a887d042a00bc0198283196e0974748852903d217440098f4a9ef339dc1d5835d0fa60ac476582d91c0a017c7bc89b31362212c5c788d70f4e1f6c1ad86e31d3e17442b18a6a9ef33b2c3e987f1143e3dde38d8e0506ba1f4c3d38991171e1f6c1ad86e31bc9036e604854701b60374479809702f215ec204883e9eeb1f4c79c8ee886b30d64774c5db0bb2379271cc5d50bae3792321ce390a8e190c4d9884b1dd1190e599818b1c0a262c3218ee98f4e174453546438fa61fc438d8ec5116e1c541d583ad05620d7416c8991132e2e3c49c87db0c8610241ad85d50e923adc7744e39875638143e98e39136626c442588d70f4e29ac2ed8e7f8bb23a7a71cc7d30fe21c6c1d583ad1666062c7028ec51c7224c44c887a71cfe29aa7b9c8db135538e6158835d05b2235c1ad8e389d970d743e982b1118a233c46a8b6113561fd43f887db1e721c4c38d86db0dc637940818eca9ee30d747b0c2b11d1d3d2e06e80d700e13cb62a383030fa61e9c4c78c0716c215cc3f8845508a23cb2130c26113b13a7614283d2988f0bf4623426184c21f4c1588f611ebe3a7454f8a4b074a0d5417d8f4a9d3b178c1588331105228747b885b30b4a16642d78f731d3a28fc53089c706aa0bec7a48bc71e153dce3ef87e319ee09441c98113022e1724319850d0a793d261d28f489ee320a419885e31ee13ab617c8eac9d3b1f4c15885f10bde179c52083a506aa0bec7a488ed11d623a446488d716c2338c16c8e05066a3d5c0c581011d393dc631887df0fc6045c7b7c25107253db641b8f6b82c618c27b4c495081a110a7b1c7d315723b1465b4e618a7e01ac730487190e217ca5a5c79716953d867b08f62880b004c29f806b06020ac44948889119223cc2ad80b305b631547028421080a024c74b4f678822145423b4f639ec628727b2c6310c6e144429e4f63941e37de17d8df69ec309847afce5914412db65b6855a9cb320dc6e742618fa60ac413089ef13da27ac7af89dd1b860e941aa8b6f0fea3d5c3f98baf0e263d844f386f90da608441998e590f4d3d861aa82b10f4e26445e088d718a60ccc19a818f032e39427afc2611eb627ba7aec91d0a513d6e4188dce9e9f180c2ff803c9983017c2ad426199823d3c3e982b104c13d2e7a58f489eb32bec43a4f578fa60eac7aac71d0fe52e5e3868b969e9b24444664f3d822a18da660ccc11b9e2882704c529004a248a660c7d305623cf47a78261998209847a68a49074a38227a6c7a7133621446818f4c9ea7173c56a4e518256210a130cf4f0fa60ac454e8a47074a0d543d38991131e2f0446b8b611c0a09846294cc19e9e1f4c1988cc11bee29243d38e51131d37de3e983a51e9237dc3fa4cc18fa62a746608a469ea32f14282848c8ae331540098e050fa617c42f78f510fe61c744308ab911323bdc0a885270ae202d27a8c7ef1bca149c3a884e91c653d3e18182fb14913d367a48a0e9c1338241aa8f4b91da23ac47488c911ae2d847028ce304c30cd413083329e930d547034f4792a2) (q (ReplayFast.packedGroup 6 0x58c4e848439086233c4cd8de3143d22162998c2690ff162c28d8bec90e70a8401e484384ba0c04285835d05622ccc70282d90312017c421856310df0c043e98a6b149e004c3d48991132e263c20b8b8f121e2d843f888871d8638e2421c6ab17f5142e12e850b1442340c4198dce8e1710fc64e46758bce29ca2b8c5390c6d142e1d2825d0a162a8c3858a488adf0144044450b84ba0c0c1d2850b1c5a15bc510450b86a6142a2b7c82d0fbe1c2c3818a428a170984510444d854e1df2202c7d30a8e15d42b98edf0a0e3b12130c82d0fc5097603289d8842701ac64c81e5960a0b620efc71b08a2329a0eec16f0335036e29f884f0ae9019613080db00ca28740ee81e50b6616942cc85af05620d743e981df060227144e389c3089a17c42f3821283bf077c1ae82b1108617442ec85db118a3c2c4e385f119b5077e0ef86750add079628582f905f60c042b8835d0fa60ac40f281950dba1f6c4d389a112ae232446a8b610ca20cd47ab8baf02563a2c55c41e58a160be417d83010ae20d743e982b103ca268446a8b61066a1fcc5d7812b0b7a3a1a0f2c50b05f60be4180857106ba1f4c1588f391a0217642ed8845004a2b5442d8891124610142f885ef0a7e2ae438e82831eae26cc4d889b512c623cc46b897d06660cd40f2825d01c2000c43987570ce611542944405880a283a2b8c35d0fa60ac433a89b11eae1fcc5d78571032a1b743ed89a71342255c46488d50ca20b74199833502f218ec0958043157515c64de8571142519d61ae87d305622e3c46b87db1e72340419a86e30c87040c49f45718e2a3bec0f48e4b0f8d142e285835d0fa60ac432185710a16210c47488c51e9219d2421c5d1196d19d628585db0fa6262c2ec835d0fb61b6c2e882b11e162ccc0c48cdb0fa604ac2f8833511b626dc3f984051c9d190e3e98031006617ac742456f91d63d22285c35d0fa60ac4285856f0ae3269c4d088c911aa2d845998e0506660cd47ab818b1ca115be3e98d011159142e3e985eb175e303445641dd943a01941ae82b10fde07742d985a50b3216bc2858301138a11347ba89a912fa3c32285c2b106ba0e940ef844d17b6142a2b6c06b0165142e7028ee8889b17bc28284ff186a271c0098f0b1e9a12320efc7d3138a298452785e70026221c4d389a913422224464890d12fa2d842b841dd80ca28740ef81dd089912fe0338006889b0eac3e9844d134e268446a88c91c0a39042e88e7e889b178c7ba85d10bde340c41b8f6b106e18c40ad8a17142a1e645df8c430f25077e03281df03bb0c044de85e303b9077e0328a1d06ba0ac44c58a1303be269c4648e8e880b26f441b8e7c83bf0e9450987ef0756178c1ae87d305621f6c79c86e301ba03f41ad810b020e040c46588c5119a259446a888b0672077c2f78ec5116e08540b3817902e2230c2b6856f0ac6157c33a80b11df626f403c81e914860d6621b800e83d320dc6e941df942a33a45908051011207767b68d0281bb24fc2f58de480cb0d743e982b100ca16cc2d285990b5e03740ee87f5136626c44648c09171e235c3ed8f3906660cd43718103108a22440ef8301138a271c2e8893283bf0ac41ae810310c622ec42f8b3305b2062c0218215005e3a4400385d10b7e29842268a4e83bb077418089c5138e190c4e141dd85620d740ee89a7134223245b08a131e160d644e341dd8fa60d743ed86e31e72262c43781dd0ba221fa0eec7d3138a293c42f8de5002623ec38d85250fe22dac20040dd86ba1f4c15889cf14d229dc52c83011e1614fc20280131196231446189a71366213460387f50fe215cc1d683ab074a19ac2838f3280cb0d743e982b1143a01943fa89b3136226d449488c912c62e3c46b897d0fb63ce419983350dc61b74081884510c62b5442d81dd112222ec48f80dd0ba2077c0f282151c4200bc38e825d11e60384001806710e619cc7b185290906156a0f2c8c9031605e416e855511e5077e01880331e0a038206ecdf70206216c4b187d30562142c49f87151e5203720eec8c905620d7416c8b330316040c457884510c62b5443e88bb123e085401780330e3a0a0c12e8e910ba23d2c3ab81e9002614a2032ca1d03ba01943e989a116c21fc438d82b106ba269c464895707560eb455c81df032a1b74745865083bf07743e989a116c21fc438a84bf1bee142a032c7d313422d843f8871b0e2a12fc18083ab075a37dc1ae850b0dba269c4ab81950ca218ec3c48e2b11920ac416e89a111e223544d4897d1572019443c89171e96139c773406592ae0654328863b0c7a38ac46482b105ba22bc55c886b11f239ac4538065038e3a8c011828908521d6424381e483bb12fc1d58df706ba1f4c15887db1e721b8c36e81dd0bae38e4431885b0e3622ec3f8850b136626c44b188d71e52085419c80dd81ba16fc41f863f11e507763e9835d0fb61b743718f39097e0eac1d688430bb63ba4780884510c6224445d87d30e361fc44da897d1362235c4d989631bee0ac42858f29042a0ce4070806705ba07740ef867309fa1d5a421cdf70fa60ac449f810b0206142c38a87f1136626c4464896311ae0b747948339110a210a285cefb06020be42858e1e910b077c0ee818b06020be46fb87d305621c6c3f889b3136226d4604896311ae25f419c8757042a13f445d8673110a) (ReplayFast.packedGroup 6 0x179c2ba4f9d889e122a7cdc5a5103a1f127ccc3a915ad3e5e3e885e70fe93e562e28f938a3e1b427c8c73d0c1e20427c7c123024a1fd27c6c8110ec22032684c28d06ce34227c5c7cf0fb53e2615a89389f0f056c3174f8384c63e0a7c2c17302d20b5a7c1c25707a53e0627e852a9d1b10947468c4c8e9f1d3c1ed4bcb90662f2a701c3631c053dfe11983d2809f019c0274f7b8b2a15927bcc89f03353dde282866c9eeb09c43694f71844e1b627b6c27b07913d8e11383bf06a13d861b383d29d2f064474b4e3f86ca38fa7acc7a9176a0f527a8c5ef08a215ca7a6c6a50f8d3d2e3fa8baf10e13d2635b83269e871f143e086b1064d3cde41a86b50f912db60ca8b6c9e133c243ed4f338dce139c7154f2f86da3cda634cc690aed221e2d9888691bb241422e4371908a23741b84f2d8c221712790c8c3131d3c361b9834884270c141094f058e3617bc3fc410587b204141e94f01902e202277bc10d1dd3041c1ea41df8bde077a773c5fb10193b7e41887e29d970d746af4eb9993e1f6a75bc2270da532b63e98cac9cdb1c9c7364eb182c60fea62fc19518be1e9a756c145027e0d325e1c83717853aa631d863d107d2db62128b2f05b61e245b64ea3864a1f1274fc28d03c524863c8860112413a463e587151a113a363c4855a9d171154009806b0a7e232c46288cd121e301c445848d189230c429185e302923a2631987bb0c5d3a1e0ca828d18de23b41e94e858ce202547084e7f884e107c5664e7d8b1e158a73dc6fd0df600b273cc08505e139de1a982f4998b33143384bef97de1232728c6b50975393e22b84591575392e1c783910059390627b87de98e731cc3f18e2d8fbe0e041c184f70059389e07685ca9c4714ec25c4e1f881a11fa702c53b0c6d37de1a5824306a1378e3a88b5b0f4d372e099862e9ae306bc3314d01851a1d5a66dc36705f606546374cb78a523c8448f4ca786d605341ed4c998fb60dac1b48c7d89c63822637c957119231563288c358f160b5a4bfc5631dba25fc2e543e98fbe1f8c1288c35005a13d4316863707d230e609c8164986b04642b14c279eb2193a5fdc1af17b71bf437d82ef05e62f1608c802c96d718f415988f29597063c565497986da1ba43ed49338c7a0acc49c44838f961b7431c871516d61fcc3f881311266120c3368c0312c2258c2738955171e25ec59687db0ea2043411c885b178a219a241c7150f962dac3f989330fe218e436e848312f625e44ab8b8f165a193c3ed84e7021a08e44c544838f961c545b587f10a0a120c3f9893302621b743a88867123a138c2944b6b8e2a18e43e586dd136626c44da895712c62e3c4be8b2d0c9e2f4c63e87db0ea608e40b484e704ae043456a8863117e22841478d890331120e38a86390f961b7424187f1136626d44ab897d1ae2193a241c4830e2a18e43e586dd12f625e44bb8957171e2d84596864f0fb61fcc11c8423021a24cc4c5cad51111257e2c7855e89071c5431c87cb0dba1d443a985270906193c4a98afb16c226a43f987db12662224086823515a924ce38a86dd04c609645e9895f0ea5248661c858491fb0c545fa48f9904a10aa46dc13b01412226282886f82622ae2285c061056a0b6220bc36705fa23244ab82df05ae01a4030878b0566194432986e70dd2106c56644058d66005c25b41e78cb6197427c40dd8a1609743a3840510de105c50f8f7b03ce037220bc3310fae0e5441c8a1f07560eb43a387d31bc622247bc80dd9bc626445e08303171e0d6c1ae87d30fb6388c45680dd0b36169c5308a4f1d62105c79640dd915a378c4c88b8f0fa60d743ed84eb17820c0c1ad8e23138a270c2c780dd1d623cb44e348ad8b62168c4e248898fa60d746f18991171e1f6c36d82b1131e2d847118303042622b429d86ab0eee1c4c20b87f090df287c2858f7b0a1621bc509488782c6034a437c303166e0d741818f60908717ac5f14405880a287c7bd850a880b142c1ae825d0e8e210c20281e710de169c535830311b521be4e889cb060638b20f3c35d074a0eac3e9830111b6168c2c781e7130638145478a5514e6378c0098991082e2e3c7968886880b0e942028a49147a169c2d188ad138110161ae839f0e8e1f4c41c84051426222450f85a70b46163c6f18e231386271c4c88417171e2f043ed835b1e5a3ac2202c35d0fa60ac418088f914d6378c71184171322263c4378b8f1782301c5b085970fb6315459987f114c23ac40c5840491f3168c4568a1e91e31c9c34648ad860219141ae87470fa6378c7118991132e263c5c78bc1121e2d843ed8c5516661b6c27581891c6222b400988f10fe23d441ae8de313222e3c3e987db09d6388c6f248f180263b0c375896d11fa24842958400915b1f4c52b8de501ba2f8a421cd0304ba20e4285835d073e210c4568a19111238b450f48ad84ba142c1ae83a507561d1c18088db115a23c40f3c30106ba1f4c15888cb118a233c42688d51356266c3ed84eb0f56296c5478013032a1ba40f381eb1e5e22f445f88b515aa040c7a1833891e30d741808f6111b729ac7168a64915b14ec180883906ba1f4c31685e3115a232c46288cf15f62d844d5899b0fe21f6c38986db0eee1a7c3d38c6f152d22b61808f709087097441c850b073e210c5098889143e1eac4c88bc11ee1222617c830307ee)))) (q (q (ReplayFast.packedGroup 6 0xb27a6c7971e9933763ca8cdc9f7b0c8441a8fbca257145420884d8a253133c01680e70b8d449e3cb86a50d192cfe3538b3ea24b068c6d651238586003a890c7431021447e31886330b2e14f2864c13b21911db6318876d0c5d447631c8c4ca23702e488cc11502c9445e0a29108a22b1a543465113884a1222888c6990d19443e076834ea21b088436950b58d7242d2885c0172065442609e85c6a20f20e4811510586d20a2c1e9510382c618d2880c733101143fe35c8780a1fb0ef467350fb828a18ca04fc09f001d43e636d85230eed43de0ff8018a1eb0c946b550f38132003a878c15b007943be29e862ca1db25f43a950eb89062812874c23f0555439e31081611aae1df2872ccad181a4132871c1cb041543862cc8584a1bf146c5e6417782ee085286ec5f10fea04b42bd50db89ae133c07680f5005a2b8400750d993ea435e8268c0d1de5435626a84d708ed434e29d85af0c5943462128c0388aa300a867ca2f032a276a6c5cd8b13b1433617d89d8a19728cc36e8a2ea193015c07b50b9901a42e440450c78c72193a486c90d0911431608c839ca187184c860c73d101142fe39f880aa17b11fc85dc4b7097213cc22350b982822c6a85bc81d101142d600b820ca05309e401e4ff586ce3fd206ec2c901b901960ec80649feb0dbc7fa40dd83b20372743c2fb1d0d0976164825c9d8f1f3c76344c5898a40a262fc30318bd3bce3e98ef29f4f0bec7d34e0385f6380a385c7050e153ce63e78f389b4f147c6d350978f9e425a7fcc7311ff1210e3e888429f371e547cd4fd18e6e3f42859c79514453c461188f109ccb09c473250698a2a41a27eac17d1fa9236e02b88daa16306cc3334cf5801206a467a50af85861e4a856c79d0f2542ae03082daa0cb3d5483250a980260c1c0f550a78ace42961738792a147002404450a1801603da84fcad510dd3b2e3e78ecaa13b1f3c1ae8f08a13710dc2b3509986320bca84bc35d0fb5425618982eea12707440c18792a1231a5c3cb87c6a11f05f40da4bc9979212ca846c05f05ed422e11486d2a113021417a4fb386ce065466d89a716ba3eca843c3190b5602146b5508592aa2f0462a508387aa0f6c12c8290a1031ca441183b9101541fe31e81690ca141f63908d8704c641ca83dc9550c9d41e60058088a0ef08dc11e83daa0eb08d414850738c7219ba838c35303120bba837c3090f4d41b6370885aa0d7083c106817b037141a62088478a0cf209c73850658e3a1d5a580c6db1601418e2d38c8aa0c3151c2f38c48a0bf175c2ea8ad4932b10dc4ca505d8fea416e0968574a0b31c4c1cf8d869fbf0a147ef50578dca0a2c3a950558d2e1f0a829c3690dca357a828c0950be215d2740c5091d012ea66038b611751413e0d482f4980b004c1838c04a09b1f3c1ab87daa09713fc2848750a0930624596504789ae1712822c4252079410e11b83d2a083205c3f1503f8db61d2c3f2835307a540f63d28b070ca531663798c58a07703d41a7503997820dbc08582dea06f03d42e54c7798ee1fca6e4c5471b923e5a767c2b31d9d40d66038b611ea21c6c3c287f0a06703440698051014940c60428562a05f12e470f84baa05b00d4815c8a9038940a637d84350da214742095027857a283c812c3571419408e15487789fcb1a6c7f24fb78f363eda791cab31e4540864db885107a5407e005808aa03b08a436b501585e60bbc08c9014a0370af4177901986f60df40165017857e0bcc17786630cca046427b901584a200b2570c6c9049e2b845f3500fa01e17142e384d501e600f4808c227069209ec369500fa01e089c80885c309aa0d2c809c1450079404636885cb0a3e03cc01e500f869e170c36b4f5584b23d52742c6a516d115e65988c071e7615cc2bc871f0f1215242a58e849e772cc46038f3aa01b0c6c18e8018a017192437544b5803212d2804c0f10b8d401e2c9855ea00b1cec39f8a1b0a9f120c511454d8a9a153a6e2c5c10252040c6e250038fc61f7c1c18bbaa0032b241c887e29fff159c32f82f49ffb255c4648c350ca53fee29d85a30c593fe63508ff7839a1a3262ec6e718b93fd61ae836d075e237c42d4ff3877a20327f8c8190e860eec4054fef905e0aa43c04fed857e3fae160800e9fd31fcc5d78f8f04b62ae27f3c2c10f220afc00782bd1b4a13c420784110d161a4c0e88caf1fcb1a843884fe38a7620e431b4fe18c9230d2569c42515a53f7e1458ad69f63065c7d84fdd89ee110a7edc7d10bce1fc27ecc4ef09b13f5e08980f69fab09041154fd3822a0fe2437c4ff10dd3f463cd86929f9f1e7c3494fcd8be20ea43fc4fcb902e1f7a565c427083e2b2a7e3c7270d1d3f0e31c8fc3159a3f147e34fc98aee14142ba4acd965a239c5664fc79c222ae40f1823715a93f160e08e5f0cdd3f0e0c98acd831a2b327e0c18f05660b6a7d7c6b51f5d3efe2d78dd8982330442ad492b80d624aa7dec6b70f913eee35b8b349f731cec75b4fb78e6e202a7dac0131c663e042454fb38fb61e0c3284fb192f20db45bd4b6d8ebe18ca495c42512562db27d7c5af0f813eb61b1819705bd3eae306858889bf137c2614fa988aa10947724f9d80263e727d3c35505622d9a7d2c5ed0fe901a61b7806905bd3e8e2f78be29f3f151c7cf4b6d832a2db43c58b2e9f43106c31d86529f3f) (q (ReplayFast.packedGroup 6 0x4ac680e800ea55f050401e5271a4e229f2956c7a123cd4aae4f88a0b1e16275290ec03924394aa659191fa87bf0f7c1f08634a54f061c00752a5945229bc12e89faa207209488152a3935e003a950c35d06ae27da94fc05d001d4a763e78a0ca52b2c8c17851c384f6470a949c8350899487601d83caa38348749499295247a470421b9117252e4a46940800e900f4a4440388050da60d0c3c9529195be171c11083450da6200c3c951c1a52a48f4949921d2522051494091c1253710c400751c1a52249f48e05299a0320bd294ad295222e4a4c948923d2502487494c842f001d4a6679291c0a52f2bfc0075295a5260e5c8e085c9068e1b5a949d23d243a4a440a28da700794a4691e928fa2124a325dacbb523b14a366bf803ca50749f49418440a517411c0075289958e00f2919c5c50b8e3c9492e9232a50f28d45528a49140e3bcc1588f0f13654a1616c89f483cb28e450587a70562079292bca8f154a2a8c92b8a96a50700ac89a5281807a145c81b4dc19b82288a93fcb23190b0b046424f7385623dca6e0cdc10fe949f6277840f088149ee5188715146549e63d29277946a2a9412e8a06a4eb28d450382b1066949ce51b8aa704ba2822938ca2b04ba27f2937c2b106aa0cd2936c355042549ae01d83c2a19f433c4fa526980fe003a933c6190c361df2932c40d08ed3a1e1b38e86a4c70c641784ab19562287a930c7af0f25497e08990c8a4bb014c91a525b80ae236c91a80d2a4b32adc826525789062a7292ac4a309e61122929c02900560e62928ca4306ce2802927c1a504a515f62be8476a49b0a34521524b82c200b2924c2c304ee491e1118186a48b464c3d3524393c641bc51f521da43a48f401e8145247a442401e52419b2a1f4c51b523f946a28a410989bea47b09ec13986d2a3834704368523b90721df291cd04d149948de0a2813d0b9148d608880f6a43b00e490e803b158e0f2a919c4a70ac52fc61588bf0a46327a45188a451be6280a608cc110f4948be29f8a14a45b29a429f8a76a4572dc43f25229945614fc5145227894e12542c25225862a39e2911c7a5152d488654a845514b1487e0ea8186a43b135480e521b98321fd290cc7a5143d2f463cd8bd0a42f0e0c016521589e61102909c79f0b154846271893ea41f183401e520d805a133c6d4520b857a1b4c37a8d57221f40648875209828204ec1a8520784ee0f22902c13b00ae0292901ca990ba22a02900c4550a7e122448888f4a3ff20e48814b4d969a41ca8fec2c506a147ee0d7831305ed47e615f82c314160d7451c4571907215c28fbc4f30c6d47d615486a1041947ce7f682f4a3e3159c02f8eb2a3df1df43bb8269047e1ab41554f239b52355c79151ed89da104a768c02d16463b42871c1a121c530a629d8c28a3d70ae446151e9882a157a8f3cfed0f2547960e591c8a3c71a2c349869b03a147860d18b1ca3bf364400751dd83560bda8edc09d007916562ca9030876723941d951d7941e0bfc8c991d713e5377634d868c81af035c6ee51d98612381a8ebc415084a284c7bdc0851ef51bbe012896f0ddd3dce1ae90971ee60cd2841c8c12105475630d855ea3a7181478051d1853a08128e7c5d114954736239800ea3970d9c1ea51c98d361a428e3c4730d25471629e8636a38709b43be51c18a3e051458851bf8e761ce401e51bd8efe1ddc12582aaa377227c42f51b989ae44d28dbc24705dd46d623a803ca367045c0b24f8189163e0424751b1803212e28d7c02d087e157a8d6c029022a14f43174b49861a004c5a451ab848e0ab28d4c50f08ed469e2d38562a34b06c480a8666a25317f489451a38e5a468614f877aa33f060c0bf8208a33b0afc0074fe98a7e25c27b0c26b055931a629f8c690f493b4604082f08ee71dcc3b3825295bf171c2e280ed15bd08de1b387cb11da269c4d98f6107aa362411b8fe9020e3b428cdc6d9129639925e3c3d3178e0b5a8ccc7990b2616128cbc3811aa9465640b842aa32726f48c8c30b141d30e631b8c390c59463e0d18664a31b29dc38a8a74a31706841774bf78fc62fdc3ef4ded8d1a37b4348505f8352199a71cc7d51322263c5c78b6120be38e438d85eb0fe138e679c8e38a0bf263c5b08f5713222e3c79c87d50fea2ebc2f6905f1571462628f8607230f1cfc01e5185844a00f28c1c1450c0a339a6e7c8191b9d4606349868d0d3211da8bfc743101545f636d86d2a2f708a41a847718ee218c28bcc37706ea00b28bbcaeb0fc945d63f187df07062e5a8b9c229001d45c61778c8305e945be4169002a2db278c1848a3ea2d7179c664516988aa25c2821c7f3175e311211ec23d20853dfe11c8f7ea2cf0be41798dbca2cb1cac8b1c72d0079458629f8ab4a2bf0b5c16d8653021213a442f515d832e2cb411e82d6a2b70bcc8acc1a1001d455e18587aca2ab09340dc515385fa142a8a8c84115aa0acc701514f89ee159a8a6c1af1ae2199427b9014a2972dbc7cb514984a2093c17b514781020c546c7514590f222525b6cac90da51d763ae8b6ca28714642e2514180a202826aec1451ab944fe3c8913d8d221a2c89dc27903a12dfe2cc8b7ea273158c2b385a3088544de89b8aa70f9a2a2289bc7cb0fa22a1a89ac6d70da209d41154f2b85163caa899c8030da144c6139822aa25f40043ef512d849e) (ReplayFast.packedGroup 6 0x3cb404486b3144220ec96c85e30bee1e843c98fed24f2263c5b0934a9f2713547c9535394160bfc5264e4d9c9a291a14bd3090b86046c016821b052e094a980c83b0b8e18cc0879300a68f3cb4044934726a61a6434d8d6f249a154421f8b2324f249cc93b89911b7a2e3c9aa535b84920e6a9aac35325c216e49ac810b1d6627ca926d27d1dc649329a9d3471e5a02248e093530d8a495c21f9354a6af4c947598a0aa6ab2c8c2a89343268a11e492f87a10f264d3c2e385e326aa015401e8563053a187430d83fb05f2287c1a985b90f4a26444c78b8f26ae1c4c3698243005a03f451093599b2a1f6c275893f0dca28729aad34f0b8e4d0c16392c30e26287c2f19354a6af4c9454d8a7d14be115479d5355944236543d2898f16c21fc4511525f8bee163c92f5257a4fa110494186d10dae4c24014800924ae00e43a25353a68e3cb40448415094e1254251843d0d6610ec5918f8724f249cc93b92e1254a263c6ca8dbd16c2301c9a692710f4214fc8b08c110f264d0c9a785c70bc637047218ea50ae604b401e825526a2286c33587f0a6a32a6c3208e4ea69f044c66b534d8bee497a9a3c0890cba494c1ca93470d321a6c2208fed26994d2e6ca934aa69b1e4c33b86d3048600b404382f32693469c1975347a4a63cb4044865d268e4d24220534b9b3a288a9a4c39524a64d0c9a28fed0f264cd43d0807f1cf94d1e796883b268d497e2e3925f0b0d4c5601c93150c1a171a9a3c3951e5a4b642fb92aca68b4d0c2fe93150b8d4d0e26a85f90b894cd69539185001d4a9e3699029254d3e1e2fe8f869e5b3f2c796531d866604a407052e580360cac1024b4f86722d3c19a52858f9e4b92796d1c1250a1844044931d1a5200dc01c865d1e5a171c277813301e2320c00786cf266a1e443fe921f0d664d0629e8632a66b4a1430885c701ce3cb4277802d045a4704044931d026600e42dc880d23ce4cd42a8843d0a7a209431785a71442287c3d28991178228348c987cf2542357c50e86e3127e0d6c4f95335a66a49f298ec6111e5a171c277872919054a160449285087e17ec2e38ac7263a00f4075931100594cfe1b38a24a67b1ca44074d638226358a99dca112673312450d533781ee00a40878441266b129c251862ea50b17ec04485c50b8e49f425384a30c5e043c66b92850f253f4e08c8fd2a64701ec5925285958e493421d85c7250a1ff4983d2c31db64c8a943c06b18214a1656391c1230e203a400c8010b89493693e8f21a61200f278bd1bb0331372e0858c10992f3c843d241e5a49a279a044cdcb192e022478b93350fca1f7c9198f5b06a6186c2f185f90ac6017c9798119099e3c940168e4b095609241268243260e1afc5b687132052081417c928703ca1e9c66189910f0e1f4c5e09284a66b3c5c64b8447088a0e5c01484a7095617142e592f32192178c3ef8f5b0c46033c999ca1f2666263c922533396c24cb65068d9b144526061978980a4af03dc8c2851f0b91325e64b8dcb8bfa4b542e384a70946372a64bc0891e2e4cb498392570bc6105464b5331a612133c96186d304364bd2984c6d104ea1b5a983d32d0bf2022498393090d8e129c21c803d265f1cec96186d304364bd42b1532d8b8a48cc1cb532b860a26f278bc5fb25aa17142e384a709460e5c31781332465325e3d289911e2e255464b932994364c9e38a8a1c9e2f26444c7895516c2325c92087f0992f2a4c78b8c96a64b49046615323a63e00b2990c1c9030d4c7e988803ca63b00f439f931ba586003a98cca7b14da282445889d2a62f067c0c35315806e1d146415313806e1d12988c73f261f086c369530d81e2003a985c6dd212d4c263538d6f1e4a4b5436885cb0e7604fc01e4d298f3634a2983cd6f088e0e5c01586d71dc6461489a5305956e425a981c1ab05dd4c0641d86330266059297fca1925fb120c50e52fb8906291a97cc2f103fa0bd26ccc24305e902260448d991dc63c9425392f782b63f8a978c5fd0b8d36666cc92f6a5df0d744f952e586ba0ce2028c051001d4b0e8c286d2811302246ccd2c30d7200a401584ef088a4b542e592f31dc6366400491650daa08ac2b1829f24cd320e07380f125e1022697292ef0d3e125425584a725ee3b8c1cb8563190617f42e3811100a64324099858701a21e848f38088a5ef459497784a725f210e42b192f309aa4bda97cc3970da14bde369918525ea086c01e52f5a5ce00b2978d2f100594bce2e292dd0b954bbe79286c30e4e1b42972c72923822b1c97284a325de208c407877d0c2221ca977d2e50d72128c253872925de1b4436984cf072e158c97987ff0efa09a487452f38b8e2aa402992f19c8e003a977d2e5094e4704394880b0f26365c3698397030a158c976c055001d4bae9348562a5d3497417a52e780fa003a972c7291e4a1b42971ca7b1532312452e52e199d627ca96fc19513b14b7609f925ca5b72ac44f952d9894e128c31652d7945e0e9452152d59e4a1712969ca37074a292a968c19514114b3e150877ca59b0c5c17852cb84e609b412952c98f3e161257bc3bf15ed4b1e11086d6a58b1f2c5104c9795262a8464b8aa6a5871ab435c8442a5831e7c95fcae70f254af646d8586a57703d400752b984424ade39486d2a56b182c6595299857a4a62959d23d04421b4c36b84d50e89))) (q (ReplayFast.packedGroup 6 0x263c60392e295cb14fc624433f9dc63e5479040898112470419f92912382022419f9281206e4704044833f15ca4a0680e85c322f534961618d2495cb170c572834a86830d042e1917b15ca0d441108227005a046400792a725014dc692b85c315ce0d2a948c34109de170c8bd83410b862b941a892910442050c007802d02320172948c3410b860d44113929086830d042e5517b858645ea953c14300b90cfe04491c10b8a171c56f84d504424dc411080f315fe0cfc12692a6a6e32b9c1a452cf8e6a208c967536f8bfa00f29b6cae50f2540de81b800ea6d7146c28f8692a6d30b0c92381cf00794b4696889ee9af320e46bc5367a67628529b2cf2520394d8e15e837324494d863898cc2a6bf3ee401e535da0fa2b5a9acc0f30bfa1722923d2470079497e394920ca4af1b44984874486830d0436b444590521f7a1cbc483145d022604483970b4a158c92b84450d6a46da222c089072e16942b19257088a46de79292f2888b022492f86bb26aa0e5c21c80890b4a158c8e08087005a111418b8b23106e2f0c1fa8791236d111604483970b4a158c03f80872062128c61c87af23bd0e5e0449257088a1a8c35a925f072e32329abc25d1419495e92b80890d621aa492f935593e64d4e506935184ba288a92bd257087e022432e9351062e2c8c7f682eea6a3022434b86a924be4d44646d3091f2a32329a8c0890d521abc92b843f09aa14f48f387b50f5e158c81880871871495e04486af0d2e1aa492f9256a69f16cc5e1534d9e5a1e4a9a5ca8b13d229144a88a02a68f05fc3c952759b2249a292fd1c11dce0222918c2f505de0c740454f2d8b963b8c66b4ee78f2a207477348ed90a237ca117c715195906168fc8a0a82934a8499f89f48113287c11780890d361a5479681850fca05243f283530fbe20c4476843f1c96288c686cdc322c61e9c4cd8851141a09744fb89d7074a4762476d27d0da21c4c511883d8f4a15ee4c78b61092b3414506422f81123cb40c287df0fca05241a98415092a07643569257087e3e547258b7108f2497c4768a3514b62a5c5528a9d140e292453c87d30e2a0ac41d28455195a26cc4d888c91812258c46b8bff24ea0ccc3c480d50b8e178c30d857b0ac6011c02f82dd045e20f2476c7e516e24d147ca847924be392c0ec835311da3434815ca27146228cc4fa8a25145600f438a8c2508aa09544cb898f1e7625942f785f117fe19cc01a8641205534363f28b71268a3e5423c925f1c962b6696d87a10f4e1e4c4c7934f16c2171c2f18d9a93271f4c7798e4d0fe123b651c8aa11536297c53e8a0b26a6293422a82b10f4e264c7598997131e23b402f890f12ca301c2b1848b0912169c4ea80af01520f6c3a68d0c892b1f7c3f28149105a1b120a4c3530fae10542dc84a7092a128c21e86990d6610ec3558e4b16e24d3493b8dc3254a1e9c4cd88510292458c56c87151cc648c256cd1631b861e9c4cd8851131e2d844cb897d1322249c99889db145648a44fa8a251162372c1468fcd1a020f6c271814f15b2177a998c25d031732b44fb41499b861e9c4cd8851131e301c4c88bc1254a28e45508a9b13e229f433b8a0b149a37cc6088ce3051a0e8c1d0806703160f6c72781491ada15ca997c77507f54c962d39030a507041c1ed4b538f4a2d4c719527f8bee17121f3c2f307ce0bd2926d1190c61458e519825d1409015e02b800e9cc728c41d28a449b83050c09d85c88cef398c5374297a6521fc20c2cdc101120a5c0c2865d0ced37060448297087e15f40c24d6f8c420fe233bcf9522c63e5496186d3007a003c99882690436158c9338daf01d6171a2bec5fd0b8e320c09987610ec618ca14bc089030a1aac93e92830da21b5c3958ee32309061679680890cba4d1c0c286990d3635bc926843f1b8219dc34d8d6f0d3214f414b879125ca1b4c961803d04e249fc99886930b8e15f42b152e58e7600f233bcd6f0a7a0a5c3c98677258649fc2e3803d265e3e1c998861d023600b293fcedb005a3e1c01e5279a4fe003a6e0c0891e5a061434d8d6f0d32493421f85510b7217f42e38c8301e219dc007879323ce49e493b89911b7a2e3c5e08dc1244f28348fcc25d13e5370651c8a0b06b64d4214bc29724f249cc4c78b61244e178c9a542979fda45c20c2cf2d268e022432e91c11b821b1492b843f1f2a06149a293550b8e17dc3d0879325ca17dc3d087930bc63e547f682c7258600f4389826f1f0e00b40b0829707e6017c17c8a1f055e4c949ab91f9154d4d562a885b924ba39f495487a10f26335c07e8a1f0f4a26445c78a2126b24bbc5065351954e47e49ac4185a68a061299bc0830ac506169a1853d244e17dc3d087931fda0614972c055007a158c30e8296830b0b1c01e818503064b0c137825325ca4cd601693018106469a913c83b2602169c3164f9589aa3e527c3c21b0532094a6e0d355011210f435984a3094e3cb420a8f872686489c2f185f70f421e4c1579335058200f4952927924e649dc9388dbd04aa263c6ca8c071b824ca49925335855e178c7f692a524f249cc93882c7131e3654961803d16c2301c38982550fe249dc6e0c53f1b7a45846e08c111c8615cc752812d26a1489e9a18089087a3cb42e39227266e1e8402d8792a44f10ec98a8495094e19742e392270b0e1e4402b9334a6ab) (q (ReplayFast.packedGroup 6 0x28fa9e3c53b10724f1c37b844ca78f00b40b09394960b088401642bb960a283a0dfc9551d8218e424085db07b20f5456a885b06ae240c0df8e2112720aec001845b0ce2076c3ec86509f8b1bd49df4ee9933621441b58ee89f87255437384e7218d12fe31c899712ca26444aa884d17821d1c9e38a0914da4b4418184bf1cce317c7e286530e3e292c274841f160a3f0c2f88a7aa78f284c3e5898f16c216e44c889551d824f145d7863922ba265c4b2907d090246947c489fd160a370c9e34f898c7226444aa915d1d82265c4b281950bb6194c56a885b10be107c48181bf1c423e2400353c790962c14507823713e54f1631c899112aa45744c78b61132e259483e87ef026219b428293c3a34a21c29e0c34114314efe26784f8a77b168c2af53bb882a31ec044508f8482423a472ce4322c214fc09680490ae600d472788e5056e0eba7ccc5db1f31239e11e88e6a34b17c455c915f8bb62b520dfc005037e116c338515d884e1b9c3274c29907222260b18c28897f065418187a713222554329841f132e25944268fc51782317c79488890f0e457425f4e67832a0c0c3d3899112aa194c20f8c5f09d2265c4b2884d1f8a266c428898f16c22f04733871f1f860ea411e915f0dda1e1c4b68e3f10c53f0e181886712d21bb400f915d056a3f0a8afc23d0dda25a44b6886710c63e3c1b283d49ccf065418187a713222554329841f132e25944268fc51782317c79488890f0e380c25fd15f097e0b6a444c3030f4e265c4b28f290cda19bc4c78b611322330c3f98505026222247088e671f1140ee099902b821e0592686c53b0b2e18b2582c8390a76165c2fb862c91db00ac8d2470f8a7200b22c1c309061626e21a0c58306821c0e418870e86831c0c5528583254e293437c83410cce28e40c488ed141630945828c5295b301fc2b348eda7763532381c583254e1c0c81d86f90cce2b6454b8a9d146a1c5447686b3034606b452d9135099e3534915802d149204640898cad0ace171c4d98a6b0bc617dc6048ae514f123b64f68f5b146a2a7437c8a490fca32b41d293bb136e23b45034ad9a54e160c37c86670e0640ec68681d90d6606bc0d181ad226a133c6a6922b099e00b408984d52252171c2fb8ad92055343695385830df2199c381903b1eb61be43f283531a1a4eee12686f90352392c2679134a77328a49d2ccad1479062e0c589f4a65328744ec91d9141d40ee2c186f906811c0e2c192a70e060d0481d8667036206a489a8d4d099e392a81dc583254e1c0c333903b0fbd160e2c18a229d5b176c2ec885a97f717dc2cb85868b07160c50f4987835e2fec3334583930e3ab42c192a7274a1acc50693290f492f6e32d8bdaa65349045109329131e2d844cb896512fa26445c787f30fe2276450e8a1b07563c0c79493b91a761d44825836109c637929dcca1b143a1b6c371939d0cce06c40d49135001e133c01f802d01fa217c4c58007276f18fc33653a5930e3ab49208583254e1b1450681af1c6a199c3d286fb131e2d8499487f11a0a178c9d292a8930f3ab42c189870d66489a956c58d093a1622580cbc1171e425c5808b32930f160c3628ead254e261c92087a51322263c5c78b611442287450d89f30e2a425c3f886db0bc64e7433385c50b8e068c0d684cf001e03ac01649879d5a28322c1ca23254e261c378866703623ab40d4913509ae4ab489a84cf09ae160a9d9c0870acd334676d85c68b0700b400782c101d601ec3c9805d0b06171a4c3c987143d248e42389232765236646c89b3066633443f949879d5a1bc435692a7130d4ed61ae82b106653c4e0e08f12930f49046df898f16c228344c387f313b203744f949878e26261a9d9c48b091a138429553af8be21fea9d2caa90b8d4a9e32c80889d5b0d0437d8e7b1d5a03b46b4c2bd203235a41a74ead868239ec37e86fb274a3ab2891cf9322453ab650f80ed275e45e456f85cb0d9a13549538ead27630ed401e53af94464b6c3d3898f16c24eb42f18adea75b4b1414b53ab8e2a286a9d4c375048a0d229d3c59b18854e963788340a7472e3c56053a18a7e284a9cfc735054209f2880c60f22014dc6399877ca0771ab43b089470da53e4e162903a95df40641a5434195de4e7c7c98341247a404a1a0cf9324ae135c267834126e14e7e0448aef0cce2bfc9cf81a715bd4e7e044800f273b135c20986d10a3a495a9cdd01d0452061c26a86d304f21d129ccc4650825132e2e385c501da132c01653978112199a9cac633095a18c2577d38b0d5a022457782bd0cce06c49ca8d5d06fa406490684cf0ec613e2768c3151da12bbe9c79385130a2b4436b85c3007a05145775395a71e4e1401e53938a7e32829c5d38f270a4e2a9c8c7131c8d4e3e3968eb6a3ff166c8ff538d876e00f29c5c03d271303cc2e35387a0d216329c2c4d50e561b429c1c3b522fd4e060d89298a6ff1134016537d849a0e729bdc03d01e6173266ad2c90b3633523d7c7b50f5e18c29bccd0314454dde80c82bd24614dd63cc90e0a6e7135c00752e98c722ffa971c6970d461122953d17906994a4606083f299b7336c4d352818b4a1dc2907c609241d47062fc936ea2ff0a841fc509f9eaa08d484f4fd79fae4ba23b8c7710c5d40de3cd917e9f2b27ec0ca89e095d31f942198ae881130224207833e9e43) (ReplayFast.packedGroup 6 0x135c4a586d9044e483c56f49698d721d1c31c8e5f14ba29b46118a09084a41140cb818f09d61bb44b4896d1c424c3a72fc7cb0d72465c3d28991132e263c4b28b6120fa2f8c3f887f514221c4c72f8a12a1070ea449f8035020e420a72fc39f12aa3f0c49387cb0c7210948228c4d04761b6c72f8fc513ee0aa48bc883924761b4c1fc8533044e43c27e2c5db031e216c71088c305a2156a70bc57d0092385c9208fc50f4a263c5b087f5073e4fec9694fc59c2e49042be834100924ff47e287a5131e2d843fa839f27f6398a9fec7a5131e2d843fa839f25ae4fee8cb93c49f8b4fec70b92410afa01248cb8fc5005a03f460c863919b21fc43fa8721073e4f149fe8a291de628f29fec6390f4a26444aa8fc3189a1ba46f293fc9f8b306411692410c7233643f887f50e420e7c7e293fd1de628f43d289911f8606fa9feca29144a1e9472f89909f8b0a947e253fb9c2e49042be80490d72289c8cb8c191de61fd451d839f278b0aa4189883916460fd28cbc53927893f16189838510720fd270bc34100921ae43a3919715322a4452e8a6d184618e4212904504763f143c28dcb09d6385a7e2c341232e2a4454c86390afa3f128cbc04927a615f43e587a5131e2d843f887f50e260e7c9e5802924193f163d28991131e25545b093bb0fea3f148cb457d8afa287a9fcd07304c61fca9e9c6f727a54fde0ac925c86f70dec0d582bd05dd4fd6374835f1a7544767c281c49847308c88e4f8190ae247c00a8f80a7171da48dc8d568afb15f46ab87690ece4e2a9f9c11127e33c942b3538b8bc646e6319810f0b8d15f69c5857d2372178c2e385c5099e00b407380eb251a003a9f7c5c70b8a133c5548566a7db057c01653eb92f2216a9c8c63914354a369c2928ca61f372c431508d831242328dcc00d23714a3601e872d25853e1e41c8b7c8afb4e2c2f1834100924a345488a2f045a1d1c2be8a650f4a26444c78b8f16c23e1c50090970bb6176477e4f87945e411c7c3930f14854a361a085e327164a342bec02b0b8e411c2be925d227148be9178a12a51b4e2c2f18049251a08b492086b90e8e2a6452e8a6d146e18e482287a51322263c4aa8b61223a4e4450484eb0562063c37688c327cf38844b45391946e411c7c38a4b261f4c3c6569391001d4a369c58049251a178c98785e3208e0a949f38839001e391c9c287630e5a4fa68788632a7cf0e540079317833e087c129528d8bc63e1c98b87a49f0f06ac0158b2327c23e1c9465317931e2d844cb89650bc6411c987800f043e0afc72393170e2606f46c390731cc54c3e2e3934301e200f48b2930ea7cb005424753e3863e058c1fe53e19072056c5be538b8bc64e2c9efc6f715bd447654c8a5d223a29b29eec1170c654e2e2f1938aa7b70e7c1a853d989ae4e149c7937aa7af03b42e6510f857a443c0164fc58a723f129e9c37b054a4f4a9eacaff22e61b4a9e9c2210356094a9e8ce4b0fc52e6e07a82c515fe2e6c1a8860d044e00f26dbc2c31b6d4f3e11b8f99874e3e629e6c8c9046d4d8638f84590cd901260248a1ea49f0ed49c64ab79d822adc25f433792aa235c760886315aa22ec55c812b02ef0cdc0bb8334a46b087c927521789ae4e62024c3410d86012490b87670ed2355c2d18637022a158a90bc04901120d049de86c2a34b171c8238ad90ace320c91a5197a0320af41cf93c880f301e40074049943631640244e6789fa19b2473d3c9232e485a472ce4b0fc901261a08049143122b6035814e809301244ec488197c637943fa4537801e014c17a41bf8bb6379204bc4cf0a6e13e2024c639037e0d04361853b278a239417c8309061a220404b85f70bfa17e48d28048910328f44e288ad02c63f8a024c049183220e429d87f10fea1c4c1cf92c502c221cc1fd40498f4a28fc01e8991131e14fc5d4825516c2301c72189390fea04b402440978f4a263c5b08a210f9614ec9e287f10e264f1c507404990d60124440809691cb0d04361853b278a06fc24088e70bee17f42fc8e67234a239450952c59aae4dfa8d2d2410f96292c01e883922f23e2639682a1076a439c1fc48e58f4e265c4b293c30c72263c6038b6119862f8c3fa8713073e239451f803d10720a8487383f914f63e2459189fc9ccf1d1c50987a7258a0f3431c899112aa263c5b087f5234a3b0473348e786821b0c29d93c5037e239c9e68a6d147a1f2c9b093c6a79b4b143d3899712ca4f0c31c898f180e2d8429d93c519862f8c3fa8713278e292c9e688e5147d4f364c78b610fea0e7c5f1853b278a12042b58f891b3a27dc9e5d019057a4f261a5834901da2c12473ca13079a18e43d3899112aa14ec9e2874727923b0473388e6a7931e9c29d93c50e8e4b148d2c3cd132e25949e186391322263c5b08be30fea397c733d1a51cce282272fcfc31f3106fe62c81bf1435096672f8d8704b2098c0f153c58dea02247e241bf837e276225fc6e906d234ea0dfc7a506821b0c9e08639132225549dd84bf059206fc51053c383821c8483951a5873e4b4c15e9019069234941a58221036a2aa417a48e7933621444c8895511cd0aee275864e837f14ec7e28a1313223f0c4c78b61132e259483e89551d821f2c2f185b9278a1fcc5d78713234a4f0c7c793c7037e0c2450741bf8bc64f1c4c8899712ca266c42881bf0576))))) (q (q (q (ReplayFast.packedGroup 6 0x1e946308991132e25544be8965218e1d4c3a88bd9084e08cc109c4fd1c11062e04484ad03ea4f041a080490d7a062c50189cd060a1e9c4c88bfb14ea2f044939401277a299c458853f22ee28c41588dd50c9631e20c5c0890682012435e818b099e50249df418b8682012435e86bf03b24f040fa84ad01122fec91594010c724ef43d28991132e263c425896516c21f941a98aeb045e236438a8bd30316084c5128a2b245248fc7e693610f0e4f92109c2b10425236646c8a0497f74f040248bfb245637be2678c8c97f70d0402486bd095a022490b94010bee165c9a285c7205618bc24c8bfa8427084c9d24d1784423e4a3eec2710302075a27cc7d31baa37ba256ca1f1436396c1a080490d7e1af49e087dd063e005c27c84ad094e1e944cb897d12ca2f4c0de8d170db61f949df8b709a2f1c5468b8ea089f30d0402486bd27821f74a038b711b9a133c04484f9281314b492b54079cb60d0402486bf0d7a005ca0486db280d50263f293c09cb7012450e4dd58fa63752434c09b001d1f763ee8a1e8af715ec3d347dd8fba396c1a981f527820d0402486bd0b7216c4a0586db15922bb499b940910d1502e1a080490d7a1f7472d835303ea4f042dc808928022bac9de940310d329145018a671cc628c417f87d305621e9c7598991131e01b45e088d716c232b43fa8baf10d1500e3d287150af51f7672d81f527820d0402486bd152a291c502863905fe1e9c4c8898f109625545b093bb0b6223643ee8ac915da057c51986310bc6264a46cca4728022bac46c8a329d4318e46304e5b83ea4f041a080490d7a1afc7508ed702be1f9436d9403281229145018e6314620bfc1aa82b10fa61e9c759899100be235c72d811aa8130d0402486bd0b621afc00b94078f4a2f2638a8991132e25544be89650ea2148c5e4540382be009c2d8801715be17dc2fe87e30c3e40cc17c87a71322265c4aa896514362f2631c871527762f22750c7d7152a291c502863905fe1e9c4c8898f12aa235c5b08ed70fca1b6c32890c7032e500c51987d3074a0d5415889931d420cd2a01c15f01fa16e4076811b01064cce534842712813b7e52282ff140523663e983a506aa0ac446c41f5943e4f040fa88e787123b7a0fac34100921afc35e93c1280e1e944c78b6113222554a01802911ca1b6c47381f5031206846308b2d0f06398c3fa85e3208e33420fad3330bc6411c7f69047005223941c882ef05ea07d403d8111001e1724366818691cf00a401382bd11ce443c56f82732381501ea02940395920224a0187e4a80b16c418c808102be35aaa01d12f1c961f74a00c535277d4ffe3f2926301022b225fdc8db17f54ff64a58adea7f72e3c3ed85db12720da442f816d113e06629e0d3c114453f165c787db0472176c1b88fc510b54f762918756a7834f049ee8a1aa7cf18bc25193bca3a307248e853dda7ba28824a0c0251282177a9f2c7f31272098c0b9902ca7bb012497e530f8452061a969c115022e0bc268dc7911a363fb2117c9bf138208bc4e752c594d2120c536520f94ee120c53d51eb808a01c28d2c5ab2061420e71091eb107d3f1620f855312720ae415b883e809301245114f2188ae21b2783c2c3069d1da63b493dd1775397e927834a9c2f09cc1a5475b8562230a263c4c70eb613e26b4c2a10e5a439a3adc75b0a412e6e10c834892d30aa48cb93fb1f0e4f845e68161116e00b2497d179076a0fe22abc9551782155c49c48b7862606ac102485790ae4f92168c2d1182115f68238aff037f36dc007404998b20122025cc830079012650f83411432306402592410afa06fc02487a5143628844c88955232e1fc4389863917c64eec49789f3116e2832497c55f0ace021c6ab802d234a0a94933404b9ad206fc2be83410092465c4978c190d72385c4af919712d22a6402587a50f0a3c82025ca090e8e1fc43fa8be30e261c841cf855f0b1e169c5cd87a514f6274c5258991132e263c22a8cff060a0ea45e0890f180e15cc491804b10d63c1c0548fc1000d25a635c8e17232e15440ec87470b721f2c3f887f50e260e7c133855f0b1e169c3d28991131e266c5c78bc110a22e6c72f8a0314ea27345228979060a3624275893f12d2353c3c68ba89cbf2e3c3e587f10fea099c5f18fc313e625e42a881d90e8e16e49958969141d385e0448f251c4e355a497d3d3125d35a602486b91421308e8bc93c897370aa441c917907f2189c0b092c492d30d9c841492fa796443c0168347276635a404441bf837e287a376c4250c7225545c78b2f22ba25e42ed818f10b6217c48a8e21098624e415a8007089e21b20dfc57d0682012435c87471c2e24bc4b48a19248224bc31c81bf14ba29b46118a371412411411d82b10f4a063c4c884eb12724f9c37641bf8c7249045cd8cd9037e28a44fd87a5116f0ac41ae8991131e2e3c5e088d71f862d849fa87f51d8a379445b810b02060b740c78b4e837f18e49208cd9084a41143d28991131e25544938fc316c231343fa86e91f8a06fc4fa4b9b944e293c3d28991131e2e3c7e18b6127ea176c440492f94ae2a2c5338a9914061f2c3d28991132e263c5c7890f16c225e42ed87f10fea099c2ec885b125e1c8c2838501222525a635c896914aa2a4453287cb0f4a263c5b08c070fe21fd4389839f1b6e2b945398b9b001e) (q (ReplayFast.packedGroup 6 0xd740ca855905b926e6970932f142a0cde31c86b708aa284c212853f181626e44618337124a22c44eb532f90661ad435b801d0646058c2d980d10c6a40cc0a0932ea76b0c0463a43378a7e109431c8fa9121624244aa8b31180e317432792e9278631242ed87d90fde0cda4dcc9bb13720ac40ca88c312a62cba9d3c317164628448468a14a74b058c2d980d1206605041fb508da74218e45098be1884a2f8415788c312a62494597908d0ab52f8621282f105de017c0c48be0a73f18e49e1939f08a62b5a9cfc66d0e3e2b5a9c9c6a91431459e4939166a717269c69d528180160282668c5c70b4a4a046688562a2cf459c2ad52d98f324ad62cc929d8b0a41a42e2526b98ee2ffa8dcc73d21f9459e0858940a20b14e4591404b8096287a804c1b10ccd3fce01c800b09a203dc2e64fc59a9a171c7c5c24d022600b2025c04b00922fee40b83c68577139c15d4811807249aa2b0c8251fe5012e024804b0e7e15846bf92a7007a339c4c386670482069c5688f8a80971584408804b14412046953803715f21afe37e8986809701242b0804b0d7e1b146bf88110f222fec36d865b1cf6171c92e810f0226459c9ca82f50f4e20944c88b8f10292fee36884cf09ae4c1c2e348118092158402586bf254e20244088825073e485c36d8bfb00b7411c3c985c700b6477a5fdcf3f1322266c5c78851068228cc4ed89f5144a0d9c8ec46bf8d7e28824c3d1290b8920561a08a0c8d7f01242b092a70d7e1acc823804b130e4d0c23c8fc50b8a171c267912924ba14f401680fd237203ac0878113104a18bc2db9009230e1acc408921717f6196c40a50098f2200f400781a3230a4c825fdc7a5132e266c428898f180e25f44c88b8f073e485c36d8341146228cc5138a29145600f45fd89f5144a17649c98255025e412c17f910515ad3f163ce927f0b1a4ad489493a70f25261e9538f41130e1b127c5d009001d339e73d86c901ce17224c3c6bf27dd236618989868d7f06b471a45619442012402586bd1f8a1afc46c873d0f4a15840ec8ce70e7e00f40ad939499cf16e47c5929c91b3012402586bd1f8a158435f81d9101e4b6446c8ce70f49236646c929c99cf16e47c588d991b2339a96ccac7009115862e392d9272a04cc2b0531f89aa26227e2ca21009220940258fc5253b2a545458a4514621b7464f904c95c73f242fa439995c6090c1cc4f8b9432264494e8b8f12aa3e2a7e2c049104a4c7c02586bf03b23f143d25387826e05040684fc593224a7450c8b8f12aa16e47c5c6391f16287436e8bab218e413484b84e71f8a28f27c5cb8f146628945618639171e255451990cb17561f6c7c590c6a193171c31790c902be236a9a2c6dd14394cce18981a105ed4a561899294a63f012c35e85c70b460cfc09993e6a6230a8c1f952b9877a00f2946ca33209a291a2b0c5c70b4649742b04f738f9e3dca3b3c03d0e522362270c7350776203a025c0490ece1384025876700921ca437893d927a9185630a803c8ecf01242fd8049251a1d9c99e528f8b8e18cc099803c99a304cc92e476780964a9c02487670cce1d8436986d1048205f426b8cd124bd4a3602592a70092498e39486f1242d48fe3e793b4a467171c2b3813d24b9485e91e8af98da63f5433344e195f24e3c3b38d5701da13828abc4d527f923be37988eea267355c9c24d198f3a3462880c3570f9e2e3c46b904d06661b6c7645081873e203a7c6c30313053e2e2738239021a0dc449f855327f5396e52a8a8b14ca2b94539475b949e29444fc853f0eb52fee5188a2b144e48a46244bd994ce29849748a4e974300e401d87330786203a400c60b028204f440085cc8ab31564329481586320bda400c79d255a4e1a3ffc5fb0ee7058431944e19ec61e446784347877e06fa025c04b0ece01242fd938a86834a847c5433fa46606de0db85c684072364673880e836f49742b3404b8092012c0db82a90e52208c2fd8ba121fa203a0dbc0490e5206dc2fd9197068d06de4108048812f135c19f404b80921b0c0258097036e208c39488d9251a1b4c89885fb101d06de394882311b21134298931e812f012439483b921022f643c886d124be133c1bb93c88097080c02586c30112012404b802d0bf6208429d91b88097012402580270e522db41218814809701245ec87291c8e06dc1ca804b06824404404880b0c224b2c01e43418e5200ac40093850da64c4426b834109c200f2025c04917b20e543948e47036e00ac3b9821b00962be49478f8c80971ca43ff9385208e012c2e34bd9a57201225e4c79105e12b2e1dd939e92d31e44040926291b30ef4270c611101d0d064028340895b01dc007420380921ca42fd8821232e203c404879127164e1491e86d3095a0ee459193c71faa1b0c177820312d112b641087290bf60d1e404880f226648f436984d70683171c6418347078508be4b2897d0e3241cc12b8752809301245114213a5e6159a024c341009228620c5c639031507d657687e283172cb4565864e8093287c50d804906821af49e081f5095a062c36d8ac901fa08bc24088d90f4a1c544c8899712aa25f44b28b2d218e1d445ec819709c2084a46cc6390fae16e44e783050f4e26444aa93bb165a431c9de8197266508be5028e6f1376120411789fb0b464ef47ad84ab13ee2f248ab422f8c72) (ReplayFast.packedGroup 6 0x244e3e78e8290eb29d450189e9139a42dc52b481b9066012c40d87990b321f0240dca0d143628643e18b0f142a18e43e78a131066012c29f881b063a4b8449c896121f221d240dc53f0f9e20cc025881b122643e6419853b0c592c3e3e18a130096285441985af0f9e16cc29f8b0f1227288c74192e10636244c50847c38f86283285bc53f12570c0449547c38f861f3c85b50b9a76a278a492c06b06ba0ac43e7853f118624944d088c51162425c32682dc9a830aa4106820f02f645540dc83fd049e350285bca1b1432012c41987c90b5e16645098a151d064b8470e93a6a11b0aa4106820f02f6075c13c82770efe189c1fd4e838c7214fc49c896110eb21d45084c759d0621d23e1c04b142620cc3e485b3211a1f0c3c88c750b8d423641987c90b664b8484689f32542288c4de8a0f1a063a2a846c8330f2a1f0a321cec70c860cd27c5c9a71192362a787d2c514c93a2e17e806b1e1e08da744c53f1de6375e6ea89b098eb022c17882f324a63e2a43ac53f0c7221d457d842525d24804327871321f1022e02981110115319619287c6987b3f5436b476986ba31d2251c8291be9016e3f18c3d1c95012e025805b094620a43f187df0ed209446328cf70726044c08b85c90c6613549ca853c98cb1f8c5b88b0b0b89309e500880184ba2a4a3add3bf11c9128e025805b067f20a489743378d62097202dca1b066e0cfc251805b00964a9c3588ee70f2a2074404873d04f61abc3ad83c319ce04dc33389470dae133c9a047b5860226f23adc7951f51128e251804b067e1abc96c44a380960cfc9538cd100960cfc358805b066e49cc02d804b067e1ac4357833709461ed45098a231fe649c49ab875a89474b840c28a0d254a128c9384185830a27d23dac8370b663daa3adc53f1b2a27d45058e6f13ae27dc4fc92a1211a0e948728455136626c467d86e50dc6176c604896311e6235c42f85771e5218fc19a8047000d128e1ae825d2556297c4f88e8b13a90cfe02587b50eb64ef42518e890b8e04cc19f47b580961d6c668833f1e4a3b8a3adc04b0f6a1e543ad8801255a16746598c03903a42e2400c04b0f2a20023adc05b066e1d6c5108a19009628349708a1d14261b7431c86bb0f9e285429f88c312a627cc63f89d88eb71ed40258795066e16e43ad8a9f152229b452e8a7b103a31946eb475b94321ed4025879500b60cdc8b38c270dba1d6c5158a29144e109485b8c028eb71d6c5094c278f2a309c85bc713216d459e3da89510095309e31c8a3314ee48b452c8a050f9e4ba41588e828eb71b7431c83410f9e269c4d0895719a61d6a3dac04b22ce1aec02d8337009616e496c87b525c228746ca8a190c72120c36e8a6f14be19dc2128c26a2cf016c19b9354a11b1c549984ff3a2c62a8271ac27703ad26e64dc8396990b2a3438a8a92962300e498947bb8c7228623daca9f152229b452e8aa714f61c546eb46ed9442120c50c405b8096016c3da92a70dda1e543dd48ed836238d2376c04b00b61ed495393b30d5e0cdc37692a71cf623b458847bb8abe48cc3dd880c8f6b321402d804b0d764b5402586bb0dda4ecc7f98ad9001e36443da855e9fe7253c7f9847c990b016c19b86c1009642340448439085e1c44128824f190a003c15f8d910f6e4052846c33700961b042d4855e99a316942af405b80b6012c3ca8cd10d5e4a9c96c881d10121cf423e894f23cd2fbe5f7866c95f31434276853c80b7012c57c879900b533d615f8cf495f3334419b805b11db012c35886af003a4a9c3c887b70f6a411c4768bdb0cce06a489a84d5099e2be40168037001e4b4c03d80eb2066028c02e4b11a73a479a57cc74515f1200694e87bb1ba232ac40090c316213346025908d0d764b6466850cf884a297a846c33719a21b0402587990b3a3ff668d87928493091c12482f499a333445104dd78a7e10949748c0312c21b8436f916699a3286402583371bae1aec6688795103a2024389873f0e7a3ea450e86dd17b2325451590d1144d325650886dd19a6109457d8c031352413451f4bd98dba28a451e8bd9192a41327d4c561007926e650e86dd090629bc52f89b91499387626785c49baf0cdc02586c10b5e33443ca8ee7103a2f0c404873f078604dc9ca4cd1866e2f821cbc39714712f8697e8a229373496466949518f2a207c6e891b910110e5e1cb8a32866f286c0258b0f144628840258cd1066d1bb63cc8593253915662d69030866f012c9c9804b0d6a4b643548b0f24821adc2ac86ed066e28ac4ed8a292452289c51289f5219e11542128ab705f60d9c6058ffd0bb24f3a19bc6390d6e1ad419b89df14761d6c6eb89f8866f1adc4a892a10c7220cc21289b925c20cdc90085b30a4618b24dcc9e3147e27f417d82b118e925464f089fb147a254417d83a527991bb6506804b0d6e1ad496c8b0f248215645088a151a0618e44198b0f2482284c9d0926b0e261bb4489c9d908aa340c31c89bd1f52242c4848913141e25545b08b31180e21446c68ab718ba3bdc86e939e8ddb0c742d9908d0732057c31845598c72012c35a92d9232e1adc00e85b90ab228ac4ed8a292452289c22a8c0b137227d4376890b12623ea42bb89bf012238740b185b301a126e618b8b2317c1156631c804b0d6a4b648cb86b7274e26e44ef8a4f0eb627e44a988c50562))) (q (ReplayFast.packedGroup 6 0x284c158854f07e2285429f88f512362b9425086a90d6a2952250c9250a7e23d448d84a11cb524962d7853b1f7a0064817454f9372058c19185b31f9235021f8c35d05620fc435b86b50a9e271c4f193b514a1153e3e782b10a7e25c4492845513850fc6322835d05620b241f8803d138e153c528801b0a8a42e22a7c5af18423ef479b86db248e278a1f8c7cf106e0ac429f854f118624e44d089b10bb6425c4bc85d90db60fc44408a5e87e320dc2d7853b1fc60fc479b4d418d6e007481949498d6e15161908d411f79150e15885b90c86252453e8a3f14f61f4c1d283550bb2176c77989b3136223244798b8f11ae15142a185551d8e0ccc16e885f02d6001a923c2f916cd375e5268c4713a9252629f82b1059225243e788f5118624e448d89a113622b941a0803d0db6491c6108dd71445308641986b50a763082923ca3b1de6297a900ca43188e272a3aac29f0ea9190e1588a3d14de29b41aa87d3074a435c77984eb13622e3c46b8642a17f0eec85f4fc9864616d479b4dd79bae264a744c2fd13792dd6378923c9293292c53d8e89154d223e4628c0715c91d5635b877887e30fc43c045f58b62056431844ff8c8218fc31c87cf0a7e2dd4372828b1e72269c4d489a1181225f446a8fc90aee15cc27f85f50e2a439227fc50909fe1d522fac12f0bea25144a4888f108e049c1d0926e9f9319ac82b4b758f9e0d5415885d924823f2446283a516e93f263e78355056214fc920884510b623144648891116a20fc46a8c07134e2d3c0938e951f924802920c85b10be20fc44f806705b20b7417d819aa42f1bc44108729101e1ddc36892170a7649f2900c3550f9e1f6c27582b1240204ac1d1926ea40317d44a2894915aa211c1d08ec6a3af016450f51b98e2a13e28d8c6e1032e2cb27d9c2fb1f6537263e88dc887d320a41f45143870e450a570c2c315c144fe160913e809f0ad402750c38f3a430a5fbc82d17ed39d639b8795103a20242fd8605101605145e68e75007a09cc36c923d09e244aa6a0c8391a81459e0138adea06b475c50a4c0b8bde40d21f4c5a507d1116622c8c0a99ab11cc66a51478276496a86dc6cd21b5439e31190e6a1a720d48695143804e451a570c22915c101961648064838719040e14d698c4635a289fc029264544861619246a1eb003489f509d85624272027c545009d1ffe41287fe868f1cfc1a345618c0e158245bc2a3116d4386158928497e31f3c5f84af7828a2bda55fc79f157d3b3e3cd912096ff1e645bf4b3f8f3e2cfa5f2c3031d9d0f961f28be49243209449044e190461382864c5fb17f53fc63cd8ff0a16f1fa49204fd9881e3f620e1c719038619ba7fec7191f0619ba43ac71715711f0e1d387210ff10f1e0218b4e80b3016441483c682ef1be433088750cc501663e187990b3201647fe92d880b31f0c3cc85990b1205dc02590e125b21e4c02c82c702fe199424890c8a0570fbc1074c3da02e06bc107820b053a075a3e1c177009630f43e18317106e26e45c287c90f2216bc8158b230b8a49f42788660a0570bc404585c6a02f06a480b4e8b8cca10c47f647c3987a05dc74587c3141a012c41b8a2323f20c843e485af1c3a411c9a18b1d0a7a06b492586328f8720dc3e14e8b809612864dc86f118ea4e1433085af0a76387c25091b09be316d487a44a1906a3ef415484a10f0130f661e8a2098eb31d47d44d038b663a2a61eca0d141e05dc6f88c3d205636545118a131436340c85b82b70572287438a90e519f61b8c37285db10b620fc868c457142942de681932706ae42da815c04b072e32526ffc5b3063a1f22494c06b125223244588dff05bd37c66f8902b141a283c50d92a125c2365451183a5143a1c5485bccad1362235c72a502b987a05da673c6332056172261ec04b103a1e543e085af1dce202413d83c319ce1984331927d187937c66f881769f531bc4775c6610cc649f47754df180960e5c6f84e8b864a1f225f0c3a517c137c63788c751c3a19843318441128e2b4264ac6f10cc2198c93e81b1035244d263ac6f10cc2198c93e81ad034644d2601c1a9163921d693e8769a61230f20bbc1771441153e29f863918e90e5e2d790f882ef012c2a78b8d0a9e300c3b4879921c216642c483970f9e21d45458a8d14ca290c1ab8a93190a4b5c8728cad0bb6176436d86e51362411c9a18e1d10c6235c98a803d0b8e22ec12a80d502ed300e3cc8b0f8b32162460190e0872f28c4601839690eb286c3b488750a9e1e642cc8b0e8a9f28642a78a1a937320dc2d98df08a9f153c3b48837143a120c51187c38f2a3b9c40483bb22863ea22a7ca190f861da4025854f1462432c1cb8a2b0f2a2074404871321a2289c2d78a3112260e5a2a7ca1b0a9e1da464a881d137132562a787c30ed228742418a230f2a20243898c948a9f153c50d4be186ae0ac47454bd9a45a120c33b4b0f80961f02489c795103a1f022a7c5af0ed2153c43ac81d17c1153e3b4804b0f8228743ca854e90374d141a047c38ed2012c5148a6714ca29a49628a3d0f9e18e436e8a6f06ae1e5440e88090fb61c4c4d389a917b2255c4b1897d0b5e193c3368751082a112c29184b08ed3012c41987c305f2284c40d90d3062e0c841918b8d14324b8443a8769245227d44ed89bf1256289a3b4c639122629444fe876913c5) (q (ReplayFast.packedGroup 6 0x442c2e5513394464bfc50d510b81da39ea85cc72d044e482a572cae514cd2c365868710a0070af40d4930e9fd7009c0d88b1e9fd30c747b14def8df637ba7c8c6b1063645327b1c2bd2032406c17881b1010200b279bc6670112198a6f8c3471be13cae330843b22ed3c8622b93b69e1f03b41a84f0b8d523bb2739c3c1101937c67c88df1007907d60fa87de9cc70a143a94e5b878237c2717cac71c0b2c246f8803d068f0d1c16280f51ec516d62da8c658d7631926f8c0370c2203cc57f917b001e375e26b937a868f1cfc11383471a83135c36c4d33a2f6003a68ac8671e56216a413c827200532561628d5d1bee431402e4c858fea1fc41cf87131b6d31d626a93d722652f6626b9172925316bc35787c88ddb01642fd8929143639643764b89a41e29ca572cf0f14dd24a602c85f9062e20dc2fe84ff807a0a843968d6907fa2c8c8cb8d3e897b355c91d405b941a27cc494805b097a286a02dc82900b512f625e8bd900b22e2450985fb12ee17e451093790bc6264c4d88a0f11ae2e3c3c58ec7209a0d5c2ed91010bb20ccc3a2825509fd12f65ec80590bc62e242fd85f91426285429f89931366302457289b1171e25dc50e8939141e288450882b9056e41342ed8f390d5e176436d885f0cc2495c0038415097a3c825ecc0590bf21aa464a8b9d906616bc29d87c9201a40ba5c4c0590bf6288a4bdc5af129924a650d89f3067e285402c85fb125225de3e787d3154d24a602c85fb12521bb24a4d2fb14851bb650e86ed144524a650980590bf617e42fe85e326f2288c3fa89b3141e00f45108c0921ae2b9436d8c211421246e2188fea916306bc80b888f841e082c13581d690030bbc0d88ed08de7095401e454fa5fe2882250c83905421bc4396877887e3475c1f884a1141913e61b38d890bb63cbc2759240894317ec2fc85fd0bc613e450d8e590f161e0c31c8a13144612842a786f314420d7412e86b1143a1c543f889b1171e223c3ed46f38c721e243c1880114e5153e164854f0de6006c1648a9114e629544e5835d15ca24c45e08f0b1292279a250c8370b5e128412e87bb86421aec3e4464382c616cc81944f98f1617ec2fc85e3059213e441487e30fbe0d4c1288cf70726045c738864314ce2a6c522899304ba26cc4648c47139a16cc69991c48c8720a43c586391c5e190c3dd853d0c6e16cc5c486f90c721e243c18801951a32a452a47bb9c5e20a42a186f9190a290c3fb89b304ba232469992008c871be453244f98f161e0c2fd85f90bfa178c2dc864309f200f454d8a451532095473190d70fea17642ed89b1171e235c763923f09ff218c45d8f1089f316e42f185fb0c861e0c2fc82c90c7213e43dd84ff1326097440089b30d6230244588a7b11eb2b9452e48b1932626c45c782c90682223e36d866124fa495a27fc64314fa2a845268aa70bb613fa3ddc7bb0de6200696b8a7314aa1fd45a18ae48f772a4c379c6a918e913e631c85b90bc617ec32182c9072a1e2c2fc85fd0b5e13e4511899304ba26cc4d886bb11922e3c46b86f30c461eec4008a4b06aa311c4e9832522152006164835d06821b6c3308663087610c40c481ad03460b74016800f00be03ac08d47bb8c8218fc31c878b15224b5c521835d0bb63b1c2ec92408de7232435d85af0f9234cc17c86f3142a28841ae892913791bce548835d240113e63dd86f1184200f21f8d1d70bf617e42fe85e307e2299c53a8a31153614fc6ea89b10de613e472c8a9889f320dc5338a750a7e28c454d87d30562230c46288f5125a0d7427c854f0942273452b806b11623c2c16c8efb084a27a417c8d15151513e65188a9b0fa60ac446189a11baa26c454a909709f2176c79787f509d61c6c6f246f39de629121f8d1d70bf617e42fe85e307e228ac9148a39007a1bcc72c8a2914560b2485b8801144e11549708fe8900342dc91484a114661c543f889b319d623ca379c255147228a416485b9144a200441487df0fc609441c980fd022e223c5138ae5126a25943798a330e2a2ffa447c6db105228e42d785430c6e28cc29187150df228bc3a8897b12ee255c4b18b610c9e46c49b08fcd1ce520065128255146e42dc4008a2708aa2b947f484591262302415982b5136617643fa83a9108e2ae448c8841098610644364801a16e0b244478a330e2a1fc440089b2911f289451b90b70592308436d8d89134e200697088f287e3475c2fd85f90bc60fc472c88290fbe1f8c128835305620b2467b8393022e04648338a13100214f431b85b31712246c3e98a5f111e375a5c4c2b114fa28fc53b89c70e2a311c5c487f6900320a450982b10b5e2e7440086770a7e48b451f87150fee09744d98df11192311c4e34b9d8db61f4c52686f915263e9c4f886bb138742cc3e04801856224e44d888011445220619387c890034de450e87150ff5150e2d78e0487e3475c1f88a208943153c35a892487e31f3c16485fd0bf217ec2f18543142620dc1f884a113862204400891b14e61ac493848019a661abc400488189421f3c44086b10d76246c53949c3906e26e444083210f9218742d7801b007a0a741fd8bcd0419246e158853f12e2115491091b914bd22063e7835d05620b2412e8677173a4aaa250c7cf05622f644618939134226c42ed909712f2176436e888115410fc63e782c90a86) (ReplayFast.packedGroup 6 0x3d441581bb1bad088e4e789d2837703d441b808f0b5e1abc3e087911bde308a07ac08f0b5e03d435a81bb173a17e487c41ff826e18d20ddc08f01ea1ad4419853b03760e5c2fe8f6d1af60f220ddc08f0b5e03d435a88330f9214ec0dd83970bf240bc0ff88810196150a0ffc6b503fe00f4396877e81eb088c07a8c8d0d7e13fc3aa90190e22009c68b8e828eab133c9ac8f6d079209cc36c46bf9bde13fc37e910f044e1b349ac83c881eb1afc111875501ea0dfc6eb4755844637bc9e546bf84460af404785af0d760c6c3e48f911052375a27fd23d25660f242fe8ade8447088c916447b851a2762111c223073e442c510847b04f609cc91e86d90db639ec26b80ed0b8e178c26583531a62288a265d1231c2d11ee11183c9007217f43a286bf0bfa2f62111d22d011e1abc88584cb08f600dc11144cb88f6089c26591730b92003a265c2c3224a36da111c03b044e132c13c822309fe17261628be88447088c69244ffa5363832265c22717ce0b1426542238586088c89044cb844e36dc36c8e0d098f103c007447b837600f42fc84d50b91088e4a38f0f26f906ee2fe8d32811f1e8c47a8833011e0fc402c805b13e617e42fe831709fd023e47a808f03760af46c28373062e0bc423d84c70036022c1a7908f0d6e088a263c9b9250a1adc00e447b90660c5c23d83b72372022c2e5927d1e1511ee1b98ac507ee058c04541bb811e23d441981bb076e0ed401e91c10e564f7c23d85330bf21dfc14dc3e30c6506ee47a84c70e5a23d404784c7053606ea263c75511e911ee299883325260224265863308f60584263802c8eab470463a8d330079151641986b70a8a340c00d429b8d5226e400d8fa9044720cc190908d1f79023e47a808f21722e6a0ddc03b08fa243207ac2bd175a0d2407680f5211e48c2047cb9b11ea1cb45cd875511ea45bc4cf88330446178c673839f04da09dc1398a2114461f2c04787f513622e3c0dd829b238506ee511803b08fa1b6c69d83531f26465c22481ba811f45bc51085e3003a20cc3bf87790c42186436d88810f821e440478f931b270d4c698c7cb0fea303469d408f9b26033c698808f0232385a697c791044e2f9a673cb9b007611f447a899f121b089c36986f51aae112407691fd23ad088e5cd875511ea45bc4cf883304460e7c511890d0537148c14d490da7be470a111c223173600ec23e88f5133e2bfc673925523ad088e5cd875511ea45bc4cf8a2319ce148c111839f0537283c4f990cd121906ee01b803b129e1bdc00781bb2241088e673853922de20cc11185c701da00b414d877904fa0e7469781d2a3af36dc4a7800e99cf20cc6734e83849e4dda5cdd1c117352f6657f935917b21b4a67dc5330079339e67385b30c592e6e47a8833173633ec69991d6973723d441985b3173633ee9c483c8973734cc01e85330c591d5647a88330d6e340c00d8cfb0bf217f401e829f0eaa0c6c3e4820d0c3209e43bf475591ea45bc41986b71a0633ec2fc85fd007a0a7c00d899f1d060a7c2fe85f90d6e45bc41987550f8218643bf8781205248dc10482c30373093c0dc4755853e1adc3c892370eaa34fc5cd8791044e0d42741c39f1eda481c3bf820d0a463a0a67dc8f519f6171c0768d5710661cb43aa4b9b81da00b41ce8b9aa46f00dc01d827520520d441a4820901da4df267dc8f510661adc6818cfb23af00f42998ce699f723d467d86f7130d3a0e17c8a23121b28545108a13141e286c5088a1913e608dc22a8425121933ee69988f50d6e267c8b78cfb054a261a67dc39f10661de43898a23106628545108a131436284450c87cb1d06115467d4d7b84da1dfa67ac00d1c19267e47a899f0bfa17e401e86f1271d339e319903b0b8d267e47a899f19cd088e57f82230432132c0074ce790663c2c378927d27b2110429c862d0b66339a4cfcf0b1a6649f491b48f58f4623d41f8805b13e6267c3764ae1945e28c451c8a33090628da4cfc7a307e2016c4f98317106e01642fe85f92372006c67a91d715c2267c6bd826d247a0ff40b08e7a9af70fdc1fa816104de09a473d86d2933f0f2c3a2899f07e92b865918385099e1bec89a48f591ea20dc6bd8ae11bad46e64dc832302c616cc81986b10039190e191864295c323d457091b91bde17f42fc87912762308a942c83706464e92935c5b31d461b043e048f591ea48b66eb8c8d905207d247ad1b90f22442c57085fd0bc637bc646927d0b8649ac1e4923d1c2e1b6c1a98a23275a26cc4d88c09171e34ec53d8a6d11ea2a62885c82922e92e265c48a74939f27344e78483139517268238aff2562442c2e44ae1a71248b43c88aff0b8a4d0c56f928b007a2b84808824d273525264a48a44a4df3e3c1ea526ba2f64f2c6fb83510d9a2bca916d0472459496e332824f0cc1375e511854f143534ce6eb80f315fe34ca6ebc0370072375a92cc3251b05494e1dc880ca4972a8436e8a92a1d7280c5058a0921d62802923c029004e1c42920c2790db148b68579296a443075c106482b905635ea70bce17069d483e3c0877704de0aaa691c00f0142348a905c29f0419347e18e8d1ea4030c9468f4d9b9b3628328ebc6b1063622c21cec25107392c361288b0ca38b13dc2244e278f260b0c162800f09ae025c7138ac8a3731e4c16282c3001e45ce26b8c8d991a)))) (q (q (ReplayFast.packedGroup 6 0xe7c39b8a21141e28341ab87a51322266c5c7910110a2413497093290db61b7450c811f8d3635c207fc11f01fe3b82891c9dd061a270264ccc9919c144860a783d8a22f10ac13d8caaa21f066c16f5109882211da87cc6950d1543d609d85c69d5b3ce4756507390464cf20c0c18103a13fde07083389ed706bc18c82ee9e171d4c3a884e31fbd3b9e2128c109cab0d5c72a4ebf963e06b40164e5b913a0662717c69707e1320e3528b9a98eb1be49cb8e6897d31e944c78c0717d12fee55787a8900f413451447fd81e2284a3b7c36915ad03d63538c7481e303c407a85fb10423fea252c76f1e150ca60758ebe82670fe406183f481ef073400b820881eb17ec07885c70b4603d4029856281eb17ec2e284cf01ea03c47a08bfb0b8e411c56385a306524c949de841501ee003c88b81331b2234a431887fd104a320c36d8a1b143e3b9c92240f781ee00f2194c5fb0b8e03c47a08bfb158e411c07b85a31c5e105401e800f222e04cc694862f094a17ec5fd8ac71cb603c42d185c7026618c441283950c5e148c07a8f4120e604ec4c385c5099e411c89c8edd155603443d383291322265c4aa8b8f12fa201c7b587130d924c5c13f8757143903de01b873f1fee03da869c9ef0dba27aa85cc6dd144141ce54e8a8f15461b748394f6b9c8e1b6c8638a01145e3dac5485093865a0fca846d2df143141ce5038a35151e2a8c54b9305218d0d1e0c4929881ef00dc1a380f69fef00a401389890e22135c98d4fd78d66463a7d4ca9914063b2c5184f1fa65627ca717d3bd01e1360616082f0933f06b41034815863e3602403d09315311ffe23384128b930eec39f880e81e303d450f85fb0b8e2b1c82385c5099e03c43948ff7133e3ea4378930681e317ec82385c70b923c7c3ff8807009603c440385fb0b8a133c8238ac70b8e06dc944873f260e39ec32f80eb233a3f5a403c5fb0b8a133c56f93cb0dfa201a3ffcf1f0bf6411c2e385c91c5e012c3ff80f1930e03c437e8e59001d1ffe56391870bf6171471785c71e3e2fec56384cf208e28843d28991171e14f498386db1cf61ffc40a4f1f958e17ec2e284cf0a7a411c2e385c9211a00dc08e898701e24a3c116800f02ce087c3d2899712ca3c7c1648d91057e06943fe8187243e286c36981bd03b21b6c50c863918c241cc5ea81990a0e226c433871914393c7e2fd8ac70b8a133c29e85c7211a04cc31785a725aa3c7a849ca95140628c49858a8aa11b17ec7178fa89b333f546cc4ff7a08e17142e384cf01ce355c6414fa9a5aa06da7c9cbed0cc13dae84b86db0da2411c2e384cf19053c3e8268a0e9e1709a43694ee7932225548638a189d9f169c7b54e83951629545ff8a729cb3069c3314e27972e00b43f2824d0cc537be04282f69a671e9458390c69a070bfc681461586324532305c3f726b60fea2e4cdef0b92182c30a8d290f362b1c2e39233027a4a9c1a246159bde182c69985c98e6e182c2e491570c2937c65488a0918be27ba6f7c5fb0b8e2b1c8238d29027a11dc6bdcbcd1fa134ce96a92331a511cf639e803c9a2f10dc95f4ccf82ae333a681c3671d65339e0e68ddc992b45e41a44c75839a1a3a57bc4110d15183e23b868a858f002c00682c70f2503d640e860f0f2a03d46f8460f8f2a183c2fd8dd110121cfc88483c281eb1e5407a8af7101131ce79286d8987f16b47514c23a69628c25f3cc730abd2d1e1dd90368c231abc5a3460f8f2a207c30890bf007a183c8604611903e18441de8dd097b30b045894b9b8e763fda57fc47707e1209e58e8e0d036600ac220473190521f02376c05917b2022235fc73b0db1188618e896a8b930efc76744cb987e00f20dfc5c900b2132c34e88350f2e06fc28d936f0e620a846198d3f0c4224ba265c1bf099617240a280f322f61afc00782c51846133c77146bf89ae3b8c265c5c9037e016472c87970bf21afc34b84cb00791afe2fc83450d7e17e45cd45c9837e01643cb86ed0d3a146c2e48c3f007a03cc57f45c980b21e5c0df86ed0d3a146c413872d0e4e249490680ed17ce17225f4ca15245e15ca2e4c3450b9200f228dc51b0a3e1a2a376c6ed00b21e5c7134bd989ee4b8a57fc14522f51bb602c86ed00b21cb457f81bf17b21a5c2658be900792c3623992c089973ee439d82270db2170c26b8b0d09952fa60798be797ce003c26b8ee297cf050c0a28c9497b3016457f81bf0f2e17f41a28b9ba6de172639d82270db217249b9426b84de09ac3464b2b8c32187c3e04b1b84e209d43464aff837e01643cb803b26d6146c28f868b0d4a424a55ec1a51551273e23a9374933f2b7c492c2210dee1b4a486d345143123d636e8a1890572c4c02c4755807600e41e4434587e22f3458d868c837f06fc02c87970f260d142e3473d88e22af2396c2bd16251bb61618b12837f1bb402c8aff0e72411c0df46ed95fe01646999047001e1afe9728db689ff119c87a43f18d2240a434543978a32145434541bb8d1a1474348405b863a2caa02cc05b0bf601647738795103a202407ac73d1611023e41986b71a05016e02d85f700b217dc9ba8799215e023c232936c811f1e642fb92b480b71e8c04780f507e2016c4f98837062e24a437640f5811e03d40dd8fc90d6a24942fc90d2837703d441b808f0b5e06ec1db83b5007a17e4297862c8377) (q (ReplayFast.packedGroup 6 0xbfc11b46d58e261b528eec53b0d7212e28edc2a90d72342a7e3c6a11f8d37ee7cf85e71bf532a62a387d10bce32a2711c5af0d6a388a8ebc08302be033a8dcc9b9106e3b7418b87c8a33b009c1108b6ca21b1bf48864d41a37e35028cbc5a71d25463e3cf846d0d161a4455f82791e9d44ee3cf858102860fc26f5c7971bd644ec3485187835e197c00c84ba9fff1e440438ffe8f5f26e40b187ae95df1e445774b9da05e36e431649298f321e5c2d786af0a7620cc5ce892900760c5c80691bd0a3a12e23ddc8370b5e1eea1bdc31306f51f363e68a2322e7012c50b516f935e3644749800ea2b74a9c668515982860342637cc6f27153a1e36e8e86a2af16942b1512d937a283c4f98a1317c244965068af78ba22bda88bccbb1b392bde0df8a168c1f2bdc1cb860ea04b0afc5894d0f8e4e1dea631c00d1bd930de2128a1096f31e5c6c88bd9001d1cbe3cb869d1066318c397800d186e1044393868d03a22c6c36c46778cee012c5874b41941e4094510472f8f2e1a744198c6316822de43e085af0e5e343a880c34f069204f47b650f5873e0d24867472f88ee46a401d872e9a1f1a743cb8e28961f343c5878a60a19f4de450650c994ba1094548472f8e5e46f2687cb0f1a1d43162a38a16a17b292c85dc5d1147942ae30185990b1141b6300862c9d2b21fc5f680392281381684e933f1e1137de6fb90c5069530f62c58c3d0b093416803843d1a0930f60a18c3c8b27164c2af8d059a0a21fa6bed303005921fe2c9879910fe2c82682c593187a00e40a18bed233130f68a085628dbf1b7c8364bb98b4a1cc20bdc17b1bd920d60ca86dd18dd08ce41a8bb883b72cb43a9907f0466076c78b4b59978224e449982df056a20fc1b2885a8a5b319c4d68d0482bb399492040b9908e241c29f8e430ae6220c001845c814b29bc33b855a8137133436840998b62026400b8c2a813302e45ac809d0136026405286bb009216c40ae80f9063e005c2968c3d053a09dc10288b7034200b4007842d099a4e6261ec03d079611a41b982bd069e0884114802d001e10b46be452d877600f4234852c8c27462c007452d8c2632ca0aec31f010205746b540b996b2027404d85b1063e005c61e852d08ca12cc8f685b1063e02e46b5815d15c502e618f808101723812296cfed001e06848e8803d08d212cc2968b2305dd30f65ac809d0136026418f8017187a02e40ae8e95007a2b8c216800f0342474274ac03b1d2a003421681d7210f22dc0164e959fda456a61ecb59013a16c418f80171ad60204702842d00a206848e8803d0bfe349a5acc5b1063e005c5ac816320650126025804896b316c418f81571ad602040a08e050286349a587c5410a7e29c2052c0990b620c7c00b80a5007202740ab8c3d210e2c3c00690bc961f16c418f80a502ae35ac040809d0132005c01c902f027605040288b0f111e12dc17381ab05da104401684f506961da2052c5b1063e02940b18d6a814b02642d8831f002e021403b808101722d640288b0f096e11940524b59801a068480b8c1b007a029423490ba961f01442168b23005a0a8c5ac40998b620c7c00b86a71afe026401e846b161e12e403b8513179e029204cc6a7063e005c87185b1013205040ab800f1ad6119c04084b9096e13cc702cb23262200b26bfc1cd053a083224ec49d005a13242904b8994d62a142e88aa296b3488401d8037053a08345e683f2961f0c7c00b8d6b097212dc0ae84f315c72c8c8ee802c95a32e2453e4ac789ee44d2544ca6f0ba22a224cec305056a42aa4c3c6990cc1200e289851f0c691ff68ed85888ecf0af4178901b010e44b23adc7970d2e06ec8c045fb8f221804587442b941a425c4f943e783061e440dd868d0e761b24101cee30079051e2ae81111dba2b243ad40f1821a0b6206cca6f219e2a4a025c0f1009639d402c404b943e2b1c57180d90bf6012c2e487671439012e57180d90bf6337c702804b01e228743948809101e1e4490b8127130e497c5e683c30b8e09cc91e80eb0db64a2c50d81870f4a06244c88955165a2862093c6f7133a1de206ccae301e243242fd8cdf0856381402585b916b2049c6bf87911c3a172474a820310061ff401e814714361e9450a898f180e264497087e90b72176c97780d8828f17ec4c3815b0b92337c0788b2307f20fdc1518247047e092c1f38315243e2b44028808b028d3b860d88662840717ec2dc80f119be381402590c90856080c0934e959c0a28326bfc5b901e217ec66f8e05009643242158127217e34662b0803c96b34324510442b8bf61e742159117007a050409e8bbf16b217342cb906899bf1e6c66f4ae38bf635fc57140d9971e3ce43e7853f01b23ab2571c8211dc228744108825102e38142fd804b01e216e40938ae30b8a135c5108a0f141a0d5c87a803d0e7e34641cf8bcd04da3a545c7904d0db6171c96180569d2b23ac4c893291d2a1e9a87ac5fb21e93a5617c8aab2326081c04d915895c71e742fd8bbf16b2165c8238478824f1fa45108a15141e283450d8a13245e1f3c1ab87a51322265c4c78b8f12ca301c8268f391d5a17642ed86db0dba245450c80d90f160ae415b8b45107e130c22b8661082a21b206cc943116a223446b89390c7e190441f8b4f024e3a5406c8ae29dc3208450e8821104a205c70285fb1a52) (ReplayFast.packedGroup 6 0x11c400688e706260af436c894b1b4a321c340829d252107de0f98411001a073484a82bd1b4907ce09d807700fe02644738af51cf6471418981f30e7207ec2bf86930396344400741f3827601dc02f807f0132239c57a8e7b238a0c4c0fc81fb0afe1a2c34986a5039a072c0fb800f03e600f49c3894f076e0ef42cd8b0f0c262a2445b8a6914d6298c5148a539c721e9245bcb0f0c26221e9588c110ba2294c53f4613954629b48648c108aff1e4417741fb849e0684388800f09e2104a0fcc13b00ee01fc04c88e715ea39ec8e283130d9207e43c884130c2507e620991e683db0edc1a4413b82c60c4c4738af515c613c417b81891cf645245e4807f0132471436d8c17053a07ec0f681f90d1a1a440dd80cd01a61cdc365844b007a02446e0857f028204ec1a68887160e2a2450992b10f4a31a445b4c178626360418983f32666305c1784c87a26209cc9c64b07954629745488a6d0f4a2c1c7294c17801e0e7c15e8f2d082644c48e686d90e2619e439b91371372307c60b8a87154e179c53d4c179512305c3f94c1fa26e307c54487f1182f26cc60b92b0983f2a8c6438aa695eb00a40138387010247ec38841f3839a07cc667803c95b307ec1fe4689828a33921f2c39f243501fe1f2867b0dfe01fa33ec83102b643ec1fb407f87ca19ec27b8ad909e20c4c36d807f06a60dcc34481cb03420bcc0c386cb224e19f2463c6a10552081a344c07f06e60d4c1f2867b09ee13c400787ff1ed20214176801b0d121b6c33ecaf525e619f2344c3130f2e1a948158b848cfb44dc50f87a513222e3c3ed8a2080ff0f9433d84f709e20c4c17882ef00fe068400784130d1219f43c9468987ca2c4c1f2867b09ee0c4c73c84f10ffe0bc403f82ef0342104c8e6801b1afe11c401e93e115ea112c36d87930d123b8c106827f1446287c3d28997131e25f45b08c07118e285460f87531fb62a0a60fc7ef218a15ca463c98f142a2d8460f48b7a5be29ea33dc3131b6a2c8c6be43e5918e3f9c33d90a907c919ee353869b09ee110c3508fe5132a0f9433d8085003622da7f3c6a705820afc8a7802b09e2159c04282e70036239c3408413001d1a0618986810cf2081414e8fe6a29f2c8c35286a70d420b0415f879106260f940438085159200b400d82a3116e0734340800f129e104c269803d0ac2157c2c782bd02b60fcc1cf8a1f0f4a263c5b0914f14f629f496fca2b14ee38e4538514f9446307e7cb8a16918f0f9417382bf0f22021c564808500fe0c4c0078c1f118e00b4151820f0036119c3ff8dcd8d921a2a60fc4f7085e00b400d8c1e918f1e445cd802b09e23f9c20987ff0d0e006c10543e587ca3da43c88b9b118e453c6e64f69a29e4a526e6c31322924aa494a87110e4e3f9a463c3e506261be45648dcd0dfe231c17b8bc926661d9c160800f1faa159c217840d18e61a4439c81ed2052054c08d813d07e50f961898f6907ca4b946e78ac91b9a1bfc17b811b0ece07ec1f9813d07953da634d86a10626452439d81cd25c6373437f8bc90d263da42b343e5a5be0c4c01e873925ca2b246e683e5118e043c9998bad0582003c2698da4a5cb1a6c350831322924b8e8a78710a5bf0c4c0a9914f15c54b6639386f50ef613b436852d58ba229ba962c6f50a721dda95ad179076e0fe2959c5b317954ac653585d115094ab631986310a7616da955cec5275e2ae294dc83116e20fda94bc4e319c108fe11f82ac958f00340158ac6a527021c016528f9042180440751dd8b62005c8ee4f3d9e7a30e2945cf9716863e7a6edc18f00023f0416b81091bb5246e18c86b3035e185480b891b0cc94a2602592890da61b44898802b22554a2602586fb0dfa44ac89886d8a50b1fc413387f4a4bf1a74352825c974b0c7c5d2516b8d662f7a860c7950ac2207485f8dd5807a18148604c7b80b2285c5088a1b14261d1c511871522d628646eb8c7b0c7216646ea8a14a2d7284c02c8a170946445e2e88a209bab15048b540a18c0602826e4cdd513e531ee5088a1b143218e42a88059142e150450e8c7b0f2a1e645118a150bce1c546644c7b943220a43e087c524d61b044de831b0f1e27ca57dca231fb628524e1ca23141e2d048679021092924b618b88370f91233e2f39116919b1d2c1ed478f8aa220a40fa8ceb0fc60d4c7ad8dc9119e23342d78dd9138601645128a45148218e42a087d50f1d23367ad88290fc60d4c0fa8ceb1b92233449688cb15f601ac508882918f53dbe2cc87309b93311c5074c7b884a156c3ef878918f5270e41487e306a607d46758c47118a2d842a885af1bb201645068e71105216bc6ec8f5b1ede1aec3e087c913861e646e483a50c722a047cb8a749edf029c16483270f8a1e549a84f4794823d1c4f24dc9905207d483387971ede01646e490b31b7633ac1648799161e3d6c3dc87e30fbe09441c981170c62178c47989b3052d3dbe3dc882903ea3d6c1f48563264a1f8c3ef80831edd37267ad882903ea1e5486787990f2e016489790b325c227fc6e489fca4ab2044405851f10194906217855ea46f197c2b4523389ee157a918c0870ac548b62af856309ee2aa2854c0871591395e8548e571c652b7e1108adea4431b846e58940a43f024c42052178026248a906c84f1941481e0c791fd8a9a24e264dc5470bce371464d8572a3db))) (q (ReplayFast.packedGroup 6 0x17dc2e3800d009636440c288db0b364a742c2862f0a46126c8a382f9063e49cc93b82039fe6080c51c8ecb1415080e8fc8a310e2a378a0c2c5890b1a165c23c407b801a2c7460191e1031226ec93b92a525c236f46df8991178231e40c2405d8df21bc402580551b261b6c02e807b09aa1b343648203007a0e543cf8d9119ce0b021cac03d039e003402586db23021e440c381a903460b02101c07b0dfa44a203dc05d00f64d0c10142c1a4e649dc109c7a507ce264203dc2250d7d017637e8d931cf601ec7a093012686057400780eb00fa172c2e385671cfa44a49538aff1b3e1e4402e415d89ae10dc109407b80aa1bf46c9807b001e411c26b91c10bc617dc0ae873b0582253c953868e8583112c5f48a1e80f71bf49a18e7b01d6171c02a804b0b961b242f186f90de2364c37d86db072a3f9432d83f100f62a8c93b8aa5146a44fc86b8a4880f7012c07587a713222e3c30a82c100f6370402e83530c451856215927287e31bc40258d9305f20fc46de927687e30b045ed439581d6171c2fe803d009617dc2f183950f220fc403d805d0146057c76886150236433c1a98af1155e188a578caa31a622a92311c5fd0bee178c02592e31b2a357a1f8c3f10d1e07347069277254a49c46de84150a7e1ea406d89910122249c660805c87e3112c5108a1514263be449883e7971e10aa1cac03d00961e4c1f88ce70582112c93b92a524e236f4046c53f15e21ea202ac6fd1b2639ec37c808d0012002c07585c726862c1c2fb85fd00b21e5c34b8bd915fe1e4c7df8055106e188c1ca811a811b1bf4046800f208e135c8e08b0700b21e5c34b8b1b0d7d023673d83e7011a409402c8ceb810e455a1f3c6fd0df62aa48ab80590f2e1a5c1f387928eb700f48c286be811b1bf473d85cb0b8e4d0c89486c90bc617dc01e875b00b24c0404691568eb700340e7875a811b39ec08a805f2686364c02586fb0df21bc436d808d1dde169429e8637106e288c6758a0921b227da675d0b719d61a348b3ce051441364e0258a2322ce39ec07685cb0df2178c6c98a20a5c729ec04880a301b6469c53652df8096288a6c9c6db09ae1b345738351069e0e7c6c95167a2ce39ea95cc53f17514a460b185b10c5d154e3c485530c9d47968f291e284db09b48d55159906e34f23d7c6310c6e181429e46438f320c8c0b1864322b21eba4cacf25132a3f743684031805e00c4391521587720fda82ac79720a9359e11b83671acd3eae0a283449d4f3a9c32b468d937a27cc17e8a0e8b43168404e8faa83e31a340f8877e99272b041b38e8919253f9e15f8fe69d0b1e5c74251cf88e61a2a8e6c119049a0bb41c945b58b6a49aa13bc27703a9466688b8a12a29f20a440e8dd6a277284c88b8a1699571804655483585f62b0c1b38835134d44c63da89d8a1f7056c3018630a1df174454150c984ba28c2862c8331e9142a64a48a4aa12b144c316502ba0563bd609b863091d723ac77a422384462752748c6e506d23a424ddc9bb13aa09744df502b8c623c1c0b24f498f823d243e24d23947a473c520459d801a002c3cc859d08ca16142c581431a453ff60728d5d069605042c34b3f83962cfa7f3c2c1239a44f21f4c5a507d21f12662c455198a31227ebc5e7142d3f068628a14925728644f989d9142626f44958a109ed30ef41fc4f2d94ea179c54046758cea29fa783c02921dd3b8e95c880c9cf3058c41c83fc9ccf0a841dd83fa9caf179c6444e1382c616c431b4ded8c8224e40b986709bbf179c77944c7857e131a6e6c5991225300e0068c0285570aac3bd4bb5976a1eb26e0c2c100f60bd26d2c07b001d12462489214858b18141624d81863a16cc8484d7d8f223e426b6c40d1bd522c63cc8cba898f0af416084c7226912a635888b11b061994254801a99eb0454672c3f707fa09b415643598df245da162c607007902de33086630ed2251c7ec85190da502d685787931c1a0b141ac4073816a02dc0208072837706ec3488ded24ca33d23b0c7630ec218dc09c862c999f44a47714b599f5a0b6c7e082df056a0d9473f44e985f6065431c8955178231fc3298fad05b613a420f87870f1a2d6238bc7171cce1d42636c7971bbd1076420841d15a9307e15e834e982f1b4c28c86d6973f1b4c36c84f109b12e160de8c6c96d31e6423a851b23310b361468ce10db6395a0edc1730c72173c2e981db10be39fc45386531e2e0b3c16641dba3621b840ed42cd82e63c5c1668ffd038904f61a78349027a0f22583c5a5235e158c74992e695eb08a47834ae38e420eac3f9477390721dca45bc63f1c2510f621e8fd6910f119c21784b084fb00f40e791850e7609f239ec1cf1b5a1a32343c4730d034b242ff8679a42644ec9644613826a18ba2bfc6630cc206c45cf4471849e06d2173c51b07e107ee34d914c83ef265c4be8753143907ce278912b1b9904ee41b8b84819326943ed4077862604ec03b80c9001e0afc8c540c983e604ec02f807f0132239c57a8e7b238a1b6c239841101920b9c0fb87930f2e1b640fd8ee325e6089c39e41fb83122c1c5878887142507e60a1903283ef1a0c3c940c983e611c4208813b11ce2bd473d807f062615fc0fb87130e6e1cec33c8687007a082c103815701920a8c5b4871109ea3b8c6b68c1e83ef0c4c2bf81f3027607dc34682ef0822) (q (ReplayFast.packedGroup 6 0x1e342ab480d858a203220ece6b0ca2193c0c7841c929f39ec2bf48db904a384a458c15b0c651ebe03f8d708e2f169c2b18e9300f1143e29e850f0bfe1612308c639198913e63e584f88bf71f3c72a44a58c721c5a137c7d315c505d613784a481f30afc0ba40e98e6e1b42007c0e9001d038e071800e80eb01d4007405380a6003a01fc03f001d002e00580f881f7002c07d4009801203e22cec9e9139a295c54a8c0514890c1e1838e9e850b27144e485d113a502860418c1280f7017437c86f10db601ec1098185014205e451086b1050a28744dc89f3226e288c50d87151a462b044d08b6115f6285a142c2850f7644b45114285a26e284c51182850ba229c2142cb0f116108562e88a1682f31b6c37886f91cf603f402e807b042606140508b0f0d62244c860815d093616cc346839f25c2348c51089a5029203244d389a1135623cc46a8851141a284c19983d321de05e4142828b042a22ec2ec886281431be4510807b04261e6435892010142167495f81851b9a1be45c68a2300ba27cc6918a0d14262f844de40a184261ac40c28dcd0df22e3402e913724021e6403d86fb0db602843328189144227cc3c982af1926283a050c5990f321104005840d26ea02842c5418584261ac477781852402164a0c2ce7b0bf6084c77786b100f6017437e8e7b0df61be437886db0f5e16945838563245a244c02f811915ea1a3489b818525c2288c702861111b6151c4fe48db942a22c67eb82971366302499d47bf8fe2264c93d465b822e043c57a421380ba1be41098a211dde0ca61368a168427196c1948e7b0df61bc410947b995021ece2e88a668f6317444fd421384261ebe41b85a502c23d9232dc6f106521be403d805d0db6188e50e8a2113e644dc5118a1b141e1c5468489d88c2b39cc01e447f801a11fa308c9ff213a28b22fdc5ad266d0ca63ca807b1cf61bec378881d21820ca47cd85a50c220c9c0af87ae865320743ca8e7b0df61bc4194815f0b6639243d7432980f6126c860881d0f2a017473d80fd0df21bc436d8f430b32196a03dc05d0dfa39ec37c86f10db601ec19482bd057e43042fd8b070f2a207492a87e901fa19dc32d89130d5e3c1c2f18a110c4618544d3465b8fd219dc3ca881d0b5e283c31189a7135230244be8a15143628745088455189215dc2f1904b025e20243898f0a8c4728845a080c88c2b302499c8a1489533634507449b8f2a20740ae83c1077e3752194c07b0f2a1e4a0bac1a9030d057640e87951ba24624405407b82ba01ec15e8f910df6017473d86f90de21b6c45881751446285c19483f18bce28521f3c62f0f7e18ca194ca1d14361c5489b8297136a25f45078c6713de0b064f085d113c905d604385a5246e4a620aec07b057a3e4437d90191cf61bc418b8d8525a6057203dc07b19d639ea09dcf97142901ee03d86f900ba1bc436d813b02e909b62e88a1282eb05d418d81af095216cc6c1413b8df62c8c18b807b0dfa39ec378813b0d62196c17b8115106e3392109cc7b1439061654f8aa714f62a645438ca914b905d65118a2100fa284c2e88a8313ca28b452087150a5901f69018a6680f71e4402e8e7b0df61be437886db00fa40543c892d31afa01ec591815d906e05561fe826d07ed01ee3cc9137144628840aa85e302ba148c03d8a1c82bb18cc3d8862e82ab0a5c4d88b8f01d73c3c506407d8f321be402e8e7b0de21b6c18b900d0f721edc3d98a2324622874510807b0a462e7431686371806369c0aa861680f701ec5188f2d21ae291203dc7151922125202ec6f90096364c10186fd1cf61bc436d805500ba01ec1608f41260205749a183e707e2333c01e825500fa281c5518aa5146a2a5c53c8a5b13a2425c38a8455134e2684604896316c2302c790867317fe35449558175243d01f616080550df20fc43788e7b1b2601740ae8f4126020f9c00d804900961b6c0c2800f01d601f42e385670ac6178c30e865f06520d4c10982f9111e36ca109c2031f52357c6448aa6830b1bf41609343199e00f41f886f10df239ec6c9805500ba3d04980804900961b6c0c2817f042506160c287928427006c1098c1b09360caa109c21324e5126e14e919e87e3364c160815d00f6015402e804b07e2003c3d08d9087e3012c3d089ae87cf012c10186db153e2a7451987a513222e3c82690970fb6291c502835302c23ffc19491de85831bc450e80550582287a141cf57050634b2160c07b00aa012c02e86f91b26080c73d80fd07ce28c45338a99153629d49118991131e2e3c5b092b905810f9e02582030b724b7c07e86db0e2a327c1f88a370f4a265c1f3897d12761d4427185de87e31c5407e86db0fb60fc451487a50bb2265c4c78c8912fa2d843a88753213e1fca1f8c6db0e2a3ce41f884e31a8a1d421f8c71501fa1b6c56a87a507cf265c4c7897d16c21d447ab87f110de1fca160cf570bb23ce456b8de519f901ee73d927f0bee01ec2e384d71db5080e4bb8d95146d061603d8055009601743d0407b80aa017402486fd1b26012c73d86fb0df21bc436d927f0bee4d0c89486cd0b8e00f45548113021e447c41d81850f2239f4160839507ce06a410185230c5e165c03d43e7830e2c9413b8f6121250e560d193208583447c41d8ed10b3618bc291853d04060c7c6b54203a4e649dc6de8202830b) (ReplayFast.packedGroup 6 0x13e60ae87990b32496405a8687104e4d1c58e40bd8b321e6405e858888f316643cc85f7177e02f605e83e6816b1e642cc8f6f171a016c9aa80b50bee4a7205ac0b50c461b6c775415d8f32166492c815d105211e402d85990f324d5424dce93257d11e634b83c3944205e602c832882bb1a5c3cc859924b2016c69e815d177e16242c585ff20d22fb423c800d02f218dc0af83c315e64b1c9aa43c38db62e5c31141798a7a13d40158af282bb1e642cc87c5017a05742f1863082bb27cc02d8d3d143a1e642cc92590f8a02ec0ae910b0d2e19143cc8a0f13b2286c5108a230e2a4eb44d989b10f264afc4648963171e0abc1ff8ce914263ca427c415d80b64d52054c5d710bd016e02d881d0bea1e5405487c506462d2c24d815d02f2495491e83c28beb430402d80a912261abc40e8b4b0f2a300c24d815d02f2204491e82c5205516d638c887483ff00b431684f30abd016e02d80a9103a07fc3a187411ce60f0e1628ef5007907fe02d80a9103a244c2da8dd104f60f0c399876303fe00f21e1c81d0f2a02a43e289130786016c5ec86c10642425481545b5a312016a1e1c05b2312254402d85b504f602a440e87950f8a39544988c4109360f0c2fa83269263126c40e879501521f1417c8e551f5e28644d28a208b6b20746e843df84f64aba02dc81d0f2a16d450c881d01520f7c5bf8a210096285c6698a1500b626f45b38a110f2a1f1418d89d900263f0448983bf141a39d43608a1b10121d1c31c84550bc625c42b98cc705720adc498893512aa243c62e8c5b091a2104280891f0a552dfe40e912f07bd2d9e40e8795077e02a41ef8bc30f8a0c6c7d78a1905f23b2c4d2ca0d134a0e7c0ae49a5941e11ec50e88c58dba413223dc3571356214450e847b07a516d6300880887bf39d450d8b67103a1e5405487c5122639d42da83210d820f7c0ae45b594322d9c40e87950152244c66e8e75077e012c46286b70b6a26942f186011f8218e40258a11142e28546699168934b203c408902a918b28645b3881d0f2a02a43e282f91226337473a83bf00961b0419388c500961e5440e83bf142e02a43e285410a8e28543008b7f19662e8405d8bed0aca284a462c6390d82419c51089a5141a230c4628d8a96cf20743ca80a90f8a39546fc8e7505f2337450c87e31f960d4c36d89d914362d9c4f94df99caa02a448986b5103a1e543e282f919ba39d41df8a19009620248608601143a27cc71789e913de27944f190d30c7226942a38df89c5f43043ca881d077e283402590b91c5e0d744d2883516ce2912717ca991f4e292a6fcc8c312a626843288c7f25a22b0c4ee4cdd8f2a207497083bf901620241df82c487bf0eec1de803d058a02a429983df19b9334e3ea849b1419310640e912e815339d40544ad3988214f2054c599142a02a42d2881d0096284c50b85d11bf102a650c85a5009602a4833913a8153286c02585990b6616bc2d287e90cee126c5068a1d103a38bc31c8a131422285c4de842508aa1f542bb8cd312162584244848b25d202a43a48ad299a718e44aa893919a64b84765d12f144138be31c85a50b5e24c449a8955121e25945098a111c1b109422a92e909121d2432747b58f6a27ca6fec1bb1bfa00ec01b81cf15fe38bc2068e0c9bfb37f40dd4e73903a39ca4e4c9c900d6298a739d037058a374272ac5af0d76244a724c25d13ed387663389ad935a3f6a709c8330b4a1f226ecc6b50a7616bc3c087c921ee2e726eac5470bd202542ba42658ce209943364dcd875249ba6e0c0291b7f14e461c4089811233426ddc911136a3e8c90b4da78f7615126cfc839055214ec87f4ab58a8e2ad26cad2cf0e6a14ec36187789b0b14cc6c24d93904233c416288089a131e7c684476582b620e43b2853925692d8e3d48b631fb5363658b8bcd0d1d3616411937085cf1e7c9098585013a0b9a6bec5b11fc535ae2f8905c9a5b0b144074d098b1e11d42c24cfd82b63da25f1c85b0dbe065c32b471f97c61c7c7bb4857804613ac271841d1c56215a675c4250f1240f46268197031e3884275885a99b73e3c0a84b578e3e2d5a662c6a1220d33062f683a90fe9324e31c8955171e24e45d582cf0fb532460b18839174931ee2d9873098eb16945e54b8b8b4a2e2a62ac663036206a4583450f8b4a2f0c8039231187213cc28745a98b52376260dc5b3181d304e41b8fbe974f17bc5d34c0988da17dc96440b7842602da601c6a916692fa622a8547121624c42bb8b3d012a248a5edc5a51f7a3f246e9801d0c852f663ca881d24d52c3e3b48f3695e314f401c851124992b8e66d8ac08aaf063c2ab893294e31ae467747df8f060aea078c78700da03c20dbc7d31419051e3e98dbb216e1e1c3c18f5b036e1f943ef814714e231d421f8fc5239a186c2b14a718fca0d4c3ef80971eb6289457892f315c6133c17f8a7095e344e42b1861b1c392b8e02f92f31d66133c538c8e513e9051e2b3855f23aa169c31281470b8d06de7ad8a250db601743808ac9145e333c98089bf06161e9c4c889550c9e10542b3855f036e046430d87e2945b142412d8866940f1b840c98e52940b133401f49ff8d46463a4d4c721135127467e1935c939b1b841b1819718a926ee1d48cfc935f1c744d4c3a70fe5264e17f87a717222b0a4bbc2b500ce0b6a2abc7850f12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1982263c6990091128e31e82b7856e230a249c8a103350f9e1578b0285d303cc978424d849a2f12109c2130d4613fc415913a81c7038c3f842c1a7861c841d38c768427032c6eb420395a219d479685e709062a1a0c1d137037e080a065c0cb0306304c02c41838196060c3578317202e0b0410986630cc206c421d8431098e2c8c4d6802c85831abc18b901709fe42446f5846709262b4c4c341838306304c06541838d5e084c59b40cb8196060c3578a2313e60c9c12e8a0d037e2cdc03d879712f5038e1f88a1681971abc25180cb0352198c02a913a81971abc2518691219e28340c180190b5e1884160879712f6032c27f8a23105637ac233846d08d644ac174862b05ea0f9c0d8802d01c600f439d8b1b0da61b6c50a8a211a463f5c86b462b85d6369473d866287cf006431084ff0c550ba6511835305d2199433184910db639ec08b83e70bc634c4510462b85ea06c43b4802d230e18ac08d46918e5a0b02310c535087612ea160c2130d5e198c33081b10352188421d802d08621d541609019001e2eb2160c18309460b02310c0591fb2495a160c059144612a45108a0f143a0b0414693ab1385060e35781830c42084c02c86630cc210ec2188fe908f61da4122cfd500763f620c1c6af16861e5c0c1852f0a360e5c23587390a41060e5a187970d5e060c65c8e0b1446489c0df90af1fb23dc40e8418396861abc251818308ce25ac17c8797143a1c4c95f8a23141a49cc72492a10489060e3cb8deb0d22060c5894b438d5e084c02c8b378cc619844a3843b086211ea579c6af1cd21be43b486611fb210ec218803b1faa11ea574c79308ce2b9a27fc4ff1fd9095e12b86e70dd2217c43188c105260d9c2858f85000d21fe2b1855f01062b2457440bba00e33a405d887e95a71bec73d8b23135b369496648cb88aa232c5e0896504ca2fa24a5cbbd16a924a603c85629103056c95a447b8da61b5c28c84d8848b0e94656825d136e275c4288e06819709142228fbf018e016c065847b00b11d166d687448197016c51180c7143a3efc9d58a170b5e1f043cc80cb0a46220452589ef14f60a34223488180b6031c7df826d08f73bbc6eb4447935a1d5a122c0c7048a16bc6ff805b1f7e1f0485982131bae3234913434f97ce0162122c0cb0a6a16bc3e482f9018e016c7df87c111021e449e882130db61c44013824f048a094417a90f5088e0d24880813d069e49244a5803700a6436c0054447941a288c51090a908f64132065c5af0c5a16bc3e484470b5e032a223cad30031032e6dc85af1f7e1f043cc902e818f1ad4419853b15e6031c01584f7241d031e57980c7125216bc35a88330f9214ec2a1862d019605640af8db91c4600f42068c210e0e111a579c8330a7616bc35a87c912523944569c0cb0c6d031e49485af0d6a20cc3e4853b15a615940638e5095a720cc35a8e1518ea24a42d787c90a762b4c71180c7234d2b7e01d80370c2d2b4e70f803b0a3a46f2494c53b10661ad42d780191c4612ec2068dc11252111c63a8e15173924a641986b50b5e300c4948880955720dc5c949a58636360a4a8c09501262aea49ac03b24c924c64dd8b4320a123561d4814b239521d603c80ce904f0d545e3481d8b4a2f0a2c5c5990f324dd42c586032501203634b86608ddb1e643c98fed1fce135c23986ed08251d0e39386d28e83369494f473d86da3cc461a470d87121b060aa82ee8d031e6c4128b471019168621b8fec85e7168417943c780e200041e346238fd23e5c2f38c85219d18563e8871b0bd6330a2fad0311555168684d8fec8a5b3fb4287c4370ccd13e659b82de88f300ac38690b087af491450f43c3858a18520aec1ad041103fe07f80bd0f32401c73e83d7081a110c01490a300a221fc85591b51906401c1eb840d1cfa02f407f84430052428c028887f0f320574414805b0b322efc89b883708f20f0c5054479a00e1034960922687af02f473e85990f324dd42c5860322810f0e5538a4d15262a8441a89f082bb02f42cc879902ba33a470a80ff017a016c803840d1d2a1a94960935486834bb43c940ff817a1e642878599017a1e6407f815da6ea162c30191411cf903fe414805b1bae166407f868716f103fe2cc855f081a3fb493040bd8b3202d481880b50b321e646078829017a36041e140bd816a02f439680b50b321e648a78c0e817b02d42cc8799181e20a402d8dd700b6288c05a8d1f0b321e646079159141e016c86786a51052080c5068a1d014e286450889d916822884509828d118a1b742128c8f134e26844d5871b0e3a255c46a88510c9e0f5c3c580ff066902d63cc80b5017a0574414926b034e32344f9925f1419069e02d8a2282bb02f405a915900b605743528dd682bb02d450e805b02ba2834867927323f229345498a0b1d0e27c20aec0b5143a28840ae87cb1432283c4ec883513e5057602d80b5017a1b045108a1d0f3229345498a0b13e220d489b92c10bee168456f8d40817b016c2cc80b5171a1e647b787c7240202f46eb8687258102f617c8a1d141a49cc7c583410dba309a05aca1d0b321e6492c815d016a1a0423a8ad309f21e647b7805b0b321f1c3438479226e1a0423a82f9171a496467480bd00be020c03c8603235e00f472c81a7039e1b6c39e936919720abc506871322ce27dc4eb852d1415) (q (ReplayFast.packedGroup 6 0x35c84b84eb1e5e235c5e082b119c60b74182810b108a218c448887d11760f1c2aa80671272102451183ab87560eb47888ff6881348fc5f885bd1e21100e5c787cf06ba124c06b8747212e13ac79788d717820ac42dc85d10bae4ac4537884510c6217c43e88bb00ca0e8c67182dd060a0f1a1d1cb8f0f9e175c84b84eb11ae0ac447489c281af235c5e08b8f06ba1f5c158804b0e7e425c27587350bea2ccc16c835b0476211443188911176035c691816f00860e8c13680e0874700bc1d1825f9d5648fa06bcbc1171e012c340873f0e6a17d41ad909709d62ccc11d802512de217c2a8893f01ae291c39586ea81af2e3c39f8bc100961cd42fa835b212e13ac599823b10c622ec46b80d702df1f3c1ae82b1066a438412f8eaa81af1f3c5c7873f212e2f0402587350bea2ccc11d835b056213ac2a8893f0b7e24e40b780d706ba2f045c7804b0e7e1cd42fa87cf212e2ccc11d835b11ae0ac4275884510fa218c45d82d90aa20f1c2858409114207743d4899b10a2265c487884d0dba2b54452805f0c7e100c77289c9051a37cc1ed83a1015e38024e4ca431e8a28ea204cb8f0e7e425c5e0804b0e6a17d4599823b06ba0d6c2758863114207742048e988beb1f5c17f83051a4627042d385f49387192449c49b9904a42fc4dc49ad8c0220942e489ac930739f4958481b904a1e6c39b87b88e7f124c50f88250d02206c39f82c519be260c50e49b9904a1ee42b08ada935b20943ce90c31a31260e0258a1706ba2f043e78b8f1e5e0d6c46b82b1212e13ac422887d05b2218c45d85d1078e142c42f8b3311d224e40b780070c7e286a39fc03b1036012c39f82150d02012c5c7835d0562425c36d86d11fb247c4580897b94d21b74532481b904a0b2417c8dbd10360b141dd829d07f6058c995481b904a012c9958a171d9e09b2340cb8f212e1b6c3408735103625ec5c787cf06ba425c275874717820ac417f893906b61cf47f08efc90372e3c3e7835d212e1b6c41088d705621ca4369821110364204199481b85620d745c790970db6124c524872900961b443eb8d230c0a3f6440d497b8f9e0d74410804b11ae1f5c158897b1a4629042a385bf147e0cd4300858f17020e7c8368631251e14cc09a8b7692f72e3c1ae909709d6012c24988d717820ac44bd92b105fe314c16c835b047615544c1497b904215444bd86010b1e2e043188135223639f24bdc04b092625ec5c7909709d6235c5e082ff18a60d6c11d8983927e23a442f497b950a151c53c492fa676202e50d863914e50a6e410880f053643f23dcc80b2306202239ac493143d1a0639a882100961fa424988d717821f3c1ae82b10e521b444bd868111f241cc696892f0c0a4b3c15082f91fb218646ca82d90abe0c7c33b89c90f7224e431c85d114c925ee1cf8ec9247d24be394882120e634b46b48e668e6b2084164892f10421cd41de83bb007a0b1414dcd850a660a6a4b5c40d0a411cd68398605058a1cd4333804b1fb21b42497c7290da6251c494c6ad204523a62df854d02d6438240dcab123e11cae5e087cf06ba0ac417f8c531fc2481a324c23b23760772142c5fb050a016c54445fb80960a14511451b8a363eaa249c285034d0c861908d82850b2f041ae82b1092616947478285106e124c2fd85a50fd21f5c17c87c50f2e375c2d2883705f21f143e48eef0d6200743219130850b17ec24985a5050a2f045c782c9148e425c36e86db14863a4c324825d0d62198c34681a3125119261648b330312198c3588e488bf70a145078493106616945e0835d05623ef45ed913105b2017c8ab45bd805e0382249c5fb065201643cb82c9106e16f42498a6518262e5434b8b8d1bf9124e2de85fb065201645e08b8f059219149858a690d3a26e46d389c509260c044f045bd8bf60ca402c8b8f0c924c2c5e085bd106e391434e8a1c8c9317ec1948059178216f441b9055143116f61ae82b105f20c841918b3305b2124c0c4806b13961a5c3328c130b7917ee1948059050a2f045c7892706ba0ac41648a3d0bf64c2c523869d10661cac3e482f905b2260c03589dd0c922702395c5af0b3216cc51d8a3f1cc227022fdc0590f2e19a45e08b8f06ba0cc45218e1b212e1b6c406866303121da4671927d05f225ea2decb1d001a35b2249c35d05620b6459982c9130638647ca42fb86462ca2142c8d7171e1f3c1588d89074a1b6c91f8bf104220bec2498645050a1d0c2de8a6700b218e440d8a628b7b0e9446b8b8f1b1216f415885fb0db648fc108872b05f51fde3e3856305f234d2395c6d30bfa45922dec2b1171e362436d88d7074a48fc10882fb17820d7436986d70e563f642af85670b5a017c74482d8850b0f345e0835d0562154462385d1050a1d0c02c428597821f5c7a3808f0509124e5c78d8905f61d1c46b83a517e2040c27582b11d8e3bf217dcb8f11ae0e945f881031b1213ac91f82b11d8e2f043e7835d05f6010c431885f10b6228445d887b111a2874561849319c60bf403885d10aaa03840178f111271124e0b5819b02060e94164833103b2458c6f98eab11d200bc38e8b6101c216f43fb42fb85b20b7417d816b143a218c5618492903716fc49c46498d4a023c4dc881a83bb19240ee4403880639723aac413253d1abe497803c8d2303cc57e46758f4a2d6c3ac462b80ba) (ReplayFast.packedGroup 6 0x16c40b18099062a18d4444853516461b020fbc5b102c620943188825062a058c16283bb07ee2c8c29a88da8093058c2d88fe30b62058c04c82bd141a0e247f68315143a127c02484ff0d32286436e84ab098e1c4c2b0842d03ee09fc1f9921d07be0f2c0688145095e18ba0fbc1f70f4910b6591842d099a1ffa2b0ca1d200a2862263c0991fda119c15f87910d263dd40e844ab8f2220942b087b9168e200c01e40498fae0ccc50980491bae012c10a4049893e28740b18fed01320c543d184310cce198417181550092209450b8a531445127e2d881630fae3fb404c831509562c8c1c282e305ca14d421684f1098e034c46d84131bae127c33244ab943a058c3eb8fed01320c543d1887d104a288c25584c71bae294c3158a16898f3fb427f86990e2210b427887fe89570c5404c816310fa20942d887d70666284c7f682bf057a1e4412583f3243a33b42638431081a375c34984ff07be12ac06844c78fae1e8c3f08dd724b6131c10a47e188ce1ffc36486928713026418a8a210712058c4188bf70fc10cce7f685ab066522d604c89d8914b20643f147e18fc221f61fe824b19c920067f68333810a0cca315c431098e18aa386cb231001167e0b18099062a20c47f1870c8b17058c6be42e78d4e11b42cf82e6818306bc18982a90d5a405c107820710fa47ec2c58e35003603045f9487d8d5a06bc1c38b1e869f01642d28829069d19e634c846d179e12c4289867881cb08a411080ef01ca1334016481582ae43cc40a48778d164c7c884898883e71b640f986d28f9f0fbc3aec20d041e072c8aa474381c606fc24a473f8cca103458e47358f360f0a395c83907f21dfc0ad8cfa8c1726444c78b8f16c234ec6258d868beb159c21f84371c9647ca2dec6b90a7633bc16291db0e664fa21e1c8211b2633c439983c28aab0aa42aa458b8d6606bc74582ee8acb00045b94555863e42d2285c00f005910262d391a7010646ba201c6ad17b90f1e0358c30875711cc2c543a38de21d0a1adce690df219843b484ef11c90cce217856486233d541474301a61a4bc216ec00106062dca12fcfed0cf508c618a8e78835b000460e416b86262fd2070c5d70baa218a06ec2a30059035e2d18bb681572edc01640a98cc6068c0d68b0680cb165c604404da6021c1a022c5a31fc5000606b8a23000201340548bc10592370c11883008003124c0548bc103b20004558835a80032e3c84b87cf06ba13ac022823b11ae0ac4422864911220002026cb8f092602a484b87cf09d6011411d806511ae0ac452483a5247e2fc40b5810310c625b405589390b7e0132055c23b201502a603280a90756011446b8b8f212e08ec27580ab01ba48fc0b58eff171e425c3e784eb008a08ec42f82b10c920e8c026893881bb01145c790970f9e0d74275823b075602a4055884511a221f424980a7079a2f0415880dd0c920c4416c89390aaa47aa055c49300ca2a7446b8bc10f9e0d743eb82b105920cc407e810306b60cd417c883902c60e7c30540a9879a235c5e087cf06ba0ac405582dd02060d6c19a839f00c1000649c80a9009a00040b5833306720eb4070404d808a2e3c84b823b0f9e0d7427588631176211444888d705622d3c02680e1005e04a412f42dd808a2e3c84b87cf09d608ec42d80ab0756235c15882c91072058c118864905ba24e46de8ba5073e48fc5f8816b0b7e388449f43ab8926287c5e0823126560c061ad82dd8f9e0ac40228b8f06ba425c2758649127208ec5e082d90aaa02a449f4231808a2e3c84b823b09d601945e08f8d06060d6c77e40a9808a2e3c84b823b09d60e8c054416f8a6635cc3bf8d750eb901165e082b106ba0b740328b8f212e13ac08580450c8a05bc77e4061859201820b7cbc105620d7446b8b8f1d8e0e7c0558ce305921cd462980619b7a283c648932a808b2f04158835d05ba042c671849300c21554022816f00e20c1450f416f971e1f3c1ae909709d6035c46b82b110ee21f4446884512f208c47638a9306720eb42df80e080c32f04158835d05ba2e3c3e7810b212e13ac6718493127205bc1828061151e3aa49f5416f85622f041ae82dd14322e3c3e7835d0216425c27588d7056225e4499884510c6224443e88bb078e2d3c2e8840881572874032c0d70926235c5e08b8f0f9e0d7415890971e5e1b6c27586dd0756154420185b90bae019467182dd00be2b54422886310fa22ec1e3830501560c045528a8f13da45ac4c18a5b14f2151c0ef8ec52515019620188d7171e035c3a387cf1e5e425c27585d710c622ec0b785bf11420ac449c81dd00ca288a201c3ab0aa22e3c3e7909709d63cbc5e0873508060c0c1ad893e88071cd42858b8f212e1b743e78f2f11ae1caa1d5cb8f092617d406b874714d63ab445a888d0f9e176c552840306ba425c46b8bc1056201942de82dd0aaa019c204893907560cd22fac403171e035c3a390970dba1f3c79788d70a1617d453780650e5716f408190e102de05ac7bc88b88b7b2e3c84b86dd0f9e0d742758f2f11ae0ac442288630c92224445088bb1272066c0b7804d0b7917d62858b8f212e1b743e7835d09d63cbc46b8bc10562176c7568863111a22d4450816f08120b64181819b000216f60b5931c88132e3c3e785db212e235c158855500ce24e407081290811142e5c787cf06ba))) (q (ReplayFast.packedGroup 6 0x20a450690cf24be275c4fe828d0fc63e5c1a990208e6320a402a85b300b6419c7518c1b144645d491346bb944220a402a85af0e621aec4688c1b13e6016c511906704ba323450648d194423d6c41480550b5e1f1439886bb225e0c9a465c8331f5d0e56214865284e3017462a400f801e4a7a135c05522b62e2a119c055170e006c2ff86030b2600f458d826b039e03e4193919f0729019603280588223015411983210221060613881809173112c5eb48b5881e198215fc2bf209d22ae8238fec9113133c8cd4881862a37ba237c46f1a2121f6181887c8a6311ac29884b890fb06544ac482386ce0b7c61a805f1902194a123c20b048e0832401c36920ee357a400cd2f1a590a0e38e82828ff748ec2998539110200f23f0cd2515d244f23e6c71b1571189e20886268f93015424d451b99be146c7db462788de495a0acc2bd1e19033e0ac90f3019d05ee0bd86628c4b189431381548f6f236421f867a8f4728b442d4301860238023cccb69039607347a7803d013e2c823cbc14521bd1e563338e3b0cc91d8e02e8b0e8ebf00ec01b8afe8e334cdc564470d886e2b9a360c4731bd11ade0428319035e0bca2b7c0550b4a300a125c589235a15ba0aec24b02b91ad60e58c628d5321a40674691810e4024016464390ce3d72315c0830235185e0a18c428c232ed44f345fb9fda2c9a2cfc58f14f515f638a8997131e25f45b08f550ea515e60d0816a8a87406470b44af821a24fa1cec79108ce368a1a7caa515262d3454d431b8e32398a180c8a710d50ba66de8a1e843b21a42c44203835223f20bcc21f0059044677780ca81c734e453340b7a02204f204bd2330059023e56885e704062a0a02ac79700aa28841a78799142a1e545118a170bce023c5068efb00aa28848338a1d0e2a1e5c25789b312c620a404b8a1125d237d450c4097811e01545108af300aa28848338799142a1e545118a170bce1e5c0478a0d095e26c47e08efb143218e46e48055067e2882047c05500f7323451040558f2e023c03d808f043a015450e883302f216943ca87990f22355c37b855f0ac6020c08c81150eda18dc2a185330ebe3f744bf861718e6003456f8d5d0455023e02a8a1d10661e643cb8097011e376204bc0b7043a015450e8179012e198433180a9087e10dc4a3847b0da645941808e59199d025e50880b700aa28744198179012e038c96281270059038e77d8a1900aa28743cc8a1508aa08744f9879514461f2c389916517ae25844b28001136a038c50640978b4a1e543cc87910052009c2af856308863c9408c8111022a003404b8ab3226a0d2c2be81450c6102de10e89f300aa28740bc8799142a3bec3ca8a230d6e1aa435a80891432284450b8fc104ae02dc980831a816f1e5c05b916484af179c22a863913b206543e59131137a004c465894b0c2225c42bc80690846106c15a895311562b3412b81ea843b015450e81790b4a1e545118799142a3bec918821d143218e46ab82e90d6a02245088a171f82179c664871306373c8c66842e980aa28740bc85a5246208746ab8a1910664c944de879514461f2c3cc8a151df61e5c709892d0636283c6ec8dbf13b2284401682c108aa049c389916517ae04744b389651b75087635487070afd01560bc87d70f32285477d879514461d1c2a78eef1422169402a89f3246232a450b915b129d01560bc879514463bec3eb87470a9e169438a87cb0f220b241748a1722ae33448ad8e93087e01543f987f10bc6171c8dc805315520444867821d1cb20e7487a40558fae3bec3ca8a230e8e153c0bc82e9142e334421f91570f2226c42fd8a0d00aa3cdc126900e85d305e43ca8a230f32285477d87d70e8e153c7778ca9142105e63cb8178811f023c7e480c681c70ba4071457d9006185c31840b78b660074419879920ce016c38981590b3e15f43db86310f4216cc00e864302b2288c3c885e30bfa05140a1813f226e033c6fb90cf0ff626cc4648963142a284405b8c2325d228622bec159106616cc068857d0f91167e0ac88330b660c746ff80d10afb1d8c0a1863483db0dcc0f644b58b6212d22b0d2932271144636c8517173d131e51a8a2b011a28a2257c7d3052d12ae4118e6684d3208c025831506e60af45c183b90956358c0ab800b001212b4178423f84d208fa255c37324291176483845c871316ac1c4449f801a44d2216cd2104d20fca1efcd6b18010e26400922483ef1f2c3e640498092058c2d8842d03ee48946938b2283ef10b445a83891072287402485b10b3e28840fb8a230f96058c1e68a1307be12ac50b8d271646127c50a87a50bde17c44c88997131e2e3c4be8b612522148c2978de710c2219c4718ead141a0ebc34887f3007a1c4c1da857c893f058c2d88d271646167c604849f1bad12ae50980490b62167c88b449f8b62058c18a82ef0362349c76843df94260e2441c8a1d009216c42cf8a2103ee288c3e580a709020f7c10a842d071220e402485b10b3e07dc18a8c091bae4a4429a870c885b0e2441c8a1d009216c42cf8a2103ee288c3e580a70902178c9928a1307be17dc10a43df9426285491787a51912263c5b08c0725724a146b580b8871316c40b183891fc628721c4c74707120c542d8816301320f7c59185350c6d0f7e43e815519ca0fdc9658145007a144431b43898092) (q (ReplayFast.packedGroup 6 0x283c2d28e8513e60d9c04489bd18ea28740fb80a914322b0c4d388c922a639ac50a818f1082152447982af0f2502d603d8367011226f450e81f714322b0c4d388c922a626845b089570dba0164509805b1446284407f8a15082e26bc0c78c0b15722104735841b0c9d02a6050807b00b2284c2d28e850d4a01545c58c7501123a6c00d80a9016a0eac0f8879902ba39f45838233049502d605086a500aa01ec02c8a131716169474289f300b6288c04489bd141e3d3417c81f701521b6c56089ab10a223544d08b61134e232474d8a1106ce31d450e81d9142a1ad44d78c0b1572227432285a500aa1fdc5838563056608b402f910e814301540bd807b00b616940c287d71bae0c844d2808f13e5022602a817b014227cc04481e9141d02862ac817a81130f340c180a10f7a05ec2d680b51e9a022205ac3cd030602843de817b0b5a02d48488088816b27640c18a19016a28840dd8833143902860bd85ad00aa02843e340b593b2060c8338a19059243341e68a1d051a204c0ca80b502f616b402a887f257d06ee0fb8834830705ec2d68055181e27cc61f89d91ba6283c3e0807b011207dc34e8a1d0d2e20d450c417b9426016403d40cb884e107c4aa84e923622b3a05aca0f13e6283486792e1104d028619289d90646283c18e89f300aa16b43e08599144202840258a2303ee20cc50e8835143206fc0c18a0c8143166451081f70b5a0c944ec8323141e0c744f98545143a20d450c8913016a028406540b5864a276418e89f30646283c2cc8a2103ee151450e8835143216b450b80891226288c7498055016a06ec50a875f03a2188c0bd89b10db64e8a2ccc05518f5160e2b1855f010610fc71340cb97be032a2a2d0671442016450985ad00aa2cd2280c583224513de4f2804b13e112763a585b502470f4c09183da82d3415c337885f02d23de209bc5330a7220e49e28b2316fa04dc0b08bcd210d11366ab91650eee113424e449386d64a0a222c6e3252d103e3a485010ede1f6a19fc30d1c790bee0d78d71229a199427b8fed255210dc207808b0b96239c89d4089811201ea158c7910f710a0e1dc8d2d0e6600f40ad87650c65085615392b48143028473d4177a5be2a02063c31f1aed02ee11e8f7f1d41023e507808994360a0c10a80c7011e169402a88330f8a0b2410980bb011e085416485a50426022450b805510661f1417c828302ee031c02d8a230f9628644ec8a11142a3f0431c8ab715c60b040ca85e719b21b9c2eb885b10ce02f41d489b31ace255c5b582b51f4220fa044c5a500aa20cc3e080892602355a141c08f0b4a061410ac05b02ee44ca0c2c0551f7505de04781770d62061405441bf892623aa0c1c0551a2e33420bbc05b011e15bc2d28a2304ba1f2450640bd9982210c433408f80b2284a032c397221101761458e9080b3085402e80bd011e154441b8059172a06fc02a8bc3269e0c5c0bb806502aa1874455882a82ef2c8c1c384cf2699019617b82ef02ee3fb202ec08f0aa201742cc85d1142e016474286ec80bb0194047805d0fae154402d818314460ac417d85b3063a085402c81bf1e9a28348678a150a7e28645088b4113b21b7421281df0506176c2ec8d311d4e17c40c98ad685f7085402d8551037e433c506805900ba0ac403280bd0fae060c5118a19142226f45078a15245e2d0436e88c503be24c487289ab0bb6176438988511fbe0bec25483d285f701543529127111221da158c0bd14390a16867813a817b023c2a8872f017909e611393da84ef00f429985ff23fd07c62ff89ce811f0154047883705f6023c41b806500b61f5c0f88277172a375a13bc1f10aa2016c51189f304ba44920f8c065011e01742a281f1142e15042a8892a83e301742a8808f106e015402c81bf17961a742cc872711e238a40938e6521aa2c52047c05d0aa20154047883304ee3d242cc85d1142e016434e8c6d0e4e38a419381f11656411c8d44277811e154495980bd80b20852047c55115ee017403289f304ee02f42d987d70aa2016c0c18a23141a4d4c142832513623d346ce8059011d09de3eb805b0aa228740c1868d042a06fc9708a19137a1b740358e0484270154862406580ca0852088c697171a1cc2032c551067e01763eb855100b6060c51180550b5e09dc4a68c030196044410985d1142e01640df8065141a01743a189b1050a27ca02ec0550e26377402e81ef1e6d09de02a88cb0fae154402d85af042627cc3eb855100b616bc109827704f20524506805526a631944de8a1d0562016c511806b17c2016c3eb85510306290c36e868d1e1109e63eb855100b616bc1098277106e1eec9a9805b1f7e43aa13bc55115ed084e02a8bb3042507560e981d504ee09e46db433f867e0162080c0430202037a1f4ccbd0fe10cfe0df805d0ec649f44064177a03e009c67a407b944201ec0bb43379e7a13cc5784177867e27ca03dc07b14421aec1f4805b141a419c2228177066e288a222c05b1446419c02a833717710fa651086bb088a20a402a83e91432284c222878f13791cc602a8aab0d2e2e2c6fe4445905201542d987c5064611143988a0e888b20a402a85b30f8a0c8c60d9067191a1f8c2228cf71592057c31886370bf214f2398d067143a1cc4414805524d616cc3e2832305f202f463d8ea31836323402d8a171446) (ReplayFast.packedGroup 6 0x69e3d4898f0f962ea42ec8ad682f70b0c987415da5c2287c50989f3137a283c9368a0c82230c4c17d40ff8286184a07bc55f0ac610e497a40c9802e082407b81cb007a02d603c80ce81431ebc35b9192812b17d42ae8666811f0aa439392d90cf60e7412f405b806a0eca02cc05507ad003e2d389bd00aa287c02c85a30b1e016c8c889d9001e286c3cd87370f5a2644047861b1a52025434d868b0d6a01943c9928906861b6204ac08f102e28845c7805913b202d450e8a0f143223140508a0c811f01644ec808f1f6e337c34d82c5012a48f205ac6a11042023a050c1f70f361cd40508a1c812b2e3c50c87370f36283c04a8735077e287440b8a2103ee02865618cbb13e5025636d8b8f141a0254050904d1441028640b9000812b283439b879b009627cc0008a21102e3c041638fb7058a09cc288400f937a015450f80590b46163c02d9191142a012c50b800f14423f2c40b81f50df244bc50692e114321f5431c8ab4801f163c50a85a3142211544de8055143e016402d9191141e012c7e08a1703ee49149068991132e263c4cd8091012a2e3c5e0890f12ca301c4288ded167a022450c80a113e60d9c0008ac1141a1b6c05a800f0cce062478d84f8801f157421f843708f60884114800f005902d638683e68143015450f8a0f03ee46442d18a1100b2276402581af17fa28740509027057a3fb406484371a8502860d780a11ae2199c20a855d087e122424592f9253202b41a9874f0191028636d8e7b1abe021c73b405b80aa287c4298055143e284440d8a1b00963f0450a89bd142e4cec6ea8b3d1942178c04987a5104a17246e78a2113721e4440d8a1b08aa07dc4ec8991132e25946f6805b0f6e2864044c63917aa0994816405b80aa287c4c8845503ee265c4b28ded17822e3c41289bd0096285c4f98f1f000228341dc8283101e28743898f2f17fe3c843c5883f1a9e175442d405980aa287c0ec805b1432022439486f10da632c40c08a110142286c05a879d142a11542d389bd002620846358997131e243c603848d00b2148c2f1829b23dd02d602d8a1901121ca437886d310421ee4404861923dd02863cd91148113016c50c81d90096285c02a8a1f143a168c50880890db61be473d8a2101fa07dc3d28991132e263c5c7897d109a243c4b28c070baa169c2c789bd1b6628547e080131baa028440d8a0f059a319c79a840e8143015450f8dd51422004c0ec8a1b08aa2cf46508ee5091a024c20a879503122d246d88e110e9a3c82044c05b1432168c5088055143e07642d3858f137a36cc50a87a9132e2134487808914361b1422a8661082a3b92044ca11143a0764025879b10361cdc0748a0f0da630140c081890d26199c21f912a80b7168c02a805b03b2022432286c70142286c05a86db1f9502d602a8a1f03b2373c55787a71322255463f89f30153205c89740a180961e6c39b898d030207ca044c05b143a015450f864503b2012c50b8a2103ee1b743d28991132e263c426890f180e169c2d1858f137a36cc5088a151f82004c62d808914361e6c40d8737141e2e144c6408f8f36146a044c96508aa2cf4650822f1bda254202dc58f0b46016c2d389bc80f7015490c405b942228543a38055143e012c50b8c6b132e263c410890f12ca301c6ea80590bc6179466f8a1b0c721154132921680b320840258fc1142a4d9c2b9879b10363edc39a8cdf0896051492a8d7a80ab069c03d805b02f6016450d808900aa1f5c2a785a510661f14047821322ae0b843c9408f80aa016450d805b0fae153c4198faf142205ec2d28a1909060284044881d13e625fc50b8593142a3f0412b405b81fe27cc02c817b0152016c7778a11016a28545118a21143615bc047826b143a32a450b40ff82f603fc2b78a1c81ff01640bd805b1dde284405a8a151446286c6548a1722b609c205ac05902f6022468240a98fae01ea02cc0b50152284c02c8f5e815302d405480a100aa03fc35189730b520c5c1f583e1103e27cc3f0935281ff154405a80a9143a02844ec8089142205744f987b51ebe044450c80ff0376105466841bb814227640ca86dd00b6288c637836f06da02244de80131c56254c4ad895d16c224444598e3303d648443a68afa822302d4088815d816a015440e40b581520284044807b00b2284c2d280b502ba03fc34b9091064e0616918894e82bb02d4508807b00b2284c02d8a2303ee283c50e80a113b2057434b8a190dba06ec4f9818519a2455c39691b6830b02244de8a15014227640098a0f051a12a43348055142e3f044678e1d03be24c44d9871d115e0c020aec0890142015403d8059142616943e3832722ae0b8458940b580f601645098089014201543518973064e13fc3c940a9a0ce288402c8c751425028605086a5011226f402a807b00b607dc02c8a231426169463a8b8b1e9a3a1450e8a0f05f227cc0548a19158626ac42888d5016a27fc05086a500aa01ec02c8a131716169474289f300b6288c04489bd141e3d3417c8c75143a07dc0548a19158626ac42888d513422d8450a89af174e2ae403d80a10d4a015402c8a131716283c2d28e8513e60d9c04489bd18ea28740fb80a914322b0c4d388c922a639ac02d8a231e9a0be44d5885111aa02d44ab86dd02ba19540c1c4152779057603d80a10d4a015402c8a131716)))) (q (q (ReplayFast.packedGroup 6 0x7b22dec82519f916de2778ac68b6b169c8eb40e5845203920eec23b03b916ce37e8ee08b5f1e7c8e745a98096288a122cedf0489124620684908aeb10c420245218b8a285a269c5cd142d0d063e987f486470d0494f41b5805a369459292950369015602a832282bb01540ae44c780aa4b6a174c05505d10d3e02a834e895701544c0446380aa131a226c05525590f0e02a8d78878301548b8432f80aa0cba1dec05510750cd602a8a4886570154195432d80aa0cb2194c05515450b1e02a8a78856301542db429b80aa1e82139c0550d89091602a8a96844b015435e420980aa1b1a0e9c0550d850456104831f003502fe0d0932080b3115c02c8f2080fb01545518a37152237844f7405984ca1c92025c07d141e23bc51085ad183a1ca402c83c3141a2084696807d00962e3c340904d13e60ca48be800f264a48c410d8dbf0059016602c80bf0e6a286a05fc0590e52208403e8811143601960258cdf028a0b145e682731fa21afc2088b9e80b3015450f8729104232ac50a872900ca208403e839f017e2c2473880590096285c0e981150b46466208ac055015a012c50b85470a76208431b862d187204e48d982c5022a29c48e1832f0db628640fb87a7132208944aa904905ed074e29d88210b6218dc316815f058a03166ab91c280b332ac0258a1703a6015402c80a703ee286450f8a0f16823f045068a11142a18e43d58f5908aa2ad44cd80c5241a2d7c09282b910a217947c1888283a701540258a1700b24b6c51085d1264a284a02cc059015b01548c98a1e80b301540e981f7142a286450f8a0f168228344de8a1100b218e47ac8455132e263c0628ab5241a04940568b5f121e259425185e50572022462d8e1083a701540fb878d0a8e29e453d8a2b147e464c3d583571322235c2df8334818b263c5088c071892285205fc05500fa1ca44108cab00ca00e43028533174220243c8862d0c66074c05f81650b6e4464014856722723c944b540bf8e52208430288090f2201f45d0815f017e03146d58d571b521664269929e83a700e42d880a302ca40ec88c865b253e134c231852080fb208439487b900fa0ef440290fd03a614cc3168773089908964c892e11b8e28620e9c055044a01f440d90fd0a661ca441087b9100a019436181d30eed089603e90fd0a661ca441087b9100a0aa46c281d38ee6355a03ec05500ca20847ad87290562206c6559073078634b42f18d690c0a181c15084ab07f201f436c86d11b5208941c38fd302264b840e98245065a16f48e2800f0ac509162c591a72389074e02a82f903ee012c3f485670cee074c196858b08fa104c94f809117121eac4c8898f1272301c2ba880a83a7208418f85bd014611f43aa407d90421ca469690731ad212ac17c82a107f218142f183c300ca3d6c0fb881b1956012c3f48fd9048a355c37a86cd070e3f4c26c8acb25c2159c00681d30cee16f403e424585f20a8430385e303ee1fa496792670a760b1c970855f0cee01f62d687ab1322263c49c8c07125d0196394804b0de216a4368882100ca24a403e90731a5a145c30392cf1fb20b1c4c2407d8e52208403287b90de2201414d406590421ca437886d10b52012c8f785331fb201945ba803d0782498a032c05510421ca437885a923de14cc368804b0a72136465582cd00ca0f0c4078e710bc61864122851b0d5a287c3f4867700962abc3d5898f180e284450a8c4900f909163788663048a3bb2032c79b21f21a5403245ad80aa287a2d4c6f1256d169620a907a8b331b4c07286d08b270b1469443c3904220041e14573904218ca0fbc1f7144115be18589d48ab716ac74d433780aa20ec19b45599fda346c23286171675151696486172425055656c81548a3f1b2c88045138a3e144c317451b9566157a288cadd1ed9142e80c876689ff354c016431d863a158a084c19518be21f416b81090dbd13a62b385f5087e197c47244618c761182270c7890c963042254c63d04723c5a246c23b13222f044c78e3f10b61bbc31c818f1c42230a0b4c64902d1122615a800688f720647f8879b17a23b8a20bc2631801100e1b982bd05ea0bc418981b483531be40d488e5087e38921f3c2ff0f4e266c42889911782007c1b28e3f00da13e43c682b3056a30442128419020e20fc1ed889b051a066a1ebc2ff0f4e265c4878991178225544e6842519d64a1c608806710ae25021dfc41518210ece6e5806d0c9a2d621d5cfd51c61065e329819712810e767d6855b09ce107c42d8007056a38fa1c4d019087e199c17685668687163c8d74327851a38ac0ca8cb519c10c9601485a7010615a443f844286470bd417881af269103de92080f686434904975431d90fe01e218bc29f0db61de430f877a860300ac01485a7235d0bee41c8d5924550b861548402859b14ec355877681cb089c11080e5007a1324269850a81bb20c45b8929b07ea058406e42c7907214cc29c803d164613841dd82a11add0b0e154831307e9025e01580970abe13bc36b429197324baa141c2ed0ac509c60b185a70ae2322c5918f8707120072135cf5710ce3ab212bcad51f0108ce31c871f13a1084e1548e7883e71d5c3a9823b09ca2b520f8c8bd052107a6320800683a3263c603899712fa3a048258cf91bc506fe6968cfd15b506ee53f804b152501be2ad8dcb00dd) (q (ReplayFast.packedGroup 6 0x44263816f114a28820b7c5ad028628740088a191e3e27cc26382f90fae058c41283f7077207241ae8a0c828716b478f82f90022131c10982e8818f133c29040118b5a28644f98f1f05d2131c00880c7143a1a8450d863900c2058c0a18a2302aa07dc2d6883902c605bc2f187710c663b3c2cd8533245e493c9708c9682df0f942d6415590722dc41c68379177614e490e91c320260bea0a1cf1f098e058c1dd82c521fa14cc2b940c783f228642d6835302a900461a985ad143200441268a1c802328640a18a1b0c72034c50885ad1e3e131c1e682e905f21d1c154816f1db2031c5b8838b0a4613cc69f906b0e2600445f78455142a383c5098425091e242c484895516622cbc695866e82df0ba426382a90b5a27cc78f8a2100c2058c41c816f249e06b450641438b5a3c7c263816301a616b417484c705f2050c14e81cd040e4554006834503be0c421a2c037007609ec1a2868f0f3e11da0efc4c705d20a7401b803b07ba09f20a1c3530b5a286426381df106220e40fb8a21028628720efc1df0022034c50885ad143227cc78f82e9098e0e6c27282a902de493c01e8a0d028a18cc76785230a72284c5b884251442123c000890a873716b450e8353143209363d28991171e07e4123c1f71a2628820efc2e9098e0be46bf83eb0eba09fc15483ed03bd07e67ad84c683bf131c50c83530b5a28740e48379141a4b845b88f1f05f2091c50a81f90b4e284c91781df0c6611ec29184ed09ea288c2908cbd088d077e0698a110b5a27cc2f182c514461f4c7738c972436077c0338e6b1d8907e606881f90c61091e7a7820b8b3618c20e4c5ad02ab07dc51081438dba3ae207fc60d0a41037626a86d081a716b478f82e9002e16b426382f902c616c42aa80ff01a6055429a80dd0286288c412831107ee0a8c08c91790735050e2d680ff0a5e15540aa82e9002e131c2d88c2b02c60be43f481c902860b9c04e8a1b007a0a7412641438fd207242d6855505d2131c17c815501fe14d406e85b1002e058c0698c2b142a091c0a18dd70d6615d410581a300a1050e00b85b11856058c8198143240a0244353868f0e2616fc2e3424785d2005c2d882f9098e058c50a85ad01fe14d4615809101a6112c24c8247005a020c6348a1283930ba426382f90b5a15540aa80ff0a6a037429780170b6230ac0b181c9007a02741df846908fe075a1dfc2e9002e131c2d88c2b0b5a03fc29782f902c615540aa853501ba072401e809d01a6017c1df86a7039612dc40a8415085e284c9178c10877f0ba400b84c70b6230ac2d680ff0a5e0be40b1855502aa14d406e81c9007a0274069805f03ae375c21e8405142648bc1df41c9802e00dc0e681c92066375c2c0886881ff3c7c2aa815505d2005c26385b11856058c17c84b3144603fc25c8037053a07340e4903307f6286c43488310a9e160623285748973005c2d88c2b02c64a440a18f4f206511a62d88163002e0b9c0e58467102a40ca07fc5b1002e058c615846914360b9c07f903289673c7c26383bb058a440a234c5b1002e058c069824d054611a42a786b30c4212e410584bb005a068c206807488d320c431b424d841a0fec35988310a9d05562d882f905d2005c263816301a630ac0a0903305ce286c234824d167212e4259929114461acc2ff8f4f0a9e2f3414e883123ee0552126c2e9098e0be429a852f007a43f414e8a23179a055610682050d6609342a7883102a911a617480170b620be426381631856050481982e714361194234858110d200f45e690fd053a4744511820d034612642a788310c69155678f82e9098e139461491dd0f2e1552063c82f05523fbc3848bbb16e2031a365c0ed0b95085e934923101f2085c8d746c78c32171a15bc2b721051b1623984128a3b12e428e902e8d87056c58b4519907214cc28c877326fd0b8641c82e08d7b14cc2fc86328d7703cc2fe85c68d6b0cb41fb46b18a763292352c6ad10720aa40ad8bdd25691a8e591853923fd1a762f185c68d2f0bc417a81af065d04561548115118d1a4e21b86608d1b186494f46818a1e49a2306c60d0c1200f2332c52125ba172a2d5c5ab176d198e2a6885e865329ec194808d14d919560c08fd080cb1cdc3cd881723a601947db449b8b1e126a326c6610cce1acc4a344e59e3e324417443bb85d220941dd829d06230be47588f1e849f2ab42d6419f8ea613943ab40c9a3ba11ac00b853b110e0a94064824f033e1dec03c80cf162d0a5618882948c4f0acc6ed459188e6189a199c5910665028634d80a08b33422c2cc464b8f223f9a324cce723c9188e3cf91c68b7317fc68440098b720022005c5b9001503ee2dc80fa89b316e426c45cb8b96285a2e3c5c7142d187e9868a168c334aec50b46179db6285a268c4d1142d170e2e18a1681cf039c50b40ed81da285a079c0f3142d18363068a168bfb17f450b45f98bf2285a2fbc5f7142d135626a8a168c13182450b44d789ae285a267c4cf142d184e3e88c9a87d70fac3e745598f061cf20dacfed03690cce1998558811f1ae404740bd8fa202f217ec2fd11a9181e17f89cc8c0b37c419445f5a65216b22e6d0350b5902ae2d180aa8b931ab475f44b5861a30ba030c2ff00c112c625a84b08b8b1f4466045bf8fa237ea163d243058d09c618a82708a631a7c29841ed857a) (ReplayFast.packedGroup 6 0x151c7ed85e71ad61c4c133828f190a245c3098a050da105363e882e51f2e03ec5d7814d147d011e04a80110f52263c6038b61132224dc5e0839b0fae3b5c3f18a230276433c07e8551008e28742b186290236035450a87d10a8e3f6c2f38d6b051e137449d85e0808f03f4008805f1dba2bd497383ff02760e7c4f98a1d06960abc16c82db047228543e885471fb6179c7cf8c971ad60a3c50c863d10822b5402384dc8737025400887a9131e2d841cd8d4d0df20e4451181471b3a12542f187130b8e1b4c089824307250e6e04a80110f52263c5b0839b0722288c0a38d9d0bc6171c2908edd27e10e6e04a80110f52263c5b087e31dae0efc51181471b3a178c2e3839b0a410efe36580ed1e4a47542e3439195d60f745858e2d1e3a172a04ad3250129024e0498612871f2a841d28a32829b0f4c0a683d485cb271c7cb89d4829b052c0a641658f5a263c603861514be29f422885e51a8d03ee5508f9714ed025605480fb07220e3c05580fb077e316472586ff012a0e441bf85ad07d2101473e91cd05ca0592202d0cf0f5a263c5b0813b14450efe725837f099e19941df43ef8f3e36421dfc567077e39021f5c1ef143107f626c86d881f73b5c04380fb0b46158a0f7cb5d0cad03ee8208d4d0fca44bc9928ed7010e39f401380290b5a0fa41f585630ace44e4314861b1e4a103408d852101f632ec0f7829a81f71eb44c78b6101f600dc1158c730e262bea0f7c2bd0a164a6425581ef03fa147c34741df89a2077a1f6c29100590fae0068fed1dae021c17a82f103420cba0b2c58f0abe0a447928d910da21e7c3a28b1102ca144a0d4c0e90e6e183a04ac6f909d206a41bf8e4b239a025414843e9a64a02b219ac24f155e0cd21f2c1630b4e15c21f1c13120b505360a68fde87bb0efc76e85cb0b8e13bc8ea43bf8ac6159c30d84ef0a410eee016856302321f921d8c42f0ffd0e6e76b8d4d27e50e5e26a8520871b14cc6d58b190cb6145c319438b801a36ac58c802909b1081e0b083e30979081610282070d72006a1bccfed231649a21aec7690cca0bda1a2c4cf0dad0c460d7852d0f6d04fe2e58521027e335a180c59915890bee07682e91b561862174c4d70da10b86267925685ab037426791350b96148409f875a85a71354927421d8b363ee40fc41a38346072c10341298b363d3c094879f04390b2e984803d0bfa1482162c0330be50a8e7dc908b0da2135426b84cf249e00f48bc8d4a851f1c743e640dd8e720372126c24d0da109463688925049b133c01641f99e9e1ff20e4c64f0952195a0b7c71d051d01d60768af5023601d40aac4d70b95034e11a8d37052a317421188bf0c7a396c32b407b81ce171a030c2a304a24f8a008c07b143a16a42d680d314420ba4008807b143a131c15489f31e3e0be403088391cf20b841cf9179141a00044d88d870e261bc449440d38fd20ba403d8a1d098e0aa42d689f31e3e0be4030816302aa39e203dc5ad1e3e131c0b1801113e60be403d8a2307761c0c51087a5058a20944c88997000225f450683b907ee0fec696827f02de1c4c9ee407b81a616b40088f1f13e60ba40fc81f7144207246c387f50e261c542f18a1b0d3601ec4c88001141a093450a85e7221a358401680ed0b8d09563078520849b1a6c2cd85af0f3e37740e5821c839330642d640d38022131c38185ad144207dc1cf801113e63c7c26383cd05d20be40b180d30f4a26444c78b8f00022d846038a0d03920fdc98883f3104a0a7451187f1250a1c6c600811d025a00f412385d11f3e284c50a85a70359091e26a81df8bf214820e4c5ad144207dc0088f1f098e0d4c8bc87db0db6072450985d122e6133c1f48a228393169c0a140d38b5a034c3d241ada35e020c73e414386ea0ddc8d740d3826216b478f84c702c628840fb839f13e60f3417c8991171e00047978a0d01a6288c1d89173104a23842eb83f715aa136c8bc40d383ee28844f98991171e3cbc4c78b61000204c417481d9098e0f340698f55052a0ebc46f88bc81a71fbc3f48a2113e626440008a0d132e25f409885e30b5a3c7c2638163073e034c5088011079a0be43a987570db61494600825504c6050c1f991790602284c2e880c68287148c51089f313220004506898f16c2265c4b285ad1e3e131c0b180d314220044174816f0286286c3398455142a166c31741438d36050a0b7c3ef0c65050e6928143007a1ce42cc86d106961e441cb41439a9604a457d86ba8253166c343401181a628442d689f31e3e131c17c8a190022050c50e816f1446058c0d6839f07ee0fcc418827f03ee288436e81c90f4a04a44cb87ef21d904a651086dd03ee16b43d286751322263c4cc852712aa2e3c5b08247250a0b5416982cb06de3fd4328885b025204b43c488651d5106b62d68f1f098e058c0a18a1d02de288c00882e905f206b441893e304fe0a743f386db0cea148c33e8633007a178c2fc87d1243506b62d6816f144607dc90d85ad1832178c2d68143143a286451086dd02de375c51180111e3e27cc26381ad023a17c40958a151ee6166c3cf8cd5141a4b242c4886908ea493c69241ad8b5a050c50e816f144607dc4f980d31422286451081c905d2076426383cd1a8a06b20e4c5ad193e25e20d6c7f30e3a2ebc43388bd15721b7414a87590a4e2b541b78eb882df))) (q (ReplayFast.packedGroup 6 0x11c509417d8bfa00f205cc7a5131e301c4c889550e361fbc147886702fa284a049c5cf0172024c721417d94322854508922f084a3b9c6e58ea50dbe0f72031ca1d008e018c0be8c19195a1fcc3e883a1141905f637c87130e2a1b44369927d1c4a19840c4824102fa353417f833d073628c413987a5035e26447378bc118a50e6e6b28ca305c606ca19ec33d1aca286a17fc6f90e261b4c368927d1c4a09046a683530cc205f438a87a5131e266c5b0885123b20bfc0db87f50bc60e6c7cb8a751946278a1cdc6f905d209341a3c6170b8d0bfe37c83a117d63e5c0d9869b14e9018e03182ff0f4a265c4c7896516c232b43f987f9145e1e0c3e885e3020a0e6c74142ff943a018c1a382ff0f4a263c5b08cad0fe61fe43e88a0d0bc60e6e1b285c7099e135c07280ed0c322bac5738ac92202422a17fc7d70f4a26444cb898f133625544be8b6110a232b43f987d10fbe28341c08a511e0a3f341cd80fd1dee2b2417f8beb13f10e6e7858fdf0dc20e46704875687031f7c3c28783084a48846264347808e29941a38c19008e4ee43f987f90fa2178c1c84347808e293c53087a5132e263c4b28b6125d24ee43fc8fdb14ce178c082c06f233a0eea037c73b0e7200f407984d3099e1b248bb4063943a011c509834714321e944c78b6100de263c5b0839b0b8a0d9426b84cf0fae04140318a10820b02b412780111c963fb49ff4063931e2d840db8f8f133621444cb890f132225542b5871b0e2a0f6408289031202018a082c74d0e96444c2308c4c80c721544c78b610b8a266c4288997121e2644493895500c6041436f838080c710943a6874b051a123c6268e8d002a018c73543ff8dbe0f5e2948fdf0eb101be38d871d10d6241442c828f10f2219c2b587150fae0ffc1eb830906160bfc00a8a110b9a28343d287d31322265c7a58927121e15042458ed500dd0f5e2b583d687ff1c541ff80111436101615e8d6487ff1c6c38e8867051e15ac3eb83d794221e9c4cd88511322255449d842507fe15042e78dcb15aa1b7c7bf8e52868f011c50e834714250e0649d889d133621444cb897d132225541eb8c4d1ca6177c31e8f7f0a4e33840cc4347808e0d1c1c08a18876328343e989ba87031e944c78b611322235c4aa8a11142a28343e98380868f28643d2898f16c226444aa8713068e28442e2811d0fae1094202853f13761e0c3ef904507623132202c7d7233a0eec12685f901fa0e0c076803d07ae089c60f89fc868f1e944cd8851131e2d844c889550e3a1c6c1478a11068e0be4008922f06fe0af4178805f1dcd0d1e49d88670fae101429f8ef71f2e3b9c1eb86df0bbe27cc02f8e5309b60d1a202c4251276219c1ff85410b9e372c7ef8ad517c61b7c1e98a0703910ffe2128f4b0f0a1f7c6e585de87bb39ac626424d959209321dfc5f70777148426784d715d600b436380ed15e90ec66e5823b12810e8637c82470fca0b2c2678aea873717141c9c5f707230d942e384cf01da2bac76b4381884a2ebc4d7853f1376372c60880351572219c36f88bb1ca63134755878b1de239aa1b2c5f70a410d562948d0083531cdc36980e90f3606a47b3869b0ca90d3e28a91e2864f012c50e43258566122218ec3a11d390bee28a84d8852f063c81e428586ca1b7a130c05f10f9089626b83b08007000c2038dc482cb098c1a7414d831e15320a3cb0d2591046626785cb012f0bec0799164812b1a840e5868e810703ec7cb87d116ca29d2023c5ad008e3f2c36d904100ca2b2437c81191436286462b8d3280f31f5450640478b5a01e402385a7012a004404b814725c2469c02f80831dae0d4c75941478b561c648bb4097812a27ca03ccc590b5a011c2d3809500f23c5470780831dae2b2404b8cf70726090c09d91970dae305c26c853d0bee18bc9fb85c682773c9436b40f78bee059203cca23008e169c09d80f7012a353467b86f9232e169c00891a7077601e410f86d30e2615ea09dca23012a00443d3898f16c2011c2d3814d219e051c6ce85e3027605967938520829b0c9404bced715d6169c18e8229012d03de2af8583087e19648bb4047808e168c07b882d0a7630e431b811704c103de2d680470b4602540a68e7d00be03dc11289b302ca288a112c84b248905969708011092a05942f18ccb1cde39347598355141905365118095248a263c0a68b61008e168c142856301ef3b7411281190702428c07b42259dae2bd401380f6829b2d8402385a3012a157c2b1842f1dba172c2e384d50bc617f401e814d144605960a38d9c829b0e445738e16808f31642d6839b008e39f42c7855f029a353437c8e93087e046401682430dae305c26c414d8abe017c00d8095065600449228991132e263c4aa8bc112fa21345b0814d06a6046483c90a30886455467b92c1044a223c4f9908d05bd053604a855f00360cac0088ed70fca1b6c7ee800d081a06e461e87910f3e089444789f3029a29345498a5f15420c9c4f8414d8fa20a5c12e85e3141a161c7fe9140808f0e6c0238d4d14460d4c37c809500221ea44c78b611322235c0a687d125c2433c24a8f970e263b34515414d80221ea44cd8851131e301c5b08991126e0532023c0950736011c51180110f52266c428898f180e2d844c88937050a05361a98aeb15da136c0a68a1d02ca285426d83310fa2) (q (ReplayFast.packedGroup 6 0x26bc00140218b5a283c0108309005e286450e8063008e288c00880ad049e284c03382e71592286c0f987150c721f442a08beb092a28344d989b5136e255c4b188f312fa21445e982b903b500860108a0e804717dc2c2402194460084031802f143a06dc3d3898f16c2433c6ce85e3036e2d9455f8a1a8043288c017839300c62874240806d1432011c3d3898f16c21f444c88955135e18542e28867123a21ac453899712ca25f49d58a1b142618e45e985410046008449c406d9432018c017806d080a11b450e80470f4e263c5b083930fa226bc30a85c510ce24744cb884d12fa26442b5848101961c4c3f889f305fe284a065cfcf037a06043698b6d0db603f41eb85cf06fd024e0a79076809f0f6483a83d48047219c0278023070100be511802f0b59019e0569405049d00be0178067107900860b9802106a9019e50c8a0f005e019c8c687a5131e2d840238ebd0f4a26444c781b707621efc2f385ef275614fc5198a9509461c8431c8ab91272245c15c8e4f1082107c43684df1a65019e0178a1518320ec433481b700c6120402380670bce3e5c7799285071e28a438d828f122e024a033c047076206dc50e871b0e3a219c06582c9098e1e9c4c88bc1142614fc03383b30dbd032e1d88063143a0a3c44e871d0e361c4c24082410f4a26444cb895512fa03c406580fd0212131a065c867123a1b7c1eb842709c6032c32b41099592093401588e481e3287412083b100c612043d2899b10a2265c4be899112aa1c7438d8867123a0a3c44e90cf1dee40fc1eb842709c607bc065c64f0c7a0662037c19f0721013e55c886715aa1b7c21390c6805f16b419880470fae00bc51e8a47148628fc3d28991132e263c4aa8bc112ca2d84603804f1fb601bc1458a45098e27dc31c91b1169a4d8406580f10fbe2502065c53f0fe635ac20b404f808e28f452387a5131e301c5b0853f0662393438d871d00de1f441ef8f96805f1f5c50e8197048209140178a731402131c3d48991132e263c5e0897d12ca2d847ed8fcd00de2a2c027878301e24d8478584eb0dde0d8c11d8b7a809f1ea44cb89651e42263c5b08fcd12fa26445e0853f257226bc55c886b064a325c71f86411e1621044bb84eb091900be1228241032e287403184810f4a26444cb898f133625545e0897d12ca2d8414289fd098e032c3c187870fa238fc0378a750cda2d340178033094a141427e86df0ff234043ab88a3079e4472017cb4d12ca19b44288109005e0ea43fc812b025e049402783d903160a3436f88a312020714002845a82132d3408487c3045e17cc4a186de819725543f887f3135e155c1d482ff14ea202c5a6871f205a06540658b5485ff25545e086070cd201bc30a8ab9108e21ac483845f05fe1e2c71f8f5285ff150449c8325083e16ec436428596c22f044aa806309023f6c03782850f0e1f7c26387d713e6181c71f8940850b2d847e6853f257226bc01a886710d622a448e82ff0042372c294841f0ea23404323893902e60c945e98a0282e705cc0e24245832e306457d828a82131e9c4c88bc112aa219c084902d20fe0a147c24197943a0cc403184810e2a1c6c38e83510482065c5398a8b0a7e131c03787a90fa2179c4c8898f011a24dc5b085c51f2e000e423800308b9065e38d871509021f5c3d28991131e266c4aa8bc116c221441ce87830fa21fac3f6806f14ea39bc1228ef70c0e02343ef819710be107c46e439d8e3a1c6c38a839d14ea39bc122853f0f4a26ec033899110ce1b7c5e083b2873b1c7438d87150662120403785c5051e245c50a80938b8a1e947cb85e71322263c49b8c0701250dfe4f08f951d3d0d4650c8a1d04820a2c031848117d62b2460c80fd06fe0af438e871b0b8a219c1a882f906160bc404089bc86a31e9c4cb897d0b9e0e02145c37f057a2fac76b870101da0eec70b8d5d0bf200f20ccc67519c20a2c0cc4275883e2aea036c46d0b2e2afc59f86a70c063d3c343921301ea2b9c02b82751eda0d42033c7a5132225545e08607131e2d84493853f0e3a1c6c2ab89bb051e21ac433839d00da019c20e439b947e395c5224381923a0ffa031c0630b59041638982e880df041403785fd0bf24674126803d070603b41138e170db2135c573433d9fda35920f9c365099e239205cc6391c19018e5118a0f00c6433c1c080b90df2018c50e83a1067a1f441d383a9008e284c50887a5131e2d843f885eb10c22ae4433889917d61e944cd8851132e25f42e7801113e60f9c42d8fdf03e60d8c1cd433d8df21c4c38a86d3067a35321c0c0b900c628743d28991131e24dc5b08c07219e011c1d383a507520e841c08afa87370f6c45684f887030e8437c839f0e261c5438d828f1b6e1b442cc919d122e49f45d18e250cc235340d98aeb0d36136c04d8a75007e184a05cc063143a0e6c86780b904821e944c88997131e25544be896516c215ac1d383a90fae2864508842507ba17dc1c081050fe2286c438863916ad0e6e03190cf008e287403183a901721c4c38a828f1426286450887a513222f044aa8a1b0f3e467465d83bf13e6173c1f3860715a902e61d383a9008e1e9405c8241131e265c4be8047073501be39d873902fa01ba1cdc39b14210f763e885410b9e1fc46e585eb1a290e6e50c8a15245e10946058dcb10ce0bfe36f8f0a8483) (ReplayFast.packedGroup 6 0x168c443803115820d4451f40318cd21b9c431884512ea22441f881990fe24a146ce8a15190a00c43918547007e140c04141b9836e27cc080819913222e3c4bc85d7131e00040dc8a1c85ff0d4453b41b983322d8403286a1055220e419f87db0baa0d4c1818ad505fe1e7c2dc858f0372178c2f585ed0b122ae461686f28373066415486a119861fd4389839f220e32fc39581b9039a045217fc8390cd20d445158727124a0bfa1a8c199180e2d842a385e71fb62ea46b5928518890cfe35086db0e4e441a080c10114310cf600f8191050e380c16f83db056a053c8a2807082030404511433583321e9c4c88955171e3ccc4bc85d710be2f040ca8fa1064a08de3ec82d6820327cc0328101036e066433485510f4e26444c78b8f00022b043ed8353000a276c4ee89eb0e4e19a441c82db13be099c4f1879f0b1e16e41c581e325921624316847300a214e4221856883c720e47c48f4e800b06642eb87a7132225542ea8b8f12f2217c47d8863118222a4560898f16c2265c4268bc1000904064f980650aa2078c0db81990dce1ba433487a71322263c4258bc1126e00045b085d715aa216c446833506ce08dc2e283a7157217ac661850313b206640ca8c7105ae04043c685c0866b1ba437387a71322175c42f88fb10c62304454898f16c2265c4268bc112aa00144ee41e393e619a40328551079a06dc4ec81c78dd21e9c4c885d70dce218c460885f11f622a44c78b61132e21345e08955000b065412c829303c6071c00286270c7a36c41ca43058216043416f40c98b4614ec3508017019212ec21c93348607011436191da85ff4b643bf802d0a66062e0b0818a85a3004c16841eb83321b743d38991171e1f6c086898f16c2185471c85d503d60dc442d89af0b8a219a0f5c7a7132e21344be899112aa08e414486570eb207ac2438cb685cf043432882bb047224fa16dc69f0b46162c97b8019162e14c44398d0a85a32664445898f16c22b5442f889510f6090403942678332301c5b085471f2e3f6c6b58f5104ce311214bc53b0d3e1dda037c1991b9901962d680651425010e43e84c1008617b42e04033833200cc7aa806e8467066411942418332336a032c011143227cc0db87a913222f045c78fb104821e2c0324241833209043d440658c7a18ec2ec80648517066439093f8850b03f42eb8d5700cf17dc033401583321e944cb8965131e2d8483e871f13222e3c4bc890f08aa01a42a4854b17aa1e3414289d110ce248c708824d10aa0c1400a4285833217c490d812d19fd093e0cc893320fa2e3c4bc8fc3000224dc2f385d71f2e216c4e88dc5107e101c86e40258a92152c012424d86de3ad2012c02510b623fc41f8429052d01a60cc87a5132e25944c78b6120fa1c7c4c88b8f12f2301c5e08c97126635ac15a8e4f13a215dc0448883032a0c0c034424b81da355c04b42458bee165c29d8d0d0c5e171c41c903a848326442ab82408487165c29d8d0d0c6e35a47a7424183321e944c88b8f12f225542ed915d10b6388464b82b51cfe0b4481e41539072367c15491db0db6355c389916502a6182a094c79f0e4e1a845cd8cbf025107de0cc87a9131e301c5b08d6b034d07d62fb858883e7148426b86c683d3135c36241db8bee2afa0c5c3770315049e41c87270d3e14ec68592c5024e0a8401681610ee61af40be41b7800628820cfd1ed1449066600181f6832f493c01e815b07ed062e92783f882ff2204912817f08e1059621b861682bb0c142b6412b8c1a044a092c79f0f263fb432584d708e6082436284a70a89045e6ea8c0082270e5c2e380f30079042626b8591082503c629085c720d24af206dc79f25821e4c2398544811b098c19f406d94ee179c534806d2296023406d82670a0e04b462240039eb6000a06fc5411ab5011e3cf85b90b1e332c12540038006011c37c8fca8107037c2e04079916e07a449c4065959e138416d40478b5a01940418003098e205c8b987e9008e1eac4c8899712ca03c4970807902261e748ca8cab0a221c4c08489390a821a2453288b914cd044e3d58677132224e4084d391143103c640b81f480cb019400140cb8c961e4a054c79b0e6e03a408f86d303023f448888411067a3d9a041c0a90005018e393806280cf025c2e340638f3e445202dc3e300b6099c0b2400398b2000a017c633004340ec2e340038b5a00bc001802100c6433c033808301963fcc5118011036e27cc5b290c88197020c01780630042000c37c8597008e1acc67987e51cd2198467b91cd0862389c08b815d002e1aa2041c0630042000c0178067219e0d6c3598335144628740db8b651435019e37c85971da61a64236879f0cf21ce47348687004610ec26c8768805f008403186f900ce2fac0178b110a22020c1d08d4d15d60e0c21d8479001245ea041c6f90d663caa036cb6314ed000e010806300060044056891b0669000e2d68a2316de000c0db90cf00421be403184951b3a1c4c2f186d10da601b404186991cd2358445a8fd500761362036c6f90da61b443f284cf048600b408985c68007000c511402f8df21b4c017864c8007019c01083a10fa2000c1cd8a46800700841d0833100c612040238a13143a000c50a406780421be40318987005f10ec1ac40038a821f443d485e7191226444c7808d126e2d8495c89bb0fea))))) (q (q (q (ReplayFast.packedGroup 6 0x1162c785f71d9e3fec07840258b46476c97b9164800b288c01081b713e6001400ac0031bad00160cc80210f4e26445c78979133621444c78b61132e25940008065000a286c00a802513b62774142836700de08ca012c58f178225540ca8823141d00560cc8fc30c721c7c1458747171e25e42a880f7032a01142d390390466005451f82fd138d005631c8015004a01a207bc199171e25e44f189dd1376025e4e8886703e2124a022c955032a47a45aa400583321e9c4c88b8f12f225542a88839008a001431c8fc3012e01f40e980710db6355c5968d3b01fa24fc0c782cf23fa217a04bc58f21f501c641c91650eee1de42998872800b01142c78839079a1d1c2a889e90486001407b404583321d1c3d38991131e301c5b0899712ca213400080710c721c7c04b89db13c60404022801513bd025e0cc87a71322265c426898f16c22554038863912ca1c7c41c800118fe1b6c0a48a2b02de074c5288335012d05be4aa819503062d520a4c99112aa06545aa841518fe1b6c41c8747131e301c5b0899712ca000408093bd03a6052404bc6bb012e45942e387790bf221ca0a4c639022f00545134101833218e42a38939056a093a038c199079a1d1c5c78979000225542a889e9146206547998259000a1aec022916514ae3e8481c82a315aa217c36d88bf10f60c9484582e9052621f401f8db100e100160e3800481eb1e9c4c78b61017a175c42d404590721aec7fd80450bf235a401e40db822e3e5a03ec839048501860cc878d057235ac72788471572352448c88410986102a010ca19033200844f98061036e264c40d8a0e80c30c9c010c0211445010e0cc9064804328640018199008601840ec81b700421d1c4f980650aa2264c36e87a71322265c4c78955171e25f45b08f2f0fb60b9c1b784af2422136c2738b510eb2195c389871d0e360a540c48989117a135c26a88671d52047401f93690855018600181b700ca010c010874713e6154403084d703be14842e585fd237e00f436886d9248e089c85040618332000c3d38991171e3cbc3a3825d00fa28bc35d8ae7237e00c436d8ac10fb6290c25784db00c101f60cc80030f4e26445c78f2f12aa1d1c12e86dd060a1f6c25784db09c63ccc6f189db0e2606e4573806193121c4426a924f2751010e50c819900860764010874701ea06dc2ea89f30f4e26445c78f2f0bae00044c78c0716c2265c4be861513261b740808ad5117e0a543a98713141e019450a858f00c22832021c1b7004227cc0328a1903321e9c4c88b8f1e5e175c30a85510dba01f42ea885b13b2066448a87a7132225544c78b61132e213449b819518be09647d087890f163aa4021886680c3000c03289950292491c06d9233028e4754030802c829316e43cf8fb9043a3d3c0238568822b1e7c3438b9b15ce3d3c01e8589013e08a490441018332151c2f38f9707c64a1460040f580ca15444f98021090206dc50c807d83321e9c4c88b8f1e5e175c4cb897d12aa18544c986dd0baa218c56a885f1182247c47d85291a0e2d443ac819502dd00860808021143901d635d803181ba4d7a010c07d00ea00c401081b68193433c3d48991109600040cf40218d4201940a486bb162e008408a83551aae1b2c26a860f1ece00f46c68d2e8043019435d8b170d4203242d1853b004217e401e81cd053e03d4619832b041a125c8ea41498d4201944f9814904c21c9c86792e1052e178c2fe85f91a620c5c01e42978a423c948f842618d4203242d1853b219e00842f185fd0bf234c401e86db23450086010862e80fb000c0cc8075006227cc03e8a91151a49446af800315221b6c4f3811505ba28ba03ec00300ea00c44f980650aa201f454f89eb148e1e9c0ca8fb313221ba43738bc104c101f603a803113e601942a8807d052e0c160cc87a7132225545c78d8912f21f6c4ee8f33095d0a5e03285510db61ba4373811525c2093449f41758e4e1b4c34f853b052e1dec0ba90e880fb000c03289f313de4b4452587a700fa26441828605210a07bc3c58353082a21f408a805f1aae15a4076811b0c3a171a182c003149627cc03e86db022b1c9c06e82e91f72422c0be86c680eb286403a803113e6045450e430389ae1b6208ac1b700ca0cfc1aa819906061a841e686690aa21e9c4c8898f12aa2e3c0008b6112f21f6c17384af0f12139c0f78189022a073450a8305250a10ac2f18112860b06643d3898f180e2d846b58ba91802410a03ac065006227cc03a8a8d000606644f38a910aa220e416d8a550f560b744c88a2f171e0c143ed835306da0dbc257921109ce2d4c4e581631d9e1af49c1817c860b1b6c0dc42a383321ea44c88b8f0fb625e42574075806227cc03a80030332019401889f30aa22a7c4f587a7032a26444aa8b8f178225e47998261860a24fa0dcc2a31f7246fc0cbc5fd022501d6032855105b61e9c4c881b7000206e40cc87a713222e3c4bc800112aa20e46af8353095e136c79989db0e4e249401681610d7a01d49c1832d032d06e603286db0e4e1b441518f2513b6159c97082608063286401881018b522a82018c7a9036e04044f98991131e06e450e806500620d562c786a10d0e1e7c3938e29173632fc8da8f4f013e1622018c001126e2e3c33480650062020e5088267142900c60cc86a112f2175c5b086690a76) (q (ReplayFast.packedGroup 6 0x28f44f0836720de26444c7899b0baa2f045b088510776171419e80f48243485c00981c11e6a19ca01dca23083a10a40cc803b049e280c09089fd087a10844fc4121849e04cc09087b08267093c09987b08077107421482cd0076110c0a687a9131e301c0a881b38f66062c83085d1149d062e2e88a6082a3066435287a9131e2d8400e81510d4a056c41c81b30316313a0a8c15b10720f9410a8404829b10a4166803b088609b401d841d0332103c0cc87a9131e2d8437891650366053436885e30992146201dc41d0076180c0a881990d4a056c41c863303170edc0ad88390a7205768bc86b482a3180c0ad883904150486301815b1072163c318403b859a0f3420e8429033219140c581c503c607c42a087ab132226645e0888b0ba600ec10e806b250e106422380e1078e004c5f2815d0242054416c8325112d00ee13b803b0299078e2b583d70286078a0c5c41d085204cc136414da2ca20e401e82a103161c1c0a641338332111c2c78143107222142b1803d249e0a84099832c83c7163c41c86f103c601c48b2938f0c5a1dd43fd42cd907210a40cc853b0d563d0421c81d30862067c2f386f11b3e0b3438987ab1322263c4938f3b089612c420a858b067510e60cc8429084310e421081990ba23d0441c8a610bce1bc4166871306b110860ad88390a76114216cc7ab1332222c4c88bc100d64a1c63c82d9084208e456a8863112a22840a883c70335114630185970c69111e35680708817102c4f9444383a6067c0e2843d909e418221dca311456289c429906088731aac03844318b2e14ec41c8fe30c5a05847a7870705421ac2217c1cd24150cb619683f48857017c73e43ab8d2a0e8c37884a1075510a60cc841d0de24e3c0cb442794c2007c3d44197848e065c01e401f803e264220ec41d0b59108e41c86ab0a7601c40ad85fd0c6510764f9840b036d106e41c85f71a19105e026871708231ab467940718de201c21bfc3a3128e38da1bbc1f1000228a21a5c24b09a6135c26a8ae71cbd06ce378829304c20dfc1cf8713124a16640d9850f1b5e2b9c1bb834a881f0a6c35686f10f261a4c573440b8aca2832203c92509fd10160b183e522f200b42da92050c550ca635d8247237e00f49278d2f044e1afc26b92be833300142d64079833201e2069c19901a50ade0cc82b68007000c19443ff8332486a1fcc00315c10cde001833687e3066420743e783322e9a1f1c1990af90f7e001924687bb066440143d78006167a1eac19909450f3e0cc8c98877f066438f43bd833235aa160c19905810eee0cc89a8876706644dd43b1833226ba1d0c00313290e760cc92b88447000c111439b800642a21ccc199116d0e5e0cc8c96872b06649424393800642f21c8c00316810e0e0018ad08703000c572437f833232121b7c19921050db6001839886b7000c9d643598332330a19dc00326310ce60cc9160866b0664829432b83323d5218bc1991f1d0c160cc8f2e85bb06646af42d383322b02167c1991d850ad60cc8458854706645d7429f8006262214bc19912710a560cc8b64852706643f8428583321fca13cc003077909860cc87f484b3000c525424f8006282210ec00313a507c60018a6c83a7000c54c41c780062a9a0e2c00314b9067e0018a7a832b066419d418f83320ce20aac0030e21054e0cc87da81c3000c4f7406581c2092c927860900c901a6290811309ae133c1138068803f06645c78d8909d6000449b8bc1131e266c4258b61180e21448f68fa3137626a455c8867122e24ec49e88930dd6007c83b823b0bba053c4ce8612829b20e40cf41198496038408bc2d30b95011641c804481c3025c1259179069605545734005800a286202cc19912722d1402c8324812f1bd408c406589aa134a002c199004201942a8800522e627cc50d8153038a1e9c4c88955171e2f040db85d7012e25e452380e1158222a4373885f032a045c53b858f104605340c7419586ce06545aa882305ae168c192841b14b107160a98065004200144f98a1b0aa220940db81c50f3a18049298b730002025c51941c596e606dc002815300ca00844f98a1b22e6154404b8a770a8e063e0cc8a1d0dba324a0a9c04b000903c60cc89a2800b00840028014812f066431c87a713222e3c4bc89550dba324c5d587db0576063c0868663095d01a65738c94800b06dc002806901e2025c511411783321e9c4cb8965132218e42a3893312720c9422b8b5f04ca071204bc1990f4e263c5b089910e8e076408b804f13ee000451286bb0496171c2e585e30bf2135c3fa803d15ce09e2027c1990f4e263c5b0899712ca0a2c4c88fc30c7225545c781831336214404b8f8f07523ba442e804e812f066431c871f0516025a08bc7a7131e2d844cb89650c720a2c4c88fc312aa2e3c0c180f5141d04063d480f786a2263a034ca2301e2001415488390e8e06dc01080650f4e26440a98069008a27cc00080f70c72045c5154069833218e43d3899112aa2e3c0c1898f16c2265c4b2871f180e0aa441c816f13e6175c08089d1023a459450a8a0d00d2067e75b87fa8307066437487db047219420b7c7a70293263c5b0899712ca26442eb80fd83322e3c9fa86390e3e3f0c4e88de51f4903de35d824b22ca171c2e590e70bf2133c35740f18042286a034c58f1aae05841bb81e30ed9) (ReplayFast.packedGroup 6 0xec4507405786ea3552011c6fb099e091c16540099c2e065a003c5ad0012206c0034011800615945194009836e004400440138f5226644458997109a26445c780470026041c08584b48043176c5094013931e2d841f38013006e008456a898f16c2265c426828f1572361c195808c80431ea44cc888b0be202d2004c9f314460024001802300422872011c0070652102a010c7a70baa26444c78a15171e2d846038547060a175c57d83bd15aa0a3a004c01113e6008c004803b1446001c0108057079a26f44ec85d10f4e284c4c8898f133217547a08b8f16c2222c50883050bae2b5444a8241085630c202bc00700421a6c2e88a130b1e16e408a840a8047008c4f940478dca0a240a982391b61008e0038009008e00ec2b58023144500de29384e716a5008e3d48991171e0f3450980710f52263c5b08991171e176c44a8241128a00044cc888b137a01ac05880af00b204bc15185f2801300ec0038021004600dc50587a71c7227d400487b0806f008c01b8a22801316e4004924f00d100de136859b000e00843cf80030b7206b40fc803700124d5a01bc299063e1a6c0e6899e804727cc00387a71322008c00080bd1471008e001800700421e7c2cd802308e607d4434847503f200dc12e879f215e283201bc31f0d360a740d140098b36058c3cf8f410b7206b40a1801d249e07e40138219006e0d34004800b00ae21d205ec5f70b36051a05acebb07fd02be44a87a71332222c4c78b6104820d641ff80b1025a0a3a023c5f70006011c73e40938f3e4afc26b86c0810718542ea8ad680d3166c0a18092800f06dc008800680871b943a9823502a5001e4f98007143500ce26b8de8800f001c205800500761e9c4c88997131e2e3c4b28b61060a010c2ea85d710be00cc50a85471e420c9403c8afb04da0ee400781431a4a3a4c01f40338086102c1e6803b000a191419880330e26288c41283b9100226e2019c7a713222e3c2eb85d5060a263c5b0899712ca21344be8bc10e2a0a5430a829302622b5443188e1157222841f181c304c600cc337819b0f1608da021d1730076102c51187a7052a263c5b087150526178c1cf8068800f286c205804301060cc401d83cd000e288c3d38991171e175c18285d50f4e263c5b0899712ca21344be89d915aa23840194007808600140038a2280870ee447c400783b21e9c4c88b8f0bae0c144c78b61132e25944be8bc10baa0cc432283cd0e2a0a5430a82930bc617b460080070086058c2cd85230c5d001e4de8c010386098c003863f0cdd024e2c78163063e4c440d640839436102c8b9803b14460a541cf85f700d1016602c8071860a17648af4059826223844a282c5075d00ce38a829506b217b41d78043038200cc78984850ce501462f883ad0681001e431885f1142066c4ce8006809b1744534403b943a000e0088002803f174402640038096288c01d801f000619a421487470b5a1ea407b818b033d01361bb89fa80770664001837f007606640018f41003e19a42148747082e16a42d692450106263a01dc00303321c2c41c803b02b6013402886a5076e0572028c1990756000a026c70b0b4e013499b85c8809b169c7a08695003a013420486931cb202d201dc19900061a54038401f8332000c214801f01c100d61cf8284803f1a543cf858f0d0e007c3018589026a027c9a3876d1c61007e6b286950f3e3054265858f0d0e4bb473e40038b5a10a40cc86450e8e00ec028800300b2024c01a90bb0ba21ecc00f8a6e8127282c50189f9087a27f202cc443038d00d6322874701262a6c5268a7d14be0d9c2a384550f4a0b744c88997131e17542eb8b8f178225946038b3d189217a4057886b157200d456a89750ab20162057c2650ab23bf2049c7470126040453a409381be15443228747003f0d9c3d482dd1322265c4c7899b012617542eb8bc1121e2d844288843077602f447b891d10b6007c295823b20ee02bc52840939322263c4cd8b8f16c221442eb82d30b8a0eec05e85d51126024c42d40df948a28fc21e8a3a8007014401d842903323d040a88f4100064b540e340039e82037c09981d304b2067c0f885e722960ad40018359074e0ea422b866b10d60c9419c41339e821ecc7a090bb0ba23d043228747084d0146028842901c309b40db405193e6163c0cc803b085219143a38051036e1e9c4c88b8f1782175c507836705a617542b18efd13b2017c0c882de80a303842c7814d0c0600e401d81b703321ab4507836705ba1b6c749856308223e4c028858681c3288c20e842901c2093c3d882150331038650d81e3029a00ec20e8429033204cc79f8259038a03844cb898f133621345b088510776171405e8893042a07c42e785d310b60d8c143819107b636c40a741338e8e1e9c4c88997131e2f044878b610bae210c10a85d113c204cc51e8a4f06ce0eec2e292170baa454c55c844f22a108562c786f122ca08548458e7d235e146c9734215a2ca24920f1ca1b029a00ec21481b7033219143a381e3042a1ea44c88997131e266c5c78bc1121e2d8442888430ba2271451e8a4f05fa0d9c16983bb0baa219c07a88f7123a0f7411d852b015f0b7c0578400842b06642c78a0f06ce1ab416e86db1d26158c2af8cf325ce10fc2e441e38332105c13641518f62093a0a6c429036e06647a0826c8267))) (q (ReplayFast.packedGroup 6 0x18207fc049000101866ea8120804f0014517818306e1001e0db8a231436009c867800701fe2834322806081ff009c50740f78ba228a2078c5f70ad612546cd82a30e261c8417486d30da221c426784d5023a00f48c2821b068e00b2058cbfd0001009e01381b6812700042c79231129e3c641394027804e288a019c00102c60c542cd80d0804f28340138093006500fe21f802b0df602ac0584033941a00fc0138007053600cc3d48991131e2e3c06fcb61142a284c028839d04d62872019cf41006502d600084d706b902c6000857f0cce06bc1394027807e009c1368001000e0a6c0588087016a159a058c001016202d621b91e68163000438390a70ccd009e0008007007e0a6c05a803301be1bc401480270162417c89a879301c3135c7f640df80021e4c7f684d7027d0326000843f086e197493c40c7800205841c380870236159c15f8164806700046c88247254611f401940b58846001a057c2e923cd024e3d480799c72287201fc03f012609b201fc00101261e9c4c78b61132e25944be8991171e283400385f700f20d6c50d8a1d142609bc38a82951e72176475685db15aa379443784fb077e412c3ab863f0c821b6c13f883f24ae135c267803f16460afc91a8aa90b8d01e600087a7131e28342fb809316c2265c48780070182106c50d89d9142209bc03c89bd0de202bc05a8b23004e031c89a85c709ae185a05ac0010e0e15ac05a802d11da10542208ab31dca1c4c8b2845306b2047443840c780020afc05ec08b0b8d02d673d80ae816349f424f8440815f133c98480fe81270004003858f2462024c78c8001011209cc4a740938002163c91891af00560e140d888390e0e0a9c28782531fda1f7459282171e9e2c7c44290f10ee102260008313035e0bcc0438e7b062101f638a804280e3000429084d7099e158489c86f71c8e49a2030c2950f4e26444cd8061171e2144826823d1ef901861d28ee8800f001c0db402192aa0a5c5b08c0707aa18e44b2936105720ef415d826f04ea0182003ca191446286c03880070c721e9c4c88997131e25545c7896516c2060c1df8a0d142a014401089d080e3286c0009325000e0a6c31c87a71322265c4c7899912aa2e3c46b896516c2222c0c1907d077e28346c88045142a01444e8886b06c2229c0858103020e26f45088455096a19c4044817302e2063a022c0010b460c82003ca19144606dc0228a0d219e001c509806f141d011650c8a231436001c2418a0d142628743d389911f8605bc02285f7131e265c487848300fa01e400d89bd011a18e45088425208a27640c68f9d00e23ed2046c00110720aa409b88b100e901e62fb883902c6082a037c3570f4e26444c7899b1dd217645c78b6110a24fd47798cad00de1e8c1e940758db645943be407186de2472022c7a71322255431c8b8f0306263c0a990c706c212bc20f885b0aa60ada003c1b71446001c0388045141901c6000858f0bee158c2af8521018e3c9426b85c70ac20c8468d925d034a087c7574007800e06da02ec001035606841f6403b80020aa413883130b1e4f141618bf90a7248cc141815b110a48ec8148204800f288c2c7803b000e011650d816f143100ee00081d907f228c451c8a2f0e8e013c51282710abe00043d3899112aa0aa41898639082a431c32986db0312367c1028f25037a1f7436a8b4c800f076400380010b1e157c20a93250bee1e9c4c8898f133625545b0885100762a6c0dd90c70dba148455082451e4900ee2b5803b06ae3bcc0378cad074a0f4c284825b10e100ee000858f0abe4c942fb8521018e3c9426b825f048a2522003c3f9000e0114512401f8b2a0002003c3f9146228e45178747009d00161648001800216b2001c5db076207da000c9f3036e01c40018007098e001400087a713222e3c16986db007645cc3cd801f0e6e03a47dc805c800700ec0008003000e131c0028f4100e21e9c4c88b8f011a0b4a01dca23015e00ec0388007098e00043d3807913222e3c16980418db601d2001c007098e001404980410006288a049c071000e131c970836708563aca001c0af0126000c03c8a1c8127001c263800501260002057c7e9000e131c064408d8db606a203cc07106ce001c26387a71322263c4cd85d7171e2d84428830500de01a61d8808280bb164c845834f161100062d681b700ba0004008c26d22e500060db8a1b007601744f9807106ce001c26380050c8a45cc61285d51322265c4cd85d7171e2f044be896510a20c141698ad510be01ac44a800100220e6416b8169051a3a5c1ed812322a6053a008c78b064a43443364001800e131c000800500820172000ca1b00224b844f98071000210ac6814011800e131c00889f280831e7424d400180ba27cc1b38007098e00148b98c250baa26444cb899b0bae2e3c00080f112ca21441828a2b00d6217c2a38f21064a340c03c805f00823d149068a2680bb16b45118007141e00ec0db89f314360d9c00384c70e2a309402e829500d20d644c88997074e17642ed8b8f178225f44b2885f15aa262c169889f10de19b468081dd186901a600384c7184a01744c88997131e266c5c7896516c2214403486e305a501c60038a0e80d7233424e810715a901a61b3806f07621c5407a8069127e0a34249406981ea24fc126878b056619bc1df902c80b3) (q (ReplayFast.packedGroup 6 0x1143d3898f13222e3c0a18007008a1e9c4cb897d13222e3c2a8807b025e1c4c50c8a1d0dba2d44021815309c612ba03dc00100f6001a04fc001008a009c003879f013e03ec000807f0b2a049204fc001000e1e7c0228027013e0824065403380020c542cd8163228e00ca04fc001000e1e7c0228027013e479c8b981090b6e112204fc00100f70c4c0478071964602d412f40458002027c8b980270e8e01143d3899100e2001c5c780af00f61b6c0a983c5219e0d4c37b88d701aa288c19781611b1e178c05e40d58002355c12391c502be020408d80d501ce003426b8471162a104c29082f50422112c2f182af032a118a073cd5701ce00f439384770c2e073c13e876b0d1d01ee003809f008a1c9c06e86d3211e02942e39173013e1e9c4c78b6100f5029600082e91fda1b4426786d3014a00b41b6821f0a6d02be0008007004e01c4393879f015e03ee8e281e923cd02be0578000814b0ba407392c30c2d01c604f87a7131e2d84003872722e601c403dc5e326590116000809f000e1c9c01386a10b52011403d87a9131e2d846cd85e304aa025436d8d5705ba0d4c2e38969021e0ac43b640958e4e037436882e91ece02547e381cd007a187c2e3404580021c9c0228d570dee021c2b38fdd18e610347328fc6808b000402287270da21b4c1748f671fda02547e39269039a3664732409fa2e6009c0038121024604c404f8d5701f6288c01382b10e8e05842f188391875027e0008121004e001c09181310f56264449387270e8e45cc36886d305d2133c8478fed1646027c17a805f0116029434e8160814b03640524161804e1eac4c78a0d16c2265c48780070cd209841ac8395142227644de83ad059e3112098c001004e001c18986a105524b6459181310dee058400d91f521c6399458a84d703690586000815d855208c2098c7271989048e0008727024604bc37a8d570dee2c8c04382470ace20e489c816118e600341158c8722fd04be000808f0da60ba48478fed164a021c0bc926882470004393807f19890486022800681f7450c000409f80022c8c18a82f7095a02040bc407b80021e7c39386a11ff232fc71485af236a3fb404f861f06450116000879f0e4e364495186230b5e135c35081811629009e0038027008a00043cd91730d321cdc2d98d6122221a2c732846b08ce07f2022c07b0262433c02287a913362144029c3910be901160008131000e009c097811e804f014c8b9813100f6011401387a8808b000402980070e6e01ec098816f14321e9c4c88b8f008a00347f6934502a60d4c1e0908f034a1b4c36c84f102a9014e3d4805302620482029c07b219603ec0298991131e2e3c09f40fb80a601ec0ae816880a700040298123234a04c4867807b248a263c5b0816501f5048e00080070f3e0ccc3c940538002001c03d8131044a3fb40918a190f4e26444c78b8f16c246941978a1d14461b746cd81530bc60d4c29085c707820bc42678abd00a5048e0038225024505ce17f8aa08263001c40d813082e300ac33d416f80021a9c3cd873718a232fc23392a282bb03dc3d4413182ba04c403d87a91322263c5c7814302d3076c0034131800204c436d807b000e15447a0807f07be08943d38991009204945c780d702a6168c02280ab227204342af8167045a017c20a9211144602ce3d38991171e054c4aa89991116263c5b08a0d142a28741f389bd13b2286433a8f5705ce07bc31d81e112a202ca0b2ca0d1c72288a07bd2d500f203da098c13102bb01ec0a8c7a7029b288c03c8a0c8263001c098807b0f52263c4c88b8f03b6050e506813f81be288a099c3e704d6284a098c001000e3d041128fed0f26023c2d185610642087c0d286d30d0a061a047c02b05a901b60368aa080f7012c047807b025f1b6c090412d9cee0b7203dc00700f6023c0ba41279fd6000203dc07b0db6023c090c39105b9033e1c985d1100d005e000853b0d3e16c418c801723ba438c2988467025a12b4067407b824e023c29d80070d3e39b42d487a9131e2d846cd85e300f62d84090407b9a1e0a9439380dd0da204b4267807b0059049e0478007024e00042d192311aae05d2093c127000d04b658b91a10079049e29d869f0b46221c091c04500023fb47a081cb0342035c0c3821f0ac104861c985d114de28a46ef8a60822b48e451c408f811e001a085c83902b617f4226410183260dc2048c00123b61b0c7c3408f80d609b4093406b8002023c16d4007800e06da013c991171e17441c98a2914ca23145344007804e004400340278202001c8b98027021604543d38991132e263c4cd8b8f12ca301c4288091143a17540908a1b141a3ce45088a0f209a0d5c035831d137a28545ff8d511e422cf432089508243163c000879d22dd02460008101022a1e9c4c78c070216001c8b986b704e600745088121142a151c50d8ca1012216d44a741218002042c35b8101012504567a0810b8202009c3d38991020f2e3c50c8a1d0dba03aa013c0270202001c0838001001e02241398184820f3d04013ca1b000e040c0808a1d0f4e26445c783cd004e3ce48b985d5131e301c4cb89bd135a28644b2897d0dba129411785d710b6219c6ea8a1482074c9400040278202001c8b985d50f4e26444aa8b8f146228bc865863902a6175c01341018096001a030c455167a) (ReplayFast.packedGroup 6 0x5141e1406f981a2bea029c74100010086000800305f200846d98049003a20e40b1859b00a500860018021001a0be415486a100de006c217820f000201d46b282e31886050409a8bf280eb0004350879f1aca3fb41718c1508e600f42c6868902722fca037ce6d0019008600182f9011d007e00686690e8e01bc3d2400d8002000c0068aaf219e288c00f807517fa1e945068a1b142a28649178a131322265c4c78639004101d61f48000803f000c05681b7003e283c3d28a0d1436284c4c8898f171e17445b0904d0db603c202ec30913c100962b78a4c801b06dc0008003001a009402e8db31446012413880638f4a263c60381b280bb0004012800d1072000c17c8db3144601240b1801d008b00dc73c83fb16460e7c29c8c4f07fd00de0008271054200ec01b9105078500ee2fc817c804b000400680c10076288c50d8a1900ba0094022405d887605243d2403b855220e400182f900ba288c03a80630a761ae401d87a480f7000459193c51f0e487413d90f080c7000402e80751072006c3d2813713222e3c0a9835300c63e1a03ac001055220e436d8d9f003604dc04685fd00e90176000800d1072000c17c804904e232441098387164614e41e185fd018a0f2a01dc991131e2e3c5b0815306a600ea006c0011072000c17c800d1b6601242cd8163003a014e068809d04ee0a8403d83fc80771dfc82c83f4801b000c17c805304da000404782a91072163c918805d0076081490e8e35179a00340ad857104bd023e000859b02c6084c03dc5711645014e00182f90bee014c20d801b011a000400d813710721e944c88b8f02a60d4c31980638586056c1e5827b040d014e00086a3042501163d28991132e263c4b28b610ba2175c5148a6501fa299a013c5d1003e284a009c001062607ea003c0010d360442001c1b70166000c003801322e6009c3d48991171e02a406740279092009a017c0450001009e0008053002602cc0038003004e02940178e7b010e02ba029c001000e004c00180270db6047c01740138026018c3d480f7000e009c001801300c61ea44c78b6113222e3c059827900a6045405e8d9b0bc6148400084cf15f249f4319862d11da4fb415840538002000c00386db023e018c3d4899b10a202cc02940138002000c06387a713222e3c0a983530026011604282bf0e2d004e01380b3018e01140038003014a1e9c4c88b8f251a023c03d80131c7248e2052c0010d3632bc0d7894f086e021c05240c7800201140598003000e1b6c08f87a713362144029d0cf00a5020e2e28082808b00040598003000e1a54093870b005a021c0228849015f00040a983530ace168402a40458002001c0018695011e1d1c36d86931fda3594022408f800202cc00190cf1446023c36d8e7b010e159c21b865f014b3fb4096408f8002001c00180b3004e047c04780dd015e1e9c21b898f1fda2d846b28d871b3611dc38985e30da60604347865d014a171a059c007103602ca019c1630bee166c019862f15f2134a03bc0011cf60e1c34d8077022102ce05980630f4e03dc06340c98a7e07da063c063000e1e9c4c78a1d13222e3c05980bd141a288c5b08a1500a204ca05ec0010bee3594070852081531b6c05480008167001c40d80630f56053405940b58002417c33086670ace157c934869105d60bb426680b48167000c0638e7b0165004e0138a391466289c4ed89bf002628aa059c0010006031c2bf80b30002159c2b1865d086e17ea059c0070006031c05940b58c4a079a059c0010afe023c33280af005a135c064821f24ea19fc07c402f81d21cdc369802f03023d9c7e840af80021a442b340638006009c0318006813f0e7c1308a2280c71a540938727074638dc7768e651faa018c49a868e806f000441c83150462058c15082a70d7a0fdc01e81410bfa03341e180810e1d000e01b87a71322000c083407b8002163c2ca8e7d066e157a001c007103600dc0a8800280df263c2e88a4f14de099c5304037806e012c3a38003008b1e9c4c78a23000e19a4021c351142900de001826d000200dc6ab80871cf900de00383550e4e00be000879f07de1b4c95181810c45000e3d38991171e00dc00186db01d5000e0229173004e1e9c4c88b8f006e263c5b08007008601ec017806f147228945198a29145628bc91484bf000501be3d38991171e01bc5268aa1118a2a4a037c7a713222e3c4c78b6112aa01bc9468153209a3ce47ab810d148628f451f855303ed01be3ec806f151a4b5c3088a4280df1b745348a47071e01ba03dc00104121e7c0654043808a45cc01387a713222e3c01b898f16c2255400381d9008600bc09f805fa19601ea017c00101ba45cc13c808f0a7a4c945118d9b0bc600ba021c0010f3e45cc1f78a232546041424a4037a2e601143d3898f13222e3c04f8143000202bc8b98045004e1e9c4c88b8f00861b6c0a983530aa205fc506835f095e017c5508a5f13e200dc4ea405f8002011401387a713222e3c02186db013e02bc0a9835302fe1544506835f095e139c26d810d2422265c4be8a1d0ea21c4c1d0829f0ace135c02f926902ce02ca057c001000a45cc02280270f4e26445c780430db6054c0868955013e263c00381d900fe01ec06f8a9314de03642ec81c880f700140a9810d144e28a451785d9084a0722021c09f22e6)))) (q (q (ReplayFast.packedGroup 6 0x3600681208183000c003803b004e1b6c01e806b04d9020e3d3898f16c2020a034c5c500d101de03b810f01fe03a4060403da2e609e42fb859b011e0d942e386bb0c6218b407684ed0a1a02bc07f802d007a030c03c8219019a094a013c0270261013647a804c8263166c00185f7028e04c2099c6db006103a6333927d086a40740744131807645cc00a403b809600ea002c00503d504be00282d0825b00140e4400186020002094c3790001049e34b8000817f02fc0004125a1120002091d0a5000104867b58000823f0e24000411585220002088c2c30001043e48d800082170c8400041098806000202ac0550001041e2bc8000820b1adc000410182b2000207fcf63000103f60b5800081f707b400040f98b66000207bcb83000103c64a7800081d749a400040e9895a0002073d231000101ce002807281c3307c000407f80fe000206fc11f0001037633d800081b30dec00040d595de0002069cfff000103462858000819f001478b40cd84920002065d0030001031e0028370818b4f4c00040c1a132000205ec3c1000102ce8a48000815f406400040a9a0360002052cdb50001028668e8000813b2eb40004087810e0002042c08500010206040800081332b140004095800a0672048c2f50001023e15e8000811b0df4000408986e6000203dc2ed000101e60d8800080ef06bc000407583420002038c313000101be18c800080d700042cd80851ef606b421f938080c70a6c02fccbb0001017600086f1271e16cc1554053800e283a024c5d1072617544f08a650066299c55b82c101e900ee0db8045007500de00082bd0496172c0cb84cf0a8500d6000824b0069007600087a5131e2d84001824b057a007460f8e17175a0e7c5d883c91b0e134c0a08713006d00ee00380010006092c01a80010006092c15e801d183e385c5d68bb10792134c0a086cf006f135c366805304a100d61148af520321bd41a2401d8002000c04b9018800f000400182bd06e60c540038f6304063dac1788029095a00748b9826917060ee4005815902ae08fc1f9401d836e000418a8003057a0dcc00382f11ed63d8c10184ad26c6007401b81630f4a263c5b085d114de0004014800306e60af41778e7b2022026c8d58713006a0fca01bc001062a000c15e8373000e0bc410184ad02c61aec0ef924f085a00f200ec001000e0c540018f63057a0dcc1788203095a10d49b1870501fe327400e816310724e0c1fb83b704ee018c511401d8002001c0018373057a0c547b182f1040612b421a8705193a1e4c032829a800f06dc50c8001000e000c024936314261e944c88a110bb600144aa85d9084a0f340018331143a1b740108e5302020722003c1b70002000c003831526c60dcc07f801d02c620e4118938307ee284c1db82770ba200da003c00100060dcc0ae4003800600ec00380ac80a31a04000403b800600ec6d98007836e001c8b98045820609b201dc1b700760044003403b8112001c40d8045143606dc50e8a190c721b740288003036e001c8b982f9142a151c01d82af072d01460008007104a163c3008921246205c40ff40458096001a01dc001004241c4630400d86a60082003c003000e0034557403380ba28f2012ca47061227aa006c007000600340564017804a0e6c1858222801b0004003800305f2288c0db8017020600340d7891b03f61a6c08f8caf0e7e1e4436d927d0c92472438981cd092a26c45c780cf00761482006c007036e003450e8a190dba0e440104017800e288c0068a1d2806286a003c003000e005c6d9401f93c20c344e240178002005c003800d141a288c0db8049143a284c3d28991131e01145c78b61006628541ce801e80670074019404580f206da00fc05104d5005e00380031b66000c17c800701fe0074000816320c5001e1e6800d03b2005c035801f144606dc5098a0d143a001c50c87a5008a1b744cb898f090200842ed85d912fa2d841af8f571a6e2b543a98675123e1c6c2944045800a287450981b714321e9436e89910042176c2ec8955186e072200fc00100d6005c0ec83cd001a029c04c801f008a06da00fc01f00010116002800d00061e944c88955171e017c0378a9314de036455085db0dba1764022406f800a1e944c88997121e2e3c0378f3900e217642ed886311a60c3a038c0050f4a38e44c78b611eae26445c78f3912aa293c53286dd00420d8406992110ce901be52c8a8d14d210942ec93f50bb6095a035c001002e003400182f90aa201fc0508a23036e28645068a1d0dba1e94010836106be38e449f84db00e1005e0ec83cd001a005c0db8a231436284c3d28991132e263c5c7897d16c20d6c50685db04de287438a807d0bb20a1456a8d3710de1d5a022c1c900431e945c88152803f01dc08f4017801a022400a400d8002000c010800d219e288c0228aaf015a06dc3508103002e0be400f87a507fe26442f18b8f012a1b6c6ab8d3b01020d4c3938bc904a901160018aaf025202b200bc001280a355c00b402180020084001806b1b66012413881631072007451181b705f2007c022406b80020084006800305f21a84154883900ea06dc035801b026e1dfc3c08b1700f601fc0ad82b10ae101ae19f809123b601ac1a98713162e054c037810a80eb000441c82a90d4202641388c9104262c8c29c8d3f162e) (q (ReplayFast.packedGroup 6 0x265c4c789c514de29940718a6714c225945b08c0726c200ea00ec019001e0074014802f80924b52014c02f000500760078019000601941e680070ba217542eb89c5003e29bc5328a6713c220e43d382431322293c4aa803280331d1c0018007001e006401485010f4e26444cb898f171e2134487896516c2301c00e8039007a011419785d500aa013c37a80d080ab01541dd80f5097e29cc8308a5480ab001c4f889d514fa018452f404f8b4614ec085908b22ca1d8428e4039811e025c12580af0072038200ec0290006003c047858f01ce355c0ea8e7d0abe00740bd8229271e01ec09e4039a11e02f2014c029006b0a6c02f80028053163c01440339d8204ba014c0030abe158c0438d57003a36ac11480fb22c9007608a810b005a088409d400f803a45cc2e8800f1425007600a8033001e07643a3801d0ba2001c4e28a3d14de29940148a66803b000c0198035003a288a019c003002e003c50985d1032d006e001808904960d2c04c85e3013d005e1da82270201003e01991730072006c00b8007009649140568997131e25f460385d50bae003c4e58a8d1516290c5398dd5066a0c6c59e8ad6801f001c0569391001e013a019c0150072006c0ec80070e8e00c401e80ad248a263c01980448073000c04780dd011201c40838037025210cc052801b0f261334209829b22e603dc005803901ae11f200dc01b00a7000c04790ac8037006c00a404f8f4e26442d2855e8037006c00b81d9000e000c01792451322263c4aa8b8f16c217542eb8153009e2a2c5498a43108617141dd876e809f175c2ea812d082a257a00dc003011e037437a801a802f23d41938016806f03640844017802e2872014c30b009d005e36d8007002e00a401b80ac807b1e944cb898f12ca2d84603803c8053001c00d80ac802f005c0ec87a7132e263c4b28b61180e00a401b8045007a00ce0198a22808b29d41a88a9a807b001c0018331149a27045218a3f148a210c01dc28b01b500de00180c5020e03f4084829b024500a600180c5006e00a436d858f015604549b2855e806f00b40438e7c8067013c50c401b80060314003808f011201c4154810701ba0424094938f0866133420981d708de1194927801b0222365c10640178db60764003800300622a54546924b0066005c0278a468067023c0448071020e037406c810902520b84808811308663682018c037000500be0478097049602bc70b812a800f06dc0228006804f00144f04025811e047c02a400d8f36017a003d1731446000c003802f155e00340818bfb13222e3c0a98353006201dc4cb897d004e17640868025133621444c78b6100660da456a89d918ce0a3438d803d051d00ce19880c7045a008c016403181da02040af811a804f043451e89e1088a0da449f400d80ee00940818007005e2fec4cd8851155e000c8b9800d014e1b6c37186e51426009c52684f70bb60a340118031108a02bc08e80f3113202740a78ccc804f001c081802f155e2fec03b8a130dca263c5b0805b0bb601640644025a2e601dc01380251445009e01381030076001c0178bfb131e2d84557917312f6492c36e86e5148629cc2ed83b1019100960198025005e014c3d2853f0042263c5b08c07073a04342ec83bd0176014c00387a5131e301c29f8b61077a26442ec8021021a0e744cb897d12aa000c1988a4313ba031c50382891e0619d438e864280a7009c0038a73147e0b1c8b689e3051a26444cb898f133617642ed8b8f12fa2d8442884bf18ce33841d8871b07e200f67cc831707b100ce012802f020645cc0038a3d006627845328a6f0f5226444cb8b8f12fa054c25f8445095d0096017810322e6009c003803b014e2a845238a6913d6009453b87a50bb200844c7899b0bb60da45b0839d10a203244228f9907660a0401e402fa2e601bc03b802f1446016c3d2853f0042263c5b08c07073a04342ec83bd0176014a02dc027142900be0818a12801b00bc50985d122e6288c01d802f000e00345fd807713b22abc4cb897d01220cd47268f02805f000c04285a700b600bc2b4843f015d016e2d38085001a01ac0038003011e2abc3d38569132210545c7815306a604940c483ea801b040c136805b0006023c035800c80b745cc060810303b201ac013800700760e0c1c087a5004226444cb895512fa243c4b2810d00b6030c0dd8a4d02ee02e4252836907a231f43ac40c3800e00ec3d285d900d60084086898f180e2d8429f8949073a0ef405dc3b10edd016e003803b22e6009c1c187a5132217640358021021a266c428898f180e255429f80030662074406181bb149a05dc02d8639175602ec19c816d019d030e0358007007600843d2810d131e301c5b0853f12920ef41d88369034d0306001808f00d6009c003803b1542291c54a8a770f4a00844c88997131e0d4c1b4836b12ca2d8409083b304662a32035c06b04da01ac003806f17f62abc8b980770dca288c048c027131e2d84003803b06b6284c50a85db0be214fc02c81a680ef00ec50e406b80de01ac01d855b04e603e4204406f80d61b6c001808f00de041403b406b8076243201ec8992241009e001803b004e03040358007019a2abc3d38991171e054c1a9826d0b36023c8b985f7007a0d942e382790c6213c407680ff005a030c03c8090819b03040018027011e) (ReplayFast.packedGroup 5 0xa6c3c94009803200243d3898f16c2006c4cb897d13222e3c50e8a0f0bae0ec450d807d0105006e00c826d0002000c05080090125006600487a7131e2d84000800306b6178c50e8019002a0e7c14a8a1a8033133c37d82e1203a134c2628618802b02bc047809d069203b45824009806a002400080030ba21bc4033400b805601e405440098006018c50980010de202c400181d50196163c073856300a201e41a14001836e000c000800d001500160478008800300640008007000a00542e8801f14de29940138a68802b0064003800b000a000400a832f003a00841a98003011e00a400180070b8e044c290808b1f72133c0598154803300640038001000a1e94056898f16c2006c0268a1d141e174401085d706d201a4537401b8006002c00d808f003a00841a981f3005335748df8197044e385c2e186d8803b000c020800a8037023c03a81cb261d00660028a130ba200560018017032d00162a880150032288c0008a1d1432001c6d9800513b1006600a8003011e002c6b28001000e006400d9245015a26444c78b8f16c2175c0a98a1d141e0da40348a228037023c0448071020e037403f80370f260454094855d099a026c34184128033000400586690f4a263c47a8172802b000c0058007002a00646d987a713222e3c0a983530652000c003808f065e02f48479101016e1b6426780d08033002c001808f1aca001c35d8197237e028c11380bf060603ac346401580be1b6c09981b91f7203cc007c1130b962ec426780d4800300040188003011e002c6b287470cd2001c2d492450086263a000c0010f4a263c5b08a130ba2006a000c0030112002c393892500021bd46ab80d1010e042408c8d2507160f841c64001924a0004845924f0212021c203400b803200548b9800f000e002c00e85010f4e26444cb899912aa2e3c4be8965111601340a985d50bae17441c98a69138a299453389e106d212948638ce1045e2b5442f83cf090e2ae443d814b00e500760018007011e022407b83b90116015c692810880170064001801522e6003c2a887a51322265c4aa8b8f109a002c00e81530baa175c1a9802f031228640038003066200a41b4885f11f62cb468384810b3900be04780bc805327745228ec1018d00760078007001614043d2899b10a2263c603899712ca213400c801522e6014c00e89cb13ce2a2c5218a8d14e6079419a85d51baa2cf46538ad710be070c0e0889f012a0c1a00ec0192689002e0078019000600548b9808f011203dc1dc80171a4a015c08482ad010e03ac2de800a8033012c00ac015001e006400e803100520f340174029800e000c19887a50ba2))) (q (ReplayFast.packedGroup 3 0x1e9c0048013000a263c5b08a0f0bae003c50e8015866a01a2007c0030d2a1bc40788087004900160038003001e0cbc0058023015e00b40768004801f023c06f86fb1cf602bc076805f1c2e003a009c009002a09b40048015000200643d3898f00060f34003801b143a1754047801316c2265c4268991171e15447a0801d073e0b947cb89e314a2011c2eb812e803b02240478793003a034c73d401d811e02241a4809901ca349400980b50da210dc07791be802b000c00081b90df639ec00a80ed022d006e047801307461a54378872703023bb40dc86d10d1e358455982fa8033000c0478d648013288c001808f0012) (q (ReplayFast.packedGroup 2 0x94c100802e801f02bc046803e8013000400180a1000a0ee40808009047e022400b8825037d00260258005836e00140008009000e02b2004c003000e02846d940059446000400480190cd2000c0098005001e005403683a30d2a02c439381811dda0174248868e802b42ec3d3898f16c2175c00a400f8002) (ReplayFast.packedGroup 1 0x16b40028003001a06dc00280110012001400080070006023c025800f024e021c01f80f11cf600b403c82210016)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h27 h44 h46 h52 h53 h58 h59 h64 h91 h105 h112 h113 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u48 := (R u112 Z2435 112)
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
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3254,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z995,Z4056,Z995,Z995⟩,(R u1 Z1644 1),(R u112 Z2414 112)⟩,⟨⟨Z459,Z3425,Z459,Z459⟩,⟨Z1168,Z4134,Z1168,Z1168⟩,Z1799,Z2630⟩,⟨⟨(R u6 Z638 6),Z3642,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,(R u7 Z1968 7),(R u117 Z2788 117)⟩,⟨⟨(R u65 Z830 65),Z3833,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,Z2214,Z2911⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u112 Z3298 112),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u117 Z1039 117),(R (R Z4075 u27 27) u91 91),(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1704,(R u112 Z2470 112)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3495,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1198,Z4164,Z1198,Z1198⟩,Z1836,Z2680⟩,⟨⟨(R u7 Z691 7),Z3694,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1419,Z2005,Z2824⟩,⟨⟨Z873,Z3873,Z873,Z873⟩,Z1536,Z2259,(R Z3050 u91 91)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3319,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z4093,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1741 u66 66),(R u57 Z2503 57)⟩,⟨⟨Z564,Z3550,Z564,Z564⟩,(R u121 Z1252 121),(R (R Z1875 u5 5) u53 53),Z2696⟩,⟨⟨(R u71 Z729 71),Z3749,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,(R u57 Z2070 57),Z2849⟩,⟨⟨Z905,Z4019,Z905,Z905⟩,Z1576,Z2302,(R Z3099 u122 122)⟩⟩,⟨⟨⟨Z424,Z3376,Z424,Z424⟩,⟨(R u7 Z1126 7),Z4113,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1772 u3 3),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3608,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1298,(R u6 Z1918 6),Z2766⟩,⟨⟨(R u112 Z781 112),Z3786,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1491,(R (R Z2165 u105 105) u110 110),Z2890⟩,⟨⟨Z963,Z4037,Z963,Z963⟩,Z1620,(R (R u46 Z2355 46) u48 48),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3258 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1000,Z4061,Z1000,Z1000⟩,(R u1 Z1656 1),Z2419⟩,⟨⟨(R Z468 u66 66),Z3434,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨Z1176,Z4139,Z1176,Z1176⟩,(R (R Z1820 u44 44) u52 52),Z2640⟩,⟨⟨(R u6 Z650 6),Z3652,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1393,(R u7 Z1978 7),Z2793⟩,⟨⟨Z845,Z3840,Z845,Z845⟩,Z1520,(R Z2219 u105 105),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u112 Z3302 112),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u117 Z1048 117),Z4079,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R Z1715 u2 2),(R u112 Z2480 112)⟩,⟨⟨Z529,Z3505,Z529,Z529⟩,Z1207,Z1840,Z2684⟩,⟨⟨(R u7 Z700 7),Z3710,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1423 u91 91),(R (R Z2033 u8 8) u48 48),(R u117 Z2834 117)⟩,⟨⟨Z880,Z3877,Z880,Z880⟩,Z1544,Z2263,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3331,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1097 70),Z4099,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1745 u66 66),Z2548⟩,⟨⟨Z568,Z3566,Z568,Z568⟩,Z1269,(R u117 Z1881 117),(R u117 Z2729 117)⟩,⟨⟨Z739,Z3757,Z739,Z739⟩,(R Z1476 u125 125),(R u57 Z2078 57),Z2862⟩,⟨⟨Z925,Z4023,Z925,Z925⟩,(R Z1585 u91 91),(R (R Z2326 u110 110) u125 125),(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z433,Z3384,Z433,Z433⟩,⟨(R u71 Z1139 71),Z4119,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,Z2594⟩,⟨⟨Z612,Z3614,Z612,Z612⟩,Z1306,(R u6 Z1924 6),Z2771⟩,⟨⟨(R u1 Z795 1),Z3810,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1496,(R (R Z2169 u110 110) u122 122),Z2897⟩,⟨⟨(R Z976 u52 52),Z4042,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1625,Z2395,Z3211⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3263 u125 125),Z141,Z141⟩,⟨Z1004,(R (R Z4065 u27 27) u91 91),Z1004,Z1004⟩,(R u65 Z1679 65),Z2424⟩,⟨⟨Z474,Z3446,Z474,Z474⟩,⟨(R Z1186 u8 8),Z4151,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1826,(R Z2644 u113 113)⟩,⟨⟨(R u70 Z664 70),Z3658,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1400 u27 27),(R u71 Z1993 71),Z2805⟩,⟨⟨Z856,Z3859,Z856,Z856⟩,Z1526,Z2251,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u112 Z3306 112),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1067 6),Z4084,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1722,(R u112 (R Z2484 u110 110) 112)⟩,⟨⟨(R Z550 u44 44),Z3512,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1223 57),Z1846,Z2688⟩,⟨⟨(R u7 Z706 7),Z3718,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2043,Z2839⟩,⟨⟨Z889,Z3882,Z889,Z889⟩,(R Z1557 u27 27),(R u112 Z2267 112),Z3084⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3339,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z4103,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1751,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z578,Z3585,Z578,Z578⟩,Z1277,Z1889,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R (R Z763 u8 8) u48 48),Z3769,(R (R Z763 u8 8) u48 48),(R (R Z763 u8 8) u48 48)⟩,(R Z1480 u125 125),Z2117,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4029,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1598,(R u46 Z2335 46),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3390,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u71 Z1148 71),Z4123,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1784,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z619,Z3620,Z619,Z619⟩,(R Z1318 u122 122),(R u70 Z1941 70),(R u117 Z2780 117)⟩,⟨⟨(R u1 Z804 1),Z3818,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1502,Z2188,Z2902⟩,⟨⟨Z982,Z4047,Z982,Z982⟩,Z1630,Z2401,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3294,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1032,(R (R Z4070 u27 27) u91 91),Z1032,Z1032⟩,Z1695,(R u112 Z2466 112)⟩,⟨⟨Z501,Z3472,Z501,Z501⟩,⟨Z1191,Z4156,Z1191,Z1191⟩,Z1831,Z2676⟩,⟨⟨(R u70 Z676 70),Z3670,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,(R u71 Z2000 71),Z2813⟩,⟨⟨(R Z866 u2 2),Z3863,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1531,(R u112 Z2255 112),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u112 Z3310 112),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z4089,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1730,(R u57 Z2490 57)⟩,⟨⟨Z554,Z3521,Z554,Z554⟩,(R u57 Z1235 57),Z1850,Z2692⟩,⟨⟨(R u71 Z721 71),Z3733,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1453,(R u112 Z2051 112),(R u117 Z2844 117)⟩,⟨⟨(R Z896 u66 66),Z4015,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1564,Z2276,Z3088⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3353,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1118 7),Z4109,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,Z2579⟩,⟨⟨Z592,Z3593,Z592,Z592⟩,(R Z1292 u58 58),(R Z1900 u69 69),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u112 Z772 112),Z3780,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1486,(R u46 Z2135 46),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z951,(R (R Z4033 u27 27) u91 91),Z951,Z951⟩,(R Z1612 u64 64),(R u46 Z2346 46),(R u46 Z3178 46)⟩⟩,⟨⟨⟨Z451,Z3413,Z451,Z451⟩,⟨(R u71 Z1155 71),Z4129,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1795 u67 67),Z2626⟩,⟨⟨(R Z628 u69 69),Z3633,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R Z1952 u110 110),(R u117 Z2784 117)⟩,⟨⟨(R u1 Z811 1),Z3827,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1511,(R (R Z2195 u44 44) u59 59),Z2907⟩,⟨⟨Z989,Z4051,Z989,Z989⟩,Z1637,(R u112 Z2410 112),(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3255,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z997,Z4057,Z997,Z997⟩,(R u1 Z1649 1),(R u112 Z2415 112)⟩,⟨⟨Z460,Z3427,Z460,Z460⟩,⟨Z1170,Z4136,Z1170,Z1170⟩,Z1800,Z2637⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3644,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1390,(R u7 Z1974 7),Z2790⟩,⟨⟨(R u65 Z832 65),Z3835,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,Z2215,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3299,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1041,(R (R Z4076 u27 27) u91 91),Z1041,Z1041⟩,Z1705,(R u112 Z2471 112)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3498,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1200,Z4165,Z1200,Z1200⟩,Z1837,Z2681⟩,⟨⟨(R u7 Z694 7),Z3696,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1420,Z2011,(R Z2829 u53 53)⟩,⟨⟨Z875,Z3874,Z875,Z875⟩,Z1537,(R u112 Z2260 112),Z3052⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3320,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z4095,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1742 u66 66),(R Z2511 u53 53)⟩,⟨⟨Z565,Z3553,Z565,Z565⟩,(R u121 Z1260 121),(R (R Z1876 u5 5) u53 53),Z2697⟩,⟨⟨(R u71 Z730 71),Z3750,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1465,(R u57 Z2072 57),Z2850⟩,⟨⟨Z911,Z4020,Z911,Z911⟩,(R Z1581 u91 91),Z2317,(R Z3100 u122 122)⟩⟩,⟨⟨⟨Z425,Z3378,Z425,Z425⟩,⟨(R u7 Z1127 7),Z4114,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1773,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z607,Z3610,Z607,Z607⟩,Z1300,(R u46 (R u6 Z1920 6) 46),Z2767⟩,⟨⟨(R u112 Z784 112),Z3787,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1492,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2891⟩,⟨⟨(R Z973 u52 52),Z4038,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1621,Z2382,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3259 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,Z4062,Z1001,Z1001⟩,Z1661,Z2420⟩,⟨⟨(R Z469 u66 66),Z3437,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1178,Z4147,Z1178,Z1178⟩,(R (R Z1823 u44 44) u52 52),(R Z2641 u113 113)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3653,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1394,Z1979,Z2794⟩,⟨⟨Z847,Z3841,Z847,Z847⟩,Z1522,(R Z2220 u105 105),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3303,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z4080,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1718 u2 2),(R u112 Z2481 112)⟩,⟨⟨Z530,Z3508,Z530,Z530⟩,(R Z1210 u72 72),Z1841,Z2685⟩,⟨⟨(R u7 Z701 7),Z3712,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1424 u91 91),(R (R Z2035 u8 8) u48 48),(R u117 Z2835 117)⟩,⟨⟨Z882,Z3879,Z882,Z882⟩,Z1549,Z2264,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3333,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1099 70),Z4100,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,Z2551⟩,⟨⟨Z570,Z3568,Z570,Z570⟩,Z1270,Z1883,(R u117 Z2730 117)⟩,⟨⟨Z745,Z3763,Z745,Z745⟩,(R Z1477 u125 125),(R u57 Z2080 57),Z2863⟩,⟨⟨Z928,Z4025,Z928,Z928⟩,(R Z1586 u91 91),(R (R (R Z2327 u105 105) u110 110) u125 125),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z437,Z3385,Z437,Z437⟩,⟨(R u71 Z1142 71),Z4120,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1778,Z2606⟩,⟨⟨Z613,Z3615,Z613,Z613⟩,Z1309,(R u46 (R u6 Z1925 6) 46),(R Z2776 u53 53)⟩,⟨⟨(R u1 Z798 1),Z3811,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1497,Z2170,Z2898⟩,⟨⟨(R Z977 u52 52),Z4044,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1626,Z2396,Z3225⟩⟩⟩,⟨⟨⟨⟨Z161,Z3291,Z161,Z161⟩,⟨Z1015,(R (R Z4066 u27 27) u91 91),Z1015,Z1015⟩,(R (R Z1687 u105 105) u113 113),Z2425⟩,⟨⟨Z478,Z3469,Z478,Z478⟩,⟨(R Z1187 u8 8),Z4152,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1827,(R Z2646 u113 113)⟩,⟨⟨(R u70 Z667 70),Z3660,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1412,(R u71 Z1994 71),Z2806⟩,⟨⟨Z858,Z3860,Z858,Z858⟩,Z1528,Z2252,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u112 Z3307 112),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1069 6),Z4086,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1724,(R u112 (R Z2485 u110 110) 112)⟩,⟨⟨(R Z551 u44 44),Z3515,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1225 57),Z1847,Z2689⟩,⟨⟨(R u71 Z714 71),Z3719,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1450,(R u112 Z2045 112),Z2840⟩,⟨⟨(R Z892 u66 66),Z3883,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1560 u27 27),(R u112 Z2268 112),Z3085⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3341,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z4104,Z1105,Z1105⟩,Z1752,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z579,Z3586,Z579,Z579⟩,Z1280,(R u117 Z1890 117),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z768,Z3775,Z768,Z768⟩,Z1481,(R u46 Z2122 46),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4030,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1609 u64 64),(R u46 Z2336 46),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3408,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u71 Z1150 71),Z4125,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1786,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z622,Z3623,Z622,Z622⟩,(R Z1319 u122 122),(R u70 Z1944 70),(R u117 Z2781 117)⟩,⟨⟨(R u1 Z806 1),Z3823,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1508,(R (R Z2191 u44 44) u59 59),Z2903⟩,⟨⟨Z984,(R (R Z4048 u27 27) u91 91),Z984,Z984⟩,Z1634,(R Z2404 u48 48),(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3295,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u117 Z1034 117),(R (R Z4071 u27 27) u91 91),(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1696,(R u112 Z2467 112)⟩,⟨⟨Z504,Z3488,Z504,Z504⟩,⟨Z1193,Z4157,Z1193,Z1193⟩,Z1832,Z2677⟩,⟨⟨(R Z682 u110 110),Z3684,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1416,(R u71 Z2002 71),Z2814⟩,⟨⟨(R Z868 u2 2),Z3864,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1532,(R u112 Z2256 112),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3312,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z4090,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1731,(R u57 Z2496 57)⟩,⟨⟨Z556,Z3524,Z556,Z556⟩,(R Z1237 u27 27),Z1851,Z2693⟩,⟨⟨(R u71 Z723 71),Z3735,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1454,(R u112 Z2054 112),(R u117 Z2845 117)⟩,⟨⟨(R Z897 u66 66),Z4016,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1569,(R u46 Z2278 46),Z3095⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3372,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1120 7),Z4110,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1768 u3 3),Z2580⟩,⟨⟨Z596,Z3596,Z596,Z596⟩,(R Z1293 u58 58),Z1905,Z2753⟩,⟨⟨(R u112 Z775 112),Z3782,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1487,(R (R Z2141 u44 44) u58 58),Z2886⟩,⟨⟨Z952,Z4034,Z952,Z952⟩,(R Z1613 u64 64),(R u46 Z2348 46),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z453,Z3415,Z453,Z453⟩,⟨(R u71 Z1156 71),Z4130,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1796 u67 67),Z2627⟩,⟨⟨(R Z632 u69 69),Z3635,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1386,Z1958,(R u117 Z2785 117)⟩,⟨⟨(R u65 Z821 65),Z3828,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,(R Z2196 u59 59),Z2908⟩,⟨⟨Z990,Z4052,Z990,Z990⟩,Z1638,(R u112 Z2411 112),(R Z3237 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3256,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z998,Z4059,Z998,Z998⟩,(R u1 Z1650 1),(R u112 Z2416 112)⟩,⟨⟨Z463,Z3428,Z463,Z463⟩,⟨Z1172,Z4137,Z1172,Z1172⟩,Z1806,Z2638⟩,⟨⟨(R u6 Z647 6),Z3645,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1391,(R u7 Z1976 7),Z2791⟩,⟨⟨(R u65 Z835 65),Z3837,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1518,(R Z2217 u105 105),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u112 Z3300 112),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u117 Z1043 117),Z4077,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1707,(R u112 Z2478 112)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3500,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1202,Z4166,Z1202,Z1202⟩,Z1838,Z2682⟩,⟨⟨(R u7 Z695 7),Z3707,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1421,Z2017,(R Z2830 u53 53)⟩,⟨⟨Z876,Z3875,Z876,Z876⟩,Z1538,(R u112 Z2261 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3321,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1093 70),Z4096,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1743 u66 66),Z2541⟩,⟨⟨Z566,Z3563,Z566,Z566⟩,(R u121 Z1261 121),Z1879,Z2698⟩,⟨⟨(R u71 Z732 71),Z3752,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1466,(R u57 Z2074 57),Z2857⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4021,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1582 u91 91),(R (R (R Z2323 u105 105) u110 110) u125 125),(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z427,Z3380,Z427,Z427⟩,⟨(R u7 Z1129 7),Z4116,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1774,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z609,Z3611,Z609,Z609⟩,Z1301,(R u6 Z1921 6),Z2768⟩,⟨⟨(R Z786 u72 72),Z3789,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1493,(R (R Z2167 u105 105) u122 122),Z2895⟩,⟨⟨(R Z974 u52 52),Z4039,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1623,Z2393,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3260 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1002,(R (R Z4063 u27 27) u91 91),Z1002,Z1002⟩,(R u65 Z1670 65),Z2421⟩,⟨⟨(R Z471 u66 66),Z3441,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨Z1181,Z4149,Z1181,Z1181⟩,(R (R Z1824 u44 44) u52 52),(R Z2642 u113 113)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3654,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1395,(R u71 Z1988 71),Z2796⟩,⟨⟨Z849,Z3854,Z849,Z849⟩,Z1523,(R Z2222 u105 105),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u112 Z3304 112),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1057,Z4081,Z1057,Z1057⟩,Z1720,(R u112 (R Z2482 u110 110) 112)⟩,⟨⟨Z532,Z3509,Z532,Z532⟩,(R Z1212 u72 72),Z1842,Z2686⟩,⟨⟨(R u7 Z703 7),Z3713,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1425 u91 91),Z2038,(R u117 Z2836 117)⟩,⟨⟨Z884,Z3880,Z884,Z884⟩,Z1550,Z2265,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3335,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1100 70),Z4101,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1748,Z2560⟩,⟨⟨Z574,Z3569,Z574,Z574⟩,Z1271,(R u117 Z1884 117),(R u117 Z2736 117)⟩,⟨⟨Z751,Z3765,Z751,Z751⟩,(R Z1478 u125 125),(R u57 Z2081 57),Z2869⟩,⟨⟨Z931,Z4026,Z931,Z931⟩,Z1587,(R (R Z2328 u105 105) u125 125),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z440,Z3386,Z440,Z440⟩,⟨(R u71 Z1144 71),Z4121,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1780,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z616,Z3616,Z616,Z616⟩,Z1312,(R u70 Z1935 70),(R Z2777 u53 53)⟩,⟨⟨(R u1 Z800 1),Z3816,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1499,Z2181,Z2899⟩,⟨⟨Z978,Z4045,Z978,Z978⟩,Z1627,Z2398,Z3226⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3292,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z4067 u27 27) u91 91),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1693,Z2427⟩,⟨⟨Z481,Z3470,Z481,Z481⟩,⟨(R Z1189 u8 8),Z4154,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1828,Z2674⟩,⟨⟨(R u70 Z670 70),Z3661,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1413,(R u71 Z1997 71),Z2811⟩,⟨⟨Z860,Z3861,Z860,Z860⟩,Z1529,Z2253,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3308,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1071 6),Z4087,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1725,(R u112 Z2486 112)⟩,⟨⟨(R Z552 u44 44),Z3517,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1226 57),Z1848,Z2690⟩,⟨⟨(R u71 Z717 71),Z3721,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1451,(R u112 Z2048 112),Z2841⟩,⟨⟨(R Z894 u66 66),Z3884,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1562,Z2269,Z3086⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3351,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1110,Z4106,Z1110,Z1110⟩,Z1754,(R Z2566 u58 58)⟩,⟨⟨Z580,Z3589,Z580,Z580⟩,Z1281,(R u117 Z1892 117),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u112 Z769 112),Z3776,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1482,(R u46 Z2124 46),(R Z2883 u64 64)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4031,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1610 u64 64),(R u46 Z2337 46),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z448,Z3410,Z448,Z448⟩,⟨(R u71 Z1152 71),Z4126,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1789,(R Z2620 u59 59)⟩,⟨⟨Z625,Z3627,Z625,Z625⟩,(R Z1320 u122 122),(R u70 Z1947 70),(R u117 Z2782 117)⟩,⟨⟨(R u1 Z808 1),Z3824,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1509,(R (R Z2193 u44 44) u59 59),Z2904⟩,⟨⟨Z986,Z4049,Z986,Z986⟩,Z1635,(R Z2406 u48 48),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u112 Z3296 112),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1035,(R (R Z4073 u27 27) u91 91),Z1035,Z1035⟩,Z1699,(R u112 Z2468 112)⟩,⟨⟨Z507,Z3489,Z507,Z507⟩,⟨Z1194,Z4162,Z1194,Z1194⟩,Z1833,Z2678⟩,⟨⟨Z686,Z3689,Z686,Z686⟩,Z1417,(R u71 Z2003 71),Z2815⟩,⟨⟨(R Z870 u2 2),Z3866,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1533,Z2257,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3317,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1077 6),Z4091,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1733,(R u57 Z2497 57)⟩,⟨⟨Z559,Z3545,Z559,Z559⟩,(R u121 Z1249 121),Z1852,Z2694⟩,⟨⟨(R u71 Z726 71),Z3743,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1459,(R Z2060 u72 72),(R u117 Z2846 117)⟩,⟨⟨Z898,(R (R Z4017 u27 27) u91 91),Z898,Z898⟩,Z1570,(R u46 Z2280 46),Z3096⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3373,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1122 7),Z4111,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1769 u3 3),Z2583⟩,⟨⟨Z599,Z3602,Z599,Z599⟩,(R Z1294 u58 58),(R u46 (R u6 Z1914 6) 46),Z2764⟩,⟨⟨Z777,Z3783,Z777,Z777⟩,Z1488,Z2158,Z2887⟩,⟨⟨Z953,Z4035,Z953,Z953⟩,Z1617,(R (R u46 Z2351 46) u48 48),Z3199⟩⟩,⟨⟨⟨Z454,Z3417,Z454,Z454⟩,⟨Z1158,Z4131,Z1158,Z1158⟩,(R Z1797 u67 67),Z2628⟩,⟨⟨Z633,Z3639,Z633,Z633⟩,Z1387,(R u7 Z1965 7),(R u117 Z2786 117)⟩,⟨⟨(R u65 Z824 65),Z3829,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2201,Z2909⟩,⟨⟨Z992,Z4053,Z992,Z992⟩,Z1639,(R u112 Z2412 112),Z3242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3257,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z999,Z4060,Z999,Z999⟩,(R u1 Z1653 1),(R u112 Z2418 112)⟩,⟨⟨Z466,Z3433,Z466,Z466⟩,⟨Z1174,Z4138,Z1174,Z1174⟩,Z1812,Z2639⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3651,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1392,(R u7 Z1977 7),Z2792⟩,⟨⟨(R Z840 u113 113),Z3839,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1519,(R Z2218 u105 105),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3301,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u117 Z1045 117),Z4078,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1710,(R u112 Z2479 112)⟩,⟨⟨Z527,Z3501,Z527,Z527⟩,⟨Z1204,Z4167,Z1204,Z1204⟩,Z1839,Z2683⟩,⟨⟨(R u7 Z697 7),Z3708,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1422 u91 91),Z2023,(R u117 Z2833 117)⟩,⟨⟨Z878,Z3876,Z878,Z878⟩,Z1543,(R u112 Z2262 112),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3328,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z4098,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1744 u66 66),Z2547⟩,⟨⟨Z567,Z3564,Z567,Z567⟩,(R Z1263 u91 91),Z1880,Z2699⟩,⟨⟨Z735,Z3756,Z735,Z735⟩,Z1468,(R u57 Z2076 57),Z2859⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4022,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1583 u91 91),(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z3102 u122 122)⟩⟩,⟨⟨⟨Z431,Z3382,Z431,Z431⟩,⟨(R u7 Z1130 7),Z4117,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1775,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z610,Z3613,Z610,Z610⟩,Z1303,(R u46 (R u6 Z1923 6) 46),Z2770⟩,⟨⟨Z792,Z3791,Z792,Z792⟩,Z1494,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2896⟩,⟨⟨(R Z975 u52 52),Z4041,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1624,Z2394,(R (R Z3210 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3261 u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1003,(R (R Z4064 u27 27) u91 91),Z1003,Z1003⟩,(R u65 Z1673 65),Z2422⟩,⟨⟨(R Z472 u66 66),Z3443,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R Z1184 u8 8),Z4150,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R (R Z1825 u44 44) u52 52),(R Z2643 u113 113)⟩,⟨⟨(R u70 Z661 70),Z3656,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1396 u27 27),(R u71 Z1991 71),Z2797⟩,⟨⟨Z854,Z3858,Z854,Z854⟩,Z1525,(R u112 Z2250 112),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3305,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),Z4083,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1721,(R u112 (R Z2483 u110 110) 112)⟩,⟨⟨Z538,Z3510,Z538,Z538⟩,Z1216,Z1844,Z2687⟩,⟨⟨(R u7 Z704 7),Z3716,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1426 u91 91),(R u112 Z2042 112),Z2838⟩,⟨⟨Z886,Z3881,Z886,Z886⟩,(R Z1555 u27 27),(R u112 Z2266 112),Z3083⟩⟩,⟨⟨⟨Z391,Z3337,Z391,Z391⟩,⟨(R u70 Z1102 70),Z4102,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1749,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z575,Z3570,Z575,Z575⟩,Z1274,(R u117 Z1886 117),(R u117 Z2742 117)⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3767,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,(R Z1479 u125 125),(R u57 Z2083 57),Z2875⟩,⟨⟨Z937,Z4028,Z937,Z937⟩,Z1589,(R u46 Z2334 46),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3388,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u71 Z1146 71),Z4122,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z618,Z3619,Z618,Z618⟩,(R Z1317 u122 122),(R u70 Z1938 70),(R Z2778 u53 53)⟩,⟨⟨(R u1 Z802 1),Z3817,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,Z2183,Z2900⟩,⟨⟨Z979,Z4046,Z979,Z979⟩,Z1628,Z2399,Z3231⟩⟩⟩,⟨⟨⟨⟨Z187,(R u112 Z3293 112),Z187,Z187⟩,⟨Z1031,(R (R Z4068 u27 27) u91 91),Z1031,Z1031⟩,Z1694,Z2434⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3471,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1190,Z4155,Z1190,Z1190⟩,Z1829,Z2675⟩,⟨⟨(R u70 Z673 70),Z3663,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1414,(R u71 Z1999 71),Z2812⟩,⟨⟨Z863,Z3862,Z863,Z863⟩,Z1530,(R u112 Z2254 112),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u112 Z3309 112),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),Z4088,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1727,(R u112 (R Z2487 u110 110) 112)⟩,⟨⟨(R Z553 u44 44),Z3519,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1234 57),Z1849,Z2691⟩,⟨⟨(R u71 Z720 71),Z3722,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1452,Z2049,(R u117 Z2843 117)⟩,⟨⟨(R Z895 u66 66),Z3886,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1563,Z2273,Z3087⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3352,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z4107,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z590,Z3591,Z590,Z590⟩,(R Z1291 u58 58),(R u117 Z1895 117),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z771,Z3778,Z771,Z771⟩,Z1485,Z2126,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4032,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1611 u64 64),(R u46 Z2339 46),Z3158⟩⟩,⟨⟨⟨Z450,Z3412,Z450,Z450⟩,⟨(R u71 Z1153 71),Z4128,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1794 u67 67),Z2625⟩,⟨⟨(R Z627 u69 69),Z3632,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1321 u122 122),(R u70 Z1950 70),(R u117 Z2783 117)⟩,⟨⟨(R u1 Z809 1),Z3826,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1510,(R (R Z2194 u44 44) u59 59),Z2906⟩,⟨⟨Z987,Z4050,Z987,Z987⟩,Z1636,(R u112 Z2409 112),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3297,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u117 Z1037 117),(R (R Z4074 u27 27) u91 91),(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1701,(R u112 Z2469 112)⟩,⟨⟨Z513,Z3491,Z513,Z513⟩,⟨Z1196,Z4163,Z1196,Z1196⟩,Z1835,Z2679⟩,⟨⟨(R u7 Z688 7),Z3690,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1418,(R u71 Z2004 71),Z2823⟩,⟨⟨Z872,Z3868,Z872,Z872⟩,Z1534,Z2258,(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z368,Z3318,Z368,Z368⟩,⟨(R u70 Z1086 70),Z4092,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1736,(R u57 Z2502 57)⟩,⟨⟨Z560,Z3546,Z560,Z560⟩,(R u121 Z1251 121),Z1863,Z2695⟩,⟨⟨(R u71 Z727 71),Z3746,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,(R u57 Z2067 57),(R u117 Z2847 117)⟩,⟨⟨Z902,Z4018,Z902,Z902⟩,Z1575,(R u46 Z2283 46),Z3097⟩⟩,⟨⟨⟨Z421,Z3375,Z421,Z421⟩,⟨(R u7 Z1124 7),Z4112,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1771 u3 3),Z2586⟩,⟨⟨(R Z601 u5 5),Z3606,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1295 u58 58),(R u6 Z1915 6),Z2765⟩,⟨⟨(R u112 Z778 112),Z3784,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1490,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2888⟩,⟨⟨Z962,Z4036,Z962,Z962⟩,Z1619,(R (R u46 Z2353 46) u48 48),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z457,Z3424,Z457,Z457⟩,⟨Z1163,Z4133,Z1163,Z1163⟩,(R Z1798 u67 67),Z2629⟩,⟨⟨(R u6 Z635 6),Z3641,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1388,(R u7 Z1967 7),(R u117 Z2787 117)⟩,⟨⟨(R u65 Z826 65),Z3830,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1514,Z2205,Z2910⟩,⟨⟨Z994,Z4054,Z994,Z994⟩,Z1640,(R u112 Z2413 112),Z3243⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
