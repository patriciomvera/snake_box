import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2470952 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 68727731888189) (lf 155655) (lf 155655)) (node (lf 89464347826474012186542088) (lf 11274616837) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197744801) (lf 123710025195727)) (node (node (lf 1302673) (lf 3227907) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 12885426193) (lf 16040452267) (lf 16040452267)) (lf 5436416009) (lf 1062977070778040484)) (node (node (lf 120409073885339) (lf 3211569) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524816023605) (lf 131954281152576) (lf 66524816023605) (lf 66524816023605)) (lf 14966989007) (lf 9150666052579047833768)) (node (node (lf 6644097059) (lf 3514795) (lf 6644097059) (lf 6644097059)) (lf 68723570810909) (lf 189124053729352) (lf 16040911055))) (node (node (node (lf 1089541) (lf 1153060608667254972) (lf 1089541) (lf 1089541)) (node (lf 1342097980676988962) (lf 15301640197) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 13356277955) (lf 1843297)) (node (node (lf 1450129) (lf 3178765) (lf 1450129) (lf 1450129)) (node (lf 132503030849705) (lf 16643981329) (lf 132503030849705) (lf 132503030849705)) (lf 1663051) (lf 8781695141208057757862)) (node (node (lf 4093878293) (lf 3211583) (lf 4093878293) (lf 4093878293)) (node (lf 136902151184565) (lf 15435874388) (lf 136902151184565) (lf 136902151184565)) (lf 101553310987325458780586000) (lf 1941613)) (node (node (lf 55528357437477) (lf 3539303) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472861) (lf 121510733373595) (lf 13577312605488510795824))) (node (node (node (lf 1122313) (lf 1153061708313116862) (lf 1122313) (lf 1122313)) (node (lf 7315267629) (lf 12080021511) (lf 7315267629) (lf 7315267629)) (lf 97926681079912863791333380) (lf 1153045214564843680)) (node (node (lf 29139004465171) (lf 3227925) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170915) (lf 136350717116456) (lf 12148170915) (lf 12148170915)) (lf 7315497035) (lf 62129454227497)) (node (node (lf 4228128799) (lf 3162443) (lf 4228128799) (lf 4228128799)) (node (lf 94905178115550791936065562) (lf 138553498501216) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6107603027) (lf 15906676941)) (node (node (lf 6641602578041397330052) (lf 3424627) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705567) (lf 51133398294557) (lf 9445818464107210014896))) (node (node (node (lf 1286277) (lf 141304224686273) (lf 1286277) (lf 1286277)) (node (lf 3288719403) (lf 15435874311) (lf 3288719403) (lf 3288719403)) (lf 13490512067) (lf 1859779)) (node (node (lf 12349243528) (lf 3309861) (lf 12349243528) (lf 12349243528)) (node (lf 11363464594523139899412) (lf 109963645616186) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480325) (lf 136904835915945)) (node (node (lf 10625612834976808796176) (lf 3227993) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1548349) (lf 139654889193596) (lf 1548349) (lf 1548349)) (lf 46734814781461) (lf 69826572574799)) (node (node (lf 11745419427) (lf 3441021) (lf 11745419427) (lf 11745419427)) (lf 140200551866527) (lf 139103322218701) (lf 2039929)))) (node (node (node (node (lf 548899) (lf 1711436586065559612) (lf 548899) (lf 548899)) (node (lf 128105521160359) (lf 12482723845) (lf 128105521160359) (lf 128105521160359)) (lf 7121298999747529801888) (lf 17114603743)) (node (node (lf 1433735) (lf 3326211) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 688145) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 1892455)) (node (node (lf 120409073868947) (lf 3424565) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526453) (lf 13422461000) (lf 12953526453) (lf 12953526453)) (lf 16040714443) (lf 16040960171)) (node (node (lf 12013838499) (lf 3309923) (lf 12013838499) (lf 12013838499)) (lf 106115557187757) (lf 52233044189211) (lf 140203773452495))) (node (node (node (lf 565253) (lf 1720444884832075838) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 16107044869) (lf 11611234467) (lf 11611234467)) (lf 14161600707) (lf 6510321697)) (node (node (lf 1812111379) (lf 3293453) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607913) (lf 17046683665) (lf 132504104607913) (lf 132504104607913)) (lf 113813212455107) (lf 62129454243941)) (node (node (lf 10805813403) (lf 3350935) (lf 10805813403) (lf 10805813403)) (node (lf 12953526441) (lf 17046683732) (lf 12953526441) (lf 12953526441)) (lf 132505178595533) (lf 68727060930637)) (node (node (lf 88255274378863047984037892) (lf 3342701) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401697964) (lf 999920078253867210) (lf 132507192107217))) (node (node (node (lf 7379454313395251101828) (lf 141304359002337) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686315) (lf 12885426183) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 6778806339)) (node (node (lf 10182836931262867980292) (lf 3195163) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466515) (lf 105565196386356) (lf 1466515) (lf 1466515)) (lf 6241755205) (lf 66528037642313)) (node (node (lf 6375858207) (lf 3391821) (lf 6375858207) (lf 6375858207)) (node (lf 105016045559963) (lf 136354743648356) (lf 105016045559963) (lf 105016045559963)) (lf 6107586579) (lf 139104396091621)) (node (node (lf 8412526040113757855876) (lf 3375481) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405487) (lf 68725987057749) (lf 9445818463007429755056))) (node (node (node (lf 1679517) (lf 141303956119745) (lf 1679517) (lf 1679517)) (node (lf 3154468903) (lf 16643981319) (lf 3154468903) (lf 3154468903)) (lf 15503794375) (lf 59930162520101)) (node (node (lf 32437673631771) (lf 3326247) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163571348) (lf 125356808634426) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436465227) (lf 132506789388457)) (node (node (lf 123708011454623) (lf 3391835) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311931) (lf 51132995510293) (lf 13503521126143398363182)) (node (node (lf 8486285992611741450374) (lf 3359103) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1581121) (lf 1135030266232406172) (lf 140754200363192)))) (node (node (node (node (lf 1597573) (lf 141304224653501) (lf 1597573) (lf 1597573)) (node (lf 128104447385737) (lf 13422362629) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933327044768) (lf 14967070927)) (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (node (lf 62126769446959) (lf 15033171985) (lf 62126769446959) (lf 62126769446959)) (lf 128106595147913) (lf 13208364209916567371814)) (node (node (lf 1286173) (lf 3277113) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 126457259802696) (lf 12953526441) (lf 12953526441)) (lf 8781650092566125297862) (lf 16040878251)) (node (node (lf 12013887651) (lf 3424613) (lf 12013887651) (lf 12013887651)) (lf 103916399665309) (lf 104576584825608357357961242) (lf 62129856946281))) (node (node (node (lf 1613957) (lf 14093884496544365527102) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 16912449541) (lf 12550791339) (lf 12550791339)) (lf 1613893) (lf 141302345490641)) (node (node (lf 5570256915) (lf 3244303) (lf 5570256915) (lf 5570256915)) (node (lf 1466419) (lf 105564391079976) (lf 1466419) (lf 1466419)) (lf 13893198019) (lf 66528037642343)) (node (node (lf 10805813397) (lf 3473729) (lf 10805813397) (lf 10805813397)) (node (lf 1531963) (lf 131956025983066) (lf 1531963) (lf 1531963)) (lf 123709085556937) (lf 13429734148748914294828)) (node (node (lf 125905424130211) (lf 3375473) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808193998979228) (lf 990912328639266970) (lf 132507192074417))) (node (node (node (lf 368645) (lf 141304358969537) (lf 368645) (lf 368645)) (node (lf 11879686309) (lf 688135) (lf 11879686309) (lf 11879686309)) (lf 1026932878448541828) (lf 13060754226330580041762)) (node (node (lf 99516339626131) (lf 3178785) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638579237) (lf 123157382692916) (lf 31339638579237) (lf 31339638579237)) (lf 14027432139) (lf 132506789404901)) (node (node (lf 12819095707) (lf 3227987) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276715) (lf 136354877866086) (lf 105015911276715) (lf 105015911276715)) (lf 1728659) (lf 139104396091565)) (node (node (lf 10846892702916925472774) (lf 3473785) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12953575583) (lf 68725718556749) (lf 811091))) (node (node (node (lf 385041) (lf 9482770506747171569856) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 17046683655) (lf 7449468967) (lf 7449468967)) (lf 15503843527) (lf 13134568226422339960868)) (node (node (lf 50031738740763) (lf 3457321) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819308723) (lf 138550948364346) (lf 12819308723) (lf 12819308723)) (lf 5302214727) (lf 136905372803273)) (node (node (lf 15101075617) (lf 3162463) (lf 15101075617) (lf 15101075617)) (lf 68723570860077) (lf 1720518) (lf 16175194319)) (node (node (lf 31339370061863) (lf 3473791) (lf 31339370061863) (lf 31339370061863)) (lf 11806208975238511067168) (lf 53332690034719) (lf 140754200363192)))) (node (node (node (node (lf 1335443) (lf 140754468831420) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123400) (lf 14630469637) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 140202699612319)) (node (node (lf 401425) (lf 3178761) (lf 401425) (lf 401425)) (node (lf 91880723694654925561987088) (lf 15435874321) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 936859236700815496) (lf 131407277777063)) (node (node (lf 6241361947) (lf 3522875) (lf 6241361947) (lf 6241361947)) (node (lf 16711622825) (lf 139651399532616) (lf 16711622825) (lf 16711622825)) (lf 62128917192783) (lf 130857723248810)) (node (node (lf 29139809902627) (lf 3359079) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138605) (lf 122610379350227) (lf 62129722695729))) (node (node (node (lf 581639) (lf 140203773386943) (lf 581639) (lf 581639)) (node (lf 3020251173) (lf 139271) (lf 3020251173) (lf 3020251173)) (lf 55530505183301) (lf 1153045214564942032)) (node (node (lf 14161191059) (lf 3490067) (lf 14161191059) (lf 14161191059)) (node (lf 3959840803) (lf 123156577386536) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 66527500754985)) (node (node (lf 14832345237) (lf 3211591) (lf 14832345237) (lf 14832345237)) (node (lf 94902964506261946789871642) (lf 125359358771296) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 8265082710607389065360) (lf 16980517101)) (node (node (lf 99517413531813) (lf 3482023) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 68725987057755) (lf 141303419347121))) (node (node (node (lf 9887797121271134814212) (lf 141304224751857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906218149) (lf 15033171975) (lf 15906218149) (lf 15906218149)) (lf 56630151028807) (lf 15369789603)) (node (node (lf 152834129715206) (lf 3293473) (lf 152834129715206) (lf 152834129715206)) (node (lf 31339638464533) (lf 136351522422836) (lf 31339638464533) (lf 31339638464533)) (lf 14027432133) (lf 136905372803303)) (node (node (lf 1318945) (lf 3424597) (lf 1318945) (lf 1318945)) (node (lf 855787295844221082) (lf 138554572243056) (lf 855787295844221082) (lf 855787295844221082)) (lf 5704933445) (lf 1957999)) (node (node (lf 127004935774371) (lf 3219847) (lf 127004935774371) (lf 127004935774371)) (lf 12819325103) (lf 139103322218715) (lf 1859795))) (node (node (node (lf 385055) (lf 3162371) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 12080021521) (lf 12819243183) (lf 12819243183)) (lf 5436416071) (lf 130307766132901)) (node (node (lf 102815008792731) (lf 3244331) (lf 102815008792731) (lf 102815008792731)) (node (lf 12752191654) (lf 119859653066816) (lf 12752191654) (lf 12752191654)) (lf 7449731143) (lf 9150666052579048063176)) (node (node (lf 3422855203) (lf 3408225) (lf 3422855203) (lf 3422855203)) (lf 68723839311925) (lf 8120967253) (lf 132507192058031)) (node (node (lf 57728186064937) (lf 1089543) (lf 57728186064937) (lf 57728186064937)) (lf 106115691421857) (lf 69825364451359) (lf 8523833435))))) (node (node (node (node (node (lf 286727) (lf 68726792364093) (lf 286727) (lf 286727)) (node (lf 89464347826477860678582280) (lf 11275378728) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115557105825) (lf 140202833862875)) (node (node (lf 1433745) (lf 3260675) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 12886089792) (lf 12819226791) (lf 12819226791)) (lf 7047028745) (lf 1044961022799544484)) (node (node (lf 102815008776339) (lf 3260721) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279119913) (lf 136352327729216) (lf 66524279119913) (lf 66524279119913)) (lf 16040730831) (lf 9150666052578913616040)) (node (node (lf 6644129827) (lf 3539297) (lf 6644129827) (lf 6644129827)) (lf 95507501207548606221221916) (lf 189124053827656) (lf 16040911023))) (node (node (node (lf 73733) (lf 2089087) (lf 73733) (lf 73733)) (node (lf 102816082665643) (lf 15301910628) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 6510338141)) (node (node (lf 1712273) (lf 3195149) (lf 1712273) (lf 1712273)) (node (lf 132504104607919) (lf 16644186232) (lf 132504104607919) (lf 132504104607919)) (lf 43435877294147) (lf 1044962122311188646)) (node (node (lf 6241361941) (lf 3277119) (lf 6241361941) (lf 6241361941)) (node (lf 12416622761) (lf 16107044948) (lf 12416622761) (lf 12416622761)) (lf 101553901283135817486237712) (lf 68727060930661)) (node (node (lf 55528894308389) (lf 3178861) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 122610245066955) (lf 13577312605488242360368))) (node (node (node (lf 9740061023700435124228) (lf 140203706269886) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4094009381) (lf 12080701492) (lf 4094009381) (lf 4094009381)) (lf 112713432342723) (lf 1153045214430625952)) (node (node (lf 46731190509587) (lf 3277077) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148170899) (lf 138549740404776) (lf 12148170899) (lf 12148170899)) (lf 5436448837) (lf 66527500738633)) (node (node (lf 6375612447) (lf 3195211) (lf 6375612447) (lf 6375612447)) (node (lf 94905178124557991190806554) (lf 139653010145376) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 5704933443) (lf 15906676909)) (node (node (lf 8412490009117514285188) (lf 3473779) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11732417495893935505438) (lf 68725718605901) (lf 8892402629997261095088))) (node (node (node (lf 1417349) (lf 141304224555201) (lf 1417349) (lf 1417349)) (node (lf 3288719399) (lf 15436144742) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 1859747)) (node (node (lf 12349341832) (lf 3211559) (lf 12349341832) (lf 12349341832)) (node (lf 11363464596172608667668) (lf 12482936890) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 128108608430249)) (node (node (lf 10625756950164884652048) (lf 3277145) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 35738222026805) (lf 6241820741) (lf 69826572574767)) (node (node (lf 127005338427555) (lf 3473789) (lf 127005338427555) (lf 127005338427555)) (lf 17114325167) (lf 139103322218653) (lf 206716307046456)))) (node (node (node (node (lf 9518817198302440767492) (lf 14020088513050138345532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402121) (lf 12483338298) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595545776) (lf 15101321375)) (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 1187924) (lf 1450033) (lf 1450033)) (lf 110514274869385) (lf 61029942616163)) (node (node (lf 837756402579759250) (lf 3473717) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622761) (lf 119860189937736) (lf 12416622761) (lf 12416622761)) (lf 14966972615) (lf 15906660523)) (node (node (lf 11476983971) (lf 3342691) (lf 11476983971) (lf 11476983971)) (lf 106115557187741) (lf 51133398278171) (lf 140203773452463))) (node (node (node (lf 1122437) (lf 1720444884831944766) (lf 1122437) (lf 1122437)) (node (lf 12550774955) (lf 16107217008) (lf 12550774955) (lf 12550774955)) (lf 15235342531) (lf 12986944728738600452128)) (node (node (lf 3422724115) (lf 3326221) (lf 3422724115) (lf 3422724115)) (node (lf 7084346957107568115856) (lf 17046839422) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13893214411) (lf 66527500755045)) (node (node (lf 10537361557) (lf 3375425) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184553) (lf 123159932829786) (lf 136902151184553) (lf 136902151184553)) (lf 123709085573321) (lf 68727060930605)) (node (node (lf 88255274414894044026257412) (lf 3285391) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9298023808194401697948) (lf 8191345281055680184474) (lf 132507192107185))) (node (node (node (lf 237585) (lf 141304359002305) (lf 237585) (lf 237585)) (node (lf 11611234469) (lf 12886007872) (lf 11611234469) (lf 11611234469)) (lf 918844288368394372) (lf 6778806307)) (node (node (lf 10182981046450943836164) (lf 3244315) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 109963242962996) (lf 12550824099) (lf 12550824099)) (lf 7315497029) (lf 66528037642281)) (node (node (lf 10805829787) (lf 3178833) (lf 10805829787) (lf 10805829787)) (node (lf 103916399648939) (lf 138553766936676) (lf 103916399648939) (lf 103916399648939)) (lf 12470404363979179180050) (lf 132507057823949)) (node (node (lf 1368103) (lf 3408249) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 53332555767837) (lf 1007715))) (node (node (node (lf 1679533) (lf 141303419248833) (lf 1679533) (lf 1679533)) (node (lf 4228243499) (lf 16644104312) (lf 4228243499) (lf 4228243499)) (lf 13893165251) (lf 13134568226422340206660)) (node (node (lf 50029859676187) (lf 3375401) (lf 50029859676187) (lf 50029859676187)) (node (lf 828761849185206420) (lf 126456320278586) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436465223) (lf 136904835899593)) (node (node (lf 12953329821) (lf 3440987) (lf 12953329821) (lf 12953329821)) (lf 33539064504365) (lf 12544200348022960848916) (lf 13503584176538181550126)) (node (node (lf 1384489) (lf 3383707) (lf 1384489) (lf 1384489)) (lf 11806208975238779568176) (lf 1826911) (lf 17181909176)))) (node (node (node (node (lf 1204359) (lf 141304224522429) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 13422862408) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602263833815416992) (lf 17114587355)) (node (node (lf 927837191354318982) (lf 3514795) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62125695672361) (lf 15033573472) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035269) (lf 13208337187768711561254)) (node (node (lf 2214830107) (lf 3359035) (lf 2214830107) (lf 2214830107)) (node (lf 1581241) (lf 131954818023496) (lf 1581241) (lf 1581241)) (lf 1712209) (lf 16040681643)) (node (node (lf 15235113123) (lf 3457381) (lf 15235113123) (lf 15235113123)) (lf 139100906021045) (lf 104576584825608357357895706) (lf 62129856946257))) (node (node (node (lf 73735) (lf 141304358887647) (lf 73735) (lf 73735)) (node (lf 12550758563) (lf 16912523388) (lf 12550758563) (lf 12550758563)) (lf 55530236715075) (lf 123710025113761)) (node (node (lf 82814444134824463330082835) (lf 3260687) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3959857203) (lf 109962437656616) (lf 3959857203) (lf 3959857203)) (lf 14698537163) (lf 62129454243913)) (node (node (lf 12684894365) (lf 3522881) (lf 12684894365) (lf 12684894365)) (node (lf 34638710399003) (lf 136354072559706) (lf 34638710399003) (lf 34638710399003)) (lf 132505178579145) (lf 13429788193594314162220)) (node (node (lf 99517413499043) (lf 3408241) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 999919527894007962) (lf 141303419363537))) (node (node (node (lf 368669) (lf 141304358904033) (lf 368669) (lf 368669)) (node (lf 12685025453) (lf 1106004) (lf 12685025453) (lf 12685025453)) (lf 1026932878649892996) (lf 15504023779)) (node (node (lf 12147990677) (lf 3211553) (lf 12147990677) (lf 12147990677)) (node (lf 33538661834789) (lf 125356405981236) (lf 33538661834789) (lf 33538661834789)) (lf 13758980293) (lf 136904835916005)) (node (node (lf 14966579355) (lf 3277139) (lf 14966579355) (lf 14966579355)) (node (lf 105015911211163) (lf 138553901154406) (lf 105015911211163) (lf 105015911211163)) (lf 14698569923) (lf 139104127590605)) (node (node (lf 10847144907794593103878) (lf 3506553) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 17114341567) (lf 68725718556701) (lf 811059))) (node (node (node (lf 647185) (lf 9482770506746634698944) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 17046757502) (lf 7449600047) (lf 7449600047)) (lf 8486430125394151096454) (lf 130307766132963)) (node (node (lf 50031738707987) (lf 3522857) (lf 50031738707987) (lf 50031738707987)) (node (lf 104465954128038) (lf 139650460008506) (lf 104465954128038) (lf 104465954128038)) (lf 6375989323) (lf 136905372803241)) (node (node (lf 8265006124671624773776) (lf 3277151) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860061) (lf 1818822) (lf 16175194287)) (node (node (lf 31339370061861) (lf 3506559) (lf 31339370061861) (lf 31339370061861)) (lf 11806208974138999439392) (lf 69825498701903) (lf 8523849851)))) (node (node (node (node (lf 1597587) (lf 140754468700348) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034107016) (lf 14630821978) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644342851) (lf 17114587343)) (node (node (lf 663569) (lf 3211529) (lf 663569) (lf 663569)) (node (lf 91882494582086001678942224) (lf 15436226662) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1044945627757707400) (lf 131407143297191)) (node (node (lf 2214830101) (lf 3277117) (lf 2214830101) (lf 2214830101)) (node (lf 2039993) (lf 14630469716) (lf 2039993) (lf 2039993)) (lf 62127843418185) (lf 130857723052202)) (node (node (lf 55528088969251) (lf 3408231) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138589) (lf 122610379350219) (lf 13577312605488510992464))) (node (node (node (lf 1122439) (lf 140754603065566) (lf 1122439) (lf 1122439)) (node (lf 7315234859) (lf 1187975) (lf 7315234859) (lf 7315234859)) (lf 55531042054213) (lf 1013431976714698912)) (node (node (lf 14161240211) (lf 3522835) (lf 14161240211) (lf 14161240211)) (node (lf 3959840787) (lf 125355600674856) (lf 3959840787) (lf 3959840787)) (lf 5436448843) (lf 57731273269289)) (node (node (lf 14832607389) (lf 3227975) (lf 14832607389) (lf 14832607389)) (node (lf 94905178124558541550665770) (lf 126458870415456) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8855378520966094717072) (lf 16175177933)) (node (node (lf 125905692598437) (lf 3539313) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956079) (lf 53332555816989) (lf 132507057660081))) (node (node (node (lf 1286289) (lf 141304224751841) (lf 1286289) (lf 1286289)) (node (lf 15906349229) (lf 15033491552) (lf 15906349229) (lf 15906349229)) (lf 56630151012419) (lf 1892579)) (node (node (lf 101165808386184) (lf 3178789) (lf 101165808386184) (lf 101165808386184)) (node (lf 11363464596172608782372) (lf 138550545711156) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832771277) (lf 132506789404873)) (node (node (lf 35736342749213) (lf 3473749) (lf 35736342749213) (lf 35736342749213)) (node (lf 855787295844155546) (lf 139654083887216) (lf 855787295844155546) (lf 855787295844155546)) (lf 5704933397) (lf 69826572574823)) (node (node (lf 11745435815) (lf 3375485) (lf 11745435815) (lf 11745435815)) (lf 12819325087) (lf 123709890977949) (lf 1859763))) (node (node (node (lf 647199) (lf 3187075) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 12080783412) (lf 16040468655) (lf 16040468655)) (lf 44535120453641) (lf 128108474179749)) (node (node (lf 120407194837147) (lf 3260715) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752142502) (lf 123158187999296) (lf 12752142502) (lf 12752142502)) (lf 7449862223) (lf 9150666052579048063144)) (node (node (lf 6644080675) (lf 3440993) (lf 6644080675) (lf 6644080675)) (lf 68723839311917) (lf 8120868937) (lf 140203907735759)) (node (node (lf 89462576903014139050622984) (lf 1106053) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744829) (lf 12913153249393756454942) (lf 8523833403))))) (node (node (node (node (node (lf 286739) (lf 1711436586065690716) (lf 286739) (lf 286739)) (node (lf 89464347826477860678565896) (lf 12080021509) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197728417) (lf 123710025195679)) (node (node (lf 1695889) (lf 3285391) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 13422362641) (lf 16040452263) (lf 16040452263)) (lf 99135754491495030974873608) (lf 1062975421309026468)) (node (node (lf 120407194820755) (lf 3375413) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524816023593) (lf 138551351017536) (lf 66524816023593) (lf 66524816023593)) (lf 13893198023) (lf 16040960227)) (node (node (lf 11208532131) (lf 3162467) (lf 11208532131) (lf 11208532131)) (lf 95509714830349899919622172) (lf 1549304248956256328) (lf 17114718415))) (node (node (node (lf 172037) (lf 69826438225983) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 15435874309) (lf 11745468587) (lf 11745468587)) (lf 15235326147) (lf 53332690051153)) (node (node (lf 1204243) (lf 3244301) (lf 1204243) (lf 1204243)) (node (lf 106114751766697) (lf 16912449553) (lf 106114751766697) (lf 106114751766697)) (lf 50032947060803) (lf 1071983720075411622)) (node (node (lf 6241624093) (lf 3309887) (lf 6241624093) (lf 6241624093)) (node (lf 136901614280873) (lf 16643981396) (lf 136901614280873) (lf 136901614280873)) (lf 114912858317001) (lf 62129722662989)) (node (node (lf 55528894341157) (lf 3195245) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 122610245001371) (lf 13577312604388730732592))) (node (node (node (lf 9740205138888510980100) (lf 141304359002361) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315234853) (lf 12482723847) (lf 7315234853) (lf 7315234853)) (lf 125907571876035) (lf 1859683)) (node (node (lf 46732801122323) (lf 3227927) (lf 46732801122323) (lf 46732801122323)) (node (lf 1532083) (lf 139649252048936) (lf 1532083) (lf 1532083)) (lf 6241787981) (lf 66527500738601)) (node (node (lf 4228112411) (lf 3244363) (lf 4228112411) (lf 4228112411)) (node (lf 105016045559987) (lf 126459138850916) (lf 105016045559987) (lf 105016045559987)) (lf 5704933395) (lf 16980484301)) (node (node (lf 8412526037914533249156) (lf 3539315) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11732696719070832476190) (lf 68725718605853) (lf 9445818464107209818288))) (node (node (node (lf 1679493) (lf 141303956250849) (lf 1679493) (lf 1679493)) (node (lf 4228259887) (lf 16107044871) (lf 4228259887) (lf 4228259887)) (lf 13893181639) (lf 1876069)) (node (node (lf 101165808386184) (lf 3227943) (lf 101165808386184) (lf 101165808386184)) (node (lf 103915996995749) (lf 119859250413626) (lf 103915996995749) (lf 103915996995749)) (lf 8707854109071898132676) (lf 136905372803301)) (node (node (lf 12953329823) (lf 3293529) (lf 12953329823) (lf 12953329823)) (lf 35738222026797) (lf 6241820693) (lf 69826438291535)) (node (node (lf 15503515811) (lf 3506557) (lf 15503515811) (lf 15503515811)) (lf 17114325151) (lf 1008927827197264028) (lf 141303956185273)))) (node (node (node (node (lf 1204357) (lf 1711436585126035516) (lf 1204357) (lf 1204357)) (node (lf 128104984289445) (lf 12885426181) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595545760) (lf 140202833862863)) (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 35737416622121) (lf 14630469649) (lf 35737416622121) (lf 35737416622121)) (lf 128107132035271) (lf 61029808365607)) (node (node (lf 981871590655615122) (lf 3522869) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515701) (lf 123158724870216) (lf 1515701) (lf 1515701)) (lf 16040714439) (lf 15906463915)) (node (node (lf 12013854883) (lf 3375461) (lf 12013854883) (lf 12013854883)) (lf 139101174472891) (lf 52232909905947) (lf 9372026984762097385646))) (node (node (node (lf 1220741) (lf 14093884496544365527102) (lf 1220741) (lf 1220741)) (node (lf 102816082649251) (lf 16643981317) (lf 102816082649251) (lf 102816082649251)) (lf 14161633475) (lf 141302345490653)) (node (node (lf 5570207763) (lf 3162383) (lf 5570207763) (lf 5570207763)) (node (lf 8855234388183685070992) (lf 98967321215016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13758980291) (lf 57731273498697)) (node (node (lf 12684861595) (lf 3408193) (lf 12684861595) (lf 12684861595)) (node (lf 16711688377) (lf 125358956118106) (lf 16711688377) (lf 16711688377)) (lf 132505178595529) (lf 68726792429645)) (node (node (lf 95119098552483) (lf 3309935) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401632412) (lf 999920078253867162) (lf 141303419363561))) (node (node (node (lf 368657) (lf 141304358969585) (lf 368657) (lf 368657)) (node (lf 12684992683) (lf 13422362631) (lf 12684992683) (lf 12684992683)) (lf 8412634141899923931268) (lf 6913024067)) (node (node (lf 10537312403) (lf 3277083) (lf 10537312403) (lf 10537312403)) (node (lf 12550824083) (lf 12080283700) (lf 12550824083) (lf 12550824083)) (lf 7315628109) (lf 62129453998121)) (node (node (lf 12819112095) (lf 3211601) (lf 12819112095) (lf 12819112095)) (node (lf 103916399648923) (lf 139653278580836) (lf 103916399648923) (lf 103916399648923)) (lf 1794259) (lf 132507057823917)) (node (node (lf 56627600613411) (lf 3424633) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117051) (lf 68725987057741) (lf 1007699))) (node (node (node (lf 918828892453732484) (lf 9482770506747171700960) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7449468971) (lf 16912449543) (lf 7449468971) (lf 7449468971)) (lf 127007486173379) (lf 13134568226422340206628)) (node (node (lf 32437539397651) (lf 3408169) (lf 32437539397651) (lf 32437539397651)) (node (lf 846776247694688404) (lf 131953878499386) (lf 846776247694688404) (lf 846776247694688404)) (lf 6376005711) (lf 136904835899561)) (node (node (lf 15100813469) (lf 3490139) (lf 15100813469) (lf 15100813469)) (lf 33539064504349) (lf 14899888326) (lf 16175194343)) (node (node (lf 26940786663461) (lf 3408255) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238779568160) (lf 53332690034767) (lf 16712007864)))) (node (node (node (node (lf 1335431) (lf 139104127525053) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 688133) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 14967070879)) (node (node (lf 139273) (lf 3547567) (lf 139273) (lf 139273)) (node (lf 62126769446957) (lf 15301640209) (lf 62126769446957) (lf 62126769446957)) (lf 128107132035209) (lf 13208364209916567142438)) (node (node (lf 1946378261) (lf 3391803) (lf 1946378261) (lf 1946378261)) (node (lf 16711688377) (lf 136352864600136) (lf 16711688377) (lf 16711688377)) (lf 53331750412365) (lf 15235375275)) (node (node (lf 8338730055520019054755) (lf 3506533) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021037) (lf 104576584816600607743361050) (lf 62129856946225))) (node (node (node (lf 188423) (lf 141304358887615) (lf 188423) (lf 188423)) (node (lf 837765199746654370) (lf 17046683653) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530505150531) (lf 141302345490593)) (node (node (lf 10403094675) (lf 3293455) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 11274977320) (lf 3557187619) (lf 3557187619)) (lf 14698504387) (lf 62129454243881)) (node (node (lf 14832378013) (lf 3547567) (lf 14832378013) (lf 14832378013)) (node (lf 33539064487963) (lf 138553095848026) (lf 33539064487963) (lf 33539064487963)) (lf 132506252353741) (lf 13429788191944442740780)) (node (node (lf 125905692565667) (lf 3441009) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244527) (lf 1810525) (lf 141303419347177))) (node (node (node (lf 630813) (lf 141304358904001) (lf 630813) (lf 630813)) (node (lf 15906250925) (lf 14630469639) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 1876195)) (node (node (lf 810733704834072708) (lf 3244321) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33538661834773) (lf 126455917625396) (lf 33538661834773) (lf 33538661834773)) (lf 14832738507) (lf 128108608659657)) (node (node (lf 14966841503) (lf 3375445) (lf 14966841503) (lf 14966841503)) (node (lf 102816351084699) (lf 139653412798566) (lf 102816351084699) (lf 102816351084699)) (lf 14698569875) (lf 139104127590573)) (node (node (lf 96218610196643) (lf 3539321) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117039) (lf 105180088500219139439820828) (lf 679987))) (node (node (node (lf 253959) (lf 9482770504547611443392) (lf 253959) (lf 253959)) (node (lf 11879702699) (lf 11274616849) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 128108474425541)) (node (node (lf 10404224882845128286226) (lf 3162411) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12752191666) (lf 109964048269376) (lf 12752191666) (lf 12752191666)) (lf 7449731147) (lf 132506789159081)) (node (node (lf 2617548835) (lf 3318163) (lf 2617548835) (lf 2617548835)) (lf 35738221977645) (lf 14899888326) (lf 140203907735783)) (node (node (lf 57727649128485) (lf 3539327) (lf 57727649128485) (lf 57727649128485)) (lf 106115691421881) (lf 69825498701855) (lf 8389615707)))) (node (node (node (node (lf 1597603) (lf 1153060608667254972) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 15033171973) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 17114587295)) (node (node (lf 1187977) (lf 3227913) (lf 1187977) (lf 1187977)) (node (lf 91882494649641645491191824) (lf 16107044881) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1044949476249747592) (lf 1071984270166999238)) (node (node (lf 4093911069) (lf 3309885) (lf 4093911069) (lf 4093911069)) (node (lf 106115288703145) (lf 15033172052) (lf 106115288703145) (lf 106115288703145)) (lf 62128917192781) (lf 129757540335786)) (node (node (lf 55528894275619) (lf 3424615) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472885) (lf 122610379350171) (lf 13577312605488510992432))) (node (node (node (lf 1368199) (lf 140754603065534) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 11274616839) (lf 3288703013) (lf 3288703013)) (lf 55531042086981) (lf 1153045214564941984)) (node (node (lf 945853788618653843) (lf 3178773) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1482931) (lf 126455112319016) (lf 1482931) (lf 1482931)) (lf 5167996997) (lf 66528037642341)) (node (node (lf 1302559) (lf 3342663) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 131956428636256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8855446076609906966672) (lf 16175177901)) (node (node (lf 125906229469349) (lf 3359091) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956063) (lf 51133398294605) (lf 132506789224625))) (node (node (node (lf 1417361) (lf 141304224751809) (lf 1417361) (lf 1417361)) (node (lf 8707709976289488486564) (lf 15301640199) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027628456416746422278) (lf 15504007363)) (node (node (lf 10738630792) (lf 3195173) (lf 10738630792) (lf 10738630792)) (node (lf 11363464596172608782356) (lf 139650057355316) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906513101) (lf 132506789404841)) (node (node (lf 53330676293663) (lf 3490133) (lf 53330676293663) (lf 53330676293663)) (node (lf 846779546229620890) (lf 138555109113976) (lf 846779546229620890) (lf 846779546229620890)) (lf 51132995625029) (lf 62129856897103)) (node (node (lf 127005338443943) (lf 3391869) (lf 127005338443943) (lf 127005338443943)) (lf 17114325179) (lf 139103053766861) (lf 1728691))) (node (node (node (lf 647215) (lf 3195139) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 12482723857) (lf 11745452199) (lf 11745452199)) (lf 5436416069) (lf 130307497435301)) (node (node (lf 102814874558611) (lf 3309867) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515577) (lf 125357211287616) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 8855486620552901755048)) (node (node (lf 2886000675) (lf 3473761) (lf 2886000675) (lf 2886000675)) (lf 68723839311901) (lf 8120967241) (lf 140203907735727)) (node (node (lf 89464347826477860678582308) (lf 1089553) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691323553) (lf 12913288357932668928030) (lf 8255135803))))) (node (node (node (node (node (lf 548883) (lf 1711436586065690684) (lf 548883) (lf 548883)) (node (lf 97318121824393) (lf 12080685108) (lf 97318121824393) (lf 97318121824393)) (lf 106115288670369) (lf 15101321423)) (node (node (lf 1302663) (lf 3293443) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 13422960712) (lf 16040583343) (lf 16040583343)) (lf 114912455614661) (lf 1062977070777794724)) (node (node (lf 120409073901723) (lf 3391797) (lf 120409073901723) (lf 120409073901723)) (node (lf 1405189058732695592) (lf 139650862661696) (lf 1405189058732695592) (lf 1405189058732695592)) (lf 14966972619) (lf 16040960203)) (node (node (lf 11476967587) (lf 3228003) (lf 11476967587) (lf 11476967587)) (lf 106115557187765) (lf 1794139) (lf 17114718383))) (node (node (node (lf 303109) (lf 1720444884832075870) (lf 303109) (lf 303109)) (node (lf 102815948431523) (lf 15436128358) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 6510338129)) (node (node (lf 1543675923) (lf 3260685) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 16912621692) (lf 132504104607917) (lf 132504104607917)) (lf 1486230763086635074) (lf 1908841)) (node (node (lf 85837127663781805736280084) (lf 3326271) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16711622837) (lf 16912449620) (lf 16711622837) (lf 16711622837)) (lf 123709085573325) (lf 62129722662957)) (node (node (lf 88253503491431971867082756) (lf 3309933) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084401006900703232156) (lf 120410684874907) (lf 141303419363565))) (node (node (node (lf 13490266249) (lf 141304359002353) (lf 13490266249) (lf 13490266249)) (node (lf 7315365933) (lf 12483354682) (lf 7315365933) (lf 7315365933)) (lf 125907840311491) (lf 6913040483)) (node (node (lf 46732801187861) (lf 3162395) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466531) (lf 102266661453876) (lf 1466531) (lf 1466531)) (lf 7315529805) (lf 57731139051561)) (node (node (lf 6375596059) (lf 3342667) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559979) (lf 131956697071716) (lf 105016045559979) (lf 105016045559979)) (lf 6107586627) (lf 16980484269)) (node (node (lf 8412526040113556504708) (lf 3252619) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953575611) (lf 53332555767885) (lf 9445818464106941382832))) (node (node (node (lf 1417373) (lf 141303956250817) (lf 1417373) (lf 1417373)) (node (lf 7449485359) (lf 16107233392) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 59930430972003)) (node (node (lf 1269787) (lf 3309863) (lf 1269787) (lf 1269787)) (node (lf 846777897163571364) (lf 123157785346106) (lf 846777897163571364) (lf 846777897163571364)) (lf 1695823) (lf 132506789388489)) (node (node (lf 15100813471) (lf 3359067) (lf 15100813471) (lf 15100813471)) (lf 35738222026781) (lf 5704818709) (lf 69826438291503)) (node (node (lf 15503581351) (lf 3539325) (lf 15503581351) (lf 15503581351)) (lf 9371810785588751483038) (lf 1135028616763637916) (lf 17181909224)))) (node (node (node (node (lf 1335429) (lf 141304224653533) (lf 1335429) (lf 1335429)) (node (lf 128105521160357) (lf 12885991488) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595480224) (lf 140202833862815)) (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 62125695688745) (lf 14630920282) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614601) (lf 13208364209916567371846)) (node (node (lf 981886983818403986) (lf 3178809) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622837) (lf 125357748158536) (lf 16711622837) (lf 16711622837)) (lf 16040845519) (lf 16040878283)) (node (node (lf 15235080355) (lf 3391845) (lf 15235080355) (lf 15235080355)) (lf 103916399665325) (lf 104576584825608357357961290) (lf 1974385))) (node (node (node (lf 1351813) (lf 1720444884026638398) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 16644087928) (lf 11745452195) (lf 11745452195)) (lf 8338874188302428700867) (lf 123710025212065)) (node (node (lf 3422773267) (lf 3211535) (lf 3422773267) (lf 3422773267)) (node (lf 8855301943827497320592) (lf 102265856147496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14698520779) (lf 57731273498665)) (node (node (lf 14832345243) (lf 3440961) (lf 14832345243) (lf 14832345243)) (node (lf 16711622825) (lf 126458467762266) (lf 16711622825) (lf 16711622825)) (lf 132506252353743) (lf 68726792429613)) (node (node (lf 99517145063587) (lf 3342703) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 999920078253801626) (lf 132507192074449))) (node (node (node (lf 630801) (lf 141304358969569) (lf 630801) (lf 630801)) (node (lf 15906218155) (lf 13422878792) (lf 15906218155) (lf 15906218155)) (lf 1026930679425286276) (lf 6913024035)) (node (node (lf 12147925139) (lf 3490077) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 119858847760436) (lf 1482805) (lf 1482805)) (lf 100344827939109294114947140) (lf 66527500509225)) (node (node (lf 14966595743) (lf 3342673) (lf 14966595743) (lf 14966595743)) (node (lf 103916399583387) (lf 131956831289446) (lf 103916399583387) (lf 103916399583387)) (lf 1728707) (lf 139104396091597)) (node (node (lf 56628003282983) (lf 3449251) (lf 56628003282983) (lf 56628003282983)) (lf 12953575599) (lf 68725987057693) (lf 1007667))) (node (node (node (lf 253969) (lf 9482770506747171700928) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 16912539772) (lf 4228243495) (lf 4228243495)) (lf 15503777987) (lf 13134550210374361710628)) (node (node (lf 50031738724379) (lf 3424553) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163456660) (lf 136351925076026) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449747535) (lf 128108474212521)) (node (node (lf 123708011454621) (lf 3277149) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860085) (lf 1818834) (lf 17114734831)) (node (node (lf 31338833174565) (lf 3441023) (lf 31338833174565) (lf 31338833174565)) (lf 11806208975238779502624) (lf 69825498701915) (lf 140754200363192)))) (node (node (node (node (lf 1597575) (lf 140754468831452) (lf 1597575) (lf 1597575)) (node (lf 8560118005452542083208) (lf 1089620) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 140202699612367)) (node (node (lf 270353) (lf 3383707) (lf 270353) (lf 270353)) (node (lf 62126769446953) (lf 15302008932) (lf 62126769446953) (lf 62126769446953)) (lf 1044949476249747652) (lf 128108608643271)) (node (node (lf 4093878299) (lf 3440955) (lf 4093878299) (lf 4093878299)) (node (lf 1515689) (lf 138551887888456) (lf 1515689) (lf 1515689)) (lf 62127843434569) (lf 130857723248842)) (node (node (lf 1351717) (lf 3539301) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 104576584825607806998102042) (lf 62129856913489))) (node (node (node (lf 319495) (lf 141304358756543) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 17046741118) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 123709890896033)) (node (node (lf 12013707411) (lf 3326223) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 119858042454056) (lf 3557187603) (lf 3557187603)) (lf 981897982156300482) (lf 66527500755017)) (node (node (lf 12684861589) (lf 3195205) (lf 12684861589) (lf 12684861589)) (node (lf 34638576115739) (lf 139652607492186) (lf 34638576115739) (lf 34638576115739)) (lf 132506252353737) (lf 16175177957)) (node (node (lf 125906229436579) (lf 3457393) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244511) (lf 53332555817045) (lf 132507057856689))) (node (node (node (lf 630829) (lf 141304358772929) (lf 630829) (lf 630829)) (node (lf 12684992677) (lf 14630838362) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 15369789635)) (node (node (lf 1252017190627065862) (lf 3277089) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 29140480991253) (lf 131953475846196) (lf 29140480991253) (lf 29140480991253)) (lf 15906480331) (lf 128108608659625)) (node (node (lf 999903581619609754) (lf 3391829) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 855787295844221098) (lf 136355548954736) (lf 855787295844221098) (lf 855787295844221098)) (lf 6241820755) (lf 9298240007367613317292)) (node (node (lf 11342766243) (lf 3187075) (lf 11342766243) (lf 11342766243)) (lf 140200686117023) (lf 123709890977997) (lf 1666398938913718322))) (node (node (node (lf 647175) (lf 9482761497348356702400) (lf 647175) (lf 647175)) (node (lf 11879702695) (lf 11275477032) (lf 11879702695) (lf 11879702695)) (lf 44535120453701) (lf 130307766132933)) (node (node (lf 10404368998033204142098) (lf 3195179) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12349489318) (lf 12885590080) (lf 12349489318) (lf 12349489318)) (lf 6375989319) (lf 136904835670185)) (node (node (lf 2885984291) (lf 3342687) (lf 2885984291) (lf 2885984291)) (lf 35738221977629) (lf 6510256201) (lf 132507192058063)) (node (node (lf 57728185999397) (lf 57349) (lf 57728185999397) (lf 57728185999397)) (lf 106115691421873) (lf 69825364451407) (lf 8389615675)))) (node (node (node (node (lf 873787397950718084) (lf 139104060407996) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 32438613270563) (lf 15033475168) (lf 32438613270563) (lf 32438613270563)) (lf 6644392003) (lf 9371954918371161129118)) (node (node (lf 1319057) (lf 3293449) (lf 1319057) (lf 1319057)) (node (lf 106114751783081) (lf 16107315312) (lf 106114751783081) (lf 106114751783081)) (lf 1044949476249731208) (lf 1071984270166999206)) (node (node (lf 6241394717) (lf 3162431) (lf 6241394717) (lf 6241394717)) (node (lf 12953526453) (lf 15301640276) (lf 12953526453) (lf 12953526453)) (lf 62128917192777) (lf 130857051963562)) (node (node (lf 29140078370853) (lf 3457383) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 121510733439179) (lf 111225344864161882050265136))) (node (node (node (lf 1630343) (lf 140754602934462) (lf 1630343) (lf 1630343)) (node (lf 4094042157) (lf 11275395112) (lf 4094042157) (lf 4094042157)) (lf 97926090784102505085681668) (lf 9445746397716005126304)) (node (node (lf 1220629) (lf 3195157) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 131952670539816) (lf 12550840499) (lf 12550840499)) (lf 6241755211) (lf 62129454227529)) (node (node (lf 2214846491) (lf 3457353) (lf 2214846491) (lf 2214846491)) (node (lf 94905178124558541550600218) (lf 136354475212896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1728595) (lf 16980484325)) (node (node (lf 125906229502117) (lf 3391859) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 68725718605909) (lf 9445818464107210014928))) (node (node (node (lf 1679505) (lf 141304224686305) (lf 1679505) (lf 1679505)) (node (lf 1433647) (lf 15301927012) (lf 1433647) (lf 1433647)) (lf 12027736546106338197510) (lf 15504007331)) (node (node (lf 12349341844) (lf 3227941) (lf 12349341844) (lf 12349341844)) (node (lf 11363446580124630417428) (lf 105565599039546) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738501) (lf 136904835915977)) (node (node (lf 53330676293661) (lf 3178841) (lf 53330676293661) (lf 53330676293661)) (node (lf 855786745484361882) (lf 139654620758136) (lf 855786745484361882) (lf 855786745484361882)) (lf 51132995624981) (lf 62129856897071)) (node (node (lf 15503532199) (lf 3416479) (lf 15503532199) (lf 15503532199)) (lf 140200551866543) (lf 139103053766813) (lf 15168323762))) (node (node (node (lf 9961593105864873607174) (lf 3219847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819226795) (lf 12483436602) (lf 12819226795) (lf 12819226795)) (lf 44535120437257) (lf 1062977070778040516)) (node (node (lf 120407060603027) (lf 3178801) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953542185) (lf 126456722931776) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 9150634525732254580904)) (node (node (lf 3422871587) (lf 3490145) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 189122443116616) (lf 17114718439)) (node (node (lf 89464347790445215167578120) (lf 1187973) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197744817) (lf 15101321435) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p2470952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24a5ddc84d10752ee64cc88eb93d623aa5d4c4d7102d0d363ee834d0b592e9e3bd884710752dde4c78b7193be272a4cfc9b9133d185e0cb86848693185c5a1834916ee1c4c11882331526296c50f8b7117422e9c0494ba187c2187442146178c2e2d045bb8349046208cc1158a9314b6287c3fc8ba9165612d425984af1742007c049806d02120b342ef8baa8c2f2ddc1a48231046608ac5498a5b143e1fcc3fa8b43165612d425984af1742007c049806d0c2e042416683e102760d625d5c35902aa16b230bcb77069208c41198a9314b6287c3f987f516862cac25a8617003e2e9608485ac96ef0d241198a5b143e2dc45bb4b979122264a5bbc349046208ac5498a5b143e2ddc5d28b430fe61fe45a08b2b020e04240808093172e2e3403687170bba143c2d44ba596ee0d24118822b1526296c50f8bab16821fd459581070212040430b8ba5172e01b42d48bad89c61c5a5d5c34916ee0d545d68bb906922ddc1aa8bab0e221f7a5d5c3491526287c0978353171a08c452d8717172e210c0818bba96ef2f041a48bad175616cc59587f916861fd45a08bbd16ee203c41d4b7797820d245d68bab0b662cac3fc8b430fea2d0438b88190fb621145bb4bc194b62a4c5d68bab0b662cac3fc8b43174a0f845e24bbd977a207c3848842977b0d445dcc81f0e161f7a5d5cbad069208c4119822b17562cac3fc87f516862d045de8bc117722f1c41b881a978f2eb45e2c2c506b12f06384883310312ef63ed870b103220dc1ac4bb98e2e203c41e83510fbd2eae5498a5b143e16c430b8b430fe62d045d585df00d92eb61a4823104662a4c52d8a1f069e2eb45a18bb916821fd45958ba10b66185e30c861701252ee65d68b4306920d1c1a7834b04660e341c98afb15a22ee45e08b3d17862cec5de88450fbe1c4441e4bc38cb61f7a5e0c8470ede20f25decb3f06020d843e786b10fc6272c446890705ba02fc5de4bbf90fa002a5deca5b143e1f7c05e8b969777186c0494bb994b6287c5b84bb78d0a19fc37681c097631a9c3f34bad86920d3c119822b1526296c50f87f30ff22d04595839700da2eae2ee85b1174315542a9801e86932a4c50f834917421f643ed835d17562eb45a187f30ff22d045958397072a16c45d7c5dd00d92eb65d5834917421f6c1ae835f0fb22a4c52d8a1f07c20f7c5d280930e362ed45a087f51656185c2d94bab86922e843ed835d06be2a4c52d8a1f17522d0c1f083df012612ac2598bac97430d245498a5b143e2e845a18bb7174a1c7c5d5835d06b60b2c1668baf003d2eae52d8a9317422d0c5db8ba50e3e1c641a48a1f176a2ec45a087f5165612cc04983df17560d7a5dbcba116860d245498a5b143e0f841ad835f0fba0b2c166801f17621c745da8b410fea2cac30c85b2976b0e5c5c64bb19526287c25a84ad175b2cac3fa8b41072e0e540364ba186922a4c52d8a1f0fe61fe45a08b2b174212d45d4835d17570b2c166801e97531fcc5a0839717552e8638e8b8d072e177c1ae87dd0b610d265498a5b143e2e840968349020e04245cb8b9f174a2d0c3f98bab16822e345d44b9f8e321c7c12d84d700d90d265d0812d1526287c59583490fea2e7a5d0ca9314b6287c5d08109059a02ec07e810316560d5c3fc87f516862d041ef8b8d01262ea45d3c5050a0e15d25d0ca9314b6287c5cb8bb1020e04045d3801f05960d5c5d087190e3e2e342598b4101261fcc5d64bb1943e296c59587f916862ec400f82cb17670f741ab4bb19762287c52d8b97058a0d5c5d08baf0e3d2ec659587f516821fe45a18a1f14b62a4c07c83e102a62e341ab8ba90fba0b2c00f84270ae92e9e5498a5b143e041c0808b99096a2e3438f8b410fe62e9a5d7ca9314b612d42588b2b01261fe45d6c3df16852e860a88a9314b6287c14380930f0a14245a18ba90fe61fe45a08b2b02022e321a4cb2b0fea2d043fc8b4317522a4c52d8a1f06c20d24096834d071a0e541c98afb00da2b4425684d509562e840818153003e198c38c87590ede1dfc59e8b3b175a2cfc422883e975b1f3c3e583010d621f8c4e489cb112e22344cc89070d220b6c0e5819703292e8659587f516821fe45a187cf1526296c04987870e32195432d88171672211c4228b3d16c62cfc1808b691392272c44b888d1332241c16d81a317422ae25d5ca93143e1fcc3fc8b4116560e54257806c97532a4c52d8a1f0e3a1c6c3308663003e04240818b2b0ff22e9e5d28b429743287c5498b2b0fea2d045c68ba105f52e963c3878501252e865498a5b03962e8425581db01252e8e45788a380b221fc4514ba18f961c7438d865b0eb21a4459d4b9f971a2d025cec87b018a2e6e43c800a9733198425a871c972f1984331801e972b002c02c887913ae22825c9c9d710f12e4635e866c971f22b44eb894a971b1d1c3a2806c97170afc1c3835897131f6c5b54b878e462e161bc8806970711a42b64b8188762c325bfc00b00fe21f44ec88ae96fb22bc03f4b7b900a2de644789e096ef2cfc58e8a9314b615ec58685710ade119430e8837012609f417d4b75884a108c38b4b73862e038a5b8c54f0aa2007a5b7c1d90d452db635887e296d7077c3514b698d7a1f8a5b3cad50d622b5a5b2cb210d622c8a5b1cb6316922d443548b5696c72d8c5a286b1168d2d8e35586bd169d) (q (ReplayFast.packedGroup 6 0x15dc5438d5d15561e3c2f580a3013a02140418a3b00be27fc6ac8a9b0f1a1d6c6b28a970d52191c6b5845109321154347899d111e27bc413882f0ff60ecc53f82c50fbe0bd417d8663063207a26b5c08300ba0074330871f0fbe0b1411a4d6983da1e726b3c65b15353596041805d0e7e195438e87df058a0b1c11a4d638da61e326b0c7210cd5357e2348a9a9abb15e45514d5b8aee2a1a6acc0a3013a11a436f849c912f18b444b8aa31aaf0c6c3f54d55865e29da6a9c9ef1aa3273c4ce4d4d83460b6c6058bd09a8712043d248979556350c53d88971a9a2a0a6a7c905131a0b7c2b3866e9a9b027c04e89558626038a44bc5ff151e1fe454585410c5a35042f585b5014602841808955112e259c4f485910b1e209c41580e709421d641d983b914fe0b141ac88150f8a2a7c6a5c75b1536352632d87169a8f1ce440c495593922554051809f013a1f8c353857b150e127c21880dd1a8b02fc2b54d43813e027418680e29a83017c02d85e90bfe179a69fc6530fbd34f604f809d05fa038a69dc3b3105534e61b088089a6f0a5c1014d358102016c05dc0bb021934ce14b879c9a630d8440f4d2f96ee19b2696c1e50d4934ae0f286a29a530ee4611493387da225644a893296f32de44c84d27861e0af41734d258a3e1e92691c0a1013a077c1094d218612104a68fc7590d21347621c866a977f0d84173487d93b221f243fc87f086e2efa5d1cba300fd346e18082b306c60b6a68cc8a100b12dee5bd89cc9a2f0f342074b9b887619aa43dc87b173534561bc8808987f153461f4d1380fe1da445a8975135934463ef842d19fa167c40b482d877220b2687c9d712810eae21184d308a10ea61d5806707513436323876d16a1342e16f82e105fa0d842094d0983be0862608c3a11821341e2a685e69a0b1de40f1869e9a070c441794cff99fe17843a9881699ff30ec67f4d0182de178c31e4cff902e20642f18c1099fb2ea425b4cdb88e2336a67dc4df089533e626f845099e72c643638b4c99e333c43a9875519e533de329868299eb33c43a8874f19e72ebc03683a1103533c640b8819073e2ebe2ef8bae99df0f4c41f4ced865205c40714ceb873a0ba2674c4670d3918be31780dc99cf1db434e4cab8db61a7a478c1cb04012246478889113a21f8a486c90d19561f8a672c18505cd338e0eb82f699c31f7417a493f937224fa66fc60719bb11942b94cdb8eee1a7266cc1e505ed335e31a80e299ab095c0364cd383961a7a668c81b1032333e2ef8b8c999b196c34e4ccb85fa1faa664ccc51009331e17e87ec998b30144ed4cc398160b8a660cbd5131932fe5128bf7144132f603f83c3116626ac4914cbb83961a5265cc1bd0dd21a0265bc739102d32d632a87de996706f43748cb18caa32be39b868098eb13b463a4cad88d21272655c89513a925c64eb8970916f0afc1c382e6911701fc44588b699530dbc19e4ca78fb61c62638c54d18e13296210847299470c3c3f64ca18726207a64fc74b00d923ce44a88f2993b1d9441348ef939e23ba64dc15505060f9a64ccc9510112fde014802717ed31be3a78c6e992f0f4c6104c9596f22422649cb7912b132463ad8c8f8c8e1a3a646c6470d25322e323875b0d521a42644c3c718a1321e0ef869e990b0b141ee8358990711a434e4c8189d2129a63fc283012531f637287e698f71b643f34c79861e1faa63bc907125931d6277882698e70c843f5490793be241a632cc65104d31c62ff856e931f277c4c74c6f8ea201b2604cb6d0eb63022636cc630fc531ae37887e698d311a42b94c67911e2732632cc0716d923fe47f88c793ae231a631c9cd139e24ba630c6f71819317e41584fb1051317615f8358915f01fc07b88af119327644644c5b8e461aa45e74c5798ae241262cc4b50b61315e44b89e910553156154841098a70e4c1ac4c51858a0bd2627c60d189531360de86ef0d01312e3c2883a9893267c3484c47857a0c3c17a4c4586d22022621c89111e131063eb890513d626f261fc611096616ca61ec5ff0b5930ee3aa806c98731b8461bc32b0fd130d62f5882698671dd441e4c3188de15d2617c809185b272c615c9df13b930a643487e691d7080447589e8984f21343f34c25879a2e2a611c5ef1055308615e830905e9307e304856e97eb2fd44784c1d8c2a15d260dc7590d3d30663b7883a982f12d42d94c15912a2432609c89713d220a2608c39f00d925764e589df120e0b7a449c89312b92236446898f0cdd303e42e87ea9327216c3f5495b932626e44ad495793be255a606c3250fd9302e5cb890a981320a4603c9c9180b27ac4f44c0397aa2722600c9cd139e26d25ffc6130ae92ff644280f697f716e44044bf988b21a3a5fbc6470cdd2fd64dc89d091cb271c4724bf3862a1fa25f8c76d0d3d2fbe19d8913912e244a5f6c2b317d7009c01282de97d30c543f54be78da61f9a5f2c73f10312f8e305864097c311a4351493b938e24ea5b8c07f115e21fc47b822091f72dc44834885919a221447d822097bf0af418782f697bb21943f34bdb873a20625ecc7d90ae12f5e159836f05b52f564f5899897a7137c0364bd1887619ba5e7c6470cd92f3642787ea975313545d44bcb8d061a04270874d00d92f26341868109c2112a5dec50d17792f1e119871e97831db438f4bbd850e) (ReplayFast.packedGroup 6 0xc422740498076012229cc0a30a7114f6051853c8a77028c29d40d5805a0352156c0a105590aae05082aa977b00fc5de444b8062112a157c0a1055d072601781c882e7027c0b941e9807a07a2228c03108a11136018844c88a700c422941c7805e071a0e1c02f0385071601781c4838300bc0e04e31805a38c21d5c031075521e6323864d0c9e002c0d4887913ae236a742c2c51be93a0e09d85e91d0301ac1d84e7f90ce382a73ec4710d4939ee0b886429cf327a44144e778a1e14043e34e758f82140c3e4447788ee1e6a739c4b30cb61e0438b4e718dc21fb2737c047093939b625985109cd715342b64e698bd618ea733c7090d01399616d8909939e24226d6c4491b59398e094840c9cc311142174e5f88921a1a72ec6a70fd9396e3298c829cb3054c1ac4e578e761cf40364e55971a2062729c22b06ad39462388510915b22b403f4e4f89be1a12726c609107d392e2e78e4987022022723c5f51055391609182dc915301644ba88a89c872c242be8b1c9c8316e458d4dfd9bfa1e6a71fc6ed0fd938f60b7840e9c771fcc4034e398c8e2c7a43ec87d0015329e6538356999b11a46664e3784620d5a49bc9d9126d38d61c688189c671dfc41e4e31816a04ac06a4e2f808e036a716c18d03160d5a715c7211c5319543404e2793d21e72712c04701c5388e3fa85b9100927761b089df13ba201a710c77f1085387e3ac88429c3b09f41af4b8f8a462e3c03f4e1b84660d5a70cc2bf06ad385e2a6856e9c2b111433f4e138bd615b2708c6131085383e2a687de9c1b011c6764e0b8de61fa2704c6ed0fd1381e1888c889af71c8c6ff49999af62662702c6f70fdd380e37b87ec9c0321ac29b87c69bff1e746fec8071bf730ac4d94df9889219fa6fbc35f06ae04b45cf4c9f8e421e923a6c74d193d37d60ef82f29be71b046994df183ca0bea6f7c5a904b604b45d4806c9a57197c6954ded95722cf45a18ae7052e0ee41f540bb858a1f7c1ab835d07b602ea6f5c3db177937a62f085e300d9379e034806b074d379618d8de501c612446f087ea9bcb04c40b9814f029a378e670856e9bc315c42b987dd05ea0bdc41b8c9a9bbf05541f34ddd8d561f8c60186929bb70f4417a4bc9979237660188682937f26fc3eb4dd783621a0263fc03d18fd37561ee8dba9ba715342d64dd187ca373e30e883e9b9b068c6e488969b9729ac04948ad93ae22b26e4cc0b05b5371e3478cc10cd5371615982da92b7256c3374dc38fe620126e0c7211b7f0a5c3d24dbd8d5219aa6ddc2c505f536e6119871d102a0d724acc9cf12b10d561aa87de9323273c4c84db7868a1534447856e9b6b219c6394db38dca1fb26d8c6470d5e35926d7c7f30e4632446bf88049b5b195433f47158e2a0d7a6d5c75b1acd363e39f8d8e9b430b240854d9f857a1f7a5cdc6470e462e6a69ac2c50fbd27361948408901f15e45454345911e028c04f805b00be2a3c1a28a970bca179c320885f1b42367c4318813101e2a7c5558aa315061af43fc8d351b5620a44f789cf139a34f43f14dab810a017c3ad8d4b153612dc2168c30980f301c4134da99b5e20aa6d2c6a91922354c4154d4b8eb2352a6d1c1d90d3d0d1602d805f068a179a6cecb931b0b30b43f14d59857e32d2688c2c5196926761d983b91ab10d1644780a3013e0d146888aa31b462a7c4ce8d9d0dce36145494da39b4a204c6888aa3151e223c2da8da9150e368c55587f91b56218c5458a830a82357c69a8dad0daa1bbc54d8a770eb60c144148daf980e1f8a6d6c0a3013e027424e849f08d210c454d875b105227bc4e78959139a15ac5b680bf05fa03926afc0a3013a1a9c3588d5f093936ae02d805f0bc9368e44780a3013e016c02f8da29b5334446d3caa30af62a2a69ac3b3077229fc16283591a6a15ba6d2c88f0146027c02d805f0c821792688c3451a2126e64f887a3136f26e44db4d9f90b61902688c08300ba27fc042805f0e7e195438c8717096e0074211842d046a2edc1fac2bf0fbd0d16447808300b6021402f8d9f0caa3694551873f068a1e3436987e710b617921a2c05d00b6021442288190fd620fc1fa8c79074e0d1c1a28d110e393696051809d1b4a2a6c5458da70af632b45434da78daa15ec5434da59b3e223c051809f0106016c042805f0d121e346d1c5e51b4321243204d9f911e028c04f805b00be17946cec85f0c81366e53b832314f536661dc88289b2f1b9c3e44d958dae19fa458c8b100fd364e25e84a692831b4433f48a180b222844eb8941094d36463bf883a92ff26044bf4d8f8fba12d45cc83550b653636119835e9b171dbc43b4d898e421a026c3c8510142027c1e98315082131163fb836f10112e4e3fb8c4491a3002c5c988d09b0b15f45434b7b96d21c8c5bd4d83904e36066a986949aff2f544ed4d7d8f3627a64f48d7b93d626c26bcc78d0e2d35de66288089aeb201466288269ae72dec3f14d718d921f8a6b7c09f013a35b618d80e2978f198c5e34d5d858a0d5a6a0c3b30f3a1d6441e489783462f3a447c05f00b6223c30486130bc9223e6a08a8b112e2a4c4478d5d153d35960d1866e9abb35946ae4d6b8e220d7a6b2c57915461bc46ad4d5d8e72028c05087c910b235726accbc514fd267605180a10f8e203c3e1488f9a82225c549805f00b617942a6859b1516))) (q (ReplayFast.packedGroup 6 0x3b1478c8f1d0bde11066ab8b328837106c2204f1d9d8a20ac1dc83b31aae28bc581831305ea0be43ee82c7059200f478dc5710ade11bc235861f011a07a278cc9f312fe27b44b389ef05660cc46ab8b25145a29a459985410b6e17bc4a885910b1e191407780f301e212846408b491dc21cfc40c88170e3a04ec12682810bca08d426f81870d09320620f8c570c9621f400588d3128e058431584bb19013c5e3758f158aee2c2a789c5430a8a21ea468c8d102c13c4657e86d315fd3c3e2bb8af49e1b2ad46ab8f0b8af22b022a4c54911013c261dc83051b513be677c87e29e0f1ccc02c89a89e0b2a645308ba29e071b3c5874efd8d023bf457d4f018a8e25a277fc1cf039a2dfa77ec1971a35301e60387e29df7346c77cc1f507d53bde341867f1deb09640e04ef395823b745ab4ef1852e0faa777c31305e93bb61b58eeb833e0b6a774c205040605d40e94ee78a92151c0788b7e914325442c785910c9a12ec27480ef11413b963ac8ee18caa1cfc38b881710322ea47704ee38caa1cfc40b88190cfe137c770c13b0bc93b7e44a89f49dbb0a5c17f83ea9db727bc4f689f51212245444a8ed985ba0cf41f68113015204fc07b80cb1182232a76bc96913da209a714c6e51c513b56329867e8a7313fc29c4ed387820efc5d14ed18fb60bd2767c6d90fd13b360798b949d971b7c3f34ec9971a304440c4a8f951e005c009801512e93b1e15989689d8b1fec3fe8b369d87205c40d83a117193b0616381e8928b129c44089449d7f234c0b04ebb8c923aea62bc3b918ae28ea75ec8c916f93aee3258b7e9d73250c2534eb79d6e0c141808aac9d6f2ac41818ac894770d8c51d4eb58ff61fe45724225844a1c6a759cb3f0b722cca758c61b0c3a005a280c5010a161272757ce9d085615c2756c2331bed3aae28e851917453aa60a9810c9d4f0a0414281949d4b08cc72b87189d47395c38b4ea18122141c38f89ff04693a7e2858507085d3a7601f85709d37054c0854dd9805e376274cc02f005a0baa74bc66305821f7a74ac7ad0f6a1c5a749c7f70fe62bca748c6610fbd3a3e32e869c9be31b043658b489b9b0ba417782c1038536e604e804899ff2b045778ad914c62d22648ca6719fe1c8c59c85b9165927ae53989eb1922201267fca671923201c1b78ad10b722b3a539c7f50fee2b92537c2ad04aa29ae124871894cf1fdc62288050e462b4a531c36f0fee1c8c5238c95100d297e01e82f894b701a40854a57807e00f43524a538e2e27fc3ab4a4f937a062c17949fb830e27ea525c6cb0fc5291e0d18bd694870bac1748257038527ae4f58ae50fea201251fc6df0fd928ee15982ff03460b6a519c4b5085d27fe38b824f0e3d27ee12581c093d72b9c2dc8ae493bf06845e749d98d5e37324ebc2cb1b71273e4318cfe938f1aa4648401f9456007a4e2ca171389270e50789c2938328cc4e049bf943e26fa4deca2f137926ae51b89aa934b284c4d2498b940e262a4c4ca271311261e5118986930b280c4c24981941626024baca1b12e9024e4ff8092925327fc494403b805600ea024c02b0091011604a804480870254021404580660112021c0330085024e4fd8092802f005c0494015802a024a009c0130125007e533801e938b294c00f49c39496007a4e0ca6f003d26fe52d801e937b29ac00f49ab94e6007a4d2ca4f003d262e521801e9313298c00f498794be007a4c2ca3f003d2606523801e92eb295c00f49299476007a044c089003d021e043801e807f00fc00f403d807a007a01dc03b003d022e045801e80b324a402c400b9252002a493c929124d23a649488e880ff25d403f488792ea221a4b2c97512c923664ba88d8913f25d444f48a79356229a444c9ab1111220e4d58882920726ac48148b9938e22e2459c9c7116522064e3888092c3271c4b048df938e237a462c9c7118923064e388c0913b271c44e496d93b226924a1c9d9128523de4ec88f691bb276446e48bf93b222fa328c9d70ca1247e4eb891e91eb275c47a4951939e25424b4c9df137d133e4ef84ce92cf277c4b4491593be24524a4c9eb129124d64f58966816724d40594919926a2462093c981024d22ae4c088aa92a726044b647d7938a1f5a4a8c9c10fad25264de87d6919f270c3eb4651930a194245dc98b0ca122e64c38650916b2624328454b92a6152a459c9510a95133e4a484ce824f233c09340b3917602ca455c8b9016501fe45a807e914f22cc03f405991560162452c8a500b122264538058801722240054887910e002a441c88300152206440800a9b5f1aa46d74d4d8d8e35326e3c6471b8d2e6e3598b9a99eb218467a4879804e21e26eec6471bb920b63fd882c9bd700fc6f54c378dda30da6edc2c71be134161898dda98a70afc62948978d5e225a680c65f1a09035e4318d00806b00d406b429d81320a725e0c65b17810a6e04c829a82c3025c0b04163812e058a065c02501950a6604c82988357009c0d541a7804e069a0d4c0270351036601a80d883a300dc0e841d3806e074a22ec03908b9117e01c845e888300a4220443f805210fa290c09b0a41011601180448087008c02145238136148a064c02501913a363f98b849d171fcc4144e898dd61fb271ac85d1c693a1e19088b6994b00fc6524cfb806233ea67cc03119f111ce01f8472889f) (q (ReplayFast.packedGroup 6 0x3c2e19885391d26355c7854d4d8c8e3532785cf7b1e162ae27bdc3bf0782161c7aa8a1d15222cfc1818f771ef31f8c2bd86b90a9a2c347ae8b3a9eef0c0c159836f139630ac4838915188a201c7928dc51e820b742668199018a346446388f501ee3dd611083409eab0ee4770c3b30af22c0c1898f548a7314e47704f5795ae1d6c56a4f35903620643aa8bae9e3b15e45684ef98db6320a43fcc35129219bc15c887e986b192c324887c8b8f192c0e94539986a14e45a08b1d1aae171a6f7c6551ead333e1b183b90ff60acc4828913180a0cf419d88291056051c13684fb12ef222c4bb85fa8b8f2ae45a185c715f60bfc1b183b90ff62cfc78e8d1b199e27bc4fa8c67112a3be2667cb430ff62ae42e38afb077220ac2f588290eb20d8c17f8b3f121a2ce45498a1f066215346678def10322ebc129857b161a3cd44978ded0dce1f0278ecb3f120a305460289d510561f8c2f5857b1e662c322e3ca93143e3b2229cc5390b8e3c727b9c5430a8a21f27b8c28b08213dbe0c582349e3b15e478e4f6d9d7a20aa2e3c539186a171c3fd8f269ed7031c0628d19114a21ec7b4c89d039a011410045c78b8e3c9a7abc73f0d013d4e16382c91355171e6ab8f531eae2b042e38eb69eaf3d4c6ab830305fe3d5c5814f678a9a3d940f285750c223cea7b2c1e508e23cea7abcaa3145e3b227aaca2f0aee15347ab8b149ea7355c7a985c70af23d527b1c033006e08027afc095013208127aaca2f1eaa0ecc2bb854d162a0c4c7abc2f50ae20b1c164846114bd3d567aa8f57056615dc2a68b151ebe20ac7b0c5eb0add3d7e4f789ed12120b7c2ad89690c8e2d447aec4690ae13d6e10e87189eb3099c13881fc9eaf068c2bc8f55945e2a8c6788b489e8f319c48b4ccf9e8e333a7a9cd571e163af42c38ed910560ee47a94ed99db23d4e2bc8b029db327bc4848eed1e820acc4fa889513da24541dc8363099e0fac19e833b1b8a0b741468ed89ea3196c38c4f4f887619c27a3c05b00ba36dc1d3881a999f3d1c2a68ccf1bdd3d363ad8afe9e972bf478886e50eb62c027a4c6550d093d1e39f8a229e8b1e6c0fa87a09e871e743cd828f1d553af62f58e169207198c11487188b8f280c53b8ec889470ee4251882a899f0d8c0ae83ec894727bc4848f4113ea22544f6891505660ee41b18ebd07d60cf419d8dc505ba01f4054817701ee232c46688df1102240c44481a9086e0a6c2e384a30e4a14742674f4185660db479fc0c705b93b66062817717f93af64fa889513da24544f7890905660ee41b1833d06760b741f580a901ee098475e45398a721fec5944539986a14e476c8b269e7b053c2074f3b802e004c01e4ef58d0619fc0c28ef49e73232447b8221068202a407b4f37839607f2772c6530e6e3b92798c6550e861a1278cc6531dcb1b443404ed996523b645924ee38e4a14743cd4edb82c218aa76ccab5060629445448a1715163b6c2f585f50be615347908def139627545d78907122a225476c8af7073e1d1c40c4ed985660ee41b18ee2921b068c362890d1b8933460d186709997068c5a44539986a14e459348af93ea22544f6891513de242415983b906c63b6229ccb290566161c5458a17156a2a245288edb0bd617d42f9854d1bde17745d78ccb19a22c7c678875515ee0ee41b18ee50a7220a4497892d1212245416e833d067602a408a826d115d3b961b182b313de27b44fa8909122a2254771c2dd067a0fac1f680a902260a3406588c1116133465458a171db617ac2a68def175e177c2ee8cd1125e27bc5c68539942e2a2c40c83611822094c57b83b907d620a414b8759164631ac3e285390ad937be40d88171bde16b2668c1a3142e2a2c4848dc506c2334276dca1715160acc2c38ee3163e33c457b83b906c60bfc76d882a9dc7285c5458c5715ee3b2676185dd0bbe3b2261acc351dc32b345688d570af22b6261acec505663b9458e8b4316822ae459585411aae2cfc1818ee1120a3054602894913aa19143f186a70d721b3c59d8b0d19063ccc3ac8c349dc33b1458e8ab916563cbc59c830316860acc7988f19165617e42fb85eb163a2ae47978b39060615045488a1d14b20acc062857b161a3cd44f78f330fc6272c4b48ee11dc61d6436a882916760efc326864f16fd3cce7998ab89e6b2ae463387e31e671ae46348b3a9e633b1458e8b2b15723cbc59c830305663c647628b1d16562ae47978b39168602fc798882b07660ee457d831305f20bd407087dd058e0b2478d803a9e630c0c4f78c670fc61a9c7714f2f860615045488a1d14b20acc0d186c50fc6272c4c7890712d23c9416f86450c92192c32380c7018a2cec43d8d19087a19c42bd8725161a2cf4673c4690db6339a796c91913e93cae36986e51e532cec3ad8b3c9e333c6416e4ee59dca2ca4793cd570af22d7a78cc36117c93c3639f86849dcb3b147868f191dca17bc2bc8b1a8b97172c2e388a29e4b0c0c776c2b31dd93b962bc8ee49e470b7c2b0c7d10ac219ba772cf0d06062c6c5938f21139627244c7890712ce301441588271dca2c7c1dc8af7142e2a2c18181a30d8a37141b083331d8620642da87210b221f443364f218fc61a9c36286b90d9e1b2c58f8b2116122c8c32984690e921a8c33f8681088a06144e285511e3f0b243ef4f199e323c766ab8b5c9e33) (ReplayFast.packedGroup 6 0x1fbc56785ef0a8215e456c8c9113de27b44f98c2b12ce25fc4f58809172616442c7824709820dcc078833500b222244a8894711ae107c25384e91db53246567854115a217bc2e48a7914822814415882707660f041df83b915923ebc5698c91066f27844ed89350b22163c079833709ea3aec4a84c91862a29e45208a05066227ac4048c91048e3c9c1b0837315ae103420588a3054605945be84e71f1522ee2a68f5c8fdf3c7456c88bb1efe1fba7d7cbf30dca1b4c7ab47ef95a23c743f78ad89f1729ec0098017002a262a3f7c5c917262b24196857715963a243f78a670de22b5a793c72d0e522b4c7c08ad691770ee45f48ac88883110445d44a5894a163a45dcf271651110645d83310a723a4c7c58441157229d451e8ab70b723e8c62283c1077e0ee44ed8935180a2ad42f788270a82163c27a8579115a243c18344419f1622ec29c83031f5e3ec41988e931f4611027d7cf8b06063ebc7d8cd57167d3ebe7c582fd05fe0c0c29c88bb06623a4c3f58fa09c8317247204fa1877e0f041598b2516663acc5348aa10a8217bc62289e113b627944a88935180a25fc2c78591104e13d420f80ef1116229c4a388d7094e058425d862a9f1722ec29c83311d263e8455c8ab71f460ee45588f8b1f5b2ae47d4c57915693e8645d85391f423ea46ab8fab96560cc47498b3f05662c742df8541188a27844ed8c6712a230143f18645105215ec35386b90eb22c346418b3a9f530ee457d8be91f4f3e9c5954f93922a3e4a7d3cb3f07722bec1d98b1d0b7e31144f08c670fc615ec35c8b0d16760c4c670cce11eb93e8645d83310a723a4c7d04fa5961e3d745a24fa185660dbc7d08fa3143229545468b1b0b9231144ed8913180a0cec414882b18be09b42fa8f849f4716e42f78c45198a20aa7d0cd571cb53e7e590875b164528e6253894700b228e40054f0b86363a2272dc36f1e162c6c59285b90bde24346228b1f13c2276c6338c050fc6209c2be86a70d721d645848e5b16413c2e1df83c105660dbc2e48c450af227844ed8b33145a29a45508909126a30142f785411b8a0b74413858f12a2066406284f5083e2dfa45dcf0b11762ca27cec6470d5e19ba7cdc14511653e4e054834112df09ac11048bb9e1622ec58e491785660dbc6228807099a2fbc2ea811902460cf416e8909122d17562ea888912dd22ee785853911763e4c55a4f99802a26127c9c3311d263e4a7cbc2e10152032a6e5c6150c220f3c6e54f95802a26f27c9cd571f1d2fbe1598bee9f1f2a2450a8587164a0c0c7c787e30afa1ae47c8cb090a9a3d745904f8f85660dbc4e589c91856241c48a8c05188a392c19e882b0b9a17d445948bb9e1622ec55a4f8b97d22b0275fc1770472088245dcf0b066214e474988bb05fa1fac75f4f818dca2fca75fc53906623a4c78588bb06062c925c7c8a70d1a230c00280ca91d3067c17048bb9aae060245cc36f121237140cc8a4705660b747768beb077e0f046228e4b0b9a22cc44488a51a32230c47a88ad0196001c056895104420d0448c89f5193a22e245ac1990441199e18a8e888a2b2fa4524418195120dbc159818113c2242416e8dc503323bb44f2897f13b630144898c67077e0f042c38b250fc6145436580550b9e046c08a834114a215f4333862b18ea2e3a333c5f316e11456528836f13c224246e2819905660b747768beb13ca25fc4ed8c0512260efc1e085150b9a199a28ac3b9077e0f0428a88a311a62df40b085f318ea18aa28ac3b9077e0f04159836f113e1a3428a862b1e723afa44fc3bf07820acc1b785f30d1b3ce45be418185660dbc6228e4b0b9a2a240c0890918ce2fac6e28eed05ba291c0cc88a91112230c59280cb000e02b44a887e30d7222d2333c8b311523e2c1a0454b9b8a3bb4241c1991729060650a8a5113de245c62285cd06de201c72583bf0782161c159854b0c46209c0c083410476228c4548b7d11fa269c3b082210e62060c6208a468303209c1dc83bf07820acc1b788b31216241462189490cce067c3978241030203dc00280070d1a327445a88bb113e23a40e984828d1b01fc45888b5113a1a3424141819196233444e88e5114e3274241818103a5199e45188a91112238c4808b7d134e233464e876101ee0a7439880050346199c0e981fc91670acc77682dd111202a446680f68a9727bc48b8c450b9a0dbc4038e4b077e0acc31188b3068208ec454888911fa088400280090a9522ce1df83c1016203dc46588cd113a239445988a71112002464e819f1dda09040e9890b1886120e0fe81fb09060112785cf0b1e4f3c9c5a14f0b8a720cc47498f0b1f02355c7c14f8d85660dbc3b1876704da2cf459d833b0cb61b6448b89191212279c6e28a47100e065c6c48b389f1723f41104f89856627844ed890912a2244c19e833b03060884029819f01ee3e1e06282e09ef70acc1b78f8518be27bc4f68909185624547a08eed188a0cf42e88f7b118e34627c2c2b306de229c45688cd1f0a311440385d10ba634645f7ceed04762fbc4824f85856627844ed890912263dec19e4f8395720acc1b78b3f0606243459c8f79139627246158915180a201c19d88290e4208743ac86550e313de659f8f7915713e062e48c451eff276c6028f6c9efb031c17048859ef606644424f7b85663d0416e80c501ed)))) (q (q (ReplayFast.packedGroup 6 0x17ac2a6894710ce2d642b6845508d22d4c4e38667169514fe4f689ef128e0cb43fd82b31eaa3dac5a98e8916963694323845512d214fc2b84f6b865a28fa7aacd51076628fc5a98e8916960be40e58c8a9e1f3af44424d298dbe320a442c86716b21fec415882707660c543ac875b16a6196c44289478aee2c5a442c6df0d3a1a7c23181e513821a3616482f4851b1fec159885d10b20a34442894707720d8c17f829707d624bc496892b1212245460282dd1b8a3bb419e882b1052317c08a8199028e17bc3b18a55151a1a324a3c7fb05662bdc57c8a0d149217bc2a085b7128e27bc4f689f312a2259c4bf86450b76163c2c88577094203cc0788af519022bf439f86eb1f961c724a3c5ef0ff63e0c41348858ff60acc5918b31160234a42f785410b6e0ee41b189ed18ae25a448a8967168e191419d858f043a128439f871c851b161c7aa89ef13da27d448a8895051a3bf457b8ebd13e625fc4f889b713de354448488ef132227b43fd82b3128e221417e8f8f1e1e0bf45248a0d08ea3dac51f87ed0a322bfc3758afd1916191c6d281cd12d2150c7b98fa1927211727c7c75b15fe28fc78748859f063c3c4f789091dda27c44db8d5111de264415988849f073c3c3ad8aff1edb1b7c76dc31b0fd9251e5248a81141a1fec15983b307820efc18d8edb128e3db428c851f16fa2bd43f686eb0dbe2bf457f8c8b0c8e07347b989689edb3c3c7b5c7ed0d4e1bac36f87a315fa2bfc0f88c8a9db70efc1e08a49150228341598eed1e82172c3b08f0f110b0c6c5248a81141a11d43f686a70dd61b7c57e8aff0346191c77189c705be19bc20b8f6a8b972df445385cb11ae3b6a146c9090ff60acc5918b0107720d8c17f84cf07d6371419e833b1dda0a344424f559eda3af43fd882b07723d547878af69edb1fec58083b91ed93de616482c713853d563fd83b91d7a209c3ac875b15fe196c36f869f0d3a07942318f1f13853bf61dc8edd86c63b72694c7fb166234a45804ee1877220aa76cc4ff0a793a6e0ac80e29cb73a6c2d84dcb9d122d2a474c2b306d623a24a3ca83141e1d6c7938afe83033f0c2d440b38ff6110405987ff10e20fa40c08b3f164a251c5998fa11f45251e59f85c9188a276c60287fb1eda3b8459f48d18e6e19fa0c0c0b30ff6060450e8a9115720c0c4688587163a3de47c183c1077e3dda468cfa71f5506060c083031f5106067d680b30af21fec0c08fa31f1e2c6a450cc2d188906063fd8e5b1eaa0602059c441016627bc4848c6711422d0455c8b3f06061f8c35386c50d721b2c59c8b3b167a194c3a488611df92286059844111a22b045ae8ed905fa0bfc5818861114217ac70b8fb491432d5c5818b25154229a45168ac113e226dc4f6896713de35443fd82b31b962d4435a875b1f922ccc2a085b712d2163c2c888a10c9e193407980570526002c3d189470a32129a7e7c6851f9b27ec38e4dcb964a29a45168ac113e625fc4f689670ff60acc6e58b330a8216dc4b485bb0b1e16442bb8645094203cc0788b1519022d2439f871d0daa3f2e4fd86809b972c0c5518a2f1f96372c7934ed9888202cc4688b25154229a45168b5d158227cc4bf89ed12ce27bc48487fb05663bb47a08ed91f6a2ccc2a085b712d2163c2c88645094203cc0788c8116921cfc38e871713f61a043d688750aee0fa458a88a10daa2d4276cc0b30882234476c8b5c9f970c4c2a68aa3145e3f2c79385751a0a0bdc1e78f649f970b24163857508de26f276ccac10ff62c942c38ed910c22d5c4f78d511f962d443ad8fc986262d5c5608b510d6a15347e486450c8e2d2439f87df05920b1c4de8b9913f61a0434284450e013f262a68aa30d1e1a4422a81cb0aea0bdc17c86150c220b2416383cf1f913f2e592857711762c527e4c017137923464688f218af22c9a468c9ef18ce23447d44f1f8aaa3c7a468c3030af23c82450c9f312fe27b44b389ef0ff625a42dd85911142193c32680f301e223443154fc78da2194c3a486808b7716ec7e34efb86c63bea7e3c0ef0b2112fe2c884bf0b2d3f1625385969f87054c2d84edb9d563b6a7e0c1611f7f229c46b4fbd858e3d6e33187de9e670b2416384b513853cbe0f386a49e3707841794e458566391245ac8b5068102ce3fd84411eb62d0459f80b31056209c1d983b915f6218459e875b16762a4c50f83131e4e0bd417c8ddb0fba0b2406ccf1b137d02ce2f58b1d1d7a2cac2fb85f90ff62ae47978b390a820c0c5488a1d14b20acc2bd8b0d1e661f8c4e589d512d219147dc88290eb23eec59d87670c9e19345be88b110fa231407980c501b202ca7ddc6d519053ee61d983b915f63ede1898de29eb711047ad8fb50ff620ac1dc8fb7164e2bdc4308b230ff6209c3ad8b2110560ee457b8313164a0ecc2be8ce116113ede3fd882b07720ecc413857916ba2c0c430831316ae1d6c5a8857719c22c527dac5ef1f672c6c2bc8b329f631cfc40f4e4586da39127d7c4cd11453e462bc8aa09eff27444cf86949eb71fec2208ebd1056209c1dc8f5b164e2c9457b8861164615f43ad8f909eb71fec7aa882a9e4f153417a82f91bb60b240f38a5f1ece11bc60e4ebb9eb60d02648c003044127ae1b8880704760cea3f7c3c1077e2df229cc72f13bd1106220853906623a4c56e8acd14f2281456883310b92) (q (ReplayFast.packedGroup 6 0x2a4455c853f16820dbc05b886715f60ee417f8b1d1a5220ac62f88291f1a333c4f089db13ce242448988951e820cf41f681471bdb3efc0b14ccf8ff62a4417f836f14b2311440385bf0e42333c51d8bd71672065c7144d2985fe0dbc15989ef13da27d44848c2b122a22547a08c45067a0fb42df85d1027e22ca05bc161088202cc29f8b4106de2ae45488a1d14b21fec1598873167a02dc58e8d291056317c4148763065a37b44f089db1212244c19e814716fa3ae42a0895111722ce479587ec9bdb1d6c59d865b0eb20dbc3fd88070e421c8c59c87191e563f2a694cb1d06de2a4450e82b313de27b44848c2b122a3114403833d067627ac2df85d10ba61c84391821d165622244548b3911d3233447e865517321c74257889f032e0b84062855f01ee254403c88b58306088206cc3150fd902de22080b302c214fc4398b3d062a02dc2f58fb8816f058405983b3088214fc5a08a93143e1fec45a89db180a209c3ac875b1676196c6948f271b720bd417c8ddb01c21f7405b80d89173068c7c38c34916b0acc1b78ab9163a296450e8a910b960efc3fd8c45100e16fc2e885d30e561c8c7698b390ec2209c4f689f1122a26dc4578e891b722c3436685170f4607cc17080bf01c122be45488fd06de0acc45a45cb86de1fec4828c15180a279c4138c45100e1d842e885d30e563b4a2ddc7290f3514fe55c8a9114b21fec159833110ba216457d83b906c60bfc6f6892f125a24ac4848915180a3bb46e2833d067620ac146cc5f105206640a3826d16e1058605987fb08820a340b08ab50b9231144ed8c050a7e3e8c4158ebd156d14fe3fd83b91562219c55f853f104e15dc3ac875b15662af432d8d2882c30a341b780b30ff60acc22081611f46172c43388af0b9231144ed8913180a0cf44158c5f1052051c2f585ba915f1fec7d18af705fe22bc415841f8bd6107a2e5c7fb1f460dbc45c85eb0bea17cc47485c9188a276c60288290b77172c2dd8eb98566276c489833b04da0cf44f089091eaa01fc4538b7d11fa23347c485451ee603dc0cc8f7c91d322e42f587fb1f46107a45cc36f0ff60acc41589ef13da27cc4848c2b122a25fc7aa8c451c96201c19e833b13d63c3c2e685c91c821c8410e88a5164623043918b1f0caa2e6438e84af113e065c7cb489f8d021a14375844a8f2f325462241618ffe0ee40b0887315ee160618d857715ea106e37887ec82c3219c0b085eb0bde0c5420d841f0b7616042e5ce1714a916ee70b8a8c8b0317ac2f785cb05660dbc62289e11212276c48989e3136e20942c085bb0f2e1cac14986270f411e5e1598c4513b6244c3fd836f0782031c2f987ef119217bc06280f70682278444f81830ab625422e5ce17166116ee17081f703e6068c31385770f463e9a2c0c2b306de17bc3fd8bd705ba3bb47a08f50883f385c58d441b9c2e390210fcc9505b905861b787fb062a22e44ed89e5180a25fc4138f0f02c216e47d587fb13b6301441382b313c224247aa89e512fe24d448983b9077e0f043f0821f0a8215dc2dd833712a2163c2e58fa9083e015c75c87ee843f1fec413890907720efc1e08b230ec216020b0c7fb1172276c60288271f5622e44f2897f1e1e1fec4ed8c05104e244c4f0890911de0ee41df83c106de0acc0b0805300ae067c474841b1f8603142bb8f9b0fde222c4588fc11192253c44e88e50c5603dc022852306821d6c1498797043e074c0ff4f9b8ec21d945988b1311762d3a20dc3b30b9239045458a171f6a2c8a0b0c8b913ca25fc78787fb13b6301441382b306de27844848f551f363f240b08055018e0b840cc81a30aee106c7d487ee8837256449b8f7312a2106c2b541618ff6209c159836f12123d541dc83bf078215dc2e581a305c203142ad8951186a234c3f7816109de18aa2e5cfa90b963e9a7e4c7fb104e3f0e1d98a8b142e2c8c58d8fb58eb63c9c5904f9b8b9e3e6a7d5ca5114ca1d6c2bb8a61147e2932787ca890b923c3a7d4c7611f4f2d1c7448b129f3717342e48ed30ec22c8a45cc3bf07820dbc3fd8c451c96201c2e685c90b7228545448a5116461cac3918dcb1da62c7c3b0882713de27c46a888b9136e39743f68e890f461b4c58481f11642116434a48b597ae3e6c45a4f8f800a02a447482209f070a4c395879c9eab009401382e09ea3066444f4581914e1fbc4b188f70b0222147e04f0f8136025c3154de1843a1d643b1822111fa22a47a88a989b97026c7554c819152068c4a3c9a70e61221602982b30236044c45a82e08b0318ac28f858089471b4c3f6428d816611041468ac3156a128c29fc5eb0bde133e70b8ab68947217455883630772216455f87fb056620ac4f789ed122a259c19d821d09462adc2a085b712a215dc2c786451566128438e873f1576191c7b68abc89472ac43fd83b9147a280453a83310b0e128c17e8e170a7e18546dc80e101c604c40b944a385660d8c3fd83b9105627b448a833b13ea22544f789091b8a133c11c84a28a7f0c6c45d8e891bc22af455d84551b490a360598441051a2c9c29f8b0510e622142f78ebd166922163fd8c571696199e3728eda8a7f28c453687fb056614fc59a85ef0a8216dc33389ef13da27cc4a8896712fe16ec2c785910aee0cb407980f1162e32046e546678bde221229fc86716b23c3c4f78d510a7e) (ReplayFast.packedGroup 6 0xb7c5ce8d189f4b10f43928cd09ec711d43fd82b306061b2c52589cb13a227244c78907188630145f5882b104e0ecc3ac875b0ec23ed47ec8fa503463d7c16f8561018a3d8c3fd887f0fdd3e967d287dd1ddd3f667dd8a2715363f0e5f283a1139d3ed61818fb502e22c7c189890d06c210327e0c7fb16ae2d641818fc1105627bc63387e30d4e1ae45a7817108d23d7469589550aa2153c01d4fc194562a7c1d98171062610341cf8c111bd214c43214fbb8ca63eea220c7fb056603b42208fd710de3f54053c0a71fb23f0c5348aa116060ee47e04fc38d96292c4e889d5133e22547e18fb91fbf2bd42bd8af69f8717ac1d983b9104a15bc2b987dd0aa2153c22a82fb1386072c0f28fc29fbb051c5b84fd99faa1fec1598b5714ca2a745808b1307720d8c36787e3139627244838915180a3bb41468d1a814f3f543fd83311fb23f6c5818a0f1506292c4e48c051056209c1d987590eb62bfc32d80a708de376c7bc8a5705f615440f3856f0c163d92053c65b0d4a1a740f381e50e061cfc38c89fb046a1a1403580a69fb71fec1dc8fb91dbf3b7c4154fd98ff62d5c5808b130d9e3c227ebcdb91df705c44aa444181da110477d886f1f563f247ea8fd11fa7305448389d5125a3f4a7eac30305fe2c0a7e8cfab1f9217ac3fd8fd50eb21d6c7e889d5112a3ee46348afe9fab20a44f789f518ce22547e9ca4b14cd3f465258b0316a228ec7938b489f9317ac1d983b9104a2c0c18186cb0fc627444cf856f0fba0bec2b981cb08aa11a47e1c69515fd3f0653383631f7f24bc496892b121224546028eed1b8a0a3619e828d06753ee61b18ef09f6f28ec5964fb59e4e2c827d5c7fb056618845ab8a65153a2c0418183b906c63eac3f189cb139227544838915180a225416e833d0676317c41483ed0236051c1368dec9f572d5c2f586b91f4f31a45a74f97912a26e277dc5eb0ff6218c5ac85c71392301477988290eb631a45a94ef38bd6334e1d98fb688831fec220882b13de27d44848c67112a171c4318a6706061f8c18186cb1371299e58183631de526e65ab8efb160111061dc844113de319c2e3886316063adc5258b008b8f2d745ac8303149511061dc83bf078211d43fd88270eb211045828b031d6e2c045068a8114921b2c3ad87610fc62bfc45889cb13a23c9c44e88e5131e241c6218afd1e4a068c486836d1da61c94022866d0b8e0802220c7fb104e0efc1e083b308ea0acc4318a6d154a2d745ac83030d961d6c3b087e31162272c4e8889d11ca241c621804502e20c4c774828b08120d8416e80bf01bd03b62208cd315ba2b440768f9714ce26e44338ac907721fec5688fa710553ea631483ec9f4f27b46158b930b922b32533ccd315ba2b444dc8a668a331d8c14785189ea3173c7a1c37310113c6e1638f1a94cf110407687ff10e6334c56b8f9715ba2b445568a670aee2b32755c3711d371cac4034a6795963aac53387fb105627bc7a189f1136e35444c88315147e2b5474d8d6999161c8c6b48bce9d570c547554f438eb63dac56a4a678ff629e45208a0507660f0418a8eab1ea2209c4f689f1185626dc7c18a670b9e3d0c3918e9a94cf3a245334f51940e1d643ad8ad50cb61b7c34f869d03ca118c346803c9d571b0474dce8915a536961338271040526be1df83c11a251da64d787689a633e3456840ed99a62b74568844115b63e5c42e885915ae03b44dcc5eb0bde385c5674519937220a2076caad15920a5c1dc87fb15a220ac4f889f313ea26dc4bf88951ea20bf407684750d9a147c6dc8d250e423a6c31583ef0b6a34c2076cac905fa2b441dc82970ff620ac4fa889513e226dc4f6891513de35444c88a79148228145658a3f1d12397456a8ad30eb63e1c6d286471dc6322c6f987a303de1c9c7ce8417159a03b40ae83ef06ce3464789887b05762542076c519039e3aac77f836701da0aec19e4f5187721fec41589f5112a27c44db8aad052e29e45208a0507d60fc41b3836502ba3d44366851f1a4a1e8c39087590ec61d6c3b08ad516fa196c38c88a313f61c9456986d30d013d461dc87fb105627d444a8aad052e0fc40ae83eb06ca0d9c4f889b713de23bc53c8a41140a2b2c7a88fa90d6a3e9a7d4c7a30a3a3aac451889b008a080c0e78fa7863628fc56a4f5194f229045028aad0ec61d847a88b7d1b962b4c45186c10e4a1e927cbccd315a22b647c6c57915993e2622a8cba9f0f193c0e686909ea31d643ad8ad51e4f196c39f86d51f961c62714c42309a61132694c57d1595334e2208331056602cc51a8a7115522b146948e9306de3c3c5af8f2705fe2c1c4338b5b1c522d340d186c10e46201c4f089e3132223bc48489b7112e334433682e116aa1914324864b165210ec21e88b9018e031458c889b11021b7c02288a51f060a4c3ac8cd303fd3cae2bb8b429e4f2b145a18e29169a291c60a89e7188a17245944e299e1e2d7c7148b429e1f333c5a14d29816611045b08d2916862b1442e8b0710b22d6c14b82ff06c638a45a681a314761b044858907188624b410283f30636010474d4e4f8aee2c62714cb290aee3c2c58c4983912a260a694c0b316862d7c667c579165114fe32a8e4f0caa1a1434087ad0dce029e5ba844a806b029c01a41618ca61c0205bc265040502ce15984410ff602cc0b08a59143a))) (q (q (ReplayFast.packedGroup 6 0x31c459985f71fe137864dc836f05660b7405f83b91f7e2c0a4dcc36f0ff60acc18186cb1496272c4e889c91856241c48a89b7180a31144038eab1eaa0b6c7da8e450e421ca40cc89b9067620a43ad8de093733914159836f1eaa1fec4128fc31a3222bc47a85891ee922865ab8303153a28a4532836f0ff60acc31088a11372241460a8913180a279c19d833d1052311413681470b123dec48b49b996ae2284181836f0bd60acc16e80bf164615bc2a68b310b7e31144f089e718ce22543f18fbf13713aee159836f0aca0b72450c3030bd6228460a89d50fc61b3c35c8fa7162522861dc8fe91601110605388a1088126be26689479152251a220c7fb1faa11047e98ebb16062a0452589c9180a20ac7fb8826888311045ab48a1814e0dbc3fd82b301da26bc450882b13de27b44848c671856245462288071d560cec19e87291fda0c0c6388cff99fe2cca7f6c11905660dbc7aa8bd705ba292c0cc8aa11167346444488f51186088403c88b30b7e3e6a450c3b311420bf41818a2f15463bec02482f505f21f7416382c90ae2118401e48a1877e0dbc3fd82b31d762fac77688a113de27b46338c2b122a292c62288071542391439488af19ff16fc59248a19d760efc1e087fb104e1d6c67f88a11fd933fe3ad875906623fdc67f8b511f763f5a7fbc7610eb63bb41598beb077e0dbc3fd86cb1496272c4e88c2b188631144038e450e521e544528ed31feb23940198ee89fe7174c2e88ed29fe3170c2e28ed291432a845448a4b0b7e22827f7c9db126a163a7f6cbd703323bb45508fed1496074c4e588e305660dbc16e8c2b122a31147228f389d770dbc3fd82b30662241460a8913180a279c4ea882b104e31144038eab14961d643b087210e5228b45348aa119fe195476981191d753fb604a809915423fae3658a4b17ea080a7cdc0f301de032a4d7c7fb16ae299454e830316463fa44828c15180a279c4ea882b104e31143f185bf0d9e1ae47cd89ae9fd30c0c1b782b31fcf0b747f2c0bf1f7f05c47a3c31301bd029e07680a71e8e3f445614f47814e1fec15980ed1e8e23647e88a6d154a2d6458283b906c60bfc7df4fe387723ee27f0cc1312553f7632689689fb71224210844c8a331fec5be87ef0a313f6651185c69e8f029c0768f471fa22d645828fd385fe3f6a7e8c85b1aad3d1e0538b9d91b203b24e7c9cf0e7e36dc40b48d990d22fa2053c7fb056603b431080a7158629d451e8ac1157e2e745588eb707720d8c46c882b1f6a20a462f87590eb62af432d8fd115761cfc793871915660874364833b1e8e1f8a7e8c36305662da44e58907122a346c19d833d033a06947ee48d986c60acc4f789ed13ea24246338915112a346c16e8b6906760cf41f681770472045409f81a902c623644704b9d814e2e745614fc1929614825cec0ed10c6280c53b85c79d86178c7e042378c16181c79d40a781da08dc5ce8fd50b8e3f543fd82b3014d3efe7df8fb8973b08dc5ce48cf972e233a7e4c033006e29740d182009f87026c04c87a29f6b1fec1df8fab8ec620a261dc75318753e5e7af81a315293dc60b88ef3862610325cecdb91df603b250dc57b161d273e7e1889b8caa3f62447cfb5013e028c447864286db2c4c2bd8b22846f03b411b8fd506da171e5ac8b050b8e0ee46318fb886db3f541b68fab1fa23f247e9436d9faa0db45ab8fdb16050db67ea87fb08823f6c3658a4b141a2a0452489cb1392263c4838c051e4a20ac41387590eb61d8457f8f2715fa24341b68ed31f4a2bda220cfd50ff62c041dc8f09105627bc4fa89091f2d08de22080ed046e17ac4e7889b145e2a8c7f08b5c913717ac3fd80ed0606292c4e48c0511363bcc41487590eb62d4c32d81710c823eec234852b0a6215b42a6854f096e294a44dc3031496272c4838f2505662fac4e88c43131e1b2c23a87fb01da3dc47a08a1b1fc6068c7d28f5f05be228c2b0889b12d20114324864b040200dc5ce4fe38bd6288c54b8fe181ae3f067618e55073e37a250dc3031496272c0768f71056617ac3fd8331143615044b486451f6a3f047ecc02f00623c327e0cfc301d922ae2a082b3018a03cc4554a1b94363f0c7dac09f0146190250dc0d7001a286c2ec854d1fb216b40b4810a9ee30c0c2f58f71121a0d845458a1701ae39527b8cb1f1516285c7e14f63913201124e7c5eb0ff62d5c5ac8a9f14560c0c06b8f6313961f8c36289cf168d3d8e1818a2914ca0fa423a82b3131e241c7928b231ec62d1c0d186c505be1f8c2b080c513a2272443f8c431136240402282050402098c14e4f6394562a7c7e1423788ea11043fd80ed1f8208dc5368aa516ba171c18186cb13a227246218c051056209c1d983c1077e1d6c3b088b1113a2394022817106263dc4774423788ea1fec15980ed1ec628bc55181711f6a27bc4f8899111de24244db8b251fb22ccc2a0823712a13f662ec85ff0c793ed65518a2f1056209c1d987590eb60c4c2068b510cb610441d08b9f04ea29ba11bcfc3046d342e2908059129d08de0b88aa114d22a8c5178a2d0ff60acc3108b491be2068c32486470c963e945ce82fd1efa08dc4518d191136238c4a6887b008a031468582e105160d840ff840d03a60ecc03e85210a3108de11b82930e4e37a43d285130c853df6159836d1ef92e761598eed1e82) (ReplayFast.packedGroup 6 0x20a462f81470eb63ae45be88ad1162150447b895f11ca25440c1822103a6067c39582930b061b346a181fe833301dc17f87910bd61624252407b9bc2378c3c8836f0ff60acc310819913da3ed44148c5f00f6068c3608723100e27844ed89911212244c33682e106760cf40c18649028e02a45bf419986de1fec1598c2b122a31144038eab0b120cf439481190ba901ee46c8f4b0fd901de0f981ef03f20dbc3fd82b300ee06640f781f9051a241403d428d988a174c3fd8eab0ba222a447e836f0b7e0acc4898c051f0a0cec7da8c9080f707bc75d8c4480ef1fec03d807700fa17dc7bd41ef83f207cc0f741f985662fac4838de1125a3f8a0f9ca6306de1fec54a81f315322f9c369886915023f8c497892d0ca624246158bd7100e065c6c441f38d6a1d6c73c8fc283df0dbc3fd82b30c4207bc0f9819993c2276c4f389091226301444a8bd71dda0cec19e8fb51fc606640a3822111fa1e4403f41f38ff6245c528858883df1fec2fb8c5f198a245a093c007104a03041b787fb056618840f78517066e27844f189db132224244db8c051eaa049c0d186c10e463df47e18fa51f0607e466888a318ea10ec4a68520824f0acc1b7833713c224247aa89db180a244c4f189b713ca145c1dc83bf0fc21fec31087911bc607cc394872b051a16142fb87ef1da623dc063888501de049a2c2c5eb0772129646c8e1715f10a362f5828c83e70acc1b789091eaa20941df83c10ff607e463a87ef115a252c4af84a50a421b346ff8f8303e63df44514519818a220219bc36f0ff6201c39183368a2f20941dc83bf0fc21fec3108a631bc21e446f1833713c2278c4ed8909136e244c6028f4117ae3bb428b8f450e523b4c2fb88ae8a2f0efc1e087fb18ea22b4769895f094b146c2c143378bd63114146c5b50b7e23641dc8afd15f219542a687df1e6616a20f7c3b911b22bda060c00713722a745148a65164622841b787fb056603041b787fb0566311440385d10ba62fbc45488a3134e1cc452389051226301419d833d1052317c0a3826d16f903064f089db1212244c6028bd71dda0a32003c36f0ff60acc3108a671fa6030441589ef13da24246a88c2b122a3d5462288071d560cec19e87290e4604646f188891152228c68c81ef119a23f44a68791066e16fc252851704423c4c03c876304d2254407b80070ca21ad434a851908f2148228bc9090332060c170855f12a1129603d807d1f1e03da19bcfd30f2204646f18d191aa21fec1598621094a175435a875b1f0e145a0f7c90905660dbc16e8bd7033204647aa88b28183299c7e98de3018105f639187a48183299c7e9879103de03043fd89db180a209c3b082b306de27844848f5513220efc1e08b7d02fa068c3608723117219b20bec1ef0ff6276c60288270eb605f47e984a481831fec4ed8c05104e1d843ad89e3136e05f41df83c11fa60dbc25286c10e461e44060809b01321e92060c9e113221b040d1866d0c921f44668890905660b847aa89db126a244c4f189b716fa030445f8943066e3e6c2648fc48183264436081a30cda19243258cd112120acc1708f5511de2df44588937186a239406081d3171e015c149843f0f4a11fc0ff41ef82fa0bf41df8fd306de1fec1598c45100e3aac39487230f2237846f181ef0b8a3fc44548d190ec223f44138e5d094a27bc4f68d51122a3e1c11083410a2f03cc2c5887b03ef19344a841ef9fa61fec1b788070e46378c6f087910e523aac622817d077e0f040fb85d31fe6172c44488a9119a23f43fd8761104e27c44db89ed122a27bc6a882fd1fa60acc72e84a51f0e08841a080f7018a0b840f781f30d2a13ac3d141f79fa6378c6f0879105fa1fec15986210baa048c08c8e5d094a1d6c41389ef13da24246a8891505c23e1c1a081f716e1129617e84a51aad07de0f9819903ee1f843fd82b30c421d8441389ed13e224544db83410f46088428b88fd12ca1612252c7ed10d23c420bec3bf07823f4c1b787fb05661e446f08de302fa27844ed8909122624d46028bd705ba3bb441381990ec22df447b82210682045405488a31e7221f42e18ee70949378e46c8a8082fb1fec1b788070e5231147558fd31bc21e441df82b302fa3b4c44488a90ec2230c47e882713de27b4484891517ae0b7445781991f2616fc0654de191b228323c8c8d9149105f61df83c10ff60acc7228119121624146218913180a0d04413875b0ec21e543c8817d044223f447c8ff500fd05f60cc817d03f9299e1b787fb056628a454e89b9105627bc4f68c2b122a311440389eb067a299c450c2ff1141299e08c84cd1152269c4848a470e6126e61dc88a191b22c02220c0a701da110445089b9154617ac53382fd1faa3bec6f1856f00920f441e785510a9e15cc4de84650029299e6f088a113722a845348a2d06de1fec1598a670bee17e42c489e113b624244898c0517ae3bb419d8fb503322dc22c4c5f90bee0dbc3fd82b3188a3aac2c485c30b8a0cf4451891916fa27d47da4a67914226e45508a69145a299c4ed8f851649299e45089b9154229a4516836f0ff60acc31089171f0a24ac4828fe714cd3e161b787fb0566244c602833d1f6a317c0a38f849bc317ac1d98de105fa378a0fcc79b03f21e827bac7230f35378645089b9154229a451687fb1bc230544f38c451d56)) (q (ReplayFast.packedGroup 6 0x1b844c281a31b92334273cc2f108ea3b6c19786fc85e33b6c35387db0022003c032800d005e227c36986ed0dca1c844c48985003e39e450f8eb90fd62fa4008800f001a26145078379052e3aa451b82f11c993ae6434884f141e28dc1bc82971d531fcc3ad8dfe9cf315dc50b4e5d85fa378e016802b01c1378619787ec9b5f15dc50f4d8982b218ea6c2c86918e535a6018802b00ca126c76c849e9a9b0af45034d438022003c00686d90de61bc44c489851a9a284a67ec0c719c310f421b8b9499ab1c8439186851445334e4a489da99631e1c41e4c918e861d040364c0b8de2127a600c3a3074a01b25e9c819102e0e8c1d28bd297df206440b8681027633525c7c257171d2f9e39b87be971f04b41d84b7183462b12533c359049a0d7a500c79b18021f8a4dcc10d1d52052c31d4999837a1a024b2c2970d961e8a49bc37905fe068c46e49179be624364c789b291d3201c402837d06f6131468548dd9322242433688cf8fa60b6a45fc43b0a82233c33548b9837a1d0c3a082e705d604dc03648b78fee22ce1a48ae6910b2a4c00a8013137d21fe32582b512a118961bf872f100d11de32582b512d110fe3f987230c8e1aa43ad8885104e10fc3478dc71b5e266c6a880290992263c61589b5179e201c7e1879b024a090c02c8c750c4a253c23e8520887f1d6c3f98885104e1aa4323872308ee13dc43f89b513662644615866b100a105c7d084c9126e158c21f48af861e0bca43fc7f30eb6221441384f708ee00e4414887f02921aa432387231f861e6c456888b129624f4457866b172e278c40284c50c4a1482457c4f71143105c22e48858eb61aa432387f30e4627bc4f689f11322354461589b7179e19ac5fb8c8b1ad220144038fc30f3a090c0ba84c904c6049445188a91202238414c8e8d034d11de3ad86a90c8e1fcc3918885104e27bc4f88991136e11dc33548858eb622143ad86a90e46228423c879a914300e43ad86a90c8e1fcc39189b5136626c44c88c2b180a2f3c3358bf7100a201c41482430872049443f88a30b9522163548fc3136a26445cd8a8890ff1d6c354872304de099464589990f39207618f88b68f2321445f4465190ae39322e5c4f70a2f05245be436b90ce3e020f7c6c50fc5012603b80ed066201243ff81ef075221ac1d9836b1b72145a2c4c17101c9145e1d4831302e210440728253026e0eba1b5c07701da0cc43ff83a910d614dc18981710822190c129813b075d07e62fb8c9c83df01241b783b9076601dc07681ef06d616140fc436b95fa21ac1b541ef8a2e0ee41d9807701da07bc0fcc1f9160507be1dc83b300ee03b40f7857b03f22bd20f7c30300920ee41df83c1076607bc2c485bf188a278463387e30d722bfc7ae8ddb0aa2153c4e14589941a2a0418187fb15f23ddc3f186b911762bfa0f7c30300920dbc1d980770ff60acc076858913c224245eb82dd0ab62544322819710d6223c37386811bb207bc3a681351de51626076807710d614dc62285b51cf51616181890c8a2f0ee457b807701da21ac1d98f70899f361462244a58d721f8a14ec6e71961012603b80ed00920a364328d5681830b7c6058f9c80930ee403b80ed053a01245ae8b0310be2a8c51785c680930ee41d9833101820a345538b0510d605c4189841104a60ebc09d81370c86039429b8048851b0c0c1b0890d07720a3442f888f15fa288c1cf84a502e237a429a8642851b217c44782b306060ee43fd83310e920a342f085d90276129457c83a70a82093412b8f1915fe1ae43f189cb12d21914798871d0e3214242118cfc894b3044015802d088305c418980e4851b1d2442f881681830c0c1dc83b301822434146885f08820dae7b88afc81830ee41d980c1051907be43581ef0e9903063fd878f077e0ee41b580c1094907be0b781ee81830c0c159866503461b143f189cb13a227244c7890718862fac16f8fc9018a158443f896911c6240432586470181129642f888f077211047ec8afc8883217c5f243378a82164214ec07701da2c9c42f83b915ee285c54585c68527272c3f1428d960a07e64358f7083e70a9c3e241ef881e1eec32140c183a60a740fe40a78e72207203bc0ed014e001c55f80770181049e75f833a818328f45008a7506de1fec1598ab501822b04093882b1f6a20a462f87590eb62af40f789e113b62424489833b067a051c453807f16fa233447e8ebf17ae0b847be82fd018a03dc2a08951186a128c55d41ef8cb60dbc3fd88070e421c8c55d87190da63f2a093ca0114ea0dbc15989ef13da24246158915188a201c755833b067a16fc2e885d30e421c8c10e8ab7111222a44748aba818328f453a836f0ff60acc06081ef13c2276c4848c671226301419d833d1f6a317c0a38b7d11ba23dc0938ebf1d6e3f9417041ef8bd628f45008a750b12133a0ccc8fb05b9030655a87fb105627b461580c0824f2da416d8177047206a203bc12700ed060e35e8aba824f17ac1dc8cd3156101de1dc8ab107662afc3fd807705fa2ad406089db180a3f5c413875b19c22af2060cc450b7e31c455b407b82f606a203bc3b9156228f45008a7506de0acc55a85cb1fcd001e05380ed0882001c060812700ee0bfc6f08de300ee0bf417f807b0fc20dbc3fd82b30c421e440cc89e113c6276c47789b71226301419d833d1f6a) (ReplayFast.packedGroup 6 0x18e1898c88805f226c0174061850607a2017c00f001a004423c8a2f1406262c1788065138200bc51b8f551b5e007c2428cd50d4e1bb4369898513121d6c0038a0b1302270c18a83c705e6072c0f48091050a09f40308cb50e3e0d7c2d384b680c31914348835713ba266a017c479145e018c018802f00c228ac4268f810dca1fa467b83191f260f8c1f282ab012635a473b8bba80c319cc1d980608ce711e4517878f006200bc3398f4894170a5c1bc8dfe94070bc4016802f061e0baa339c4850da6280c17886730fbe0bec008800f00ca07a4048828504fa210c74c871e94070c6470486ed10a23722030c00d001e00444e08cd50f1e11e451782f100c60184016802f07a60f7450783ad14160bb43fb898b170a279c44a8edd14060c643768dc8942730ac4964479806200bc23c8a2719ee1b545094e998b4612da50bc31302e21022491c1cb05f511e6018802f1f420044007800d142e26147a58e990fc6275444a89d1136e272c6158479141e36bc00f829713fa27e4805879d07e60fac3ad875d0ebe0504453889b124627041e2900f8fee201a805c479141e0044007800d05e200b4017900e9f4f0adc4b44f9385e2003c41e877d1eef07a417d447988f228ac6d7c6551b5d246e42a8f1088f30044007800d08f23e4c7d3447992360044007800d142e261474c900b1316292c4e8899f136e272c4838c2b1e9600c401784790d2a1a3c32287d30d0a1c8444d879d138207b47bb880488f3246c008800f001a285c4c28e99149627246028f4b006200bc22a8479140240543908a370d0a209c3ec8e1288f31154018802b0022003c006851308f1246e008800f001a285c4c28e99149627444cf8f4b006200ac3e58f55123628dc80a868f0a26115423cc4790932269248dcf9312354056008800f001a285c4c28e992016262c52589d1133e26dc4e589071e9600c40178a010f461c8466a8685138219144258691103207b41b0838d1b8a282a805c2f1005a00bc18482ea9d330bc417e83031d313d56008800f001a1fcc8054a178022003c0068a171eaa270a809c1690c753e4e3ac875b146e215c788c3d310791216018802f0909285e18b8031005600bc50b8f930dd2086c3dd8f10942f003c006801107d2285a808c57b1389285e50b8dc90dde2692807c36105da262c1bc900a84c709bc131500d82fe05d416d426384c60faa805c89b13813c3632a8f0ca013182460c4daf806200bc6d740c9819215aa66ac72319aa195451150078b7e1fd44044c7b90ca31ea350c65b0d41401614b851f0f453bae1ba8eeaa0070dd416d9001847a0faa7ffc36106b13ff62e48c449ff717247734ff991be06a27fbc4f70d1d3fd64968c2b1a293fce13e87189fdb08c438f4fe984620f7c1af4fe786f20faa241c19f09053cfe1bb8f3e9fc727844044fd99056317c4bb4fd384620d7a7e5c21f100d3d2e018802f0d4e1ae47a54fc58e5a334426488049f4f3bcc50f4f779eee0b7a74dc37f1d353e863908f48890b19543414043808612127c9c031005e1ba43434d4790c2351a7c7c5ef0ff220ac2c883b301ce0d627aac3291eaa246a7c2c00f001a00444e24f7b8ba220127bbc011001e00342b289c49ee334e41ac491b943e0044007800d1de50e0e444891b07053d2e67b8a269e8b25244e44a178af6285a74cce99140d3cce1c3835685e30bc47a54dd984f60ab2317c7fb0782391a178c62f058a0af4178806300c200b40158efb1bb20e9c06e8635103518be016802b0c5e376208ec3f1023a0faa76cc849107537663ee856e9a9b0d2c11a42f18022003c00689c11db23ccc6a689e118ce0bc26a6c7f71bb2201c1b78d4c9e673ccc50f800f002200347a289c305fa3d56016802b0b113bb60ed83cf05f13766008800f001a376400f87db19ab00c40178cd485e30044007800d1bb2007c17889bd0fb61f8c5b48eec9e973ccc50f4f458022003c00682f1137a0c046a64f338022003c0068f329e7308c438c4f3385e226f4779c57913893ae613f871e9bb31f6c018802f1d72378c7798a0f1bb2272c4838011001e003415e82c51316282c51d8317140537667998de305fa0044007800d05e226f43ed87e30d4e376451186ab0d86289c77c89a49e67378c17e8011001e003417889bd0fb63ce43f186a71e6637645118a170d8615e44d28537143d3ce67798a0f0022003c006876f146e1d644e48c051db236663fd8d989e670044007800d05e226f4018802b1e23127c509ca170af6284a779c011001e003417889bd005a00ac50b85790882287a776c6a71bb2288a773c7f31a293b6616289809a5f1b140d18d2f0fc53aee0aa815306b52e9e3068ba69d73288c6d7c7370d0935a63be877b01250bc66a68011001e003417889c11aae216442d8de30fca35a45098a17001a003c00882f11382355c42d8dae9cf31924325887a9b93018c015802f042e086c13b82ae8183068c0604d43865e1faa178c2b10022003c0068edb1cba0bc44d286eb0dee1b7c3788a23130a262400f843f0e4628dc4ec83790f22270a178cedb142e0bc45118d431b5e1a9c008800f001a21a44278865141e28dc00f87f3087e1c8c5c28a2713c21b8449b89849a870044007800d0fd6350c1bc8be91385350e50b82f1144610ec72e8edb0d4e0ac4008800f001a350c00f87231cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x21454989ef18ce26e417e8305060229dc53d81bd1a460af417382130f1a20441c98f6f0e312a4e382808301020214415882f0ff61fe43ac873f14fe2a3c38b87190bb212d41198fb112520d3c2aa8c3c937335c45438d5f0fc5203e54f8863150619946db86bd0146027c041808100ba021431d85ff151e1fe469e87e313a227246218c051056209c1d983b90eb629fc54d82c51bb60bec0e581df14ee070c14b81fd101e068c7c5480f8146016c1c98c5305da02d44dc47058caa2a5c02f8f61182a2a9c6db8705101e2a4c447860910be2aac54f8d871aa91c163828aa3151636dc051809f1acd369e2bc8a929acf15e481b442b885611ca6adc24107d530566db8c149a7704241ae4c159a76027c051863b182934ee69d8d55950e1c146d34d3b8e0a2a8c6aa8aab0fe617ac3ed80a3013a020c02f865b0caa198c54d8a97087e1aac54f8f61093e1bd469e81e90fc627246028d3a9aab182460aca93101f1c144078aa2932f1c8c4cb866a8e0b1c145454c0b94260fb2382c7050146027402f86551ec2305454f88651816356c5494c158caa2a5c3828c15150e359c2bb8a9310b6213c553843f155530566aa805f0caa3d8454b87051b6e1f6c051809d00ba127c24c87e50dee1a5c2158a9b1b0e2aac4288845109e2a0c5538a930b92198c49481c31b562e5c4f1880d005e30526d5ca77152e1f6c44b8a7b019e290a6c3cf4b1b56267c4f88d869ec310942284dab8146027424f84990d2e11544e38a9a9b0f36ac41387fb1b0e29fa7a5c7d91ec1355632a8a970e0a36dc3ec8083010202143918aa710ba216c422865b0cc619845418a9315562a6c4948dab1aaa271c4cf89f11b3229fc6c385eb0bde2e945474d878cc6198449487db0fb2020c0408085104e20bc3fc83b3151e042438a85b09aab1f6422a8570998304242d84c15977e29ea382c65515162a5c042808301021f9c3f58c15153e36dc6aa8aa7102e1c843828aab1b56017c32d830f1f162a6c330888f15261a9c32280a3013a11446c38a870dee126453b8455112e33044e34d878a3e10ec3cd890d0cd535563828aab182a2a7c54b843f1acd30564478a93182a1f9a68bcd5310511c164478a930fce1c1454f8c158de22a1c2bb8a8a932f2e5c4f188048e0b19543f58705061e29ea382ca971b0e1c1455387eb05fa1f9c3538d550e46191453181a314fe19b44cb8b97182a278c68b8a8306f22e143e782da9a2f028404f8d169b0f1c143f5805d00b60c3c6c383b08e0b1fac1878db71036205c3828f4b107934ee69d82faa06f18ec54950358e82111c38b850d085d40ce1e3903302562e2a819c30905d140c615487c09f031b5c7c043a187422e3270cc3931c3140be17b806105e940b6119871ca04b0bac1738137204940ae15f82e720530e3c1c8806ca04f0b0432c82eb05ce1a04341813709c2409612d806c9f5709947d54c0d8dc23032811c80510121ca41b98d188e6319a4398502192a627ca80fc6590d091526271813b00d9151e2a38548a03b40742f18de918de0e5440c501d9036205c1cb8c6ea0372e341d2881aa033264448488cf0cdd405e36e901583ba1a7a805c72d1a393fce1eb883e9f43218415487c89f270b041618a269f0b20a462f814304ce2df27c0c6dd0ead3d9e29b886b0c853d9601480270ce13d5633488ce9e97017402d83d307ba0e9a5e9c295174500360068bd2980300346004237801a08da61dc00d187532460068c909cab003472a48b9801a22e25f7c00d17dd3cd60068f349d9300347644f49801a3d9279dc00d1e753bce0068f669d8700347614ea5801a3a92756c00d1d59022600680889d4700347514087801a021a52fc00d14bd022e006808a807b003401e403f801a00fa52bc00d14ad3abe0068eae8e9b00343a64de9801a37a26fbc00d1bed395e0068e5698df00346374cf1801a33c2608c00d182133d60068cf4975f00345d74bcb801a2f2a5dbc00d176d01b6006806c973f00345cf4b8d801a2e325dac00d17693a7626984b69a9b09346a64e5d849a1c72705c24b0469378e0068de2941f283c4de451789da145a6f1c7590eb6295c4c44a278fba288e0068e9c943f003401e8a1f17be26f250fc9290062283e77989be940f196c3524031801a00c24efc849102d00be1bc880c805b191c017802d0b8e281a016cbcf13be00b2503ceff16fa07f412088a28b8f073c7ac86908063218c2e3402f834200b60cd8b9480570c441e38e848043067415a82de80230c4417c400f8632382a006c00d140e0c346f1400d9cba00c4016802b0022003c0068f851e9226f42bd8579134a287c06e8021144e11a42b98633093100860178a230022003c0068f49137a3e146f18317130a1b140d1802b0af2287c77d8a0f0fc6272c4c780210ace3e727a4c31b1bc53a663798bdc8f2f1e5c5eb4dc98cb61e0c79c4daf908e20f24fec7a90c7d27e61ba81a505c500860178a230346263c48388971f3a0b8c16f824706ee00bc51189fd0042132c21b89f91a3135a62fc882a99ef10fc00f4cd587a619425ddc28b0f8528de21986490cdd27e64fc8021056e0ad443d4a2f83963772515c4551bb9280e29787be93bb0ef45d1489b908e20fa339c85d0fd11216326864f110111e62d482f18a1e1c5a0a1c141028620aa049c279055d01960f482851fe5) (q (ReplayFast.packedGroup 6 0x2ef602d8bbc80db016c0364b9f80b62e7a5c6c05b17192ed602d8bb4a1a3091c1c150cf85b60b7c337812109962292866c6ab034a2f3c12382daa197016c79d8013002e005401f86a0a193191c355866aa18f1ce438d50c586022db27a2c2b306023d145b650c3825a0432860c31705e93e5602d80171f2942f602d90bd0c3a186c00950bf90fa228c15a8eeaa17b016c30e861b002a3ac44de50bb907a414c17d50b980b606f44cc868309c24092635c86518d540a602d9028a16f034c18f8dcc93fb016c5c687188f4f1e9c4fe4f9980b6005c7cc4dfb9bf61e6a72cc1551cb142ce8558b610fea2cda855c7f30ff22cd24bacb590fe62d6a40ac05b203642dc39f8815171a1d1c097813912ea0afc855835d05da08cc19181c292eb016c80d90b7171a178c4ba90b2a16f016c4ba901b10320e8c1c98de921672b8c8598ae6a16b1c7438b8281046942ce2bc8c7915dd42be02d80150026005c4c050ad8e2e42cc38d497580b6406c8568ec50ffa42bc1d18815180213544ba883f107a143c3c3861d151d25d602d833112ea1c7438b828121621e141f2801492eb016c19886630cc225d4858871b050e1e141f28012a167198c858c27f046942be02d87fd203642b472a85e316562c6c2bc8c79166542b602d85dd0bbe300472a501b80b6406c40b50ab80b60e4c72a881b02720ba2764c05b10ba3b22854c05b0e9237e45f74e7f865639fa853c505084e12da5f0c6e317c142963c58842a1470d4c38e50a1850e09fc38c509f8da21a7a84ec5bf1b85426e36a869ea13304041ae509784561c6284ac6ab15a9415637a9054a127134426e8716a1230dec14a83eaa11f05c4320508d91ea3462845c77b1075422637a87c8a10f0a9c209508580b61f043df82a70a6a37a460888209aeb1fcc6ba508381da2b1a840c43f15ad41fe12482aa9a07076c681507d822a28e283dcd99198a223a83ccc051b3141de4b489ed106141d62858c7ea0e7223c838ccc51dc141be57481a3155d41b603385e8a0d72bb43918ae8a0d31ab43548b129b7b191c6de50679c822c742df8b2aa0cb0eac2d985a9025e137c2f4506383b60bca830c1730262011c070505f826e0ec282ec31906be062c0f44fb9947631dc7dc505b87c632c2625c61b189541663ca83eaa0af016c00a80170026270282ac0470431414e1428f3b80b63cea828c05b0c3a3ac400a8013209f00f417d504d9c822012024c2cf0091001e0f5800680ef208c03b40b3859e02ca254c661095140d602d812b00d901260f58048800f208c0034c578ff6315a03bc2cf00ed27ae3fb89ea8a7f1cdc29f4fa38fee3e8a059c82301653bfe01b8efe895312a481a4d2f860634ba782ca251e093b863fd8ee09dd70bfc7754f518fee3d427d2c6c11f493aae3fb8eaa9d43143c7504eaf8fb23aba4ebc66313ad361e3fb8d868a731abc29c50178ef2405a28bc09b0a2d07e63fc81f88b9700e42e5502d8cc640b2825c77f140d3bb61888eec97670b145d948b5847622d27b7c27d1edd028e28280a29a9b06446a64e0b830e382a824c5070e3d411e02d80150026005c4c449c380b600540098017138533a66748a5780b6004c00b801514ad411656081df16a131fe02d8c7e9e77005479d504383821a12820c30907a60bca81fc3b3105140f61938e88a0772144639503985b60b8c15b80ca813f3eac04f442d885a12da81bc2c507ba0bca7e5c2bd061a0bda7c5c31317493d2e00d810a9d8327ec38c4e698dca309a6dbc7f706de3f2a6d5c6ed1bc1369e2f98c9c9b370c8c1754d8786de201a6b8c243047e07f260dc1cb183535be0c381c29acf02fc06e445b9102116c3474d5f84661c625ffc54d17fd35560eb82f29a97006406a4d41857a2f0a69ec64b02ea19b2655c7751955348e3b38e8b04de2a1a656c86718d52dae6bb882895571bcc3f64aa78b92370a02dcd6f00b52a8e120824707e52a6e18682e69517070c1734a878c8e1a42457c2bd115d2a0e0c281c294f70c140f7499d858a383a30bc7271a31071e10d8219030a071a051c42708e5016e5458aa300b6369a04fc7630f45016e02d8a8a813b1c8430b4085823e0fb2041c5c50b86228a040c78d0e31016e02d8a83013a3bea02fc37d00bb174c404405b96d62aac02f8aa707d21fcc051809f013a017402d8db70c7617ac656808110560c3406e83b11c622672040c05f154e2dac55587f31ade2a8c6db80810106021453d8a8f0b7e32b469e89ef13da319c6158a870fc6345454d86b91b3532b604f809d01c52a1e051809d1a7a15ec3f18a870d4e32b25e9c29117a5305639582950f392e9617a8ec105f12dae051809f1b6e182431d49b98b1e201425089b8953f1b4c3f44a978aa61f7a549c555174929fe0db82ec93731c8438b49298fe6209a447c7f706d2201a1a2c4ed09f61e6a02fc0a3013e0d14447885b10be21245518e6900bd203e25a85a88e0b1b5c5b542099a820faa050c6a50d3a0824381405f90c62a0c5558345153e1c14042805f101e2a5c05083b914fe0b144dc873f1526209c3ac8d4b0e3208cc3ef842d096e15544944a938106020404287f9151e29ee051809f0bfe18ea4dcc345153e020c040808513de319c7d883931f160c044dc43458bb20d1253bc6cb1a650286555880f152e218c5418a9f0e0a028404e808300ba) (ReplayFast.packedGroup 6 0x296c8d985a91d42143c7b0806b2159296e1d58a5b002e16c422887d923a301ac85a4225850e089485651cf811626f42be85ff1109473600985071983155466051a195de2d7c8d08ac0a38b471457851cb89a6108c22551c995d61d6c57651c795e22d848e2cac3000e2b6a8e1c2b306c60cf25f6cbed1411470615e82eaa37f0c2452151bd90ce2fa28ddc6112373005c0098a22a36f0c8c17451b58026007a675c2bd19d546ce2a98555011546c62bc8ae694b7005c0098a5b08a146be43087c4a35b10fc5ab51ab964e46a62bc8b40a34f15e45a144938926136422951a580d201ac1d6519b89121084227518195fa0de45694e5b852e2bf2178c2f1003a396c8c086590cf6466c8d28015020e05542d784af0466112c38c86d50dce1e328d2c2cb050608b61168194a3370f7c1f08014a303460472dc01d0032466c3ec867508a20eac0348e5b0b51466e178919b0912428400a81550ae5468e74987fb15e146860038ad8a33f21ac3e25169a2d22ca28cdc01d089e112c32c867b00d2134c8cd919d82aa05442d7519b8032005463f810b04fe16c43ee8194a3330f941f18014a30f461c8c7c0ed15e1461e0768af315d22bac21f8aec99530acc65442f189660bc22d5c0e101c604c406a42f1a30e463c32c82f10b55465e608881ea32b0e648c9c30905cd16ae047801d003215342d5810b00d2112c8c8c4890ad946168c28b1ea31f461c04783ab003200742288069021601ac2d7850f2159463615588710f89462e19282e6a313197c3ef5187896640b28c2c5c91671460e19182e6a3030eac816517f970a201457b917d8b922bea8bdc39700d945e626c844a9bc7378c3ad865b131145de390880499ef33dc4c3517580da12bc7515173857e1c6439d8e57213340a484c517196a616fc597516f80d201ac1d7516d83460bfc100508f90d6423a8b5c6ab150e300e60187e2a2d315e42ff8b42901f154c40751678fb2194c8b2c5710ade142c21551638c16181c897c015225d0a7e14f9161879e10428afc3a30ea22062882c06d073244128aec5370c81456e15d8948a2b31f7c16082c3007d455e3ed82eaa2ab196c3bf8c82a2a71dfc7dd51518ca61b5c0d88bc8a29f0b0c160913a937330ac4b389b8a257194c36b869e9d9b03bc7664ef1860a3bc288ec61d0c363cea88dc2c9058e289a865c3e50c1e210a828c69b14af187430d90a5106e20cc86590510fb6295a865c61d0c36446c0f390cb0fb60b1c89d86a4a2370b2400990cb83ce0bea852c69b0c36187485282c900260f8c85d50a58d36186c30e877f107a0f8c88d8eaf14ad1a6e34d90a51b211a6e00c912b0d360f8c1f2911c8d3744ac16488430d360bea852d0cb214a376c89d8575221e1f7482750cb87c60f9441a911b219644fc045514d858e021a8a5c5731c9a20ec1f28bbca2930c4c17c4daf8efa36ba758ceb1228f076c17c51458dc6118c5c451438c1a3b628a0c29f042544fe00b846b221d44f60ed82faa27711bc01f513987ca0bea89bc4711bd60f641ed90ca8e0b194c382512588e20f441e79124a26b11bc3525133878e0d62898c2790f8944be0098017135544b62878155050e0052895c5510ae944a61e88c7f057a0c2417b512788e2449600a911c91bf237c4525123896a42d2890c2bd061637d288fc2971bfd44762378471002600fa88dc1e50cbe00543c48e7ca197432c52b869722331f642ba511783ce3d242ba42af8432085c12882aea22b1e1442151138d3e079c67451119b72038a887ceb10a9e15d2886c3dd1085442e3b982a10f854426194817101bd441e13b82ac83271c6c38b81930469441606982e8a207077c17b5101857a3f2c17a8d0519be31fa87fc57918e22ce287ec5bf0b290e661cd839900d93ebe2d685a9020212bc036424186f21fcc49789e113de3f9c1f68e8d1a2a09047c2811f1f5d43ee3ec871f13fe3dba63bc3eb18ee0b6a87cc3951ca543de37b8de0a1eb1bc461350f382ce0f940ab50f18d962802877c343067e0ae415d837306e22e52876c18b0e3d43ae269871c9fe3206c40b874f1801310651d86471881020e3fe89cb139230ac6028fb501063fc43b085f7104d3fc61e08eab0ffa3fc44569022810727246028fb5139630ac75587fd1056317c2fc88ad16fa020c811422f845e00523c5c78b107943a60f281d70e01439e1ae8151021943961c5838900d9438e40f90e1872e0e5403650df9036205c1cb8c3aa1bb135c3ab501d90be407286dc2330329356e1e382f29a2720a462f8d12848f091c6ad50018486400286ccb8d103d435e1a990b0a1ab435433086631309435638b871d05021dc47cc4bfb8b0e29cc5fd50d38fb22e0a1d0c3a115761ae45a243a18d561b1455e405b80b60e822a4c05b0a91409602d9024a057016c815501d80b64072813c05b204d00c602d8030801b016c0064c0180b6300211bc05b046d30ee02d8c3a9923016c6484e5580b6395245cc05b11712fbe02d8bee9e6b016c79a4f4980b63d22779c05b1de53b0e02d8ec29d4b016c7524ead80b63ab2751c05b1d45005602d80148027016c009401780b6005a758c05b1d61379602d8de48e9b016c3a64deb80b637aa6f4c05b1bd137de02d8df69caf016c72b4c6f80b631ba678c05b19e1304602d8c1099eb016c67a4baf80b62eba5e5c05b1795))) (q (q (ReplayFast.packedGroup 6 0x499c9174603907208949338cc10cea180c37286d30dd6384493746038cf620e41129267198232849358f190daa112c26c881d0c06270c36a9276938719ec78c886f0dae19d441c8cc10d4e18e491285eb0c02270a116c22d0029270e38b921b0eb23e6482b89c31f2a49d4897525d8fe6301a301d25d0c063882935c839044a499c93586e724e6330493bd02d138a26942bb89bea4e720e41129267194249ac33d86e7089601a440e927309b201ac374867519821a9c8ba8e95243640b43ac87710c7248947cc905713863e544d585eb24eb1fcc1828c06a4e71b9c1128e10a4e31dbc8ba526b907219d41129267198249ac937d02d011649b638b921b0f1949ae41c82251ac63842934c34f0e39358e33d82bf089240a46b15267857e134c1d590290cf6358e1ab8c5d1ac608ac81a52658112022c0438cf6a42710fc5744839907247bc22786df0de2466c67c921317b20eac2a68d78a4c71d6c34a4d79a43611e46bc5213a3de466c5ff51ef90721bac33a8cfb239619ec44f80691b42383a8d6cb590b922cf28c8c32705cd36863ee85b10302368241cd2130cf646b48c88cfb0dde1b9c41c91ef2342176426f800d232a21d28f7c5d923de46c68f680ed236147be2ec8baf001a0e8c43a854d23de464a8c8d1ad2426464436a8cfaa4c3225476e525fa3de1f7a92ec8771c6546468d6921323221b9c67d5071a0e22e4a8c8c839235a137c2da9213232233ec5a88b5f16ae1d6c5ae8aef0cf61bbc8d0925b232a2c0a92dcb93198a36628c8c839235a484c8c88cfaa3e31d6c6cc51918cf61a9c24486ef232239ac2f585ff01da47dc5578aeb15da2b1c3ad8303245946462a684df23e2464241cc8392359496640491dd158e345456f4e1197fe38442868472a473477491c8ac6a45f15349175257a2361f7a92ac7fb1dc23d3441352539b322b22928c11f07e5493e576807715ad30762a68c1ca49b2bc457385c915c5491e57583b915fd4896302924d0b5d46b690992250dce19d48e591ad0e2e1c743b89247045d49360a5863e88f312cc23c5231845e479a912d231244948fe1178194a46348fc9098675044a376c8d65225a47e48c490986752449492e56e8301160d3d367a68b00a4930af48c1523f891248fa923c54d0301491612983aea44b472c22591ad0e2e1c7490d806900324894047878c820b153404781050c2a16b2921c5ff1cd549067a982c70592260403b898aa3cf1c6482991e70f1948fe2a68570a47b0cec91dc14501ed25be1a0896f0679487e3fb921ea4730de456f5237859248d61888a5ea17f42fc5be4e63825a398a918c54d246148ce3ee81e105f548c630985a92322472a0d3c8df034d396e72d8aba833306643f1522f8bfe16a2909c54d24254896085822f0a1e16ba90dc71705021c72909d213244a486c37c4cf7802633da916d1a3180d33de82b9047002a33dc897522b8026415c8238015130e007c39190c8820b02343c68104a45302343c6514d85924532913c7231b0d489632d8e7319f211441d5806b0e3a060411790b4a44710fc58052219b0e2b42909c54d2425487e1b78340a43b198c1178718a42b198c114871ca427485437a844e820b03ec082921300d9485690a921b891215c290ccd531b31485e5bb8f9ca42b38a437f876d1a91484e4818086a42312245ff48319aa620c2907cae10afa2b9a906cae907722bf2226ce29089a137c2d4520b95e20ee4582520983462b6a8fcc2a30f89478619082e886a70afc8fc42f18dca1bc42264225844a0bc421284230aa61c748508b7506a616cc0aa91e0a40f08ac38e52058af22ae2901c6e90dea1132900c7df059a0b2c51151ff8cea1f7a8fcc2cb0389478e3b787189ac70afc8f142f185e233e467d867509121b543738d63214247ec2b94ea186a616ca6b1c2f11073184c8fc422585e2089433a90a1107200746b18ea102aa005a41cc2f11072089433a90a119f61b5437391f923f7166c38b850f0f1942be07690ae9073089433a82f123f6166c41c8716a3fb2bbc6228ad89ac7154c6b151fb85e215348fc8d63803612d46b151f999f6122473551f781da2bca8fac577167d47ce2ed806ca3e316642ff85e923d647be16082c3144547b65718b2900ee2b328f5c13902760bb28f4c30b2381465615e9194a3cf065404451e5861a47028f0c50f002d477e0a88087059202f28eec36f06d22b228e8cae917262bf2112c2f109be47440aa859b0c22089400b8450a3a3153417884df1fb615b2898c287226146764398c789ac7358c2d94be990ba2fa2875c2a7235d358e09781510215296e7d88395072e0d1c875806c85e3467433a90a114b60bc48ef91dd02aa47346b186d50dce1114045878d23ae168c8f04d63a3ba055452d919d0cea42848e691df05e2472c8eb850f002e26946b191d0a3c740a417651e1a39a288a8efc61323bb296c17891db901e2a4c8eac03f0ae5467652d82f10756467466090a323aa475c41c850f002e113c4e2808b23b23e542ff85791109476637886df0f19475e38b871b0fb20d4c2d851d5850e2dd404450a38b5216bc3ec90a2a3a3004c8e74d638dca358a52dca5b0cea428417891d102aa474e2a691baa3a3296c33a82f1101e46b42448572a35b472c8e8844a94b70bc452d50ad96922d7c5ae91ad16a1296e1d5919d044a) (ReplayFast.packedGroup 6 0x49b404083ab045a137c228814b175e3d845cc824d0b31124e04083ab045a137c0a5867b175d052e040822d09be3f6c5ff822d09be02042288553089e41942ed83ab0b66006c2498f6116ee042c047814b0c823a549364b77845a137c04089ab88a2154c22790650bb601b43d7c3ab0cf73d84903453f96060de456c4081810247bc2108bff010247bc00d822d0f5e177c2118553089e16cc085808f0cea49b411687af010247bc33d8baf0a7e2e6412688188f5f02048f7842117fe02048f784230aa6113c2d9801b045a04bc085808f0cea49b404091ef0846154c22785b3003608b4097810b0296137c2f4867b0a7e2dd43d786408a3f2d7c577925b1605089658e851f1611020604092110cea113c11684df2396112c2a985b3025e089a040c44f045a137c112808100da040409d898986b21f7416582cd0b6612d45114081931219d411682251356111404049ab8cea262e8e592068c6f18dc2074989845a137c37391cb089e112c2a985b3025e19d4113d20700d90206903822b0b4212cc1138a6701020d6a494c0a30ad91c561b48af28e1f43941ad4619962215ec5904603926e2782227c44f084a08b42cd921b0899166674a8818844f0b2c113835e889f08b411288390b3244bc22782cd1445113e2cc91ff19f111363088615002d0d56151840e845b08b4212842303010d4e56681a315690d3e0ed8288869b15e4178c57b161906062a9818108f2486c00b422d86a6153441c822506aa113c54985a90b5a3ebc935834d020e0d3c12b822d10861c3c3ef422d89a60bc42598839089a198c1169230889b134c17884b30112113438c86750c31113e1aa854d10720894897844f072e0e5403684d30b4b3304511444f889e0d543098225107244bc2a685a50c0633046c686198cb64992301c5a5044a20e489783530a9a141c38a8e290dbe02043ef45a5844a20e489783530a9a19d43698479010232d2227c3530dca1bc422743558a9a20e41128e1b103e0d54549927c889b1e348ec86d31c510d56309844d044a20e470d83530a9a180c2d28cc10b62499432d83550e3916962d28e2906b21b7c16692648c07113411288391c360d4c2a686750da635e42d2835909130b34513444d844a20e470d881f06a61b9441c86f11c5233044c386f3130a1b644c484310c06262c0d18f9d131a30144e0808b011200f42a6844d0bd60604178806b00d208944944353a44a153441c822508621a9c1a98b77225e413c37c848921aa186438a8cc10b6206044de80891312007c045834f24e62db438d89cb0f1a263c4198817245518666c684d321c244bc4d586191c2143569128b77209e1be4244822510720d4c89790d50e2a207c6608e10a1ab48945bb904f0df21224112883906a644bc2a6847921aa330493687171066208470850d5a44a2ddc82786f90912089441c8353225e169440f8359059a3842827d0d5044a20e41a9912f16ee1534827512fa05a16943d8504fa25e1f6c38a8cc1209d1c563ed85a50e2944be1d58d8ca1ab0d4c2f5854d107208943538e1b21aa480c034806b09a633040c0881f137a00f404489c1011649cc3f189c9180a24a649487db05f524a69389175225e1d644944e1b8596386a86ac54d1072089486a87db06b2042451150d5a44a2ddc1a9854d1072180c11286a7103e10c486a876f0c32485c42a883ca1ab17ac1d590d49c5b05bc7b34b7786a648942a68839044a1a9c33a867b08f22ddc3748e2d1b1a134c8708613135736342d287b108f217ac040835f045601b409b80bd137a262400f89ab138249cc3ad925c81030b341a58089010138b67d88e2d0c2617ac93685a506b20b344de801f13562704939919a96ef19ec33a83530a9a20e430182250d4e2ddc7d891cd0dce46b4716c2cb046638b40ca51ad8c2617ac86a85a506b20d6c1668231010e473c4d250d59982060438b90d5137a262c4d589c10eb246b28e6cb771f62153433a847906a617ac91288390c060894353861324da16943d8920896ef19d42a6883916ee1b9c8e58d8da4d216c25bbc67506a648942a686031072089435387010892438423c861324da169493387b18596363230cc619059a04247f491cc86a748942a68839044a10c454985a90b5a3ebc93584d30966041c115927b1fb60d4c9018b7706ae0b2c4de80891312007c93987b096ef08ac0838a93069a095c5ff91e70cc649923d8d22b16ee2db21a9d27b0c0620e42a68faf045616b408385a90966489411284310d4e1bec93f8357194e0d4c3d8825ca4ff2a4c1a6838904ae485c3318ead1d4e005290bc9bd1316261c4c4898524f2068c90b527b907215347d7822b1526089493d8357059649f601f8574a4f720e42a6834d196949e675b87e2a4ef075c179820f032949d63be885523f149ce01e926f85fa0be2912c839044a39cc6e49225059608cc00a810706bd489632d854d1072489451387dea4d7153441c8faf072a207a933c5eb24134824912c2cd0fbd48264de898b003e26ac4c289c11bc646b63f98303180d466e6f1925c9f33142c28786a4845b197c11681e30029358e1138194941f482456149c3a35a2c8a301c839044a180c67c8d6319f5180e41c822524ce33046508603089e466c4e186f10dbe40b470849c3907208949338cc1138640b45074e1197fe49924e1c839044a)) (q (ReplayFast.packedGroup 6 0x272c4e889c913a6263c615899f180a25fc5fb8fa7232e473481a8b27163a1fcc8ec8fdb193a20ac1de8b7d115a252c6785035a06a483e2bc88b2a06b0fa44388a7b060a1e3c60390350eb201ac39d84af0a6646368c687c504ea1c6a904c399057e483c5c5503587d2191c4e8899f1f4e272c4c78bf71392301441592090a7240d290bd029057e48461ac920f86ae0404867520987d227444cf91970c8e3e9c4e5898f17ee27246028c9d1056482481ad035005a2b6a904cc2b1fb6172a902d1ef1641480e67a8af6a3ff15e48ff51f38af247cc56851ff99ea2bea459c7fb116547ce1d983b915ce0afc65090f9175d47be2bc8b3a84cb3d64745826504de07f2866c73b021643328f3cab518e248128ecc72f06f638ea8e7c309057a119447d4a338cc228ca8e6ca890af22a428d6c1691a41465e0e78767150d40d61d9920b057e40a41ab8e1b06b208ac0e1903505d945de266866aa26714dc43590ff0e7a07ca87fc06d02de20e2867c22b00d9433639d84af0bae1392042c9d5112a272c615837d010a20227edcc2b131e1cb486484c91b853e9e01c80370d2538de32389cb131e171c29c8bf713a2267c61581a300ba19bc4518d19114a10dc49c80091e263e9c4404d8d8bb2217c65b4d6fa1fe2c7a02ec38100b935862bc8b3881031a9c2188d61010133c645185230b9e057c31549dd849635ba2e5c05f13b9002600481cd08ba1a4a2e3c43d0e5a19aa28cc86b02e24572016c1a306061f8c4e5898f0cde10dc69784cb13a2267c62185c713aa22544e48c05120e14643b2802d077a091c2e587330f9e269c79f88a8805b0c0c45689a30e66014c86682b70059172e12387331346269c45688a902860ddc1f6451983460c0c3f189cb131e19bc21b89d1133e310c2e389071a5e3e1c2e587cf1dd6433c28c82de8b970c0c3f189d1133e3e1c3478691139230144e58c07105213dc0a485cb1dfe3dcc7d34c1d90d614dc2ff81f3092618e22b4c56905c5293e230803e930321ac18485350f7a14bc1cc9129081523ee89482f4813b293c04e867711f633c443186550e7e30743428c3d23ee06ec0d88baf216a12bc8cb48fb949e2d7c5aa809d0cee2c1c4c08b5b0caa1cfc60e868515e6065c61e8add218a23ec68d4c3d9fb646b2527c09d0cee260460e86550e7e36343428a4f16a22d5c3ad8e37036206ec4de90b5175e15542578fb1102e465c0368875025a30f271bcaef158238dc01891cd01d938de5778b570e7e2c0c71b8d9907723f6c4fa926115b1293e5278677013a1cfc32a8685130230748999177239b0e748d6c1bf175e3ec28bbc031236144ce39f86551c6e095c7ed81c11fbb0b1c7074fdb84ae1cfc32a81b7180212bc85a4f7995c6366457b4f35a4a62b1a71bc81f1e6a176443a4981813a19dc3a48c1d1302195434281bf036e2ebc85a8fb1095e30024c0c09d0cee1d2432a86851c6e205c79a8257175d027604e8b5f1302293e377912e9303027460e8fdb16aa1a9c8828ac516c22bcc3fb8b5b16be29c451a8aa915ba0acc181836f03321f8c8f689cb018e03146158907100e3114394855f1fba152a082c5d30ba2346204ec67722ee027415e9132813b26048bb865516a23f6c5ab875b183a2bbc5ae867715b2041417e83111606366404e89ec820b15344c08ad90caa30745778b5d1fb619dc52789ed1856361c8fe87210b6a36346bc8479095e041433d90a11e361a3452f4a4f8a9a45dc32a898116a23f6c5ab875b183a2bbc8d186771052366441383b3160617ac34691ad1ef2293c93b9234a35b195425a8bff101e466e2d9812f192145de32a89811fb630745778077209e2b6288fc369223d44ce18588b9837a195445c8684930344144c046798cf21d048124e6b95c215ec5714981983a3f6c32a912f0dde471c4c08e6b01d9260635391a30dde493c33b8aeb155e2b1c3ad8303245a17ac5578ac706061f8c4e58c2b0caa2602897ce170bfe08b27bcc2c7246e3de204ec9071856361c04e8bd6930315343ef82c7059226044078bff0b6a45da735c54d0bfe39ac3ef846124813f6e7ed91058caa413e2a68d9e9fb730743748fdb209e2bba86acb99137926be09189ae9fb7307437386e91fb541b61b782b306753f6e7ed904f98e203b27edcc71241d02de0e780b68cef19dc0404f61a1ca390a74acfaf0b5e1f74386835c849f0e2412783569c870b1489945298a521f1271bc6550dd21eb47604e2987b60f6400a4d3b859a34ea708cca1037e2eba6c6c55317fd332685081550cf5307632a899c97ff12d421787170a1a49b25bbccc9105126ae230842e931704245498a6706b216cc249813b09aa17a241cc4930c79089e4fd822703811ebe18f91048cf7004c7ca46758ee63ce22ccd0a11c6d124e2eb91f2889f12cc3b8871686ab0f241aa434d80d641b2116c34d1c85089e12b835a8297154c00b81070b65042e116814b044e20e421085df0aa6113c21185b30036042a113c22d02962ebc26f87af045a052c5d780810cea1b544c5414b889e08b426f814b1fb6089c41c801b0aa6108c2d9812f0215089e0a5822d09be26aa0a5c0810daa19d4227822d09be472c225801b0aa610842d9812f044e042e60e810a8103020411684df1fb62ffc04083ab045a137c2288553089e052c2d985df00363d84249810b011e) (ReplayFast.packedGroup 6 0x3072227c5ff089d172e08887210c8e2a845348a2d0d4e17ac592844f167e17cc2fa8aa71e0e3bac4f088a31aa2465c5be444f8202124c41c81331d2900260048cf5005a027437f80091d7a042c71b8ac116922c0c2278aef18ae2b6460089bf10322ebc3d68903057a0c3417482e7019e092c86a444f813a1bfc0168009021638dc22782c5138205541ec867b09661dc486391d704562eba227c02d0012027437f810b1c6e0b144e085cb07b20f6c3ec844f0cf5172e1ed83d90cf612cc3b88ea10e3500260168009013a042c5a886ff0b9627cc49e80ed15de3e545c5854d135626f42a68109059a262c61f835f0c2a08c40094e1d8cc60b2c7564c1d96fa148c0a1862a927b042c004809d0dfe00b45a885cb13e621ac29b85ff183a39b449e49f3813a00b45928ac116922b645ae8b510c8e1bfc23a878f0d4e2c0c62b8d8d15de0b142a689ab18e2267459f86631e0e27cc4de82fb021238740f445cb964a2d740858b490c8e2b0435385eb18e22cfc0768f071dd617cc2fa8aef0a9a26ac73685cb1ee22a4c4de8b8ba05a386c25790e495270b344c545cb95b2068c5508a69145a2c0c29f8fd508b6172c4c889090ac20b8a49ec7730cf605a432045cb9b1a068c3f9864708b624246a8901912a20b8c8cb8437056e031c85f445b8fe6278412080a58776172a004c02d16ba02740858b4916a22b0437f86a7164a2a4c7aa8b3f17162bbc75e8e171dd6191c78385c9059e1fcc5508a69145a11d42a689ab0c2a184433d8773243a26f4052903513de27b44ac8d5118563d4402c8889114a346449e88c300121d947c3845a8013191c00488811e2610dc064503590560ecc184868c9fff0af418482f29e132a1c0e582f28bd31fcc32385e90ece345c8cb45e996fa22c449d85e89dd714e43978eea8bd323dc45181111ea20dcc2f489e113b616b46a8891301ce0024110833e97170afc1c38f95242e2e2c1ab84af1e12041c1188661089e005a7cacf7109661dc481691d70e360d3486b8c3e9ee30f241e5867a9cdb1dc429684651cd93d5629b886b1eaa1814300867b0ee647e27aac537219a0e6443590ff22660a9c3b88773235a19ea549cb2516ba2c0c75e8a9315de41c42e48cc998e22cfa549cac116ba2c0c6c687f30c8e11d43c786a7057e2a4c59f85c91e0e27cc90b806b095e14cc66487590ee21dcc413867b13da041c6158f70999321c48c649f38b921fcc5508a69145a0ecc41589ef13da27cc6a88c2b12fe465c02f80591146253c66484e71e870f6c1ec867a99932df4291815d0c552a4e29b90cd2052485c54986050c0219ec66482310cc6198469d89bc9e1340b408489bc9e0f1cb42e38eeb96f22a9a6c6c53916f24762549d029242e0afc6c68a93101e428c4de84b30cc608cc33a835d020e3e526c6c49304562e6469d835d137a168481649ab8cc212d44d549d3858a48422cec063158d15a602282048103025c04c83f0805b027437f8ebd005a2af45a28b21010236348f740819642020429990cd23dd02065a98b210d4e020457f859d23dd02063f9830514f63c244e589c915d6263c6158907180a20ac1d982c524220d848148e3b10122b547aa81a30ad219ba016cebd013a1bfc040802d163e36346b0402d9b1a3eb46c68739021638dc3ff878f0d4e00b43e787fb241e2a2450a8ae313a62b341a992030c8e34bc1828a7b1396263c48382db1dd63e741bb84cb1e0d274e39c8c01137e0afc40a8baf0f5a08ac7a190c6805b38dc01689d324053d0e2d0835c93a729ec78489c915c6301441583b313a500b68ff864714f6272c4e889c9131e267c6028bf71f4e47340164e378e7212bc29985dd09c935be0768ae6805b20ac32387390ffe1e3c01691f293a70b144e0d21121f245ea4dfcc01103d020604e8d6f0102479a2cec5ff0a31020663891cd13a631c475e809d0dfe16745938af701020bf418189bf159902063f98b1d142a294432386a70fc6301c4e589c90eb21d944c78c2b1fb63014040853910560ecc4e08ae31c6e01a4035873b095e14cc8ba84e5205a1f6c33085b5138a20240848ffe9c6f294450a8b1d0fe6301c3b287e3139630ac7ed898f0a722724602882b13822b8c1d9875921ca482456688970e42329c1188f8a93833d44769459d98e216743f991aa8b3b274c638859d05fa0c0c2bc8afb15a226fe70b82bd05ea1844894459d93a631c43238ebd013a1bfc35387e3180e272c3ac8765131e020467889bf138201a403584b90e7612bc299917509ca1f6c2da859d23522724602882b0766191c4e8899f1f4e272c4c78bf7185614e4404857906c20d6457383731da527064e48c0510560ecc4e5898f08ea1a9c7a186110c2a415c4e08adb231e225c87282310e42329a4e0c3b3184126fe353809d0dfe11d475e8c7113a633c43f189c9180a20ac1d986471396263c0408c070eb240d4034806b0e7612bc299917509ca1f643ed86630cc216d42d981c3137e27044c580b5237e463a4dfc6470fc6272c4e8899f1f4e301c3b28c2b1c6e20242bc836115a226fc05a82eca06b1a9c04e86ff08ea3af463889d319e21f8c603876523523d0e4e48c0510560ecc32389d1133e3e9c4e5898f17ee30ac7ed85391c6e15e4568920915ce3b4c2e98f4299e315e457d49d398e2191c75e809d0dfe11d43c786a714f6)))) (q (q (ReplayFast.packedGroup 6 0xf8c946517d8fee223c8be880499630c5c8a343d587aa32c2947c84520b54a36426877d10794a2e4228d56934b004c00b801513494a2632a87372141137626e853ca50f13ec27687a09cdf14dc7375285876e470a941c727034a2f3a811ceab2045296e39f8a5aa33700648cd51d38c2a474a940c621016542a637390a8a16f0e6c85b50eb8a8243aa8afc2c905f540ce1c890329fe3217c8af8de91fe102963f980a491d3026c47450ef8fee43ba811c7f72045148e08485229f0b02647c2511f8fee447a024c82300913cb63fd8f2ca3370b2481751978d52466a67bc01719ed42de03390b69a471aac6914007859e001a807c3d1201d45463579196a20300748a84c238ff2308a87ec30d220143ae3fa90fca10b21ac8424db7856636da779c1e71de5431e18690c693e7183c4f947518ea243aa90fc2b3243d32a63fb8ca8a1e7183c8794d2d8cbe34b284dc65321350a7e188829ea29718248a55033857a40ca7a4c1e71e913a963318ea499d70c2467551638c12458a4e7c863139d468e41191a29d3b108c74e454984b6152293fc2b30b921fdc6698c44a4fb025c04c83f284c71d7c1318690a4f71d745be52778e92205a939c0a912dd49c642d87e6a4a7195439f867f24a61a02796c3b91b323cb48e14e5f9022397c600526b837a4922934c6551b3d409e0db9026a4cf137c33f526184a21f2292ec1b71791494e8e59231a43648c2920c32f1d1148665828b6116b2480c90c89c6a46f213c3f34a63963e2b345918a63156943565a08b39167643545a15235a1322c7a918ce0b0e3948b65698aad1be62b22915c0ed15d548a642d8c78a44b15dc58852138a263622907c577167948269278b5aa4072d643ad8b60a3ff2d1c3ad8b4ca3f3023c91451f389c61d5a798c1bf1e6146d600a91b4a3e3134429d51ef88762c626fdcdfb100947a68f48af2930f004c4c351e9a4262bb28f3c577168147760c2803ca3af0c3c8eb51d98aee2b828ebce97237f0af481751bb93c238ea8dbcbaf0b3e1d1c90a4a53975a294a8d6c3d507ae19ea8cdc2910ebe35ea8c6caed155e34cc56f517b837a47a28bbc3e3108545d6096806c97fb0fac1f68261027e2ff2264c4c922ed456e569864715a933c66788af69fe706e492449f390ae3fca407c4b5101e466c4f95133973e09341d650bb829a038a836d1d1100a2024835872306d22c0220bc4170d1d2eb62578baca0af2744862500f862245341794ec787aa0f5c82b4a938aaa2a4a6a9c5c9164134863fb906c9833211c60c4ccf858a333a523c303148d333e1ee90ba930f005400b898697b328ec55a4a3387c620f247fc16f0c7d1bee8ee900e853703dc47f829a8303198425a81808df30f7441e46138aa628ca272c2bd091b0c3481740098012075e3098e16835b288c0678109017902765da881a80b7354c4e34009813a002437c8ccf03ae06b4608805b0bba12bc08584e5091a14945ec926c835b027400486fb0df2333c0eb8329008e06b45c6816b01c506b60d6881f199d06b604e80090df6333c0eb8baf0e8e0a940d6809d00121bec37c81d7008e15344aa8e1702ca3482109c7fb1d8d075e667821303ae2e34099809d00121be437d8b99808e2dca0ebc00918e221d40eb8817199d084e0eb8ccf001231c443a881a83af333c04e80090df21bec5d785d90e8e44cc8ad824d04a62e6418b80470426011c0eb803d01c61a340a69060a2b7002466785d910ea177c72a514195ce15e457151338012333c2ec8875175e177c12b8e54a25f06e48ca5123903e46dc0698b8ca18f153415e856f1f960bd4308861518fd333e8638c71168602740048ccf215943fe59e90d78af22c8a86ac43f167907560ea9140a18f31c4004809d215a481486390cd967215e458f50c7a13246ac21f90bf8af22cf2851cb59160a47c45784131826204cc1745099964610fc5935073815a032a004c009206b2ca45af8c71234d3e56789915b10f53dc622a8c8c9eab1cec41c4f3d839645aa6b1c2cb1ac53c8e58c857b16513c1e165835c9dd7055479e4ebd84fe0d62756c2b31291221600b88849d43263c4838f2312d13a561888d550d1a48d2736c36306020faa71bcae705662b426aac2c71aa938b65638ee11591348677691ba99930b141e390e5242117a60518572801317a40048b2498af2a1c13788288013002437a8b150aee332260ec72f06e238ea5c5cae30aee2b9a4f9c01d0cc2448a4decacb04bb15ec56641ad835a08a412e49ab865205c4209498b8cc212d44ff493d95d62e4c57f49039cd615ec5c98af4907312bc81647b7895e04e403645e980121bd489745cb87660d7a291c2cd0179113e01684af0e3900b615f909900d900260048739005a113c5778b5d013a00243db87b50e422b045a48b51154228b437f84750f1e1a9c39e8e570e7604442e59073160620e459f80ed0bd2056459287f30c8e2a9c2e48f071dd6276c4f288a3180a25fc4a6862b193a148a41ccaef20e62c0c2498e2c8bd30e6c69045cb82222b042f58aef16ba191c5508a69145a11d43538b2518e22cfc2f985f51e0e3bac2a68ed30bd1113e01680090f6a1e3c39e8e57013a1bfc5a88b4915822d742e581110fe61c843238aa114d228b423a86a7164a113c59f8aa70b923c1c77589e113b627944518d51180a25fc4a69197193a) (q (ReplayFast.packedGroup 6 0x11c19480e1019e460c2308a1e8887011c19480e1019e4cfc8c18a1f073a33b4221912f00d9110e221849b09321bd429284dd09b6207a99fc32901a605ac717533d8af243528c1c1af05820e748c1533b89c242d299cc781256d4cde32986d50cfd4cd6281850f0c814cce2a08b36a6630e7442e8818a65f1784600532d865e39c2995c3191ce248d2245c4910fb6011c2458ef69feb0de414b8ff507d54ca60eb8ae4a64f2b946c38ace9b6f2bbc6db8ad8a64b19546488685037e06dc85a84d500d92d96985857916c947be59491ef16994c8e9868b24a6432784403531f826e44ca535c73d14d61f0298ec1bf0d0146d600b91b4a63703dc4b74ded8af62c5a4ccc6d71331044e09f81131bd94c661ee883e9ef71ca47bd531791d236fa8acc65322b128ce3be8a3294c7298c57153158ca61b4434e502381ee05dc1a041059d5604148114d8b9086362c41f531381ee0d02988c65f14854c3e0de9182a6030af497c52eb83be44aa6f8c6c90d962aca0c1c18316ae4c045a341839be2060c56052e9a5d22d5c5a386c316254ba697592e916294c3658a843b16912e0658e8b811671427e329909ea5d71af4975530b96761ac459e51778f0e45da1b2c365114515a614b8568a613196c3709014a28f0bf48a38eb68267102c20890e50732096c09983aea5e74bcc58886c316894c1e55a858586c61612350c6e30d4108961128b22a5ef4bdc58886c9169d4c161d087e2a6070f8c0f082c705f5431e18b8047218d0d3e53c8f9714e90a86150834ea6031b1455f52ff96963e7456152fd9696323c5a94d7f9afe3232712c3291c49407e0db901e92bb25743f152fb94762b02652c42b194a19fa91dd23b06814be618682f4a5ef1ac435b8b12a5c74b8c56d52f58cb206d434052f38d561adc58752ef8d624bba922c40d248a1042978c3e319614bbe3648b10a5db2d2c56d8d2f15854bae3648b0ea5d31afc5a452e796b21af45a552e596b22b0c6998b04a443488457352e395e2470c5824a278596289a4e6c16513994b8636186c515651a860ee86a09f732c145618b4b15e23ee456d52df9322316a96ec17701522ff296dc6c1132d4b663a18680a02b1e0c80a52d783be0c6417b52d58f061c7a969c327147d05ce0988172a5a348d432d899c9a03340400a4d778fe635dc41352cf8a16143c34e52cd96b62d3435f8b18a59709ec13b869ea59318c43f3428184fa0a0434f52c796b62b146f98b4ca58b08ac39e87189d0301a474052c389661e045e352c18a12141469652bfa56e31fc5de869ea57b00f401f86a2a577217461c52b986323a1295bc6a320a61a72674c78119d1118e23184450c254ad634f850d0d454ace22490e0a54b0f841ef92a4a5630c9c5e652658eb22daa831c31920c548d66388a96a4471ad46994d3b9d7a34ec1658088922f2d4c5a58b59160a2b6c48b8ac2a36738f43a650af86c233163f9882b198a38ea5b5c7f316d542065748aeb15e62bb421f8af09e3f19541158c910e393b266a186fc97ff2ffc33f84d700d936869118afe99ef050c1f64bff8d06096433f4a938296041c54987b1010d052e046808f02952a5e0eb86768eaf2b5456e8adb21022b4a33bc6771d9246cc70b86150c220c5478f91bd19ee0f3c3468f1b24ca2a5c33084b517fe47cc6d0806900ce1d5a78fc677062a46cc70b86150c22153493486550fbe3c7c1639235215e02241e784b505f209f4142871ea53f288452e8a95174548d633b832b865638fa8d9c677078e0b1418a92a30d1a153469a818f152e46ca8fdc31b23f60bd2863c2a103b6086233bc6771fda48d49584fed8de6378275ecebd06b93d6e33084b5089a1dcc7f647c98f921efc13d82aa8a7b0b2c7ad44d9893a126c26c853c8fe3156c16e46778cee21cc94f92b30a9a0c6c863857109221fc2959d29f256336e4863529f8cee21cc6a152358a9a0c6c3f690c7092215c25dbcbb717bd431e863831b233616aa5dbcc7f188d19de91a867721ee385c30a91d30a9a0c6c2b8929f233611840f0803c8cef48d433b8bb70dfa3b6a94fc2f705f21f6c16382c907ce09fc143929f01112ede70b86110a9a474c658857104fe0a1c051842b0e3d19de70b86110a9a49a432a873f24a6383c9368677058e166c3428bb704ae3ec2704c3191c11474e3088615002a474a831c2c507b2418a957c25703914ab612d83b0a52313842295235a46a4a422ccc2570b314a461628e1706360bd43088e29205d48d6162899d06322a5c33191b30d1a04241ed8c3f23f731fc17b51b3807a0bda10fc21f1011462e4339290a2e712cc8d985b0a0cb06f48c54f55857e198c119906522e61dc400a810706ba3d5481450658ee608c48b94d79a46a2c825d6cbad00d92ffe2a984b51af22ffc90d91fb20c94aae3a58df8a553195415f81b721b54a9e03381bf1795384615f902920560ba40df80d300d900b63a0802c8217195439f8e110d0a042c34052a59e763752951c2c505e54a8644c8d19008a067c1024917922e225a0a5c4b502954a7e25a871ea3e70d348f9505d858a0bd482e82faa53b20ac41383b30eb2387254bc661152d4a6e18d841aa46b48d459452998dda266294bc7f70ff62d8294ac7a30e4a1482911d22315f9234632a88d0a5270c843f652918dca1fc2192c3251c7d38161928e04a51b) (ReplayFast.packedGroup 6 0x2cda168cb892205098e3238437087a00a46a885410ff2322c3ad89c712a23e9c413817f13da259c19b858f015e13c44a241a782fe1aa432385bd0b8207b44528ce111ca19bc0d382d304c507b635492830e4e07b2131c17f034e0b4413181d097ef406c9978efe82f307ac323854112a20ac44c886a917ee35447d3843b17a219ac393872502f2366c9c1857715a105e60bc85b70b822a445a181a7114a271c15b84571101366e4c889590cde15ac0cb80bf1b354e165898b17161e10fc5885383932225644a88bd105ae15aa9c0c4d5214d4dfe3c390e69aeb17bc6ba424f86b2093c097806ca0bf417c5a9537d88ea07ac6dc937d064231cc15e8400a6fb11d40f58db902e5305e2a98c169e0f08cc783537b8ece0efc41448ff90d623fa9bcd0a70e353c063268f008a3f147c5ae50138c16404a9bbc46f0ae14dd612c81c2a6e74b3c95b50618cb61dfc830904aa6bb4d7459653598cb6135c8539358a6e317bc58e536f969a2ce42f78b2c9927324c2b5536d87960d5a9b5c78126d31e0c00953678796004a9b2c0d319d54d6e89d86a526b631fa152c06d0bca0a944d553638aaa4d862a98086a6bf3ad4413535d8d7a2cc29adc1550ae94d66383869c81f703ec2d853578b7e2ca29aac73b0a6a1efa9a9c1df0dba2fc29a8cb290b7e2cda3bbc7790eee004a9a7c2370ae94d364318c11081913162628dbe97e3196c5f8534b96ba35dc5af533b965a1b0455b52c996961b0456151d5963e1af459151b984920ab2212c425003a01ac99d51b590a618244204885808e22128c1c7491971458e3fd87fd160e075c57c50619ede1c7a5b9c0470ade2dcc0a79060a29b4bac8af81df0e0a2ef417b846f229942c60eb91630e321c5c858806b214d458e0eb87410e86429c858871ea1cf187430d8012a0d3209c139882a98ab0ca462a504791ee21f4079896e989f313c009501189b630ec2f1839710353f3e32a873f102e19fc5f7c4df17dd3ede3ca83f29e770f940094eff9036178c72a4eaf95f23edc55b4e018642303a251c82f094620aa6f1c54f0add373e2a7808689471fe43ad8b30842341a4348408b857e0e4c19382e705d24b4406980cf1b9e092c03682111032138c40d40899ce2128c4ee40878116022404380129b9f0afc1c98dce8423217442d82bf07260c9c17480cf05ce328c19381731f96084426e8a4f0ae1373e8738e18995f0e4c5f24c4187aa312c00983d71b9d309e3918e22951f328c0b98fcb041613742b94a23993a1d9427b8694938b1f4c15a82b711023bfc45887670d21269661080ec930f1cfc32a8fce8933126426d44c18b2a1304402498586020902442c5370dea127233dc2a90dea380224ccbb5230500fe1158de880770acc620401f9292276c68a40158dca32ba009c0170026005400f8a230fba47ea00fc985002e00540098f3b0cf600ec00f803f0fba47542a685eb138a2a3c2bc888522c6378c3fc9011180d00fe00a91b8807719ec4c28015002e004c01f803b130e27142bc857b110a26949218eaf23aa1b9c24c8a8f0bd6458c22883ab0ff201a45118f3b184e301c3ee901185fa0bda24cc5370931309e3ac8ea2930f19ec00a80170026261c80889a4930f19ec00a8017002600fc01d934a930b005400b8013007e00ec353934d208e261433d86b70d6246d24c2d34d208e1a9c00a8017002600fc01d8985003e1acc4d284d9093a4b248ea4985930a269400a8017002600fc353803b093a14dc9a68c27246a187c2b94985a69a411c00b801500261aec35689851b56261a9a6c0131e76005400b803f0d4e3abc35151b5a36a26949a5c49d0a6e27142bc888493fb019c11589fca12f1d0c84b4837a1ee0c6c6ab883717494d263f587ed0de621ca95ecb290b922d8285cc2bd217105ce19382bd1ada0bd40a68172a2bf1c1423781df0dae194c8af8ddb257930be61787e29cbb152409d86610d0a137c2118e5d00d94d1e54681d7155113ce27984a696f3370c5bc8cd0a37723748dd53458cb60fd21b3c5ef20e10d961b38364a6872d842f78b34a683429c38b47158e2a2c1a99fc6d919454b3658285bf15ed417e8598b612406209a533ca6720be0d62868c7f31b862024260811721a144be5768ae9138e2baa679cb2919e615ec5af46178e4a185a679c475132233cc89792cd267e2d82897cb290aee3f445a14cf3965215dc5a18b4d19e644bc5838b550db230a299fcb2908ea47bc5a68b5b17361c8c5aa8cd1265a2b128c1c81b1d631d1c6f44cf39d6211d45948b4d1212264474c8ac505fe068c67988cf17a144be59489910c8e1ab45e881a31d322b12758c37906c62d8480e8af2880335b420082f499db06fc0364a2783be2f82166c2cd144d2f3e0d186c10e46237211ec45708b22dfa0f6cbcf0f3a34f411e81ed034d293e3ee854f23ba0b9a50fd067166a2d042db8b268a4b20dc75844dd892236e226dc819102e0e546f4449b920e25a423b82e3056e21ec1bb8d1888871b843f441d58892324499b41af8652011c0708e25019e05940ea8443035e15cc23091d4888733740eac443008e33b40ea85010dde1bd437186f70c3642b499e8d7883ab38940b280470652038406781af149e011c1948e2502ca06bc24d84da835f06bc0ea801489b7011c19480e1007b033c01e8fca8937153c2b844438886))) (q (q (ReplayFast.packedGroup 6 0x4f5c18d860f227648d484c8b308c1f40dc1ee884f107e20f4307860d20a542663fa8b4703462c0417f837922762d3c35787ff153a29945148b5b1b1a42642a090070b7e278464c890910fe406415b8cfd99fa0b8a9ebcbb715ae01043ff8f0b168e0c6c41b8abf160244ec5a78b3d27ae2cc40eb9398a7af068c17f83790d5e0b1454e8a6514521fd42dc8d15193227844ed87d5056a0adc4c88909126e406449a853905c61cb49f085ef27ae2d6a9f0c5910b1e045420c8b94976f20dc02087ff227623ae162831b25f240bc1ee8e2919be4e6241bd13b11d62d6c18d8bb715ae2f3415e8fcb151e20dc0f0902e976f2afc57688eb16b63c2c5a381d7166201043fb8b0122762d3c01d8541164523ae0208aed00ee2b5c19388230ffe44ec6519399057a3f2c17a8cdf205e07846ef8bb70ae6137485d404196b2010456b8c790116211442d8c9a80832d6487b82cf1aae21149048b591aae216c59e884516b643dc55f8b0105fe0b3c89d923516621fe42f793e305620c6c78593e105ea0bdc2d587ed168e0ecc0e580410d4e068c475882aa7c72d646ab885b167a21145ad913b246a2cc42f787f921ee2afc58082ff169e0c6c78582c505ea1fb45a38b2307661a9c32381a31d4227b441553e1803240ba6e6c3a51b994f7e1e98e32a7bb0f34206537390b6483a64ccc9905b5399612083791cc9499636f8ecb190648dc4229264a2770c6c89d935b8fba33646e7513b863615bc2b88471227605549ad87db23f544ee346913aa6b715c4238856f02aa47ec5de82c705924d6a88bd12507a21a8c9b99116a277376c89d52bf82aa4afa9edc4691a564f666e78f5ca7af0f7417a4e8f88de3a3a9eac32f0885404642d90109f9b1b4c7e653d38aee4e129e8c62123b303b48ec91eca79b373c3ee831b279a338c6dc4e4d909e39329e7c7e70e8a1bf25bcc6cd08762de29e6c551063616aa9e5c2ff170e0de45e789e096f31c8c5bc50c38a9a15446e7822f225a1ec48618e1a9b43368458253c9850e004a9e3c72b06f63aa25c7cb8f06bd422e30d908aa78b29cc92c422f9b9e08bc99753c38f0a1e1c00953c1a33211c469642d385a62ca27e6c6550e7e19fc6f792532396022c7e653bf9752064a9dec01307a22e9242cc8591aad4dc69b88b1aa7772cbc2a08b20a7732cb42a08b1ea69b4d3455b53b7880605944fc91aea69b150455a4ba795ba2d345798b07158a2d54762803a91372e9c44d8a331e754cce55782b3155936be57c83b915c902f605e8086913736bc244889aa6632bcc1598adca5574ccc5944bef97de205a932cecb08d221cc8d1c8330ae544460b8886b08253bce15e8fcb1a0a3bca883c6e72555297e12a8de8875f0ebc75b8a5f220e2abc076885507a628cc8288f8aa20f3adc17e8c88849f138c2a4824e94bf0ebc17e8eb7155a444455c82f50d1a1f741638a5f0afa4e5455943af955a3adc17e83af10d6215c8888ac500ee31445574dd9858a10246ec824906ad3766162910705e50ebe0b88aad075e4444208840d2222094c6ec9107234620f456251a3a22201dc9518aaea2230f4c1e38ac5210f01dc55743af82e244441d790871bd10ebe0b891612662004c29791110b6a2ab456183af081a0ecc1e983c7158a2abc8d18c4513b6301441585eb211d0ebe561817122c24cc4009852f222216d41b08549075e0ecc1e983f7158a49948cf43af827605c41d78410a66344440b883d126621034208813b075f094c62883aea22305c47b39110a10f0e7c843533182e20f449a685e10e9e205a8b0c2a322c127ce67789f3276d0b0e16082c29a17218c41044e989d2342a761c759173d381642e839d1d864cc472a87471c094ede30680129ba3312c82d8dd10025227e42d87458e8a227a31acc79064e1bb436982bd1ada3f2c20092f90cf240bc0c58173217631fc31a93870add4ed657d8b431b322b9a8acc46f22b14086810859093d31b344f4525d803a196492e53b3888e01b24a0c65312814ec66e78d34a75f0aac3e153ad8dce37ba9d4d3a907460e9461d93a6a75737a47d853a990921d52992c0d326494e9e6f489de819f033c992c30d05d132be657873f20362f94006813b26491d5640c881b0eaa37a2068c0d1010d45e63aa931c890f121c8bc44898c1a1222802c6cd20094e9667682e685870afc16190b50846021a00ac65500294e8e206841304f20ab2702c139064238146e6489f8caa1cfc5f28817027601b412b8e5d113d27a680289e91b311d163a2881727432ea49cfc4df130d34ee1878de5238112263078012832334ec75e819109114e7618b82f89427284c1f9539b9d3a142438c53998fda1fac3788872a72f007400c91dd0d321a024fcc7710ee6004a010c9f905be008417182b706ee33827b4c6af114a3da4670449b85fe068c3578647131e241c44b866f13f20b7c26584370f9e1f5424d4f5383960c6c17b87dd1ea64e56230857099370af418d82f51f96326c5475393a4621a129c8cdcf1a7d4e3e42d88169fdf3fbc40252c78cca1e3c9638ac509de1b046df538d90fa10d4451538b892e2c5a9c4c2bf06b933ce67989e0a70f1f649c1c7190a121c7273ec7811cf94cbe3ec854f0a9a135e38c871f09ae12da6e7c5511b9d3f4e0aa80129b370f647e94b89852e1b040fe4945811e02441f342d38b6e) (ReplayFast.packedGroup 6 0xaba671cdcf269d332617f8ff48423191c108418f8efe063a662c7fb26f533061638ce298b31aa49414c519b1e0b320cac2c10329313e15e9324983f153c9bb4b779b9e15ba527c2c51b3525d63bf8d48821346dc9b140fda28a446a043c0fd010d040e0818086819b033404340d58212021a05cc0b9010d02d605a80868037006c06a410f8036043a086c01b0219006600c810c91770af43a0861d0c3631fc17a480fa59a2be23a0c3a90add154615e83a925f23f2c1f1911d0add0ea66e787dd05ee062c17a9199075232449c343a98fba0bd42a882f71b9e4c0c88e91990a9e47743ec806907520b9c3a08cdd1792112c87486850f6a422a1d4c7dd05ee373c17a919907ba0f4c2a8854f23ba062c0f2813705d60ea43ff8463270d1d0674493cc8d1b15cc2b8861d0c3608ba328cb6d0fc61ae455f44638cee324439f87370e422d645ae8b530d6219445828b270d1a1f8c2bc857b13a227545a08b17136e225445d8ac325ca0a5c23187592406144c40783b30e8122ee0b68b98901f480c3ac8e1f107a182443b47418e6e1cfc5ae8c91160a1a341f881590caa374443b86090c7644345788e6d15b6367c15e91eb036e373a346c30506022b0c56d80d322f5194639f867716ba46ac39f8b270e6e19dc5ae80fb192205bc32888570af62c5c4aa90fd00c6011c8e3465196b22d4c3588b530ca2480c0b78b590e421a3431e86430bd6144c6be905e8d1b04e47a346518ca2312c7634679a686417a33bcdab02d5189e1668cb48b572b3c03b8ae48593209c92a91c882d73c2c39b8db90e7e0b24648816b02da35b20b5cd5710e605ac6b6444d95f2150457b42c9889a0b2478593cc85931e442aa844d0caa1f7c7de82c9010e16ac77b86eb094516ae21085708b3727844778d368aab213c726905b07ca313a0cac1b70329148e3c3848888c71ad46df444d857a0c3c33c87ec869345c459040fba20a03ea157d24d111e45f457b4133a57a2d0a07dc3490266075c39f873701f600b41578463089a35ba231c1d708c613667658f6b10e5118e0eb91a0889b0abc39b80fb005a075c8ec42af869204cc07d82af26562cfa157c2af26562c92157c73f0e6e1d043a18f8103d61a2432a932b0aee2c542318047062e411480a85ab201e0aba1a8d0150b550d2607d802d22821d043a1873f0266075c07d80ed1f021cdc11680471f7611a43c084d88267075c39f873701f600b46488741069243fc9028f0f23561ac43f0886d026a1c841a8844d076604cc19491b0889b1d6c4148b7713da49346158d871f1a48821a8c75b0d6248e44038dfd13b630144138627276904ce390816b0266103414583611d510d260eb873701f60d2433b8b568693075c39f873701f600b43a19235164a2d745af8aef16a22cfc8d08ad90a9a1d6c2e4836f0a3e35dc5b583290bd60ecc34682f5101e45240c68086855b1a346aa8086851f3ed41478e2681f71d0c2498c910a9a48bc2ff80fb0b5a12d407fc0ff010d04d694b8e9315e103ee32a8fdc805b4b4429185ff03ae148c64887410e4215540168b3f16be2c9455387f313b6301416285eb020220ac94e83b301f6484409d9172805b15540eb85230bd632443908655005a04d46629168826b04041b08f07026a055415691730026153462c8190855b05541b082ad1d7a113a156c59b059a0d4438f8287089900b6648852302020ecc016813586c20d6c1ac82cd04621132016c7370e8232443a1802d0a4617ac39f81d710da155409a87210692278463382ad1e390d264038e3b101a4af41a442ad8e6e1d046488743005a148c2f5873f03ae21b42aa81350e420ab48d387f31c76276c602882711761f8c2bc930a91770c046648f4c855b17ac38687f31c76276c60288270eb20ab2386c1d722d10ab62bd85791f762c3209ac10103ae1c845918acd16521fcc3868975076604d471d89db180a209c3ad8b21117608b209ac10106c20de41ad835915ee08c43ee8e070b620ab409a840e92eb075c5948acd198a0de46648af68e1b1c8425a870d059a0d7c1ae83b3215d155639f8b411e422d7207dc101058a366c0098e5907b604ec1af870d01f633049b04523992204042918f070276374a291cc910202305c8ed808702721554291402d992204043a18741205200b4783870d12ea16cc60b8555010d25d664881010e8240a415f8ebd1cb2113e61f8012805b1954016844e8b5733a4009455d8fa21f34402855d0cd5063e32d89ff20c1033e3ed82f7031e40ba020c0cf164601045899373019e44ec0208d4318f24f3a067cb2300822c4c067920f00824ac49e68c1e89470c6c6dc919b02e616aa067c0cf1646010458988d9241d033e89d804118a225d456b8b0116b231e44398fcb019e17ac2b78de30ae61f646e780a308e6143487640cf857a44ec5a78b23246a2cc45ad92f91f960c9c2df84a320e227b45768c2b07b6401c8fd83610c0e033c527856e98a325d456b8bb78766311a4bacb0116b60c6c4ba83b307723144576497596b22c045ad8b23227648d459885bf1dce276c60282cf106e010441585eb279a15ba41bcb590fea25d40eb8b308c1f16e46ba404180820cb489d87910c1e2b5c6ab90f7057a3f2c17a902f07f63392307cf0b227643dc1678041065a303c64488d9230d010687b8837157e01047858bb715ae)) (q (ReplayFast.packedGroup 6 0x3b4010415b96522c6479580e981d20a345ad40e98f1e082c24a89d910b61a5c4ec886516b63c2c5a6885b16c21c8c4348b07092a2d5456286af08ea188451a80e9172e263c4f189b3258e4c5a074c49516aa3c2c4ec886510b621a431a8add14e228d45548ac50c4211d45a68b61160e2d6c07482bf0e461abc3238c5b0a7219ac0cb815b100e0d848c8415b857e2b145ad8b07052e2d843918b550d5e2aa451a8a7113c6279c4db8895220a1e9496387590ebe130c290894b129a22b4451813d0222056c1be83f307de0bf41d982eb115e387401e81e9246a043452740e9852e1c8c3578647004204d41b4888f223e465c4f089e313b61d744c889b71226316c29c866b0f4a066c26185211296253447a88ad114608841db80e9067d27664ec8c7915b9276624a8b551e161f9c37888d90c6a33cc91a82cf174d18d65628b0705fe2d6c5a68b610c6a1c8c1bc87cf13b112567858c7b0dbe49c45b08495185218d42c4d11d1d2512569698adc84a730a41968171082210348b7825300da04ec09b86430b1212546dc51298e321c7428484b6974f4aac5d3512786ae0f6c1ec8012a23b4b448594c3790d230da882cb5b1a662c1a0f1c7d91b9e1a740f1869ea1ff480c5a95049858a0bd481780cf046638a466e912d20913b563698ed4a1eb03b4827c65b209d43b63b68718a1a710dc3374bab97563af42d685b10a0e004a5d5c107175534263718d08a15f032c0029272a1331b8c643508b8f623874961810726d142263fc87610bee301a837c28120fe1f0a5c8c7271721410e03587532085078e0f191268dfb10fc9e58abc8c6b2d845838b4d16b64f2c562420b84161bf46d58db90c6a328a748cdcf1d2200f275cd0b316c22d345aa91ef166e191c2df89968dfb082c651832722761bf411bccc1046d33ce42d849899af33cc5c24697a46a42ca105cedb20de1b841978d43279a33dc2b8856f19ae028c303820b0d2e004c17c8bbd1d7141be76d906f22761bf2837cedb1b5636e49e68d570fca335e66b856ea0d7171445250658ebe49ea830c723111d0f7e41e883b07be1222807c5bf17252e764118ad315ae1c8c80786fb173a403c41180ed15b22b5c569872310461d5c566909d20bf2b3c164905b8af62b2a807c9e118ce2b4c56b8aad0d82208c3ab900f15b21f8c93c80ed05fa3bec6dc8f5d19be1f74822cf8105e9403e411913b0ead3fde14587c49c8f0ef47234cf78c1615ba138c69304e21a3a605c3bd19ed255660588088a030c440238cc1218e25546e781650ade14040094ff590d60aa47eec537211139262e28e489f7b122441d493386fa3a2c5b589f5023e24ca77cd0d31df1280e435877714061ddc00982a30f812dbe2b885298fb22dbc6e7439987320fdc2944f81879e0f4400948fb857a23ea7b5d1292601210624488408a5b1b6c29687be9ed3423c93a84889c1332743b28ff697171d945fc49938bf20ef4415489f82e221ac62a484f86f2401a010d13b00411d1636c8eda859311a4921402185923c2c01042c9a46a2b945718021059216fc2db8af115ce48a43a242c995c22e2c91a8ae515c60b24187884f113e0d84803899315e1227e16482bd061e00846939065036e40ba427c84f25622bca427c9db180a3a847048aed15d61d6c5db882885933a847048aed05922b7c0108ac70e8a2bc491c8d1513ce225444f8aaf1b720a5c17f884e9c1300843728e0917ba2b9a790ce0915cd0b2657082c911b22b9a6f1c6e517b9213e1f981591ad905e618c93488043213c5758f690636008457891e91aae106c7f688650945008656f885902f23f442518ae719360084563484f8f2248d45728ae31ed62bc42df8ea9109e2bac5748adf1f023c843f5884d15da41ac83686a913c626dc6308aaf1bc646327c0cf6b109e2ba41938f2195be2b1c87a8f209ed7213c7648791158e33a4573885900422b7a764c84518f1213e5718f6b15c215dc5739237109e3b227b5c84d1aad3da61968c0f15e247a443387ea9c132b84164c57715c505e66d58aeb15e648d4572889f15ce216416489ef15da3ad457490f715c205e4571489f95d6227c5788bcd90b6350a44fc7ff1d322bc41978bcd1b5647a23a2c89f108a38243a2489f9b56216444f8ae71e164f4254bd11b1969008631083e9152e2b949458af3059227bc0108f0b15d10b2675a85ef05910086571847515d62bb435486470cca282453e8a45132223bc4848c5921ee2abc83782ff1f4a35243378f69018e0082790caed15e23aa49e58aaf21ee2bac5788aed1d522e1c4f0899115c22e6c57146038c062e123e6c19d0f9a11da763c17106261042750cea11d532bc409a81d714e53a866748af31c9b31c475a45ed8be617b49948af29c4f13ec13388ac9bfb1afc39381a11e9d08de6e78fcb0ade076c11b4de38eb207ac0eb8ae507d21a24574884f108a2b9c5788c2714e627849e58991158e316c8eb830f032e1f64693931f238106ee0dd8de89ba7182c6344d9b8f3a1e8436485209afb1d9c6be4ba39fb6348c5d143758e4e0dd40d288cf1721363e3b18d7d877620a26bac30116d230b45c34d55984e2bb2517ca2f05f52dce18b8b729a930adc06282de8f9b1f343e887d51d4133a6424914a99cb30d4336866b033a4e3234bc697085507b602b81ec894744ec25142af8ffe) (ReplayFast.packedGroup 6 0x22d45388b370302446c6fa848516a922d61df83c1116a4c4a274cd21195213a445a49f398561fdc1b7880f0f1e20246c384cd1d36396c48a89070566401c2e28b29142a294444488a9114a230c47e8007118242bc17048c198561fdc1b788090b8a361c2668e5b122a0acc46089f2901f396c48a890718561fdc1b787ff0566075c1ea8d871012133461b8c4517d62f5c16e8e45048a222445488cd118623f4407826b0152345c07b90071f35345e03c83b719ff3afc690426b8fee0dbc159833d243e09ac75f4c458fee0dbc40487ff0602203a61bc44d18561fdc1b7880903ae33fa4f9c07b12d1125642b877f1d250f5624a83d510ae27ca1eac49510ae0f525bfd00714a12aae4299008953f29a45168b7e91bf19548f148c18b16151c0bb921e892b1ffc0eb849480f7091446f807a889b23041298c2b06de113459b9007165111364608c2b0ffe155422648c184a6345a334d2cf257d15860eb8a1e892b30ac226421d843a1252274c07901ed094e743825286d70bf4744425389d230ac3ff8253101e3112129cc2b0cd20c54615836b118221a41b78a9f1556489c7678c2b0fee0dbc5918253145229942df856110152aae6159007163d23064348c2b065a30a454f86d9165a489c598436b89d230ac1b58af911b219a63ff844d943e31121b5c44d09d230ac3fb836f059e0cc43348af7163e0dac41187ff101247b461b8a1e8cd330ac1b79006889b30ac1b7844d1642401c59745618e5a1cbc72d8915120e1fdc1b782b3042611dc32486691d9a25bc7be908c889b13a43fb836f056610fc3238969089a094c58d8b310ac239fc9a64561920e263c0d186af0ac20b82129cc2b0a822c8c6228867122a1fdc1b787ff05660b3c1988a1f0b160cf473f83b304a513a648a8c2b0fee0acc74683b91dce1c846908ca9043a13a44608665155636cc59092350c8e3cac58d4aab87d230ac1b78ffd200e2aac91a8db38cb643b2555c9071d5e3a6459548c189d21e3c6158ee7122a0ee465481191d1a133415989eb1cb6241c4608beb128d230627482fd05fe23046d98aba918313a417e8aaa89d330ac7738915077232a408c8e8d099a348415989eb1cb6241c3fb836f09d2009405488a9114a346447e88c1118e032c807855f01ee01e445a896889d30b7417082ff004e05dc02088a9170e13a272dce5b15113cae2c589689d270f547de4e5b9856396c6224e87a27648d272dc5bf151a17246388a9080f719a403d4e0b8b8a30ba702c2a310d605c488884110a9244c26e1d0351a2f075c99580e8972336ac0744a9986d230ba53fcdc9002527660748ac506062d7a49cc6dd001124763ee8a7f1b9d15a68d38b5e89d7192c15cc2b9129113a647081a8870b1cfc5f28fcf1e1a205c72e86ef19f5027604e8816847f068c3658303070a2e4411f8e7925410e1645488a5123a22742b48384897b0bec6ed81e7002612ee6e78cf681d700743319128815702ac8ce92d30c4202ac34b853908ea03a491a8da11af212ec02084bd104e27bc4f689f11aa230ac4b389b709d228c45368aa515862d2c59a8b5325924bf414b8d3311d61e8c392872709d614844a5894d115a228c2e080eb066d13a602f8f7b12722a545968b451576288472d93b90b7e1ad49e387a309d2163a25ecd7921fe1d6c9dd9171157a2cbc5128a9914c22d1439184bd127112ee25d804091d745443b383bb1a2d12ee2f585391af203a40558da1246a188434b84751b8623ac8b88abd165e289454c8a61168a1b042fc85f70e4624e44f089e313b625644db89351a6636fc3b188ad16fa252c290843d097643ac9dd89d891d714e46bc80e9015648d43ad843f165a16fc6d0925b11d5370e29c80ab16a6370c475c8eb0041370e5a5921919fb11542b940ab9b0a02aa49cc43f0e4645c46e140ab8a7203a494986a70dbe48d470286971af2435450f89390d2602ac020923507d20b3c67e8a95165a2d1455d8a5d14424ee43ad8d77104e0d844f789ed13e247844ac8d511856259c4db80bf1f0e3dec2c8858f1f0615ac86884191d9933f691a843f0e464eec55e8b2f144a2a645308ba79b8612f67f789db126a16443918dc313b630144f08959104e20ac8348761028a2df44a189d9097a10dc25349d9a5b615ac0548c34815728c45618b4b16b22cd45a990ff0cf2150432389ef13da27c44c889591aa225441318967136e4bfc97e8f870ad616442c78ee30342107427880ab20f91a4e86a936f0d2617bc9a1843f165d24e63ee93951f251a5e85992d102691a4e59885ef167914e6375903d27b614e231ac6eb02d613e632a84f88a6314c4224849e8b13374c99c45398caa1bac0b5923509f31a0433f89fb0892111489444c38caa37bc39f89fb0cfe12569cd871c82b719546f7873f246219fc74e8449088a0244705912881d3056c78580e883370c6c82440e9833644ec074815b063641248fb42d385a6309a19fc1a305fe0de468a86031932278439782b7056a242467e90188337056c969830f0336056c07493990116326a0cdcac501d22d0c0ad819b16990b4e96f89e0833732b45ad8e0116c21c8c5aa86470d5e11d451a8a711ea648d42c4833f16524aac169904d17aa252496d89e10d262a1c21b899109f2316c22e8197033624e4743887d0576008219fc72313b6388c91a8b368443)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd065b48c6324f90a66353823b03d60d3c14c87dd26ee3e4a14cc6a71ebe065c04c80950406072c32d8e7d0cb62a242bd8579150a2a447ae8dd3247e373a135c09706c20e747db8a8084771b4c55086d5047305dc54241a98cb61a640f281e7007a004c258871682ef15ec54441459f560a62074c6552639032e0018303052502c632d8ce680f31c342d44075965200142b44049809217142e188a880932024402837d0e5a22a2002c00521ee03a2002cb9101d20c6407480750dc201240588079000a2d6a058c85b0fd101e65b08697169a1c8c07480750dc22c640248c29181a2c1c66b8adc80eb00145ad8d57169a2c645aa86ad246a2ca4024885b1d7101265a180e9165243dc72740059fda03a2001c44d101e01245af8003120e0dbc15989d905ba032c5628f25148e009c0c08e5b18561fdc6c389af1011000e407844d00922d7c16781eb00f2000c058924b0909000e03c81eb101e012406580271cb6245461587f706de0acc1988b4317f6361c4048245099a222403d88cd12d201d4001800502ee48ea058c80f030201245ad82a900f211340658e5b122a1fdc159886b028a0bf444f8f81076606a46908ca9127205dc11c8b3701e602c20a2c36f120e0acc16e8119817e4422058c1eb14e2009c4c786a712721ba437a86dd166e2d3458c8b5510f23c048058b9480f3203c0c0804916b611345af8915120e30ac3fb836f05660b3c4048f51023239145a1833d24960ecc44f404998561fdc02481eb0162017403c4049809230ac3fb836f0002202448382cf1d6e02cc13587a68163012461587f706de0004404890703d601e4722830115ed01e661580011b0e1fdc1b78809099a032c12280271cb62454159888900f623344b4807507820ee4524823b00060014811407598561fdc1b78809019624546908ca902ee01d2024cc2b089a00046c387f706de202426680cb048a009c0c08e5b122a0acc58183b91a4232a40bb81191152269c024896900eb162c0014049848a1cc2000c1810002032c0138e5b122a30ac3fb836f1b0e202412284cd00ea01246908177190230ac6c387f706de202426680cb048a009c72d88a5089a29a4159807b1182000c4b440498196009c6158d870fee0dbc40484cd048a396c000807511122444461844d07d2241c159804900f60c1c16e89690abe41ca03ac44d03022d5c48a89070fee0dbc3ff82b3059e0cc408885cf0232391459f833d05fa21ac0b883b32489000648a890718561fdc1b782b3059e202444180010b9e017408c8e4504d60cf41d783b3055213a458e40019856361c3fb836f101213340658245004e396c48a82b3111222a446688fd110e02cc0f5807b12d2000411d8003000a05dc19d8341078203da001c0cb1856361c12287f706de20242668e5b004e22a447e8889119a2454159896f016203dc03c814519fd00063fb8331000201d40018a5917f64c6a443c0cb004e30ac6c387f706de202426682451cb622244668d191106245415982cf0c4221ac0b8826b00f612144b483af18aa0ecc6908ca902ee02c42c585d501ee01d4789488383022994003823b1662220c6388b3c910706043ff8c2b0fee0dbc404862113851e9e72284858fee0acc72d80cb004e30ac1b788091b0e133403d8969048a22a447e8621122a241c16e855f0baa08ec2c5800312dd09ae0658c2b1b0e09143fb836f1012133401381811cb6241c52383031c8a251a11dc0cb1856361c12287f706de202426680271cb6230483541a982e244442978e750f8e39dc2a487a68197241c159836f05c200940c08e5b18561fdc6c38809099a048c1358665128e241c159836f05c230ac3fb88090aca241c159836f05c21fdc48a8c2b1b0e08ec1a080a913d605141d98809024606a46e287ff059e12141818d1b075e032c45e88c701ee161c57b889f143d13a64358ec6890b1134592426b920e0acc1b782e118561fdc4048123004a09ac2af80ad019630ac3fb836f1012361c266880f1cb6245415988bd1186231c4448625047627ac5a683410782162c07b426b8fee0acc4b48c2b1b0e241c1b782e11012048c26681a9004a37140c0880f089a396c48a82cf04d62d2452e8b4d128e0c0c11d89eb075e4d4c1a08b450152193c3268883110e233446188fd116a401c065426b98561fdc1b788090246361c26680251cb62454159862508ee222445488cd118623f4857896f0b7e12120d4c18106de241c2268b571a362c0415982e118561fdc3ff8809017e3efc4e141819856396c2268181145a203c3c78b25020a23d446387f700ba2d7c4f9836f1012361c48a89070566001c0d482e10abe03142428969116a0cf20c0c9f31856203c3c78d870e461fdc74d836f101224540c08bd71652001c0d48119243e09ac0bb8ff911f106a60138c2b1b0e1c8c3fb836f1012133474d8e5b122a0acc44488a900f6233447088fd12d206a413580b109d12f5e0c080271856361c39187f706de20242668e9b1cb6245448382b300ba041445488c711ea2384135848505ba0c0c0d4800509d305dc91e448598561fdc02e836f1012361c48a82b30abe03144b480f7028a13a20c0cc2b0fee0dbc40788090b6a361c26687211d36396c48a890705660b3c6e282e105fa0c0c0128123075e222445488a5119a230c47e90af0abe03144b484e90766) (q (ReplayFast.packedGroup 6 0x26404d86cb0212292c0cb89d10d0226dc64f400782b62a845408007154a026404d8a7b0d8a27444db81ff02fa2a720ffc0991502056c5508305012a1b14044823b14f507be2b48a8482b7022476d410b800e2a9404c807300e201bc027804b013601340ad8a9d02164a7c39186c10f4a001c5528a7902b62a74026804f00de01c4039804b02164a7c0d186c10e46022432d8099012a26d44d988ef126e396c7cb81ff150229f417e81cb256a3e04951410b8216001c5528a790112196c04c809703de0d842208aa105021a0411a824d0e4203ec648869f1ede2a341c587f51502201c17f8a128883056c54e8a790112196c22041ef82b62a7453c80890cb607bc1408aa108830c0c3658a4b058627440e589b70abe1a7a140c15b153a042c0038aa514f2022432d809901360a0434087590efe1c8407d90b3151a1e844d98c2b170a388c5408c2915210b0e04c809506063faa140c10b0112196c34080fb26b21c7a0f7c15b153a29e40038aa50112196c0f58099012e08d434f81ef15020de417f83f308821b2c3668aa10a722a1211ac10b0112196c73341ef8cb60224140810b031607bc1158e43046a1e0438490530d0e040c07c93b2846b196c34e82351922021c07c846d002508d634387170842134c06a90a683df062c96c823482b7042c0ad8ee51529056e53c8007154a02245f881cb02b60b0c540837903dd0b0e0038aa501122fc40e5815b11da396c53e8c4313a2071455081fb862a32220f7cc4312620bfc93e41c5860607ba0adc1a3013202540fd81ff05fe0c0c3638a81154232b4542410b94f2196c0f5807300e201bc027804b009a065c4fd815b253e07140e492af0312061412c810b21da2a72085c007154a022432d809901361c8c360810b15421a7c95a87590f061e7c00989b5136624dc2268a8126da29f20adc1eb13f6065c0038aa514f2022432d8099012a025c0ad8a8106f20bfc14c8a9d02160fcc550892f125a23bc484844d03f60b6c53e81cb05621a7c95a86a3224e37ac5c742998e6e36ca0adc1eb13f629e4044815b0532234454e429994f207ac4fd815b032e001c55280890cb6026404d810b15423bdc76a8ef503121c8434f92b50eb21dfc3c1800500261e844d98c2b089a38ec53e836126d9056e0cb867d1b662a740858aa10cb607ac38e85392395042e18181098d96056c52540078112042454a8fcf000e2a0442e810b154109ae3f1815b97ea3d7a085c9cf2399001e0848a950cb6022439f867f1bde0fa400391790586042c0ad83931942137c6f485e50272247469f415b9bde042c39f867f2462056c8e5410b821630f2003c1eb0112042454a826b1f9e196c39f867f1bde29e426189fb0b0e075c73987190e3a4d1c3b6878309a6001c43a801314fa17643028c5114b62702135c5391f99042604481091542331c0448109154209ac5408299153a1b0404c8097090a022c9148a7d152211041f8927d07720d8427493468883022432d8099012a24bc49888ef136e1102274c099013613a439087a5136a23bc7af81971a4d13a60458a7d012e026c40f88190b6a211400285ef077218ac4c18080890b02240848aa104d62a0414c8a9d0d82199432d81eb0132026c53c834f11da310c4778907126226d451d927d0f4a3f0c53e83610e421d644fe881f0d3a1c5c5d7938084d70cb4339410985322a74360866503d6026404d84e91502042424287e313a227544db8c43112a1e947e1834f0e4209ac40c4485860629e49b2839d1ca904262748a810cca196c0f58863090a0bf41818a7926ca0af41ce8b8d21b21f7c173810913ba179426a871c890b0a6454e86c10112196c04c8095090a1f8a274c299153a1b04044865b013202541828b69090b27444db8c4308833f0c60d8202853302240f5885915421b140d4886115020c140448099012a1f8c11dc9d11886080c0e58bf08353196c3b687390e321c5c3e087bf14d609d426882ab1822351a044c08922762a82044c08905320bf411d81eb060a0c0c5408a7919d642dc15e8b8d1a0a06a417b4089809a013c037807100e6012c11d929f0d4e026455280891522473455086d90dbe2a7454287231a4a26cc6158c27268e2a9c54440bb8af22a22044caa505320bf4026804f00de01c4039804b04764a7c0f5808915420c141818a8114f242dc15e8d0502e2196c05d87210e462a7436d886b130245846dc908f002611040d48f988177125455487f3057a34143538099013602ec4f189b70f4a2a7436d8fcb1cae36e40d484408177201454485bf18e22a32044c04d009e01bc0388073009608ec94f829905fa1a9c04c809b0db22a7439187a5136630ac3f5808910d229e417f8a808113155400287f3100e0d8417e865b1b0a2a044478a7d1a4e313c968808901750a66026804f00de01c4039804b04764a7c353809901360a6455086d90dbe2a74542848509d22a9439185690aaa00143d287f3136a26cc4778c2b1ebe201c0cb83611a4d13a69148568890b07ac14c8aa10dbe2a1436c8a9d009a013c037807100e6012c11d929f0d4e196c1a788ef136a1214552856909d2026404d8fc30f4a1d643908719271e162e1268de88ad32a442bb8a888abf1d647e144e990b63bfa242c099013605f214cc48513a2310c14c4485809a013c037807100e6012c11d81ef253d) (ReplayFast.packedGroup 6 0x29d204dc04d009e01bc0388073009602ec548809707660f1c1e98f8114fa2aa43fd809b1e0a302454e852f0c0e423a04dc00714ea0c448814099837a05da04bd1cd05fa001c53a808915020c0411b8a78811308e40038e0d14e9001e0858aa1000e0c145408303011229e204ac2c51ab5001e0378071009a01cc025804f000e3c1404c809502162a8435c809b02122a943f189d11886080c0e589d5112a025c0ad83f115020c4c7e58c8914f2032c53e415b80de01c402680730096013c0038f05013202540858aa10d72026c0848aa50fc6274462182030396275444a83b31f96452411a8a788137026c0378071009a01cc025804f000e3c140858aa10d7207ac54e875b1f8626d46338650821301bc038804d00e6012c02780071e0a042c55086b91122042c550815b14f201bc038804d00e6012c02780071e0a1ae40d58c6d021106ae0378071009a01cc025804f000e3c140858aa10d720af47af8197153505de15e839d2325056e0378071009a01cc025804f000e3c140858aa10d7207ac167815b13a2310c7af834f032e042c55093ad0471056e0858aa100de01c402680730096013c00384a51e09026e544809b1522042c7c8409b82b62a9404d8a9d1552211c44d415b82162a8404d8a9d155201bc038804d00e6012c02780071e0a1ae40ad87e305fa0c145408855017633bc548848902e245820adcaa902162a840ad8a7902ee0c1464b8a8082ef056c53c89d5112a27446218aa900de01c402680730096013c0038f0502162a8435c8099012a025c10181cb057a05dc54083f107660c341794177857a41020adc9d118862aa40378071009a01cc025804f000e3c140858aa10d72026404a83030196056c101414f8396375204dcaa900de01c402680730096013c0038f0502162a8435c814f154a026c53c82c30196056e0e58dd514f9026e0858aa115520b3c04d8a8119aa473204dc10b1542053c552806f00e20134039804b009e001c78286b90132025404b809b060a2db413589d113aa26dc62188951b7e080c93e83f10e4607341b481ab078a247c46d414f955201bc038804d00e6012c02780071e0a042c55086b90136056c424814f27524a7c0bb8a81060a29ec1a089d106c226dc6e0881882ef00c40ad414f94f2042c550830302b61ffc0378071009a01cc025804f000e3c1435c814f04d62a040d189cf1529056e548810b01762a820a7c10b15420c140378071009a01cc025804f000e3c1435c8099012e026c86289d113aa09ac4db8895034636fc93e83f106c61cd41e289271351042e0ad8a851512042c55485550aee2a42085c10b154a216454e81771502001c91a8a8d00de01c402680730096013c78286b50eb61fe40a78fc3152a26c46028d99104e29f42f79011152105de0858be91549056e0858aa502b64a2c554415b83d6053c29c8a94829f01bc038804d00e6012c02780071e0a042c5528859153a1d6c35a8fc3136230144da8d5111de26440f586651916072c0a78a79069e01dc44b82ff14fa1c8471a8a80829f022c4578a7d07661fec414410b82162a740378071009a01cc025804f000e3c140bb814f0aaa2aa421f8a951d12082a0a7c17702162a740378071009a01cc025804f000e3c140a78aa9087e2a5474481ee829f07bc5488823268e16e43fa8177029e29e40858a9d00de01c402680730096013c0038f050d6a026c744903b253e2a04391815b1bf505de0a7830f14f1056e41193471522053c53c810b153a01bc038804d00e6012c02780071e0a1ad43ac817712f225f461589b7184e2a540f7815b11de042c54e806f00e20134039804b009e001c78286b51d121bac17e81ff032e3d7a0bbca9110464d1c2dc8099012e026c31585eb10860ecc0f781770f4a26cc4dd8c2b112a309c1f8836b152905de391903d1529056e0a78a7902162a740378071009a01cc025804f000e3c1435a8099012e026c4bd89b50f461d6c55493470aaa1e4454885b90c5617ac547414f83d6056c6dc810b059e001c91a93cd0ade082c6b685710a16128c0a787910c3d056e0858a9d02b62a54375806f00e20134039804b009e001c78286b502ee065c0ff89bb112a3a2417e8315046b2a041bc927c83ff2a7404c809b1c561e920bbc10b153a056c54a86eb059e01bc038804d00e6012c02780071e0a1ad40f58099013605dc47789b50f4a1e8c390875b1552075c27c4177998e3d7a0adc06f00e20134039804b009e001c78286b50132026c0d1872318b624343d2410b821646f4540410b800e026404b810b14f2056c5449235151a05dc80389e7112a0fbc0bec3b3260105de17e800703d60d8469391bf030a3f2a0adc10b14f2001c0f5815b24fa02041b08369076629f415f8d27115e06140f4809104fa449a0adc10b14f224bc0ad86a71945056e4778a790132025410181cb17bd042e0378071009a01cc025804f000e3c140f582cf05fe0de493e892f11de042c94f86af069d042e1bc82ff24fa24b4615892f121223bc3ff806f00e20134039804b009e001c7828015032e3d7c16d86bb0f9e2a1468a8c6b246a287a084c361073a49f4540408981762a440bb90fd1509001e044810b000e4a4c55091cd154208e432d84690b12320a003c0890cb62a040ad8aa1060a001c54a8109153a1cdc78c819704d61b3c0588a848213))) (q (ReplayFast.packedGroup 6 0x6a67c08c7f14923f2c0d441cd807200dc6ee41ab835629a41358a4105020b0c0e6886310ae29b453887f30eb607fc19e42c385860a02170c1bd24920c7437481bd204e0e6c5e58657007a455a140c1cd07de28f40d5826b14820a0453682e114ba0dac524884910be29c41018a6487df09ac52082e114ba45ec1858cc11b9e00f432b8d9e86d7292453482fd060a28f47e58237198245ec45d803d10ea195c8c142e1949209ac52081ab14d200dc01c8ddd05fa0c1451e823704710a06524826b148206ac5348037007229441408ddd05fa0c1451e823706810a063ff8a4904d629040d58a6914ba0a0417e8305147a154411b8870850329440d58a69149209ac520803700720a040eb82e114aa1f8c3fa85bf13a230bc4cf83691f4e1a5452286450eb244345d083f50c36430a140c00704d6290452e82bd14a206ac53487ff149200dc01989f714e221bc43887f305020dac3f189cb13a2255c6158c43133e017c7d386450fa21cdc7078cb914aa28f42df9007213a08046b88361128e065c17684cb1a890dae1358a41035629a435c8a3d069f0c2c11b42e1835629a43588a6510a60d02135c1ab14d209ac53882e10d62299442981cc85c309ac53881d714aa06ac53482e114920c043f189cb185629444278a6d10920d062bc8a5885c309ac5388857039909ae0d58a6904d6292417082fd191229141a08a6d0006266c161833d806e00e419e4341835629a443182398472296219ec6b124c50b861358a4905020b0e532886b039b073452c426b904606ac5348301039a29641408a6510be09aa140c1ab14d200dc01c86b10eb63dfc5b6426b807200dc0d58a690602377452e865507d229b4437837904d6272c6158003148a26745bf8a5484d700e401b81ab14d2377452e87370caa1f8c35386b70d721a045268a3d036214dc6e7910b19ee08ee66f8012847315e452841cd94a206ac2bc8a68835700dc01981cd14ba08e4538823b04d6299421f86a9191629b44d0885d10b623cc5248a5922da28f418c8a511c0606aa135c23b0472073452e885910ce21945248037006600e41358c8d134223cc8b68179147909ae35386af1bc228f211dc239039a297401b8039148208ec532886514b209ac64686ad0d5e29346308a3c84d729c44cf89f110b229b43f98689246a29542f78bb7105508ee11c8a71039a297401b843f0eb6322c536899f10ba022c4f88a491b32291211cc1cd14ba00dc01c81d7108a15544268a5514da296453286a91afe309a11acb9f046644ca0f7c50b0a4a11ca0e6c037006636ac51e81cd148207bc53881d7108a1554426885114aa29b452c8a6514921fd42dc86b505fe166c68a41ef839a36ac51e8689006e00e411a8a6d0fe608e4433886914ca29643ad86b50d2a267c4f888270bde07ba11cca41104628f43448a4905fe080c53286e517ba03b4010867711a200544fd86550e321c743b884231d3a15343134203806e00cc01c875b0d6a080a11ac1cd148236ac51e8037006600e442c885d14ca29243ad86b505fe080e34a8bb91a6d07366d58a3d006e00e40e68a6d10b2211442e808b14ca29c45248a450eb61ad46c08d98839b0734538855514b240f4526857714a107366d58a3d006e00e43f981cd14b22194532875b0d6a1a540ffc99f13e205f60be8828839b1a240e681efa46a29520e6c7f30bde328c01b80390d4e1b94532875b1b0506ae2bb8a4c801b06f4006868683530c04520417582ea299452e86a7006e00cc51e916d112e29243918be914d905d652e86a7006e00cc3798a3d22da2924433851482b7373c2b8410b94e61ff459a4081846608ac08180f9095a01b2039c08f224d01c639c885910c22f6c56c8081021601cc038881882171ce443088190eda1ce432d871710c22ea460840818e7221845ed88591692205c5f28fcf18221ba426a939e80e7216439c8861162a206442c8861164a10ec5a886470e722f6c56c878f071a2bbc67a82b300de15043fe808100e60aa44a48ac1131a36c2040c85918222c9429a91f480e7001c42c838d15de1e3c6088cf500de1ff44308b250a821ce45ed8ad9056612e41b08b510d5a10ec3238a2d14d201cc8d78b5f0eb2084c4a487d71336263448c8b8b0d1e1a44337845702ea069476690470fde0cf2038cc1110c21ce442c853301022d240388ac10dea3e82040c655215101c642c8c110a6601cc0388b5e80e70e7c608838d10c21ce43b79275277d01c60d1807110b22c943c78cf500de15041c68aef05661fec4a48905182214cc42c838d15de0acc1b0873905c202fc9db8f4680e3218442c8d0d0c8e2d4436d8739206206a2037cb3110b22cca027c68308422f22026c6e10cb61dfc984869f03b2373c873856e80970b1496b400781022a840038a750632012c5488a89009a15dc542404d81022a840038e0314e9012e0ad8081154201bc038804d00e6012c027810b1e0a001c53a855510b621945548aa5153a38fc21f929e82b702043f58aa08217001c53a8081154239c40038a7501020c645504109871a351a05dc7a90c85026e4248bef266d025e154832920a90226043806c810347340448a81012e001c53a831718e233045468dcf097615bc2f586090c0e2aa400987f919620ecc76f80808113026c88d87dd01122a442be93951509026e04d80072182) (q (ReplayFast.packedGroup 6 0x10fc59886f110ce128a27cc62109f2022c5f48c9a89f313e45858859000a0cbc89d831b209216aa27cc621065e11d45f484a2865f2c6c1978b2b21ee3c52197cbcd1d322cc42aa8005065e05ac5968b35087e39c4597416b82d62be41958d5702d62be44348b2b0a72249a261c427123d05ae0b58acf12fa40f4585416b898600142aa8b2b163605ac9208f1482d7355c261800507d21954167884d12f625f458584f924ca05aa4bec4c3000a2c6c2aa8577165525ee26180050aaa2cac78b8b1a92f33c2c6d584a28987130c3338b3092ef194c06744c387d2355c26188230f1e21cc4a3cf0b041524e624b85168987130c04580211aae216c3f0806f1b562adc7858b0b127227a459549398fc201bc3ad8fcd165d130e6ab885b16561f840378acf1b562adc2618f0b16164f3480289bb112a3bf401091671a69130e3f0806f0eb62cbc36984c292630f7441e850f251a333c0a9905c8cd336443348e32924f2c2c2bb8b1a923f11ac936491d8af62c2a48cc6091085244615f8f32831f364471983cd235a141c285818e921b04e41d282e891e7157c47281d090df21bc24248e19822342a46dc15520e923064328c789177446c817477b81221dec9d742c18582462245ac65b0f021c7a458c65b1a6922be123823e915b1d6497548a999da4652343c3e31e75058634281610d0d229e32a9392914b38b456e415d82ba1f5a451c6630e39226e5678e1915c9224632b86590079049609285d491170e846b9488996be2d348b58b5480930bdc17a81cb0091169697890bc891b4d8c2d241b9a23606cc0dc848c903b06dc40e48879c722c82024c3b30091220e2c48484910314cc2424831957a10fc55d404990622a1a003c007009121f60038a9e80f7001c03d423f800e251a000c007000208fa43dc001000e3f6219fc00700020cfa43cc001000e4192438c00700023392437c0070002389a430c001000e32f242ec00700022e8a407c007000239920f6c00703d90d960038364834f000400381a68c2f001c30b4483800e0004241449b8002001c24d423d8002001c11e47ef800e00044e247e9800e00044c247e78002001c67041138002001c0894105800e04123ebc001000e2f4a3d3c0011f290e0e003838288b70004003845a8f43001c0008976814b000400380a48f3f001c0008d128e63001c00090ee8e5b00040038ecc8483001c00082408dc3000473c4083800e000404145478002151a366c0011f09145e00085168d8300047b946bb80023c4a351c0011869152e00380010a951a0e00380011da5175600385d48cfb00046e5400b8002002a339c00110f9166e00088808b13000443d45698002001c5be455f8002001c4584533800e000445645298002001c44545258002001c453407f8002001c03f4515800e2222274c0071151016600380588977001c4524497800e228a242c0071a3111360008878855f0abc4024441a5c23c0c55d40eba05a1354075443b8dea125a1f7c71f0a0e135a1a8c6e30cb60d421b5ce7d26d1042e0858ea886831b2c35c8b4e863b21540eb831f070e0afc61283cd063a398c0b2810d003200f4174433d84ea46e218ec38727b90c5600380010b7e15043f98723174d0b460b88f670a6e423c70282c38c0e182c009428182e23d9a0d5c4690dc60c4416841758622453201cc60b0eed0006528817514d206ac01c8a610002080c51e400182ea29a400086cb14ca1b3c526803901622982135d3970d45080668280378eee444a000c17514d200e4530800106060c145208a491ed63f2c048847103ca338c019d3d9045900060ba8a690fc607ac1358a7114a200e453080370066272c4e88c2b188608040cb828114823f240008a491a6e29947e38a6d1ff6213c52c8c7114a900060318a4504d629c401c8a61000201dc7e38a6c850300cc01b89d1188608040cb89cb185600e4530828114920c240bb8a6d05863bcc52a42c3857a29445df9006850309ac5388281148a1fec019803713a2310c4e48c0500722984528817514d234dc1dc8a65105220ac3ac85eb1df206aa140c9d118862724602826b14e24c0401c8a61006e00cc1d983c707b20f6c52480131a6e11c453287771a5a373c2ba85eb0c2220ac3fc8a5484d729440ba8a69007229841408a4d04d60d02140ca5102ea15ec534426b8c1231a211cc4690dc614a45c142038dc611a45b741ab8af629320d4d11b05f505d601c913b14c100e60d481ab176206a40d58689006e00e40ba86450c8e297433b82030d2a1d6411c8a710eb631f45324239907a20ec85090e682eb06a40d5803700663e9c4cd89a1131e23cc1018a5d047209ac51e817522da2fcc524426b83520c640d481ab0fd508e60d48a41035631e2101c9a111e606a40d5803700661f9c3f586e50dda0bf45328a3d1a6e0c5452441a9835229a20ffc76f1e2106a60d48a71035637420e6c317198106a611c81ff0356337c0d481cd002633dc0b3860b0fba2e648ae8d05147a29941018a48839b31c452a87f9039a07fc0d4828104d61f8c2f589d10ade267c6e7833d24664a2453242818d4e1ac435c8a65218e28f2135c1ab180e1d643ad8a650a6e1b9c5f341cd94ba07340ffca4d0af629420e6c1cd047206a617e81ab19be06a40b3860b01c619042478572835306ac00981a92602451c8a482771d8d) (ReplayFast.packedGroup 6 0x13606c8f0b0099066e0eb863481b3036459e804d116e1ffc59c872303361a9c37b86df157248d459d90d520ce0b241878c9715f6230414b88051af627843ac899123ae316c3ec81971a4e0bac1c88981046a40dc13e81e8859301340cd86df246a2ce459d90670591066e59c819b246a2cec8338ca30593036459e8723009a22dc568832113c22e1c4058afb06de0b22190cad11322225c87b8ab8859307ec010419b81b201343ff915509b1036694d804d809a46f40268b3d033600bc06c87911685066e968802103ae48d499590f481cb3ed443d404d81ca013459e819b109a003c251419b8ffe05e425140e5833648d401780e5167a3fb4251419ba67e2cf4072904f005d013657d878f116e1ffc568897916724f2c5c38ab913c22644026887327aa4352026cb0d116e2ce49e58b9b1572013459d40e58b7e2c3445b80e516722e0435f89970c8e44ec59d40e5961a0c940cd40d981ca2b443ff88230f1e03644398afb116e25e486a8b3927964f5455c40e58ffe208c3c7919d01b30b2458680e501b21bb40cdd37d15710396164819b13c225644c88321104616fc2a0878f161a1ffc86a8b3917021afc391856b0ce202fc6068c73032e36e4177840501c90b2641185bf0f1e2c343ff8ad10592435459c8b79265a2ae2164c8230f1e036437686d301da4f3401086550cee189c2618570833716fc45b88050e462ce432a872125322ae49be8b0c82e73f44037c06f033602c40b9419b82e601bc635817321ee0b2416783b502e6066c8c742c982e601bc3788ca315b501be0b98b27085a2d2c1da8b6116b20b245a084d916a648d433c8693129e1aa40378a1f13de2b0c0558a0f1322098c7ce494fa1ee05ca164c17321ee05cc7b68173076a02ac56d842d1696283c5ac92c915862c9c164806f0a82188423a869716c228c45a990ff00ee242c4c7847725fe31647d284371106126c46c8b049217191c4cd89b313da38248a88827105217e443085331be60a5c4a5929490cf3e742b3849a82e72c5c0b9894e8e4f264c834856882e71c9c4858db918f2219c43281728e4f242c4ae82c50e4e355a4aec31b121636e49e682f50ae215bc17b90bb20e9253e105895c8fcb1f940b1494798f2245e432820a92172c5c593857716823a6410548d78966004a41ac6e10cdd1f9629288d680b3148402c894e80b715bc2b885eb08aa016c4134727876a471c432918e8cfb142c17b815518fd199e3b6909e885b199c7858b17164e251c8f342c9859248d21dbd17b205d0ed676d879107690eb60c281e885d71f6415e81d71a4e0bac09b91a522660eb48128785049a10b438e43b59ba21f944bd86df0dee0ed48eb8dcf076e1e1c41a8ba4876f1bdc36f86eb23ae1f643788555076e34ec4ee81b30e3e437438c43b787ba38721dacdd10fca25ec3788b590dbe2d4c37b86eb0d4e11d41da87590eba1d7c1db8af107ba0b1470e902e876f2c145618adb05fe2d2c5078297066228ec7dc890b076e310c2998f6304090ed6582897b0dee2b0c56d82ff0dd62d2c6e887e50de22d6414b86df0d4e15545a08a31122e1c9c82480211f720d8c51d83b7076a242c48389b7125a1e8c1f9815f0cf925ee58b855512bb2d042bb8b2687eb195c2a783f48847195c211867e926f1d2c93349279cfe03b2460c36900420f746234883818a031c441485b9d8a3ad4579480f81fa440a10cc303043109463ac8c8e8253037409480bc84331b140d1895c842f085c128821880e70c5c7174061857e4c041868fcb0ae644dc1738061036e01ca406c6f51cde431c5cc816709f31194009432f96360a362bc8b2a82d70f7c859402f80de00bc9458b34805f01bc3c887ff10b6042c27c8b31065e2adc57c816b165a1c8c146806f0aaa287c017880d126e1e1456792a52601203603785550ffe287c407802f8ffe216c0858af909f22cc40b58b2d0e4601bc19789e1005e20345678361057e0c9c17389dd1765203e3ff885b02161f2c57c84f9166205ac5968723051a0cbc55b8991126e19b45678197057e0c9c81582eb05ce01a4407485b80de155459584f9166205ac5968723209a27844c88b1b0aee2c2c1978ab715f24f2c5678327147e2cbc62d81971a4e0cbc55b816b165a2be427c8b3127962b3c15e806f0aaa2cac27c8b3102d62cb4391904d13c226441978ab715f24f2c567832716361ffc2bb8b0b147e2cbc62d8197051a278c4db8d330eb20bac069880f9d2208d6331823489f30cbc55b84f9159e203c57c816b165a216459a806f109a1554595876f107a216c1ee802090b70bfc0d18e410f2d203e3c8806e89f301bc4268c78851b05ac197933b166201bc55b8b2d0d8e2c2c42686af1d962cba037c28d004200141978ab702d62cb43f08a1910b601bc59a892715f236bc27c8acf03460acc17f880e89f3216c59884f911822caa42dc78f051a13e45958005065e16ac63c885b12f50a3e3b1828e924f13e446c8b2a923f04b4527428d89f22cac146897d159e249c59a84f91656247c1978ab702d62cb459893cb03f62be24c0c36107223b0c6ff497d924e25ee27c8b2b065e31e443280ab041501ce15f82e905ce27749c4807302560064086803c924f13e46798b2a923f00148598cf31d6914e63b0856889f3188427c8b35000a0cbc0b58b2d22760c6c6ab87ed165e)))) (q (q (ReplayFast.packedGroup 6 0x122443b41f599aa2cda09fc8d71655046e162828505f5044e3c782c50a1e03dc89e878c81ef077c17d40d981b200bc59981131396000c59a833107d236bc59b8ce9065d03660178b330226272c4838d1b032e000c59a830105660d8c16e89d5112a27444cf8915131e036480183ed07d63b7455b81f505221f2c1308b2d0caa37bc39f8f0d0d4e1b5c3778b2f161603dc10e833881ef046c09f80a901ee2334464852510f22fe2130c15902360d8c159802f166628640ce86bd04c23afc19c813f015203dc46588cd118e166c28a8617086a19aa130c02f16661af405f8a1911fa23d427486170cd610e40398b0a83eb0d8c0178b330602044c4ea889507da0acc4e5890705ba046c8018d1b122a0cec96e91c2822703640178b33060243143f18a4b165e1b2455b8203161503660178b33122e2cdc198885b07d236bc0fa8d9906c60c047708c5f01b2044c1f640d986c60acc497892d1212245416e833b238609b40a380a9022a0362089c02f1666245c59b833107d236bc42d81f518be36641b183010286235c089892d07d6099c43d411386c60acc48a833b238609b408941f586c60acc18089ef13da27d44848c67122a225468d82dd0fc60cec8e183ed20060fac0fa811b04c204fc054829a92331ae45974917966200bc5998b1b0af22aac59548d7805e3eca469cc19108e28cc873416b82d629ca461c64f0b35220e3ff802f16661f8c2bd86a71616011c1018b2f0d621aac5988b2d0a6e39bc29884651106431c00948838c16059c31d80dd0272179a11bc02f16660bf41828237156d1fde1b487f7005e2ccc3658305004630ba429cb2d03ae2d32400c2cb21b50d4636a86530efe0d44895869d07c2076485847958e3a1c648fc850920a51e2e3c5848884e3191c646827111e513062e184c08cd3196c33446bf887a10dc4c7849b18b2220a27ac7f91a2a32541bc8c990f2e0b8c3ea82b50b22163c6bb811509ea1afa260c7f512d6278426047938f26170c2df8a15092d1e4e50c8b1b098b174424b42738f2a21e40a0c3eb02820fca0b5c7ff2166214c3b7816a82c715ec58d41058ca60a643b6906e80470c1472087ff143e1b2c525829713a227244ea89b71886301444a802304e60d2408283eb21220fc41b0880310020de41b484971a66234c3ac816302864d442628acd15c60af4186910d17660f74179827d091113162df8ae50c124432082c305052e292c4ea889506921b2c4e889b704e6310c0118e41020a3e0c69984971006234c1f9814102c50d261be9250820b0ecc3658305149627444db8273052e310c0118105077a0d249a843c5a6022b321a4c7590ffe246450f42738e521312011c023004e0812082c27307660c1452589cb18561e4c58d834900fe14cc4928105090a1cac1bd8e3b07890d263ff8a1f0eba1d841a44793860a292c4e889b7139630ac36587ff143e1fd43c98dbf0e56121424b853310f242241a4c34926a2182471047938f2613bc403853306f61212460c16307e510360b8830d070e0f1c206886b1bb122de4e5818101062b3a418c89122ad202e4fa88951f511fb634981728ea32c84026928b16a51bf6069889117951bde7aa91da8de343847d881bb1bdd1bb65b986eb839a373a372c7511bd11b7e15489aa8da721ac37482a9236640c235fcee713b624d43f9882b077a41a41bc87270abe23242a385910642087c15b80f48d37235c38d46938d263b6c37286eb04151a4e2aa804d0ffe35e474c804d0aaa2c7c91a8b1b0d26170c2e2800516422bdc1bc8a150fe60b3c55a835305fe23ac6c68515090a230c34b89ef121240e234bc99303f214ca349c555000a0134590923516362bdc1bc8a150fe60b3c3ff8ee713c2276c4c88d51180a264c0fc86930cca35e44328c6b16121ab40078ab506a60bfc64c8a370fdd1a4e0268b1f0d263c2c5844693809a2c7c2aa800516420b3c23a8de316461d6c92d8021279a344233cc65f0cba00f49884295852a4f1a33bc7d90ae215bc303842a8c6b109c38f46278e3241fc3e240ab82ce038a026c0ab009a245c6ab40ab9e160134635804d0aaa189c0108005015643dc03b40ab809a1ffc2aa80ab0c4e00140108b9d265a1d5a055cc610155189e0268c6b21ee3db43ff804d0b024b4401785bf08ea155434b80050c421d5c46c8da100823b9c4ed8c0513c626dc41882970dfa33245a291ff077a0eec35a922303f214cc3d187291f8116062aa8c6118d602aa26ec029004a15aa070c84d18650136070804d14ae013434d80e089b34f0423883b59b9e15d218dc77f178638849e08dce81c301343c8831b1aae038425181cd1b9e15c40f7856e81c301346ab831b0fda1e4487b90491bca038426e91a30d1905e64268931263101361da91bd0ffe01341878179085b4e64251404d809a0ed4216857725362b2a216c04d0b92001421684d9005e17bc83887ff0d2e106226cc3b5246a4b4499f8021265603b2216c04d0b020ed220cc5ef0a821724773837913c2276c6bb8959180a24d483489930b1e164427a85691192250c190856b0832364a1dac04d000a1ffc1da830f22761004701832527a5100618782bd0ffe02ac6dc8c79080221ca1dac3b50ffe355c439806304410ed602687ff0632380c002913b1b564f4a190c0a9022a03d2164c9fb06b5036607b88c90ad1) (q (ReplayFast.packedGroup 6 0x35cc0538643266a19042a48eeb2792103a053c089010200bc599816f02d21d343bb88ca811300bc5998081014e2c2c7fa8ab7118e022459a816b005e2ccc19c8acf014e2c2c7fa8ab7060614dc04087590a323da42f58c07166d02260538b0b0a6e21ac73d80a7161621ac0408de9073e0a9c0b885190112103a053c02f02c62cca044c2870585020619c8acf005e2ccc0c080891662029c59a81dd03e61b4c55b87370caa083459786b9041e272c0018ae51c36329c38b89fb01020d641668b750d0908360c08089166207740f986d3156e029c59a886b06722b3c0178b330da2280c3df87c10a6e14d41538b0b00da1b3c0658ae501f20b2478c41f386722b3c0538b35030202245988b2d041a07cc10789cb00062b944e88c4303ba08dc435828d194e0d54118822b0a5e14d41eb4355994e386c596802f0f7e1f1414582a9156e1bfc0d181fd0cb6072c38b808106b20b3421386a4851b0ce4567818101122cc40538b35041a07cc585820f139630ac0b581dd0c4a263c435862114321c8472b8807100a05bc20782a9156e068c7e28f4f024907ce10681dd01122cc40538b35046e21ac0c08339159e14dc33d8ab703460a344e589d10006310c5728e1b06aa07cc207828b03fa072c6dd41f381122cc433d853710d606040b781691cae004c3e281f30a5a101c03681e909563a8c3ed82f286ab21ac15183551062467a146c339159e00bc0e28b32841b0224598802f16661b0c3628b0b0cf62ada0eec0a7166a02245988339159e077429a90e515ca000c4e5820d041f08dc01787e3166508360448b3103ba14dc5858181005e2ccc367820e83bb0d840448b3110d607743908549041a2cb43a6816f0c8508360448b3103020834107c89f156d08360448b31014e2cd40b58237005e2ccc19c8acf0d8a068c46e932083bb0d840448b31014e2cd40b5823710d600bc59987bf0f8a1a9c2018c2f0b6a190a053c18101122cc40ee886b041e029c10686330f76103a053c20f01122cc443580a6841f0224598886b1822178429a874f0f8a100c32141dd90d6077460885e10a6a1d3c31f84030f89077643581dd041a31bc3dd8e3c841b14d4435908511c21ef431b41dd90d61b9441088ff18dd022621a8339159e1ffc0ee8b3721660f544e58c2b041a3a6c044420d80ba2c6a044c7ff051a060419c8a1921560f544e589d1139222dc61589b7180a2b9470e83cb0e421c8c59686550e2e1c6411883df07ee20241b0808106b20b3421184b116ea004c3428169044e083c1068408810308c41158081002612ac258808887ef2864394848512e2125c3ff90ab0c4216d41fb807d0bf641a21fbc56909ce404c00943df846208ac09e8013095612c40448f60879730ac3ff90ab07d218844038805028a1d6c59783610f1e0b140158357067a285a0a2c7ff215600bc59982371432209c74583cb092e05144a6807d1f56366a1e5c5d1163505160a48485092e14cc4808517250e43c40a2428d867200c459a828d166e00bc5998a1907aa22dc57283df0f1e206c289833900622cd41468b3707aa27444db8181143222dc57283df07961e9414590b3139630ac4038361142d0f7e0178b33166e08dc2898b2f087e1d6c3588b2d14021c8432a87170e3213f4268822b046243941ebc06d002603e472143d5805e2ccc11b878f16da235a1e5c65b0f1e1c843918717165a13f42688e9d266e14ea146c031166a07760c08339159e215c42081dd13960f541ef8ae483bb00bc59982370f1e2db41e58a4b165e077455b418186720a340c042a590c6178c6f485e1073e0a920c0c18107ae2cc42978f8087af00bc59983d3166e0f5c59a90b307660ce450c878f07ed060647a83d307ae42cc59b83b3005e2ccc0c08b3118120fe446bc8d7165d23d60178b3307a62cdc1eb8b3521660ecc19c8a1910d62cc41fbcc09165e0fdc46bcb31005e2ccc3f1881b8d92245c9ae43f9966a0ce450c83f7916e0f1c5724181805e2ccc1eb8b3503020ce48cf87c70e421a9c3f189cb18560f1c99343d787ae0fe41fb43ff82de2e321fcc86318220fe42f0864287af0f5c7c043fd87924d9a1fbc8631dfd0f5e431852718223bfa1e5c02f16662cc45258b6d0fc62adc597912b26b906060178b3306722b3c1ff827907ee0ff41e583cd07ae2b94009852f0a562cc458586c910362cd40c082929037235c40d43cb966e23d44e78b37005e2ccc1fe83cb166223d413c83b321663024597865325d629ba48bcfbb16150f2e13c8339159e00bc59982a90a5e14dc3de87bb156e004c585908507961b3c48b48f587fa144c1fb827907fe00bc5998339159e23d4154852f0a6e1ef43dd8ab70026110484283cb122f2cd40658ae491eb2cb4145802f16662cc49ae87e313a226dc3d287a30e421c8c3ad8b35165e208432d8719049237a246bca5f10310ff61fe82790585029e37280a687fb0ff41ff864091972cb43558b2e918f1ae43b68b2e906305bc72b45159a5a338a21ac03116690ce658d802f166615e419c8b2a846f2c6c09f828d046e0ce60178b330af643f45854237827e0a3411b8af8865f46fc7b59301224a373c74f85748537191c704885c851b2b3c0178b3306062adc1808af9163607346e78eed051a0a46161856e851b00bc1468b3284db0aa488842618dde06f441890b8843b) (ReplayFast.packedGroup 6 0xadc6c7823d0d1d050e0f2939080c300bc599891d1635008e0178b3301022be40b58ab7060a041452589cb185600e415e8061166a1fdc0118ae501ca0af418d8143216634e2072c02f16662c6c082808115f22adc1828a4b00461fdc57289d1133e02ec01c8a19165e039459b910d0eb24f0c89c81e103960d8434887cb185d07861ee8bb30e12386c388806481cb0c1452589c9180a27444db89cb18561fcc14a875b1ef6017c41488271b1e24e44b2406182d62adc01c8ce901ca0e4c03041dd8726050e15e865b268a373c0f282331cfa449a072cae5005e2ccc0408af9060a041452589d5112a272460282970c422cdc42d8daf01ca050c1f8416b8072044a0b1d14f0ad902ee0828039005e02ec59941458abe0aec2cd4105966204145558b3682271bac2b7410582c62cb40898237010200bc5988b3316360414597814513c2319c3f186b911062ada0a2c0811662058c5968105165e1cdc32a811302d608dc0178b1b15f22ccc50c805f028a32e45678ee71d1a174411f81dd0d6e203458541dd9d1a091477383790fc6272c483856505c505160178b33022608dc0408b3102c62cb40828b2f156e1ae43f18145058a05ac57c89c9180a35f44e8899f0c4207741d983bd03c21d6441387a11246288a0f0c2c501022cc40b18b2d020a38740538f7683bb00bc5998113046e02045988163165a041459786b90fc605140b58af91392301463387370caa28643f48829159e1d646cf87190466373a0a2c9d5112a27246028b31022605ac0408af91636017c11b8ae51b5e0da40a241058e6e19543b686d126a64c5408285352681058e0b18acf046e00bc5988b1b00722ccc2bd8b0b1f9602c40e5857314562cba0b1c237010200bc5988b1b00722be459980d915ca0b142bd8b0b0ade02c46e78cdf0ae62cbc7148455145d044e59a8b310102044c57c414587da38ec1f58809048e1e4c3664113a03a2b9406c811281ef403447940d78a521da2053c2310caa37da044c7c10c621f0a01cc08115f2029c07b80390586029c162802f166644f417d8ab703ce246201cc1450c122cdc06b90ab005e2ccc59a823701022be43f189cb18562b3c5c28721014e0b0c2f580891b5e0b14303803905f609f40f091271b9e15c47409378828b029c98041139fe22b3a06bc0d701022be40898acf01b2407457241139fe2035e0408af9014e035c07bcae501b24c0456740d7966202043048b370586029c2f582c505f60cc457c802f1666072c0f3827d03b62cbc70c889b0eb61ac48628eb7180e27443e58c48814f0b0c141808115f2029c57280d91f962b3a053c3d9058502260178b33215636a201cc50f03ba00e42918b36807302243ac85eb014e2adc01c80d7166200bc59986cb01022be41828823180e126442d40d7956e00e40408af9005e2ccc18288230eb217ac06b8c07203a216a06bcab7010200bc59986a70d9e1b1435c8b0b165a2cbc29b87491f8e49843e4403981022be40178b33060a1d642f590ab180e1b2c35c8b3100722cba053c08115f200bc59980890eb217ac3108a19014e2b949af8daf13de27b44fa8c671856225406b8b35046e24cc3f18369172641ec1f58721048e133414587990baa2cc42bd8fdd1615035e0408af9014e2b9406c8acf011232bc3ac802f166617ac0408af9014e4d7c4f78d5115ca03645678b2d22420af41858b2f0d563c22053c7590bd60b1405390ab104e27bc63380d701ee2cba06bc237005e2ccc5b68b310ee60b0a053c4990113020457c802f166620cc316808910b642cc053830506022adc56782c50726448a053c833011242cc42f8b3110b61f3c28780a71396241c162811b02261e340098ab70cb6054c72c8c530f62089c17d836110222b3c34c82db0d02068c59640a7966200bc59987e314961a9c364935d156e1bc4585873f1b5902264198b370eb217ac41389ef18ce02240178b3310be2cd411b87e305861de459786b903e502263ac802f166620cc59b85eb05860a140a2926f180d02060178b3301021d640448b31014e17ac06b8b370302058c4318b35215608dc4138c0713de1b2c63381f3956e220c58d41dd850e3f4a0b1c171011200bc59980d7166e029c2f580810eb20b0c142827b028a104420782fd180e216c1c690b2828b2cc40178b330d961b24358935d156e2c2c597865317c1035e05385230101029e0fa83390112029c59a8063046e2cc40178b3314322b942d588b70fc62db43648b2f03562c2a053c17110c6029c044833901ae136c2d540d7854a218c31e40a7805e2ccc19c8acf0e42029c59a8863028a035c1818ab702e20a9431e41458e42029c59a83ff0289035e39080a7166a02240178b330fc64d7406b8c3a828b1c840538b3510c60224598802f166602043ac89d1136e3ac431f85130f36273c9ae40a781122cc40178b3301021d6419c8acf07d2188405380bb8d961b243588ab7161608e459740a78fe608dc0178b331ae61f8c4e589d1139230ac4db8c051d36201c1c081448113020404487a903ba2cd40b185b5014e23fc72b40a7810217ac0538b370efa1222053c0810112077459a81630b6a05ac11b886b0eb200bc59980bb014e301a0eec7a90f5621ac3a78c6f1822178c0b7840f0c7e060614381550a1e004a0b1c16b046e020404487a90f561c84435802f1666))) (q (q (ReplayFast.packedGroup 6 0x16c40108017131500860028b5d092646aa00bc50f0cc208ac903825b06b63aec14380168013075c09a81010b42010406a8661004200247518a528013075c09a804101aa19842d081070012005c143921b09c615244e94009800a075c09a804101aa00845ae810713f24b9c5ac8759169619842d081010f961e042868b530012184c21884df00da481c12a82590e4219ac4c68b97131e2f544e889b30d221f8c3ce81cb05fa07c410a8ac2808300142d081d7026a041c0808b610f962d7416582330cc62f1c451875913f21c84271854901f62d64036921116964b9c12c8d63177a072c63f92c30a062d4c0048c8b133635444c789b50cd61e6c218847d2715008608381010aa612d4330802d1e3e486c03684a9002500560eb813501aa12d4007cb27000a075c5b08b5d0af248bc4594005800a00546da8005002a380401080050f2244ec007402181de0054002804100de355c4288dab0801005600a815f02e601342aa804b000a21a40108c3923d9057e00281ef0042057c95d822083df0084996804b00de01340f7815f800a21449ef802080971d14010c005065a0084195918b0f2207ea010c15f0c4200141968c0f009600540108791124e35e20fdc04b03df00548f6415f80962c74077c8d90009012e026806f00832fa4002400f80de01346bc400581de012c00a8021000a43dc076815f009a082a002c04b094603bc9e6815f04a644ec91a8023002a00843fe800f1b5601040f78005244a1d6c2bb805b161d057e0af913b1641066e32d937724ad057e0af868908ea03bc9e6819b03f607be18c85710ade07bc3f541fb81de057c23a93cd001e012c00a8021000a1fec591875b12f2016c58f419b82be11d40fd415f8d12003c0778015161243dc8f6928b01de2b3457b8ab505fe003c00a806f0336298a007c00f0db2057c426866882bf001442c806f009a005401080ef04a62b3457b8003077227b47d1841f1dc1003e42c806f009a03bc129804b002a00843f08acd246a287c57b8b93004627844848367048a213442c806f009a00540108e69001e2f6458f415d83ae008a077c2db03ae008c193913b04a60054077841b1d1243dc0208c79108a1d44037804d163e0b4c0cb82eb23ad03be16d8ec9002a00840eb80230ffa44ec129804b00de287c0268b2115ee28545848369172627844f189db13ca26444db891312fe328c0fd86a70de60c940208225163e221c62d91971eea1c8c4cb900b0eb21d74692843302ba18ac2f585f1108615a43eb83b311ee03bc75f873082bb057c0ae42db802a012c64d42c980ce034c6e642a58fb619e213dc00313d9094e13d825310b2012c57d801500424cb46a18dab167648d458e88451672008c42d80050c8e15047948d9913de254464d8e3684f7094c945804b04f6088600a8220823b24bc4f7811d07e2317c4c987e484f7012c00a825318f2211464d4253809601bc0268b1c84174a2c03741fb8946012e0b9804d03f6012c5668c0d02e601343ff85551d320c946bc41fb82e6013400a802115ee2ad40fd8acd0aaa0014129892d1dfa2c8c63d87ec83f705cc3ff8581128d05e61668d6b2401046e11583570fb60b3490384270ae103ae09d83b081c3198c400402f8cc608cc38e88010e8e072200ac02f00de013400a808b80c62bda00ac02f00de01341f48015011603842c0820a81c30fa4566804ba2761fb200ac3e9005e01bc07080050096013455a8a1525a2008c3fa8a1f26e2046c56682ff1dce276c602893509ea03ac0cb83531646005458f411b805e0384025830f08590386017806f009a4b4401187f5009615540fd83dd01c22c8c1e280eb809a2bdc55a93cb12f22c7a070c3dd01c205e2045c04d10ca31ec63c8693159900be0458f6d0ffe05cc42c92d1005e03ac69a853d0cc22ddc2b88465023602341ed810320b9046e3ff817300264a3c30f40eb90b201846e78233046e38a4075811b04f61e32017cbb5054a1f646e7854f0466386c7148bb308ca15cc01783ee854b2ed45c682c51a6a14f4330870b010e0d72045c08b279a0b145e182c880970a9402590f70593022c9e691651a690a9618c82c52206381c1528e99063205e49a442a783f21c9a152cdab00de01341528555265a35e2152c06f009a36ac58f8b230e46381c96880230fea0c6450f880513c235441528873088635e2152c06f009a36ac58f83dd25722c8432386a906320f7495c8b21206e072c83186910eb20a36873910c850b009401382e284f7211404e426f80422bba122c00516bd08f638e87190a12449a090c1a31a5e086416d81210c2d08de3318d5e844f15bc6e78ddb226e34b2107c30d057a300462793a4841b07945218dcf186200f20ffc3b91016188c77041f58cb2194c448830d076d07ce98086870c3633720f3c2b70b35004632d81df1cfa3e0400841e18d221a54326845c827f212c62041058a4a25ca072c26f10c1036628e85ba817721540ff4081873a351a030cdcf04664e1a01ccbb3221a08c4873402f8a1e47e430f4023827e00bc828802f01022be40118acf01b22b9401c82c519d22cd408980e4805f01840178b2e80c3018401c8c68805f00bc59980390176020457c810500462b3c06c8ae506021f8c4e8899f00c22cdc3ad82c50ade373c66f85731c52115465d82fa82d71d6c3e787d3056a) (ReplayFast.packedGroup 6 0x144364153800a2d720a5c00510ed04b60028b148253001459240eb800a2b6205ec0050e0102ee0028b50816b00145a440a7800a1c0a048c00516c501be77683cf13490086002802d167e2d7459282450b920084577907106ce01362f580399c2e008a010c005164a2cfc0168b5d0b9209141f480090042008c2a085ef007201344f68c2b12ce3454404859115b20d8407382bf1e0e39646e7861f0a1615c2026c005167e008c2f7833110560ecc980841915b100e612285ef00724a745bb4039848a17bc2a085c913da30ac4b388090b220d840738f0716ed00860028b3f16ba2c942e4802d048a00242a680210a7e20244ed8c050ade17ac8e98f5b253a20ac11880d5059a172a010c54d057e3d540108f5b035900867aa82bf00421bdc4fc834d007100862a6806f0122476c010804d069a03ac4c440918cc608dc752823305964b14080835d0a923eba026d1db00420d340758c17059a0132037c54d057e1bdc7aa834d004216cc257921720520132010c10100420352026cc3f1d7a305c026801280732a4c083814b009900b655580bb005a00e41f480418dda08b201cc00515562cfc01680bb00820fa4376402d800a00e401688d3155602ec1f4806f00121dbc0eb8023017a0244046921d014e210c2f581290462329c38c871b06c21f6c33084a1096e3fa40358e8101ce02d40e19157143e0bf42c9896b12a6319c4f2930510122d72094c0a703ae01bc46980bb007204a4980800507d200240968ad915b62b1c1d08eb7153104b600283e9025a4f144f0890918ce04d45a492fb15dd04d61d09278825b00145ae8af11696161456141299556234c2b040bd8ede439c42180a7814e1a1c0028039005a02ec1f4806f0ede119428284ff0dfe1c6c3e182490ef5029e3b7868c807300b43b780391b920a3201cc02d12ea1dbc32d871903ae00e47b7827d031601ac85390e7076900e6002865b155632ac11680a6805b075c39e8039005a42943da935917e23dbc5e0402d80721cf439d8aab0ede02f40948005007200b4577412983ae1a34853871f1ede08b4068c46508c2033634381a8817b395c3318661019a395c3ed86610cc61f643b780bd107a20ec873827918961a34094842b091e12443e340bd8fb2034405e861b0add034630e856e817b1ee438586610cc61f6c3ec86450e7a395c39088d300de1dbc00980d1000a2d741f182a105122a0c05e92ec81a3001400987b90e16198433187db0fb200e439e8e570e42234c55580bb00de00243b781d7004604d44f08c6707c60a84768828915060bf49828b4916a22b04357860315b202f606882ed025a02f209ac88f1c462b9a01cce570ede443401c891f21cd02ee002813501762c0a09ac0bb155633c2085c57915ed03ee0eb865b1b2205542448c7f04fe412c96a842709ad01be555810b0caa1dbc39b871700de03ec116410b8caa1dbc39b871700de03bc07dc6e703ae02ec07d84d109fa108c25b40fb8f8609d412482ab008e127424f84651d3903be00280a780822cfa037c73711bd00b60028aab167e00b4020cb150aee2c92016c00515561dbc48d81d71ba21bb4423868d15822d7423284611d661a1c88d884326020bec17a90e715b209f417e83ef0f2e19546654009800a1f2c00480232166042c3fa8b5d005a1d649e187870efe1dbc1f08b53106e1ac40208b4b00de007416283f515b60bec17a81cb03d20c443488b05133e415a037c00900461fd4859802d02164f0c1f0804116960b3403787b106b24dfc6e7883f02ae356405e840514cd01be004810b059a42cc01693c302060024859802d0f0a042c01187f50efe4f0c1f0806f00822d2c231902d1d3a1a140c282fa80df1f643318661020605e2020c0a701de01bc002800900461fd4859802d0efe2d4c5ae876f106e1ac4332875908aa0102077c009058a042a053c009216600b49e180a702a615ca053c009021642cc01693c307c21ec49bf83b480f3373c217406f801242cc016810b27860f8417e82f4809700143ac8b5d05ea0bec17e8f3c8083300c97e402d800a00b400480230fea2d748598609235500b600490b3221a042a00bc0cd0179005616283dd014e001441e821d1085003e0028e33043a3882004c1d7026a005c00a82cd01aa08cc33180090e3e012c6fb40098082075c09a8017020e002400a82cd01aa1fcc2a6806f020203bc38380788013005c0eb8135002a0354166810702020024007802d205a169c077400f802e00240eb8135020e27e400a80d5059a04042a680ef0e0e16a4896908b001d03be331883908f201b400985991d4d01be00282450fe62d72020c1d7002e010400440218cc2262c5d6401583ae370c3f980170012007400a400f800a075c856870d0fe6003a00bc1d70042305c00b87f30e1a0912010c1d7026a0b34010819106b20d74783822b26c62eac227804da6c605542d987b7017900860eb802100831fcc6e1402183ae01bc0208135009a0e3c8148391095e08d4010406f8082075c09a838921ca12bc5e3802180421232026c04103ae04d41668a4f009a4d8c05e813714ce4ab41a383db0d3501365e387b1009712cc714404183ae04d416680410e260d7c0c08e168083075c09a80410b6616bc9b1823311461524783404183ae04d4166818106be08c48e9401783ae04d425a8553182e)) (q (ReplayFast.packedGroup 6 0x8160bc8a3b034306040d6416181d60bf40f782f3035903ee6f88abf0d9e2c4a04dc6870f12295c26c4015857a0c3488182a4801f001c15e831a800f085c2498ad1000e197400a90cb001e1c844ba842709623cbc009400f8986002426384a3005a2b5c0758aad0d9649e44e58c2b15b6085c37d880709322b1c1b0800f04622eca00ac77f042d001e24e878f000e2b4c00a809b04ba085c36b84a306a20c8c007409b802a001c569849315a2085c424825d06a21e2c41f401581f61c8455684a301d63adc0038ad315921e3c2498ad1042e057452589cb18560584566809b15b6403c3bf8015158d026e36a86530135058607d8721000e2b4c3c7849315a20684424875513be4e9c67d825702c1068607584a315922ab475b8a4b13aa225407d8721042e001c56986530f1e124c568815d15b61dfc4ba871913f6068422e84d302c106863bf878f0c1a44541d98ef1002a48e207dc4a3155a03ac75b8a4b185a001c56984a315922ab414b80eb0d963adc2498ad102ba292c07d800915b6105440240fb93aa22544e889b710921d541b08208800f03ac2518ac909262b4410b86650d7a11fc25b8b691396274461589b71886131c556922d1b7e13bc10281a1000e03ec502800911d22b6a003c4ef155a12046d28006898f03ac2498ad1042e182411c89bc8933124c568821709462b241ee8687158e1e2424c44b7842e128c07584b583023ada24cd143111e2b6a23fc49315a2085c3918498800f124c56882170d12128c5648a0502ba208c07d876b15b6001c4d6420581d6128c56489d1136e1af46df82971886272c615898f09262b4410b8a050cda19c410287cb08fe03ec98b8ada89332b6c07dc77f1092450c07d8e32842f1264081cce901d6128c08184b7042d040e0818ad3005a2b5c56d80eb02ba0fbc20ac5bf1599040e01681028257373c03092a51c35040e2638ac709862b6c00484b509262b4407584a315922b5c1938ad5140a00549e1812b16da272c4e88c2b12ce26dc60a8acd07ba05742a085bf200e017c7bd8361090a321470d8d0f01ce040c2c88595082a13ca263c4c315b6124c56880eb09462b24193815d159a16fc0eb8d9c8987124c6748ad0896b124c56887590caa12d4424873f274e2f941268718896b124c56880eb15ae2b5425b8b6d139630ac25a44b78946075c07544b593aa225456d84b50bd62b5c3ac849315a203ac2518ac910860ecc00a8ac72472075c82c86fa896b19543ac849315a2128c193815d0c123b640048adb096e272c25a8acc896f03ac0899278896b16fc2a089b8896719fc34286ef13f50976565825d01d512be06884a98ae215cc6e7930321cd128e66a8498893b00b456b449995a2124e7c680ea88271504669900681bf0ca4209813701bd0a9632982a489231e7426387a285073f2c1419300891b075c13f44898586044a243c403089d05ae8b18eac80a71acc0b5402980521afa028c05300a10cbe00e832e800f1fd400343e388de0f8a0fac65703e9120e0338f1e88fb161c2f344798b0e1792087c587021d00662c38018821b161c086445d8b0e12da011c5b10045113e2d48022888716b401140d581aa008a07fc0ff004510fe2ef8022886b168401141018202008a083c107004510ce2d38022885b168c011442b8b3e008a212c5dd0045108e30a8022883f1814011441b8c02008a20cc5ff0045103e2ed8022880f176401144058bae008a201c4b300451006308802287ff12d401143fb895e008a1fcd36300450fde2a6802287eb1ffc0048b8687e31ffc0048e4a87df1ffc0048b7a84c71ffc0048d1483db1aa4131405180a207b21f2c2850a950cbe186832e87c7198426143e19eca21c21efc7f51fdd0f5e1168128854f1fe415343d58ff21a5a100c6db04010e661fd839886eb0c041ba43cf86264ef21e5c00925c5005e6e780168637295c18d43c58ff2264a1dbc6f50a01009e0138482876300a43f343afa356054a1cfc3cf1a050b1e1638cd883eb3e4c0fa436b8cb60daa03dc02700f50e46162912686cf196c73e435b89a61092191c65b2029060618b818084c30c8c13040e98e8603a20cac65903290d568ea8128869b194c4cc4347a61606a219cd14104dd0cb6735826e8657492c122432796ce03aa192c421090d0c661d781ac861f205400442f9839a056a17bc77705e506060e68dcf0301024e02386e3012509fe10b830104fe2bd42be8afa85d716bc011427f8dda3ada10bcad11d6e1bb4694418183be440c17c87db223611bc89a81810ae903f62d980228127077c07e8d09042e024c6fa41d783b63ada095c2fd03ae4f0c1f2816721e60bd4162911b021e04ac06f41db839a373c2b785710586076c65882eb04fe0a1c3ed863522350bce36e8c870fb6440a176cadb02a60c0458242eb862e0bda171c6b10d210b6e3fd882a84f309e417d418385e60c2418880ec800b00140c142d3800a22220b0c00502c1063e002818e859700142d242a1800a21f2146c0050a3d0a26002934a84eb00149744255800a36da129c00526450926002930c844b00146c54221800a3d0a10ec0050a7d085600290ac841700148fe41fb800a46820f8c00521d1028600280a083df00147ea41e9800a34320d6c005158106a60028b3e832300145164179800a2c0a0b9c00510e9057e0028b5682ab) (ReplayFast.packedGroup 6 0x27bc4f889f5132225646a88951136e22545e88211056e0b5c0d181a70ad5035620383f70b320dd420c8443090e0ffc1ca822b020e004c06a82cd06ae0a1c90e4229808602d407c80bb02be09143ad8129049208a4726882913de3544108822f83963f2a114c2bf0726058c6508de9045619dc11e41638eb61c843a38dbd06ea26343fc8c1281f3010c07c816303b607ea113c1db0359058e07c822f00a630042f08163044e1e0c244820882c7181c3c084ab0a4e3942029c0530cb6206440f8de90bc218b40b187df1b9e007490a82290b09058e3ee8162845f2e341d28c4e844f196c25690931f261f7c117816708dd014e20383f70b32106402982c108860ffc07f8b8c81f3010c043c2c50142021c1b28dc90586089a050c3d904421e04238851506cd021e32d82c5171a2ed470d835906ae03e404387090462004c236869d01423a14053404380863c8a1bbc65523961c5c90d926d058614342b94053880e16641fd89be80873f7c02183b900a639aa18bc3f70b320ffc54b405380a6195439f804307660b1469a80611b9e11cc0098e1d06ca47e2029c04307720db418b832d04ea0eec1de83b300a615ec587845f13a20b140ed930118862acc75b82fb15960a5c0d18f3686eb37a420c83f70b32110c1fd810100d9014e2d582c5139627444e490f9131e241c4cf8c051bd2092c566848d00a6196c1b28df71c3a08c42894053963e0dd45848a1504ea2c844438b8b0422014c2c385690a66048424b88f306ee40321b2c78109790c5e02183b9065a0db402183b307721d643ad83171c3a373c2bd88b116210c5e5718b211c3a196c9d8424b8726313c86c4187883e004a021c36d00861cfc0c3824b13de319c1b2857b08be1a9c97b83170a263724929445f8fc60c14240436596121b241b287e28497366441487f90b3e3a820c3c6550e7e1d643ad87170e32472c786824b030e37a47d8845f03820b962bd8b1083834e4428f82e50381117e0c38b212722147c172834b23d9010e02185ad1436010c2d6845f139230146cc8829105e1fe42d08ea080b301643d145ad8b5a27bc63385aa8b5b3de4414882f0ff216862f585a088731e0c3c08013020e0bac1fd870721c5010e1b680431436117c4e48c05087216a61e285a7883200e222fc57b14f6120221cc7630ec21d6c3ac82750872117c182857b0903076c559445f8abe239444e862116d215ec4e889c915c2310c3fd887b0a8213ac0e981db008a34dc55944398af6120458841478c2e14843eb87a480871d6c13a8b09163e2c842d589cb13a227244ea898f122a26dc49f8c05112a169c571814700850d9618285a8828f3b843fd83c5028e0fdc8e18d411599010e3b187610eb614242af889d12760d9428d87250b0e10e46df864908be010a1b2ca1506ca3bc42d445ab963e29ec2d4c1db1569169e3ac875b1642120632d84810ff220ac2f5822684372e3410d448193fa0b14240841f0836004c11883d91bed1206203848107f60ffc870806d098604047834481978e12022cfc6550e7e136c203859f0a160fec87045a5878a168e20c85a1880e0fdc2cc844307f6040487090d88b3f101c40f459b9bb64e422ccc419080e0fdc22745958a4225922a7c4710a9d130e1fc84c2889b147c76041e7856a079a0bdc7fd01e24a12005c17b089a002c3398297135221e43ce84910e69094622a8250820b04142fe459386ee185a2c3c7251a3909c622a82708b03160457d44ad8cc212b438b453d87f6008c213c53d020e27e218bc6a7084e03ea049c317012516169c1845c8b032d0c1dc8ae68ac3062c3ca455596b60ee45764553a58222d22a7ce291bb5153658383051589152e3fc85ef180d15268d481528a8f19543318a8a83d319140f487188a7f0e1c27a8dc907fa004c0838c5c8a7b040429d8ea501a914ee1ff86610e2d14e632f8da28a5b0594712452987ee135a21ac22b240e0ff421a870e8a47100c1fe451f8ca6365228ec5770259145e873937f1e7107de2a381f70b35076632d83230d3e0764289c2c316ed142e90d902d00260fe420f844e89b7100c241902d09b514263b1853889eb196c3c084f484b3427440283f7083216d42b6844f0c7611c48f8421b8e2e0fec03641c7808e1bd40e38259043513f627e81a88a0b15dc0d445038c8e1d6c76b425b82ca273412d917502ad140609684fd8aee04a227ac4030e2d13ce3298cda89df01b4271c1010885136e25b83f909b3100c20d844e89af0fec22744d18202008a18cc6b50d6206b2181c2cf06060c62263c00902a62d4c5ac82ed18c912062038480876b376c1da415b8dde109c0ad44c381aa110a239d2331b9d11be305863a85730ae43d34079803a19742378078885315cc2148472896f1014207806c8963472c5ff449d820e107c1ac87dd0885126629b8d96892702a42b5426b861a409c27240cd8ca61b5c97581df0e0a19fc3c484210199062609481a90aee09ac096412f8d0219fc4fd8bef09be204c23c8067025e07040c4835c89030fe4227447fa1be206421290e0884f19646eb441586c20de440f815285e710fc179426b8ca61b549ec8fbb08d209aa1a8c3f71a7d0c6e3ea87cf0bde408441342f3884a01b2152c10d003200f212ec1910ad20a8424b819d1ef9083621184010025082615e830d26020a0c7e58ddf0419))))) (q (q (q (ReplayFast.packedGroup 6 0x195439f803f00861b5499b8def0892111487086f1059a27ec11e4001808600040bc824502be02d4014808701761d6c02980eb047609bc6cc89ef1aa208bc645405383de089a014c001016a04a40af824502f2010c04380bb0eb6191c014826f1b3227bc4f68d51138e322c22a81cb038215041098fcb01d500a605a80870176191c094815f03220a1c23a86210662168c3fc8541047603ac01489510a0625244da89ef0bee17e44c689051b1e3cfc02940298ff2191c3ad8621056a089c485802903462232072c7f9078a07e46c788f28003010c00082fd091a021c0ed82c91f9613940678b8d0ac103560ed8aae80af1fe42fb84f10b1d000602b8043050e1f8c4e889c9133e30140008b0715fa021c57f8f4d138e322c22a80d515be49542f5857281ab1f8c4e48c050662168c3fc90891052209c0a480e48003010c14387e313a2267c00080d516522d340438b55020a0b4c6478455034e07061fb84190ad9069e0e589cb0c8e2bcc3fe854112d23f2c998410581aa010c0438b5500022bcc5a68b2900ae0a1c23a85a70ffa15043af864715e628d43f189c9139618840d384eb12d22b7415d8105027a4c0414183e682c710642b74087810e31a43c182c2828311a450340d58002010c02b82870fc627246028e4d13a2267c06a8d99104e17ac6348cfd225d035614387e3139230147268d8f18ce18843ac875b010e491c06a811d052e076c55e40d595d62724602804d24a9021e32d80868003010c14387e313a2267c02b80d5169a058c5aa800105a6323c0e58455058a15c466f82fb1c52373a000cb55169a2ca451a85a306620a1c3f189d5112a274462189b71396241c4c784750c421ffc3ae875f04762b740d387cf1e7e014c0ed8ac5052e126c7d28141018a00020d3c75f0c8e150451a87e313aa22544e5862112d21f3415b810503b62b1414b849b05aa0502082c75d0a8227444db89cb12ce255c4c78879020a014c33985c1086e164408a856a82c703545a68043050e1f8c4e88c4300ae11a432d81dd04062b7456281a31712072c3528dd306d503562d18043050e1f8c4e48c0513a2267c02b84750ff242241e28d8f0abe24ec06a82c502c62d148ff8c0903c20ecc49141638fc6272c4c78cbf139230143fc8d8f21120f14299894b0abe23944e8899f136e11d431081c1104e20a41d9930102c615040d386470472322a0d3c5410bd623940d387e282c71f8c4e5898f197e157c49d88e513a2267c4438b21159a0b8c4e38121114235940b141c18fc6272c4c78cbf2112272460287f91b1e0f142af856912860cc44e889b712ce255c23a86210eb63e7c2a082c1038201542e085910b1e045425384370ad50b062a087e311ca17ac11d81a795aa069c0898abc84774c041ed83d9047508e6029823912d103562d187f900860a1c3f189c9180a196c16280870eb240fc1b2408788d234b47978dcf05862e0a02bcb0100ae0c04182808715ad015e5a38b0116b6010c14387e300ae27247268555180a317c5768e4d0c421f8c4e48c051dc220a42f5875901aa2d3c16083c500710b0632387e313923014414876713aa22544e5898f164628a43ff887b0ad215044b6821309d625a456b82b1057619cc21b90c90cde091c0cb87330972300454d40d588d203545c140578086168c3fc82870fc6015c4e485f7180a327494e93d9169d0a1e048824b8406001202bc0571646168c2a087f9168e010c23a87e3180e272c4e889c90bd617e44c7899f180a20a41d983bb26020b142af8ad711ca24ec1258b4f0c8e323c5438969114236c40b1424b88d22e0c1b280d59a5a373a02bcb47164628a4021875900ae1f8c4e589d11392263c6218c050b4a03545a781db157e41241868ad70493068c43340d580861d6402b8b470d12077406a80d715ae2afc0d18f5880af1a9c666809080a714cc108805700a508e60b180550b2908a65c6821b00d626fa0e9c1ef03a501662488058842315a429984970c2e10f46de41d3812606b20e0c7f90ec61d8428485331192014c21e85bd097e0c842b541b18322263c48384771a921a8c86982a0834f0bfc0d189cb13a211dc62181d31711058e0bf81d082432da44e58907131e14cc09088f31a7a164c8064147956a0d4c5c440f987ee2e0a06ac4690d420b0c11c4087869e2afa02dc9c90eb241e2029c94b028d010e02d804300a6494c0ed80bc80a7016c021873f06ee195439f8f0d0cfe02f40d893b0807f0afc1c98ca1007e08f2021c05b0086057c1228179010e494c36b81ad052e07ec72686550e7e03548e580530e2e1d6413783b906c20e8c85a82c705fa3f841f540d58e7e3c3480f8f3103824eaa043c1dd01aa472c04383b301cf0b142cd40d58caa1cfc38e8483205a37a49c8834b1f61021e2cf86550e7e3c3428f898713f64e0c04385e1183e1172043c73f0caa3c3428f89fb270603ac0bc81ad05fe0a5c0cb8fb1082a0e5463b81c1056238a42cd405b808604a40af8245025a05e413a8249016a03541d983bd07720eec13782c521f237a41ba824b0ff203ac04380bb0eb6039c390805b0cee0bec2b08dce81cf191c6e388bf08b2115c15a82b70541035602180b50252092413a815f048a04b40bc819101f202ec3ad822901d6069c20383f70832110c0738f2d04de058c06a41a78c8e1d6c3fc85411052) (q (ReplayFast.packedGroup 6 0x109426b402f8c8e1fec1dc8d9905660d8c4f789ed13e225444c889091aa224544db85430a8a3164645833b1dc609a412e402380520004011873f0311008e32d8029000205cc03a80230ff21fec021826f0f064dac083812707f2027421589d68047024c01189ed12ce27bc48488ef0052050407580b50252057c00081a902f2051c2db85410aee163c09684a103a6080c00281ad052e068c51d81fd04de4f640e5802e828f008c4f789090052050405a800102e6042c075820504dd024e0008029035201d42f7814102e6042c0a340238052196c0828179000205cc03a8093105e20b41d9826f058a209c3fc80430f061e0400981070f620d641af83f921c21c4c21280228127196c0828029000206a40b980750bd617bc0b588290ff6010c1378093087105ae0008029035201d42f7817902e60ee4085826e828f06040fd4141805204a400081a90aee04b40ee820304110416014815f000201d43ac875b000200a405d8129035215dc01f812c80871fe43fd810504dd00fe2348d2d27b100a6000817300ea00fc39f8caf17ca3f3c40b827f02761a9c0a0875900862bec564854b00522b7c1d392810093095c1c24043800205cc01f81410eb23f3c3538caf04fe1f8c4e48c050e7e2f9432a804300ea01242a58d9900520ce20a0c73f102e2f9409d86550e321c5c1268ba900d901267948d9915ce43845d48d35205a373a01fc00119e2010c048800100ea00fc13f80490282051c2bc827f0a961f8c4e48c0513a2267c58f8b211ef245ac4e383f7039611541628e13105e0ecc17d4147a1ae01220a0c00100ea010c01f827f009215e47cf410b813a024e21f842521c23952024c0910fc6272c4c78cbf139230144e8899f163a2cf44598b3b1e522ce45688d8f0f9a191c8b58c091c12209c62c83bd0f42084407280c7093500fe0218091000205cc03a830f023a00fc2f785791f3e2c7c590854b05fa0af4024403f800205cc187804300ea3ca401f89c9180a05f2021c00102e6010c7e786d50459010e0218093021504164fe821b087e0272049c0430002024c08289ef18ce08b42bc8b1f16d229ec17e880f1569041602185790209047680d843f084a300472a41058126010c32d800100ea2c7c1aa81051ef2077413f8b690a9627441fb89b7023a1c846e48127841a15ba08eca77023a0f5a082cb1f0126196c0008105045a29ec08eca27156904163ac89d1188608b432d8469144e05046968ab50396373c1828d41028d024e86b8043800205cc03a80430e7e32bc5f28fcf102e2b4436b80b315ce4e848704043800201d44598093139230140218829104e0ecc2c085eb0ade373c2a783b481272ce457d822d14f6024c55c40438eb2000459e8b3915f608b435e865b028242640e581e51572373c182829714f6274462181fd03463504568403f95f62cec0d3803b80822ae2014d0df08fe10fc61d4001800200a40bc8245025204147f880b501d608bc05d803f04de39342d385410076089a014c0011fe204140148b4d160e2ca456e82c9007e2d5457985a703b615043fe803b158900a600081051fe200a411c803f00862bf457f8adf1592123432386ab0566076c55881a30b4e15040b58d4e8087000411c81051fe2010c0ed813480870004014857b047200fc0218e4d020a3fc439c885f0f1e272c4e889c913aa319c4838915133e301444a83c5015a35f40fc856911ee047424682ff0772049a17fc90717da263c7268ae91dfe1aac32380d506c20b340d182d3a1a61fba08ece4d0c422b1c5658f350772075c29b87591fee0472093c2b306c6049c68d40ada48e2bac56a879f1052099c7364029820a3fc457b8acd091a2c7c0148b21110e1aac3f189cb139227544838915180a225480e8e4d15c60ee415983631a36084c77091c3200202b2014c105163e3fc45668af700524d4c9838ae2820b1ce442f8104815b0cec16e819d015a163408a8bfc859b241c3f88968859315ec0588b18834f0c142524105902e101c7f8873910be407432a8be5102e069c6f381051bd108e6000822f8e721db432d8719034f217c65b858b1dfd046e84a8ad2820b095c9c1871d1cba1172021c85f080e32da01fd01d000100a632d876d0e72217c6e492c51bd22084870853526aa1b74313400d820e107c22140018086000401481bb0e7e1954006803f020a07ea01fc73f0caa003418b86ef045e00fa006c00d047100a6000804308ea00a408d81bb062e08e48f68eb7241215040d38a35160e2d545628af326622b7486286b1052e0d8c3fe81991e8a272c4e880c7018a193c3268907122a26dc1f2867302f621e424841a79d6e188472682c90d621d6c3288c09211227444e489b7180a3cd403b8adf155e0eec1ea829712ca252c0d342c995d601dc56a423982b606ee60f911b0471056e10784e50ea6112480f411b8052000402186ef001a1cfc32a8317007f37bc0ad81bb246211842328de708b900a600080430e7e1954014803f020b04148fc811b214234d4030878c823708bc2cf873f05923ec470d8de91b9e046a164c65521c20e5c224904300321ec2160c2c521820f6424442398daa11a469593908377207c0dd8680801b1bbc8bd81bd24d604dc72f8c3b001908be32a873f0dde37e437841a789221482082c6550e7e27f438c8de909664acc7d840298002) (ReplayFast.packedGroup 6 0x25c46d889e823704240f5827111090426000864714622b0c50782d281f3416c011800115aa046c8ad8add15a6281456d85a703b601c456481d7006300242df87e31116272c4e889c90e5e30ac4cf8c051c120f1402f885c8047008c09480eb016a02640008009025a054c0c88181035a36e42d386c71df616fc19f81788047000407c8acd163e2c9c011809916121b0c3f189cb000600c457140f9800203e4011857b0132042458b8b0f14222acc09ac0090d8a068c0e289cb131e30ac48387cd0c4a01747e28d49090a0ec441a41098eda1b740ec4023891a008c18140f98af62b2c04ccdd30db63d743bb81e280f30ffc03c4081883203e2018c76d0cb64d4c45892c51b9e07240f280e0804721ac154831102a20bda004c00900030004018802280e30c4c16840238002026404080990002042404c88d300e2008c8418f0f1ade4a0419c41158ade15c4189867d1ddd0346325866c80e300040388099827e02640008177037e06dc18482bd073a19547d882f3026a04ea04cc1150132008c000817701a2049a011c023028105460b483d1082104fe000813f0133050404c414f858e4f6204cc0990002051e03181fa828302640d48001023b04a4083851c8133026408ac13f0001034618482bd02290266000811d01a207d404c8ceb02ee083c0db803d088e0cba09dc001073a1cfc32a8fb1216a243426a8478826b00041c683c71c364ec2097c655086a100c241411d81a200040bb8ceb057a0e740118c4f171a436408e89dd025e06cc45184d50f5d04be4ee803d03861984035871d08f20ffa093c283075a3f2a08ac115208904760008023035e08b208ac65b13ba4e0c2a9937481a3008c00080d101da042e116810785f204162968eed09f10346011833900c60002057c3f7041a02ba066c5b5088502be2438443020e004a04ec3f707fe0f8c217409384062c3a02dcb230af6080c5894051850e09d2021c171053e1222011c03100030144000815d004604a402181a90aee414409686ed0e7e195402d402380a200040ae8ce90e7e1954011822d0082016e254846101a21194032818b030a228c786805789a61172011c0510046000439f877f00ae03344ba8f272395015e02886530046000439f877f089a3c32028c0010046010c028802d035204a42bb812d016a05e4003815f20a2024402b88ed0dda06b40f781a3052e07f40e584ae80af02ec0d481290aee04b40bc8191000e263c37682490359014602180010046001c13f8cf10082234c82883a10fc6272c4e8898f120e310c65f80510af22c7c1a98ab51646346c5c4814f0671012678088c312d1008e02481290002008c0d49301050615dc34390e719ba04b2024c001008607cc116404399d20002017c30b0aa1008e000884917ed000600080230e7200bc021805702f206a4122812901d617bc2bb812d01621bb405d80ed035a09bc0f782c500b6012405a405b8322068c02d89ef13da2644433405b8d5e068c3fc88eb0a820f1441581f9054e0f541d981b111320bec476804511e1015e021802f00461ce4000822d1e1e010405880ed06720b1402b80498caa1b9c097804880af1fe41168475008233c413f83a1026a272c4e889c9131e310c6028cbf078a01442f78c230af2152c83483b3159a2c7c55a8b210eca157c17d889d039601148b64051931e2c745688b391572092459d40499f6249dc32a87391a6a0e5c8708dcf220e3a9481687ad0961010e01780230e72000402181a9048a04a42f787f90aee0c347e59301025a072c1d980b10dda02ec27280cf035a056c415818b016a27bc0f487190d5e354468f404380023c3c0008cf10002010c18280411f59010e15e8023000208b4020830d26023f2c0589049205e033c4a2815b0fbe0ce40c5930500b64cba017c023005e010c1fb8cb48087012432a8739223614ec1ff87730e3a48c46a68def0f5a2f92017c0230002015c0bc81a9025202d401780eb009a010c0f7809d0359010e024826f06c60acc12283b90ff6010c05d82db0c8e0b344f6404380920144137402f8046024c01780428127008c0578049057a1ce460089bf087e01b47f9830d019e0b9c0dc83ff2461015e02b85790125010e1fd84250e72010c17589f902a24c02057c7390eda196c6a08717085a10ac0214093804601240008ae700820fdc076802f0add010e4df806900861f641144057804601240008ae300a201041fb80ed1d2e1392028c7390eda196c9a9871701da0fec6a0842b137d012639c8427009210941fd853d205a0fe2024ca4f058a4384783835906ba0fe41ed822b002601b4201843f09a100a61fb8029005f0a0c10640299f96072c7b88574804700040b98029035204a4011873f0caa32bc5f28817005e43845d484df0aee40b482186ed025900be000817300461cfc40b8be5027632bc01481fb00920e9a011c029004602ec082812902be00040d4819100ea02d4048802f01261fe42db8541104e140c4f789ed13e20c6c057899112b235440f68967136e322c4e3856b0b1e3b8c028817f00ae045420e8a38812700a40948001035205cc08e809303f60276376851c812700040b9810a805f008c0488029016a02ec082812902be00040d4817902e601d42f585ef0be617d408e83f701d600bc1378043012610fc2714093a1c200040b98e548087))) (q (q (ReplayFast.packedGroup 6 0x12c66a8d78809700c458f8acd00362c8c1aa804b01270604181404b800200245938acd1aea2bdc3918a150c420fbc5b489cb13a227244c78c2b12ce000c6218c050c4a201c57183811c0e125455a835316523f1469782650baa125c24287d10fa6192437090890ad2343c10c84a7015217e42cb40318002002400d8031009628845a58ad3168e2bf48c0848d012602445a28c2f0fc617442df85d3139627444e48c6702ba214c61589b7133e301412091ff1afa0a5405284971c1231d451188e30183193c4b281d081272d1c06080050d92024a060c00100122d2c61787e30b7e272c0018ae907ee22c2025c01b006218840608091019a0574003848d0fc6272c615804b0b7e213c1f78b008097002400087e3139205742a08b5916a62c143238f4512922bc4158860907ba012c88640cd801200040488757091a1f8c4e589d11392319c4c7899f180a32fc06680e51aea368458340e5801230ac3128b0116b62d3c7ed86471c12116a066c001001202443ab848d0fc6272c4c78cbf139230144e8899f0f9a43fc5ac8b6116a60334263916b1052191c6be8e09077a1e8409080e503d60422060c01b0062030409a8137000a080c13a41378012000424687e30af6272c61581371aea0fbc57a92cd010104de580836d109e020209ac001010e37b2060c031096a000456d801b15ae0fbc2df905e80fb22c41fc8e1b0466154c714403199aa01f450d80c10062006c091813480fb0004004801b0182024401883e90c4211d409b87e3026a272c4e889c914422d2c5a38b4d168a30ac4db8c050006017474d8f7b23fe302424b8827029224841e18059801201f47d58058826f00c40838302826b000404883e90fc6272c066800300c6420207cc00905350336000800901221f8c4e5898f197e272460289d1133e241c87f8b5916c22d4c41492fd104e3164066814909ee08447a088608183021c50d80310182004418140c18012006c04382750fc6272c615813f06da15ec3918b1902e2096205cc2fd101e0c0a018cadd20b6000400d8adb00c6041c5ce8ac680370004018801b017200840bc40b9803600c40d481290172147201dc311007502e6016803101d6006c12283b700c602cc1374031803600c4116408b80c62b9a01dc1df05ee0f449ce4031803600c413f808b00762b32045c01b006209fc78e803b876e0c0a018c01b00622b3458f80f9000200245938b1d142a02c459086ab0fc6272c4e889c91856000c4cf8c050c4a0fc419c8da710ba391c04540318036358400d8f1d006200042bc8a1d168204d401d403180363c740008579143a2d0409a83b71571007e50e81351571006e01880eb00360bf400f8053004721ac0b88efb22c212246dc401f803600c4075801f03de20340d6401f80360bf4168401b805a00040048031016a008c05d812901d6054c0c8801f025a094c356801b02f2076c2d381ad0b7e0cfa00dc009025202ec32380eb10d6054406081ad0dbe0d847df80bf1c6204dc16e801b1a96241405c89490a8210642f480fc82a30acc035c06304dd007e0118031016a02ec323812902b601ac0a88001001203ac0a98179043a007c16e821f120a155c4a4401f801215942ad801e82a300c401180bb016a1abc0a881ac80d70004004815b0a6e00c41228023016a02ec323812901d6054c03584310ab2159c2b189691292266c4ed89051dce0b7c0bc81a3035a19ec128843a80d70004004815b0a6e008c01880b50176191c09480eb02a603040d686f5008e22140a8849f08aa08741d5842108260b3467c8451133601ac270868f22161d640c9823707f214f20a8c1511fe90306004864703463e74060898d0ab625220adc031004602ec05a815b0d5e06b407582b3058209ba0adc0eb056e0ad423a8129032218840ad84370b12257c2c1415b800203ac3ea80bb0c8e04a40a9815b02d619ac4ca8893027615aa0b5c00101d604a405d864702b61f540a9872102d608740b98cc30cdd05ce0d1822682d70a047fa85b5035a15ac0d1895a82b7002400081530aca0b5c16a90191fc505461548329038d050600483810ba6031c10f413b8b7e169a066c0090ece315a018c02300622c7c44380f916422b34066848d02470c0c08dceed091103360008009164e1aac50a87e3139627444e48c2b0006267c602862515c63824066885d00c616a457b40cd8012044472483811cae10641fb8c2f084e033207cc02d165101c60048381185e048c0cc4031805a00c40388a1a812f040472b842680e300c401180f90276025c3f189cb185600045a5807115fa010e42785a68063008c07c811b25e604fc17280310fc61234181886b008500c64e580030af60cb458c92f3131e32fc32382c100c6169c181803115e904fe0008dec8237008c08d813b901a0e8208dc02301f2046c04b813b16aa191c0048a350fc6272c4c78c2b00061f342e3862500ba2bcc24286bb12d20adc1d882c116e219ba09dc009012e008c3f189cb13a22724633898f18561f344cf8c05197e189402e81350276191c7ed8d231c1213a4242845b11ce1aec0e889691bba1154442933300c62ac209dc80d1579046e0008b6116a6002432386ab012e1f8c4e589d11392263c3e6899f180a046c4b485410b4d046e00480010c8e3824159811b15e2018c2d48b04812f12341818519110a) (ReplayFast.packedGroup 6 0xfb414581590c761cdc4fc8088836324bc4958c67036230143f1868b1b3101b60358163003605bc15182b32472000c4e589ed0fc601b42f58ee103262bfc57b868b056101b637385370c7605b43a68b7725ea441c03642a381a22bac57192390b7e090c35c880d155d05be29b886b1ece18e40b782c30e9a0a8c24c42d58bd636220d9c153000627b4496836f056605e40a083b91b3204641f681b30ece1f9209dc13b1b39058e1fb816300d5088e56f8aeb034e2aba0c4c13f02ed0336872806d04460e4200fc737003d01ae066801b00d61cdc0c441e9985607a40ff85c905a50336066801b00d6069614c89fb1dc903360358097840608b2035c2d501da025c03582d8812f0b6c16a80ed003619943c782df019a2cec568815b15ce2bec55c83790d72090c2df8096819b1e3c00d866505aa0b6c2bc82de812f025c1fb8a4f019a069216fcacd02ee285458e8b2115ee2ad41bc81a70d72272c4ea8243185622542e785cd0c520764551823e85b70b54076808b05aa03b42bc806315c50b5616a82d705b300840bc42d7825206a42bb83b702590b561658040834b0b1452780af002606941ed835885a705dc0018ae2859b15e40bb42cb876e08b20ffcac915a205f4563923903fe07a2164c7b30c750b1e1e38d5c844b17e416d404998961be4952937f044900260048048815b002405642b980120ae2000c001098d07de00481f6858300042a442b780123922158c00908250abe000847c854f0004176429f80024202010c001004108d6000823485370024275428d801235ca144c009055d0a1e0048c08850300244aa427180123822134c0091b4d09960048d7c84bb000487f4133800204ca12cc0091b1d095e0048f0084ab00041464251801241da126c0010511092e0009384849300245114243801230ba11cc001259908de0048f7a844b0004112421f8012087a117c00123e508a600083ca844f00043ab421b8002471210cc0011af1085600090d4842300246fd420f801241b2104c00121450216004808480bb002402e42058002270a0fec001042907d6000924c83df002460341ed801225ba0f4c00924b1078e000920a83bf00048d241dd8002471a0ecc00922fd074e0048f4480bf002402f41d1801235ea0e4c009132d071e00486cc838b002450541c380123a6a0dfc009066d06e60048b848367002462f41b1801225420d5c00912d106960008e828347000468341a1801231d20cec0011461064e0048826831f00244144155800205520a9c00102a505fe0008b0482fb000456d414b8002052a0bbc001164d05ce0008b5882d700045a9415b80022d020a8c00116c105260008b16826f00241a1413580022d2a090c00910090426004880681cb000456140d180022bc2066c20d080603f205cc0090e5e201c121866c813f002435587e3139230144e8899f1396027c1b98e0a813f00246158c1d0d56191c7048fdb10ba1a0c6b4401f90d627e43df87c10a5e007a04ac0090fc6272460283d5090a0df4705407d8012027a025c0090e52170c6b9403189ea29fa015c6dd06460a4200fc2a30025006e000801b003e03ac0af802b042a00040048153025205742df80b501761c8c40289e11322225c0d682cb022500ae00f8129006206a42bb812d00560bf40a7402b8002002400f812902a602d400d815f006206a42bb812d01d600ac0bc93cb040606b2015c01f003600c409481a90aee04b412580090002007c0a980b501d6006c0af8723006204a40d485c9100a27840668577025a00ac02581ab0359012e484899103460344084403180960bf400d8031000a203c13a40318096007c03e803110ae063a018c03100fb007c075805183de0682018c01f003600c400882fd03f602541628bc303ca0fe2018c001003e02d407581290036057c122803113c225644c881530e4615042df8051035604b41298f4f05b215aa028c2fd191207ea018c0010061012e828801b00a2000400f8245016a054c00d815f0e4604a40758191009624b44d989ed00fa05e410e83f5237627840ce81a51322256407280091b1e046405c40e58d8203942e980c7028215ac15b84370ce5039626280e48233002460540e5892e0f8421e80c50ad501f6000801f016a03ac094801b02be03944f081530e46046403e8fe504a9046600080090a8200ac0a980eb0e460334484899110fe0462015c00102a61c8c0758381018e2f3c12a802b0359046600081530e4603ac08481ad0056046412a4109834633446a483b081cb0004122803182a61c8c84e8030819b0dfc0d288dc817300242b4850918ea3dd203ec00102a600ac03e81ad06c22f3a018c0010012054c39192270062201a025c0010012007c12280b502a6006c0af8723025203ac6158003100e4274018c0b904dd007e0048001003600c400f804b163a2b3458f8b271646221c6ba872315ee34bc2be8ab5020e2c22025c03100963582049c0090a820122025c01b003e00c478e804b012609fc085830281270004066815d2679007e00f8acd01260004004801f164e2c7c566801b16461c8c0188b1d07de2da42dc89cb1856000c403833901730d8403e401f806235840188f1d003e02e411640cd8b7e0fbc85f401f809600c478e822d0af2080c00f404b80020ebc018c0010012006c0188acd163e2c9c5918d7515ee)) (q (ReplayFast.packedGroup 6 0x33540ee40b38026022c7068188802702cc04581030012089c00982fd03b63bec6dc8cdf1f020f3c7778f1b0fba122c2b840b38026048c04540ad858a02b425b8405049e04ba02cc92100b1004e03180128133026400d40ad88320fdc2218101015e14a426c80cc81330fdc688407d838608dc02e84968027006c009809915aa022c0818add0caa00241938f5703de1f8c4e889b7140a2b1c0418287077e0f0431083f70f42139c1a2872124da0ffc92b40138132022c05680cb139627444e48c2b120e000c4db8c43133e30140e18bed15d62abc00982b70d62012c24b89210c420fa405980598d621d6c14381ef0bf20f0c03e81cf00b202dc23d86948027006c004841907ee004a065ca4b16da2af2009c15d0caa1f7c009911a815b026404580ad15d6000c4e587e31c1a4bba059ccd515e502b65b689cb000607ac06a401387fe113c07e84b7081e3d2c8fc89fe801b003426c80128133002456b80ad00c60262056c08b001205c4712836c811b387c32a84630a2d011e1ff80468117023c08580090116128c031808d15ce0d1c0658ab8811b042c0458009094605742dc830300360f4c18983a905ea446c2be9395011902665a78aed157e1ae4065408b821603b404583030b39022e08580ed0116018c0048075021603b41f4924f24562abc35a875b050e07bc1d985ed0bea3e2c12f8860811f0b340ad408da5ee133c5704089850e05ca01dcae91aaa2b9a00bc3d302ba0ca40838063229232c474a913f21ce443c210816502ae006c0518e31021e229c06d8069040e096a004c009002e00ec04480090076005c9a98eb681131db40b0403b8036005c01d81a4802f00b40048017011203ac029800905fa008a044c00905fa005c0eb802385a2008a00bc01b011202ec12280eb0012005c16c806f8352054c1f4806304de02cc7d1800303d60efc1e089ed060e09a4299890e802f0bf416c824500c601bc1378017016501be031806f04dd0226698800904fe0b2c1814017839a373c15486e9041a15d40448f810a1a11ac27f911b0f861d3407f801681130edc0e68dcf041a15d405182a90dd23a54768846b089e004c652893704b501ce6158f510c5e03e2004c02d001100966159007004901ae2dc8b1c808f1184730402585a62b32004c01b001201ac023802480db0f6c17a40478c16023436886530132059c28985732202013c6dc818501ba427c6a58139059218f2012c01b0da213cc329877700264adc6808fbb1d1e405c965801b0da2194c012874b08963bda012c01b0da21f0c19289408013058c035801b0012195439b86750586009401a867513f2004c38b80611251009632a87370dce23448838d35088a373c030845d2059007e00f8088801301ac310802501d6091405d826f00da00240b1806b003e05a4435860b211e3f5c31e85350552037c15740258012058c0358073004a2d540a88add15e64cc458392390006272c3f181a70d6e2b1458c8b290b7e059c0238d67043d0096012817d032e01cc0bf83630566078c0b5819d0012058c03581770a8206c430583eb07da05bc35c811301c900960cb807302c601ac00d86650f1e48e40128a0515aa2b241dc808f15961adc3f18d9d1396275404285c31856225445786fa811f0ee400d85370dce2b342df900724b6279c3ac88950e6e2eec1f54025832e01cc004813d02c601ac0128035811e182c2148cf6804b48e4310878f08ea009400189ed125a02b457f4025800627b41598cc503f214944b1857f0b7e401c10f89e113ca009401a419780e6058c03582a3065901ce004806b00e62b3400f905a80e700240358073032e05dc00f813e832f0a2c00fc16910d6007a039c16910d60cb400fc53717c500260358621001203ac12280bb04de007c036c1b30251007e00d806b01d601b47eb86e9003d01b605d82450c421b9c094801f03650026036800900e605f20accf2501c901ce0b581490d6e1f8c4e5857b05a5002603689bd00da00242da806b00e648e4121828b15d61adc57040738b6a0cb4159836f1fca087a036c01b001216d4036815115ba065c579406d80d6006c373800902c601b40ce817d02d603440bb82b30a8202240bf81e306c606c41f683eb02b205bc35c80e5008e14c4157813900e505be2a082b30fc606644e589c9018a084c12b8c050c9e19cc0e3406d80d600242da816300da2b540b7923904861ae44068aac80db006c03681978f2e065c14e4035800627b4662855f12c223141b782b3006a15fc45582b10c9e07da036c01b01120a8a004c06d02c6006c332878f050200245028add02fa2b545638acb15921adc1dc87e31b3a272c4ea80850b8608a66158895115e223a004c06d00122d540a88af31632000c35b829280130a04036816305aa06740b5817f01a2078c0a482b30d6e1f8c4e589c9122a3014114817b03f23314770858d01e600242af42d580da01ac196828b8c32000c4e587e30d6e1ae4240428180da26f4036818900d601b400d832d0006272c3f186a7003d05be00d80898dce007a036c06b003614dc0b1816f00da2b740be8ac7159a2b2491c85bf077241c416a828080db006c035816f02c601b45aa815115e62ca458385bf1b3a1ae44068ac480db006c035816f02c60a8c044865500d9022615986e70a6e05ac0bf81e302ee0d8c2a081b11cda) (ReplayFast.packedGroup 6 0x245ad8d350002002402d924e80070fdc000800b06f2004c246801b0ca61f8c12189cb000634d42d381f48017004c00080091602002c36586c91562080c57a400b802612343f189cb18562bdc0018adf139230144b380010036194c0058239200e150409083610e4200046e482c500264144583823d1f1e08cc2898afa8017004c24687e31396000c04c8ade8003002c05d800902be000400d80430c12009400b82fd0e81009630481130631005e00080430c12004c0058153042e05e40ae8129109e27846a880bb002e09bc162910d0eb2014a00bc0430c420024009800b02a6000410b817902ba04a442789e7112a276c48989e1121216fc05d815f043a06441598f4101aa05ec15880c50c9e07dc0ed88d5008e06b2005c001004a002400b82170026006c2318dd102961824005836106c60344095856e801700040098009004a05cc0b586b1002e085c8628dd1029618244e8899f0036002c06883dd058a443404680528017004c0048001004a05cc0b586b1002e085c862815d02ee15046e8814b13a226dc4e58915120e0674246801b0cca0acc0e98d1b02f6095c16e80c503b605640054047852e2302012c001042e005c1bc8013091a057402680251642213c2df89e10486319c9778047019500960268001042e005c1bc8013091a057435890c50096090c4e589d113aa16e42df8c2b004a267c44a8b1d142a070c0dc83dd058a182400c884300a74f0c89c81cb0d2a1154254404d8002085c00b8379002612340ae8009169e2c8c42785bf13c2090c63392f70ca2011e37686090225010e00080090026052c6e8401780020024009821702fe12345808aff16da272c0018adf185605746e8814b15ee08e43049007024245dc1b0872102560a42000c00101d6004c0218053002d010e0008245001202ec0fe801301d6005c3108129036609bc16281290012057c3ad8153002608740bc802713c2276c4f38959121235446028895031e04641d9804321820c62021c0090026057c3ad817904b2054c10e80eb03220a542d385bf0a8207e42b4855f0086125c79f80c70fa6079c20b856a8087157c49d8729015a071407b81e0804f04a40a9801302f203ac131884f0b6a10641fb80dd004d000600b8009002600040a8832b15ba2d545ad8b0700361ac486283791396090c61580030b6a06e45798721058a195459485bf09b6142c1ff80278caa106407680af0986425c0da8ea680333edc139811f092d00060048013003205ac12e800100260a9c0048173050e078c162817f02fa43144e8899f0bd60ecc35882fb1f1215ca00cc0170026075c00c8009002628141938ad515922b5c7ab8acd0fc60a5414383bb139627444e48c2b136e267c602823700be029425d81a104e2092447280c08033005c0098027008e032c4e589d1139227546338c2b136e301444a81c30032289457f8b21157a09041bc8119046e01f414b86cb014a14240d087a28033272c61581c313aa22544e48c0513a2267c4db89070c421d6c3588287009a0de413181b9050a133400c80a500be06841388965008501360048013139630ac0e189c9180a27444cf8c43136e01dc3108a0d15622bdc02e807d00b2169a023c1db002d010e03d88ce804f005c0048b4f004e076c32840278012004c5808b23002e272c615804280330de408c82590eb61ac404a80190baa0a5c1a44019812a175403887d3056a0b8c13888f2802f002403a801702be02ec3ad81a902a6004c10e81290b9209342f585ef0071005e00b8075011e004c13f800900320c9c5688f57008d00660048fad0682004c13f80090fc6272c4e88c67185626dc0ec802703861ca400c8a1d15f63ca458e896503de13b422d40198fc6272c6158019008f152c02681ee8033004c00480191e99009e0098009167a2c047fd8b22802f004c13f800900ea1bb497b87e3139627246158c05002e0b1486083b3031e09747948f4d1eae00667fd8f9e802f004c0048017041205aa00bc01304fe30ac0ff800303d22b9a009c01319aa0062009c01320a20332009c01b004e011c0ae82fd002604a42a0801712ee02da023c013017600240fe8013035204a4122802701d601bc28e80130352054c09485c90012057c122875b004e0bf407583f700c609bc0fd836f020a09345b585eb0766446402382ac804f006401384950032004c09480270efe006c06d81a8816f05740098153035216e41e9801722923bbc7c5827d031a45dc3c380650bd602dc38f40d98712394a013c01919aa018c01340b789421c841ef40278032057400981290a82054c0d485b9001202ec0af80eb032209bc10582b300060dbc3cb80d524fe27844ed814113660314326864f122607dc33988f9002e06b418c819f004e07b406c80f110f102b6394851b042100660668019016e006a00cc0090026037c0fe80cd015a004c00481fd0caa0f1c69a8dcf1c3a386c3d891f907160062056c0ed015a148c24140ed87ee106425b852909dd037e0098009019a046c0fd40dd87fe113a06dcfbb0a3903360048013019a051a06ac2b306de087a066c013023a06a204bc3c10449004e009801b012e02de0ba81bb1fad02ce71181210b7e2c7204bc22d012e004c8a9801a812f025c076801b0026018c0dd8f20812f025c009408ba112012c440401380c6002400980b30116)))) (q (q (ReplayFast.packedGroup 6 0x32c13092f6804f0004005804d003e001c332802700a60ee41438a2900524bdc35c8261157d014e5048aed0d620a1c025829507760252013cadf141a2c040418b6c8017013400f800700162d545798b07165216fc6ce86a70d72009c562400b8002013400f800700162bac57f8b210b7e3674353826b004f00040de86fd22f5002e000878f009a007c00386650caa1cdc659805300b2002c3f186a7024e1a02005c3b906d2272c4ea800b18562254803888f172628540134059809a007c5048ae304462abc2df85411396272463386b904860a344ab8c0506f60df40fc83c504ca025429284c10996233424980f480a72b7c5068af7156208e42a086b904860a343f1837106e6272c4e48c67047e301426081f9012e331407983350126157a028ccb3000100a61dc8028803f01440b58151009a007c12e81730d62152c02a815a803f01440038177011e15ec00f814880a3014402a807480a301540288b6500020144353800705c209aa028c7e313923014026805100a6015600090fd02363f5a029c0530766308400040539d16308c7944051809a1f8c003801b139630ac00080b30e420b840008309057a4c047b581270ee20e64173404d808a001a023c00106120af4033839b026249ac9d1404580020fdc93440439b3e0002014c2870fc636744e589d5001630ac44a888f004f091c266823e80170ee40424007801604d40b586ab0c8e05dc0a880d1033a001c3f189cb13a227244c7899f180a3314138802702fe078c01490c9086e169c2a08097053605140d54029800604d40b586ab0fc6272460282870c8e27444cf8271198a275444a89cb12ae263c0bb819d048e169c2a0809707aa0a6c0d58569117a268c15d86730e6610dc02a84c90191009e000813502d61aac3f189c9180a054400d825d22d6063c0e583b31ffd002e00080070016009c5a28b4d15fa2ba4510920d163e00a41a783a080530a1c3f18d9d1396275404285d10451009e0058007004e2d545948af3160e1aac09d40278016001c0138a2515d62bfc9238b21005202441d0880d25e500a61b487e31b3a272c4e489d5010a17446158c05112a30747708d99023221bc1f54027800e1aac3f189cb131e32fc014800b0c8e1aac3f189d1133e27246028d231396263c61580b9197e3f6c0038adf012a169a005c001000e1884021800b168a2d345748a210fc627444e4899f180a331400d8b4723fe020c143819307660f047ff87a103960922005c0070086002c575802716a9010e000830900460242013ca250fc6006c5a78083004e186200dc0010612008a005c0010612001c31086ab0fc6272c4c78cbf00362ca4579800b0e46008c5ad400b8c8e1aac3f189cb131e171c14685bf0015006e35587e31396263c65f8007003600a604f85a6804f00048e781c0803700041848023053d002e35587e31396263c3238c2b01722724146810921920dcc0928437090a157415c4007811e002c1d093051396263c6158cbf000e006c0128027000227444cf8339013e00a2003d0cd1e1e002c1d093051396263c65f89c913a2267c19c920518563074602898f1fb6191c0038073013e1d647948b1d00861c8472b90c90aba044421b82b90909010e0008309057a14ec45d86630e2e1c64201818b1f02060a005c00b0081009e57981331b3a2c1a012d18523a1006e59d8d531279002e0058091076e4bca005c00b1e1d005e10a85790431002e86683390fc6272c4c78cbf240a00043f189cb185630744e48c0513a2267c15e839f013e01cc1fb820d163a002c2b6401388061442005c10505e1001e00086ab0fc6272460282bd22d6063c0e583b30305000e16780018026000400180eb00a2000c003824520a20002004c3f90019001e00d88230012000c0af8153002605e40758007035a07ec14b800b125a3f9c1d980e70001002e1628013000605e407581531856098c09480270b9206a2003c00301d6054c00092eb22be011c3ac83b304de09ec0c740038002004c25a80030002002456b80070d922b2c36582031559001e004800315ae001c56e801315921f8c4e48c0504b2272c615817d140a2b3402f800b078a401c1bd808a80171f8c4e48c0513aa2254001800b155a0264001800715ba002456b8013159205f44528f3524722094778400b80361f8c4e48c050006001c56e800100264bac02387591e69000e001800902e6000400d8653002e002c8288150802f1b2c36480e5144e0522005c00302ee00240b9801302fe123400d80010d121f8c4e889c91886301412c800b008e039414b801721120f14299855f11322394774857b0089005e00980030002123400d87e31392301400582c506a1002e009817f00020024068821b115a3662001c00300160de4009848d003600040048043002e01343658025008e03ec8a98ac4804b010c009848d00160de40018017009a1b2c00090510049013600082430b7e414459440178086000c00d80010012208c00b86cb004a011c0dd80fa808f4bac3828deb22bd010e001800b06f2004c246800100122c8c2df82430d4e4f6c1b6401780160de4009848d0fc6090c4e589c913aa17146158907180a22540e1828502320964045400382ba000400d865307ee000c00b86cb1a6a009602180251589010e0c08000804b0024843401787ee0574000801b0ca6) (q (ReplayFast.packedGroup 6 0x14401a80208047006c0038001025206a428e87370caa1b9c88380250106446c03940018096008c0208049009e00e4014808f00fa02140008db90586038c2b98deb00ba05b411a404b809201040118035805200d2024c1db0083001c16c802380aa0104033806500de008c0008085019e1dc402e818b00c62e7a020c00705ad00f600381908067001c0a940258cae009200ec06b009e2f141ab8101219d005e32a80451a6a373c030801d0132015c81640158cb603b4020822b00b60e42006c65b0016013c00a8097001a093c25b805b07f9005601e83f904663c1c70d8433116a0ff2005c3c904620222003c007009e005c0248007002a002c01980168093050c03740338072012a00bc00b002a001c0278029007201bc17a808f00da0f7463f82c30ae611c402982188017002c03781e50065002e00b800b002a001c0148095209202f200bc00b011a08b2005c00b002a052c0038049002a005a000c127000100be01780008133407c00040978a7e000204ac26b0001024e9358000811f0a0c000408d84c20002045c8a9000102264888000810b1394000408381d2000203ed301000101ee92e800080f345ec0004077a5520002001c003070501d645c800080e71ebc000406f9f960002035d029000101a664b800080cf0c240004065857a000202ec2e70001013e15f800080830e3c000403d870e000201bc1b7000100a61868000802b005401b80291b720104000830d01563f2c141803c808300041868007057e139417a828300da0b0c2b980a3177a2f1a01ec1e51e92338a01cc23b000100de11680158052000400380390db6005401b403980020c348248006806f00dc1ed93008053076c020800b8002001c15f8387063e002c708881d261e0ba4034803d0052057418e8c25079a04344888165067a1022014c001000e0e1c15f800b261e103401c400b8002001c014840d000e002c014803900020c7c1c3815d184a0f3448889dd067a0bbc20480d302ca0a9201cc00b0052001c0aa8001063e0e1c1e3840b067a0b1a014ce07000d002e00580291b723bec11640298002001c005831f070e0afc1e390330032036470d8e570a8e019417d400b8002001c18f8387035e09b41164007801600a4003805d007215ec00f8fdf060a2aca014c00705fa002c014802b80020af40274029800e002c02e802b05fa00d4014403980722bda02ec001069e0104005c0550015016e3c0840313fd014e2bd824b1631013e17a82831f9625146ef81e51b9e30c4033404d91f6000201cc305156900d600082bd024e0a0c98091e505ce0b0c1f3814d217615bc2b980d303be00d424781a308dd00ae0bf830501c900a600080070a9a0a0c9808ddf007201ac003833919e241c418285ef1571009e20d8186804b1b9c70a40239ed60002005c001045a0af47e58f6b19ba0454283850f21f5001e00581890016001c0bb80870581003e23483f7084615d2005c003000e003c015800b004a001c013804f139630ac0268023200e1c540008007004a002c013804f139630ac02680230b7e04840158721069a03ec02989570a821374014404f8002194c3f186a701f62dbc0de804e809b002c003806f00020fdc8ac81c080570154037402981060cb2013c00b000e1b4402682991ede199a008c775013646d2005c027004a0044005805b04ea1f8c4e58c2b041e16fc011ca1500b9002e008802d00b600940118441065a002c0148b068017016c0088025004611043f189cb18560cb400589d5112a2724602878f000e1a240158b931fbd00ae04b85bf0472200c7bc83b91dc20fac27d826701ad008e003876d0dba14e46e7802b00dd00460128023000e004405380718002196c184935b222e3082008c011000d008e0008309004601be012822c80d716fc035405b80020094003865b07ee01bc000800707ee016c012865b24be057404e835b08a5016e0008007004a1db432d83f700b601be948807924bd016e000805b000d019e00093011f96079463f803d23bd018e85b800080b7196c29d925e804b001c0dd80248077000436a865303360fe40f281b72136399c0ca4027a0a2001a012c025004e016c0038203000a1f8c4e58c2b010e00ea012c0070cb6009c02d80070102289c00287e3139630ac107802505121c8c102405d96520174571405f80020c2415e84f52089016e000831f00b501760418b2280b7053c003404d8002194c95340278162001a00cc001057a00541004007800e01740c44007804e016c02e92f7000e05743f189cb185600642df8902809700041a780bd04d50066000804d000e1824013805d25ee1f8c4ea889513a226dc4e58c2b00320d3c55a401980b6017c003815d0d96012c0268af716422854571888f06d20a5c6ce8eab00320fcc2da921312c9017e02d8027000e05745a78b230d7216fc029405d803e001a02dc00719aa013202ccc4d0001014e5768d9d16010136003801f045900ee107803b0b722cf457d90611671009e0168006803f07cc000400b851a223c11c4007803e002c0b5815103c60224005801f01a2001c0a8817702fe05ac02880e5034e023c4e48c051b321d64231813f00020af4373853701d21f0c155827704f1002e00f804d0016009c5aa8af3160e2d6c3588029a6ae3672013c001001601340038027144a2bac5a780830fc6) (ReplayFast.packedGroup 4 0x6b404381a90bde0c5200fc0010022000c003803304de02d43918017000a06b40bc911f0eb200fa00cc0030102000c00083f700ce017c026822f0802121a00bc181000700640328cb50002000c00f8019005e373c05e807a8007000c00f80190caa005c6e78042802f000401b807b03e20382001c0110066001c12280bb000605e4094875b003209bc00b907a803f007c00380110032000c0bc80bb048a1d6c0948023011a06b491189b3185600cc84e80450031008e0038011025202ec122875b0032000c00bc033000e1c8402280170b7e095200cc001000e024405d80b50c8e07f40ae80190043001c0198011016a04a412985bf039100660008007003e07f2001c0690002001c00c800303fa008400080bd01290086003803300ce019403c809300ea04a405f8361086215042df8c93200d000e02a8001002200cc00380bb048a1d6c0fe83e9035200642f785b90c1e064c390872b0e5227bc4f686551aa2259c02c81ad063235dc7c38129002200f43ad8541037e045c00183330e5a0cd4326825080330004003804503f90046000800702bd00060038019004204b401180010022006a011c00709f9008605880008037001c014807d014200aa00cc00700020064096812900361412000c02d0042000439b80168043001c000802302f2))) (q (q (ReplayFast.packedGroup 3 0x440198017035a0a5c00280b5003a1014004875926d607441b0849c8013000c00e8405009e196c6fb8e1d04620022006c033000e004400b81ad001605e40948019048a02d439181a9154e278c4db8df30eb2000c00084690cb6003c797801f0061002e0018001003200340058097003f08bc05740198002001c01e80330022091405a8723002e00140d6826f025200640968253003e15042df909d004227844ed87d30c92192c18a828f1322256448985f70bf237f47a7856b0a6601fc15080a90186121447e80ad1d7e209409b401f8006196c1fb80428033001c122801f0032000c0038011007a00cc09480b5002e) (ReplayFast.packedGroup 2 0x11c0ea808a800b00148288002800b001c0008003001600240d48017000a029c038801a8017000c00c8015000e03bc002c007000a00240d48087000500260038011006600f412280b5002e06b42f78315025100160038019001605e40068005000e000c1ec8221004e119c3c0852b0025001600080070006)) (q (ReplayFast.packedGroup 1 0xc000801b00aa0006003826f035214040008033000e000c0aa81a9048a001401d81290bde00240bc900f13b63eec6028759105900260008003000a) (ReplayFast.packedGroup 0 0x30002013c002939103ca01da000c00320a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470952 : (runProg 6 (evenMask 217) (s2470952,get4 s2470952 0) p2470952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  intro h44 h58 h59 h64 h76 h91 h106 h107 h117 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u75 := (R u107 (R u91 (R u76 Z510 76) 91) 107)
  have u12 := (R u76 Z527 76)
  have u27 := (R u91 Z1322 91)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470952 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3168,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z975,Z3905,Z975,Z975⟩,Z1623,Z2410⟩,⟨⟨(R u71 Z301 71),Z3321,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1152 71),Z3989,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u44 Z1817 44),(R Z2589 u122 122)⟩,⟨⟨Z616,Z3546,Z616,Z616⟩,⟨Z1388,Z4098,Z1388,Z1388⟩,(R u71 Z1993 71),Z2698⟩,⟨⟨(R u1 Z808 1),Z3763,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1500,(R u44 (R (R Z2247 u12 12) u43 43) 44),(R u117 Z2844 117)⟩⟩,⟨⟨⟨Z35,(R Z3210 u122 122),Z35,Z35⟩,⟨(R (R Z1027 u5 5) u53 53),Z3925,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u65 Z1670 65),Z2435⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3372,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1196,Z4009,Z1196,Z1196⟩,Z1852,Z2643⟩,⟨⟨(R u6 Z650 6),Z3608,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1414,(R Z4117 u106 106),Z1414,Z1414⟩,Z2033,Z2753⟩,⟨⟨Z858,Z3792,Z858,Z858⟩,Z1523,Z2311,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z141,(R Z3262 u123 123),Z141,Z141⟩,⟨(R u6 Z1073 6),Z3947,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1716,(R Z2486 u108 108)⟩,⟨⟨Z427,Z3415,Z427,Z427⟩,⟨(R u121 Z1251 121),Z4045,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1915 6),Z2660⟩,⟨⟨(R u7 Z694 7),Z3661,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1453,Z4145,Z1453,Z1453⟩,(R u57 Z2070 57),(R u117 Z2785 117)⟩,⟨⟨Z892,Z3837,Z892,Z892⟩,Z1550,Z2336,Z2907⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3305,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1113 7),Z3967,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u107 Z1774 107),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R (R u76 (R Z577 u75 75) 76) u108 108),Z3495,(R (R u76 (R Z577 u75 75) 76) u108 108),(R (R u76 (R Z577 u75 75) 76) u108 108)⟩,⟨(R Z1294 u58 58),Z4078,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1950 70),Z2682⟩,⟨⟨(R Z760 u12 12),Z3727,(R Z760 u12 12),(R Z760 u12 12)⟩,⟨Z1481,Z4167,Z1481,Z1481⟩,Z2126,Z2814⟩,⟨⟨(R u91 Z935 91),Z3876,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1576,Z2369,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3181 u58 58) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z986,Z3911,Z986,Z986⟩,Z1634,(R u107 Z2414 107)⟩,⟨⟨(R u71 Z309 71),Z3327,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1158,(R Z3993 u106 106),Z1158,Z1158⟩,Z1828,Z2594⟩,⟨⟨Z625,Z3566,Z625,Z625⟩,⟨(R u91 Z1402 91),(R Z4102 u106 106),(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u71 Z2000 71),(R u117 Z2730 117)⟩,⟨⟨(R u65 Z826 65),Z3773,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1509,Z2280,Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3233 u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u117 Z1037 117),Z3931,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u65 Z1681 65),(R u44 Z2448 44)⟩,⟨⟨(R u1 Z373 1),Z3378,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1207,Z4013,Z1207,Z1207⟩,Z1879,Z2648⟩,⟨⟨(R u70 Z661 70),Z3613,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u76 Z1418 76),(R Z4122 u106 106),(R u76 Z1418 76),(R u76 Z1418 76)⟩,Z2040,Z2767⟩,⟨⟨Z868,Z3817,Z868,Z868⟩,Z1529,(R Z2323 u125 125),Z2888⟩⟩,⟨⟨⟨Z190,Z3293,Z190,Z190⟩,⟨(R u70 Z1086 70),Z3953,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,(R u57 Z2496 57)⟩,⟨⟨(R Z442 u12 12),Z3443,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4050,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u6 Z1923 6),Z2664⟩,⟨⟨(R u7 Z706 7),Z3672,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1457,Z4150,Z1457,Z1457⟩,(R u57 Z2083 57),Z2790⟩,⟨⟨Z897,Z3858,Z897,Z897⟩,Z1562,Z2341,Z2911⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3309,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1122 7),Z3973,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u107 Z1780 107),Z2548⟩,⟨⟨Z583,Z3506,Z583,Z583⟩,⟨(R Z1318 u122 122),Z4083,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1962 7),Z2686⟩,⟨⟨Z775,Z3735,Z775,Z775⟩,Z1485,Z2135,(R Z2829 u53 53)⟩,⟨⟨Z947,Z3880,Z947,Z947⟩,Z1587,(R Z2381 u106 106),(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3199,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z993,Z3915,Z993,Z993⟩,Z1638,(R u107 Z2419 107)⟩,⟨⟨(R u71 Z313 71),Z3335,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1172,Z3999,Z1172,Z1172⟩,Z1835,(R Z2616 u59 59)⟩,⟨⟨Z633,Z3585,Z633,Z633⟩,⟨(R u91 Z1406 91),Z4107,(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z2005,(R u117 Z2739 117)⟩,⟨⟨(R u65 Z835 65),Z3778,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1513,Z2299,Z2860⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3237 u59 59),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u117 Z1045 117),Z3935,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1693,Z2469⟩,⟨⟨(R u1 Z386 1),Z3385,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1216,Z4035,Z1216,Z1216⟩,(R u117 Z1890 117),Z2652⟩,⟨⟨(R u70 Z670 70),Z3617,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1428,Z4136,Z1428,Z1428⟩,Z2048,(R Z2776 u53 53)⟩,⟨⟨Z875,Z3826,Z875,Z875⟩,Z1533,(R Z2327 u125 125),Z2892⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3297,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1095 70),(R Z3957 u106 106),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1744 u106 106),(R Z2511 u53 53)⟩,⟨⟨Z453,Z3469,Z453,Z453⟩,⟨Z1271,Z4055,Z1271,Z1271⟩,(R u70 Z1935 70),Z2674⟩,⟨⟨(R u71 Z726 71),Z3701,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1465,Z4155,Z1465,Z1465⟩,(R u121 (R u107 Z2106 107) 121),Z2794⟩,⟨⟨(R Z919 u27 27),Z3862,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u91 Z1566 91),Z2346,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3313,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1129 7),Z3977,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u107 Z1789 107),(R Z2567 u58 58)⟩,⟨⟨Z596,Z3512,Z596,Z596⟩,⟨(R u91 Z1349 91),Z4088,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u7 Z1971 7),Z2690⟩,⟨⟨(R u76 Z784 76),Z3750,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1490,(R (R (R u107 (R Z2220 u75 75) 107) u108 108) u123 123),(R u117 Z2835 117)⟩,⟨⟨Z956,Z3884,Z956,Z956⟩,(R Z1612 u64 64),Z2386,(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3206 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,Z3921,Z1002,Z1002⟩,(R u1 Z1647 1),Z2424⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3351,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1184,Z4003,Z1184,Z1184⟩,(R Z1847 u108 108),Z2627⟩,⟨⟨(R u6 Z642 6),Z3596,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u91 Z1410 91),Z4112,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2019,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z847,Z3784,Z847,Z847⟩,Z1518,Z2303,Z2872⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3257,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1063 6),Z3939,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1705,(R Z2482 u108 108)⟩,⟨⟨(R u65 Z403 65),Z3408,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u57 Z1234 57),Z4040,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,Z2656⟩,⟨⟨(R u70 Z677 70),Z3644,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1449,Z4140,Z1449,Z1449⟩,Z2059,(R u117 Z2781 117)⟩,⟨⟨Z882,Z3830,Z882,Z882⟩,Z1538,Z2332,Z2900⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3301,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1102 70),Z3963,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1752,(R u121 Z2523 121)⟩,⟨⟨(R (R (R Z499 u12 12) u27 27) u43 43),Z3473,(R (R (R Z499 u12 12) u27 27) u43 43),(R (R (R Z499 u12 12) u27 27) u43 43)⟩,⟨Z1283,Z4060,Z1283,Z1283⟩,(R u70 Z1944 70),Z2678⟩,⟨⟨Z739,Z3710,Z739,Z739⟩,⟨(R Z1477 u125 125),Z4163,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u44 Z2119 44),Z2806⟩,⟨⟨Z928,Z3868,Z928,Z928⟩,(R u91 Z1571 91),Z2358,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3317,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1144 71),Z3983,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u44 Z1804 44),Z2580⟩,⟨⟨Z609,Z3521,Z609,Z609⟩,⟨(R (R u91 (R Z1373 u75 75) 91) u123 123),Z4093,(R (R u91 (R Z1373 u75 75) 91) u123 123),(R (R u91 (R Z1373 u75 75) 91) u123 123)⟩,(R u7 Z1977 7),Z2694⟩,⟨⟨(R u1 Z800 1),Z3759,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1494,(R u44 Z2235 44),Z2839⟩,⟨⟨Z969,Z3897,Z969,Z969⟩,Z1616,Z2398,(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3178,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z976,Z3906,Z976,Z976⟩,Z1627,Z2411⟩,⟨⟨(R u71 Z302 71),Z3323,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1153 71),Z3990,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u44 Z1819 44),(R Z2591 u122 122)⟩,⟨⟨Z618,Z3548,Z618,Z618⟩,⟨Z1390,Z4099,Z1390,Z1390⟩,(R u71 Z1994 71),Z2699⟩,⟨⟨(R u1 Z811 1),Z3764,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1502,(R u44 (R (R Z2248 u12 12) u43 43) 44),(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3211,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1032,Z3926,Z1032,Z1032⟩,(R u65 Z1673 65),(R u44 Z2436 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3373,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1198,Z4010,Z1198,Z1198⟩,Z1853,(R Z2644 u123 123)⟩,⟨⟨(R u6 Z651 6),Z3610,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u76 Z1415 76),(R Z4119 u106 106),(R u76 Z1415 76),(R u76 Z1415 76)⟩,Z2034,Z2764⟩,⟨⟨Z860,Z3810,Z860,Z860⟩,Z1525,Z2313,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3263 u123 123) u125 125),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u6 Z1074 6),Z3948,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1720,(R Z2487 u108 108)⟩,⟨⟨Z428,Z3417,Z428,Z428⟩,⟨(R u121 Z1252 121),Z4046,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1918 6),Z2661⟩,⟨⟨(R u7 Z695 7),Z3663,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1454,Z4146,Z1454,Z1454⟩,(R u57 Z2072 57),(R u117 Z2786 117)⟩,⟨⟨Z894,Z3839,Z894,Z894⟩,(R Z1555 u27 27),Z2337,Z2908⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3306,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1116 7),Z3968,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R (R u76 (R Z578 u75 75) 76) u108 108),Z3500,(R (R u76 (R Z578 u75 75) 76) u108 108),(R (R u76 (R Z578 u75 75) 76) u108 108)⟩,⟨(R Z1295 u58 58),(R Z4079 u106 106),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),Z2683⟩,⟨⟨(R Z761 u12 12),Z3729,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1482,(R u44 Z2128 44),Z2815⟩,⟨⟨Z937,Z3877,Z937,Z937⟩,(R u91 Z1578 91),Z2371,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3183 u58 58),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z987,Z3912,Z987,Z987⟩,Z1635,(R u107 Z2415 107)⟩,⟨⟨(R u71 Z310 71),Z3328,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1163,(R Z3994 u106 106),Z1163,Z1163⟩,Z1829,Z2595⟩,⟨⟨(R Z627 u69 69),Z3568,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1403 91),Z4104,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u71 Z2002 71),(R u117 Z2733 117)⟩,⟨⟨(R u65 Z830 65),Z3774,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1510,Z2283,Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3234 u59 59) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u117 Z1039 117),Z3932,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u65 Z1682 65),(R Z2459 u64 64)⟩,⟨⟨(R u1 Z376 1),Z3380,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1210,Z4014,Z1210,Z1210⟩,(R u117 Z1881 117),Z2649⟩,⟨⟨(R u70 Z664 70),Z3614,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1419,Z4132,Z1419,Z1419⟩,Z2042,Z2768⟩,⟨⟨Z870,Z3823,Z870,Z870⟩,Z1530,Z2324,Z2889⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3294,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1089 70),Z3954,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1741 u106 106),(R u57 Z2497 57)⟩,⟨⟨(R Z443 u12 12),Z3445,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u121 Z1260 121),Z4051,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1924 6),Z2665⟩,⟨⟨(R u71 Z714 71),Z3689,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1459,Z4151,Z1459,Z1459⟩,(R Z2086 u43 43),Z2791⟩,⟨⟨Z898,Z3859,Z898,Z898⟩,Z1563,Z2342,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3310,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1124 7),Z3974,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u107 Z1783 107),(R Z2562 u58 58)⟩,⟨⟨Z584,Z3508,Z584,Z584⟩,⟨(R Z1319 u122 122),Z4084,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1965 7),Z2687⟩,⟨⟨(R u76 Z777 76),Z3737,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1486,(R Z2142 u58 58),(R Z2832 u53 53)⟩,⟨⟨Z951,Z3881,Z951,Z951⟩,(R Z1609 u64 64),Z2382,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3200,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,Z3916,Z998,Z998⟩,Z1639,(R u107 Z2420 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3337,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1176,Z4000,Z1176,Z1176⟩,Z1837,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z635 6),Z3589,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 (R u76 Z1407 76) 91),Z4109,(R u91 (R u76 Z1407 76) 91),(R u91 (R u76 Z1407 76) 91)⟩,Z2011,(R u117 Z2742 117)⟩,⟨⟨(R u65 Z837 65),Z3780,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1514,Z2300,Z2862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3245,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1048 117),Z3936,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1696,Z2470⟩,⟨⟨Z391,Z3386,Z391,Z391⟩,⟨(R u57 Z1223 57),Z4036,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u117 Z1892 117),Z2653⟩,⟨⟨(R u70 Z673 70),Z3619,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1431,Z4137,Z1431,Z1431⟩,Z2049,(R Z2777 u53 53)⟩,⟨⟨Z876,Z3827,Z876,Z876⟩,Z1534,(R Z2328 u125 125),Z2893⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3298,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1097 70),(R Z3958 u106 106),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1745 u106 106),(R u121 Z2516 121)⟩,⟨⟨(R u76 Z459 76),Z3470,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1274,Z4056,Z1274,Z1274⟩,(R u70 Z1938 70),Z2675⟩,⟨⟨(R u71 Z727 71),Z3703,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1468,Z4156,Z1468,Z1468⟩,(R u121 Z2107 121),Z2796⟩,⟨⟨(R Z924 u27 27),Z3863,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u91 Z1567 91),Z2348,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3314,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1130 7),Z3978,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1795,Z2568⟩,⟨⟨Z599,Z3515,Z599,Z599⟩,⟨(R (R u91 Z1370 91) u123 123),Z4089,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u7 Z1973 7),Z2691⟩,⟨⟨Z789,Z3754,Z789,Z789⟩,Z1491,(R (R (R u107 (R Z2221 u75 75) 107) u108 108) u123 123),(R u117 Z2836 117)⟩,⟨⟨Z962,Z3885,Z962,Z962⟩,(R Z1613 u64 64),Z2390,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3207 u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,Z3922,Z1003,Z1003⟩,(R u1 Z1650 1),(R u107 Z2425 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3352,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1186,Z4004,Z1186,Z1186⟩,(R Z1849 u108 108),Z2639⟩,⟨⟨(R u6 Z644 6),Z3602,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 (R u76 Z1411 76) 91),(R Z4114 u106 106),(R u91 (R u76 Z1411 76) 91),(R u91 (R u76 Z1411 76) 91)⟩,Z2023,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z849,Z3786,Z849,Z849⟩,Z1519,Z2304,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3258 u123 123) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1067 6),Z3942,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1707,(R Z2483 u108 108)⟩,⟨⟨(R u65 Z412 65),Z3410,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u57 Z1235 57),Z4041,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1909 6),Z2657⟩,⟨⟨(R u70 Z679 70),Z3645,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1450,Z4141,Z1450,Z1450⟩,Z2060,(R u117 Z2782 117)⟩,⟨⟨Z884,Z3832,Z884,Z884⟩,Z1543,Z2333,Z2901⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3302,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1103 70),Z3964,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1758,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u76 (R Z574 u75 75) 76),Z3488,(R u76 (R Z574 u75 75) 76),(R u76 (R Z574 u75 75) 76)⟩,⟨(R Z1291 u58 58),Z4061,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1946 70),Z2679⟩,⟨⟨Z742,Z3712,Z742,Z742⟩,⟨(R Z1478 u125 125),Z4164,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u44 Z2121 44),Z2811⟩,⟨⟨(R u91 Z929 91),Z3873,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u91 Z1572 91),Z2359,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3318,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1146 71),Z3984,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1806,Z2583⟩,⟨⟨Z610,Z3522,Z610,Z610⟩,⟨(R (R u91 (R Z1374 u75 75) 91) u123 123),Z4094,(R (R u91 (R Z1374 u75 75) 91) u123 123),(R (R u91 (R Z1374 u75 75) 91) u123 123)⟩,(R u7 Z1978 7),Z2695⟩,⟨⟨(R u1 Z802 1),Z3760,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1496,(R u44 Z2237 44),Z2840⟩,⟨⟨Z972,Z3898,Z972,Z972⟩,Z1617,(R Z2404 u43 43),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3179 u58 58) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,Z3907,Z977,Z977⟩,Z1629,Z2412⟩,⟨⟨(R u71 Z303 71),Z3324,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1155 71),Z3991,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1822,(R Z2592 u122 122)⟩,⟨⟨Z619,Z3563,Z619,Z619⟩,⟨Z1393,Z4100,Z1393,Z1393⟩,(R u71 Z1997 71),(R u117 Z2727 117)⟩,⟨⟨(R u65 Z821 65),Z3765,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1505,(R u44 (R Z2249 u12 12) 44),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3231,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u117 Z1034 117),Z3927,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u65 Z1676 65),Z2437⟩,⟨⟨Z368,Z3375,Z368,Z368⟩,⟨Z1200,Z4011,Z1200,Z1200⟩,Z1857,(R Z2646 u123 123)⟩,⟨⟨(R u6 Z653 6),Z3611,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1416,(R Z4120 u106 106),Z1416,Z1416⟩,Z2038,Z2765⟩,⟨⟨Z863,Z3811,Z863,Z863⟩,Z1526,Z2317,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3291,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u6 Z1076 6),Z3951,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1722,Z2488⟩,⟨⟨Z431,Z3425,Z431,Z431⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4047,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u6 Z1920 6),Z2662⟩,⟨⟨(R u7 Z700 7),Z3665,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1455,Z4147,Z1455,Z1455⟩,(R u57 Z2074 57),(R u117 Z2787 117)⟩,⟨⟨Z895,Z3841,Z895,Z895⟩,(R Z1560 u27 27),Z2339,Z2909⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3307,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1118 7),Z3971,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u107 Z1777 107),Z2541⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3501,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨Z1300,Z4081,Z1300,Z1300⟩,Z1952,Z2684⟩,⟨⟨(R u76 Z771 76),Z3730,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1483,(R u44 Z2130 44),Z2823⟩,⟨⟨(R u91 Z939 91),Z3878,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u91 Z1579 91),(R Z2377 u106 106),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3184 u58 58) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,Z3913,Z990,Z990⟩,Z1636,Z2416⟩,⟨⟨(R u71 Z311 71),Z3331,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1168,Z3997,Z1168,Z1168⟩,Z1831,Z2607⟩,⟨⟨(R Z628 u69 69),Z3570,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 (R u76 Z1404 76) 91),Z4105,(R u91 (R u76 Z1404 76) 91),(R u91 (R u76 Z1404 76) 91)⟩,(R u71 Z2003 71),(R u117 Z2736 117)⟩,⟨⟨(R u65 Z832 65),Z3775,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1511,Z2289,Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3235 u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1041,Z3933,Z1041,Z1041⟩,(R u65 Z1684 65),Z2464⟩,⟨⟨(R u1 Z377 1),Z3382,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1212,Z4032,Z1212,Z1212⟩,(R u117 Z1884 117),Z2650⟩,⟨⟨(R u70 Z667 70),Z3615,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u76 Z1420 76),Z4133,(R u76 Z1420 76),(R u76 Z1420 76)⟩,Z2043,Z2770⟩,⟨⟨Z872,Z3824,Z872,Z872⟩,Z1531,(R Z2325 u125 125),Z2890⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3295,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1091 70),Z3955,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1742,(R u57 Z2502 57)⟩,⟨⟨(R u76 Z448 76),Z3446,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u121 Z1261 121),(R Z4052 u106 106),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1925 6),Z2666⟩,⟨⟨(R u71 Z720 71),Z3690,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1460,Z4152,Z1460,Z1460⟩,(R u121 (R u107 Z2102 107) 121),Z2792⟩,⟨⟨Z902,Z3860,Z902,Z902⟩,Z1564,Z2343,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3311,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1126 7),Z3975,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1784,(R Z2563 u58 58)⟩,⟨⟨Z586,Z3509,Z586,Z586⟩,⟨(R Z1320 u122 122),Z4086,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1967 7),Z2688⟩,⟨⟨(R u76 Z778 76),Z3739,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1487,(R (R (R u107 Z2217 107) u108 108) u123 123),(R u117 Z2833 117)⟩,⟨⟨Z952,Z3882,Z952,Z952⟩,(R Z1610 u64 64),Z2384,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3204,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,(R Z3917 u106 106),Z999,Z999⟩,Z1640,(R u107 Z2421 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3339,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1178,Z4001,Z1178,Z1178⟩,Z1844,(R Z2619 u59 59)⟩,⟨⟨(R u6 Z638 6),Z3591,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1408 91),Z4110,(R u91 Z1408 91),(R u91 Z1408 91)⟩,Z2013,(R u117 Z2745 117)⟩,⟨⟨Z840,Z3782,Z840,Z840⟩,Z1516,Z2301,Z2863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3246,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1051 u69 69),Z3937,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1699,Z2471⟩,⟨⟨(R u65 Z399 65),Z3388,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1225 57),(R Z4037 u106 106),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u117 Z1895 117),Z2654⟩,⟨⟨(R u70 Z674 70),Z3620,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1434,Z4138,Z1434,Z1434⟩,Z2051,(R Z2778 u53 53)⟩,⟨⟨Z878,Z3828,Z878,Z878⟩,Z1536,Z2329,Z2896⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3299,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1099 70),Z3961,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R Z472 u106 106),Z3471,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1275,Z4057,Z1275,Z1275⟩,(R u70 Z1940 70),Z2676⟩,⟨⟨(R u71 Z732 71),Z3707,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1471,Z4157,Z1471,Z1471⟩,(R u121 Z2109 121),Z2797⟩,⟨⟨Z925,Z3864,Z925,Z925⟩,Z1569,Z2351,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3315,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u71 Z1139 71),Z3981,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,Z2570⟩,⟨⟨(R Z601 u5 5),Z3517,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R u91 (R Z1371 u75 75) 91) u123 123),Z4090,(R (R u91 (R Z1371 u75 75) 91) u123 123),(R (R u91 (R Z1371 u75 75) 91) u123 123)⟩,(R u7 Z1974 7),Z2692⟩,⟨⟨(R u1 Z795 1),Z3756,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1492,(R (R u107 (R Z2222 u75 75) 107) u123 123),Z2837⟩,⟨⟨Z964,Z3886,Z964,Z964⟩,Z1614,Z2392,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3208 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1004,Z3923,Z1004,Z1004⟩,(R u1 Z1653 1),(R u107 Z2427 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3353,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1187,Z4007,Z1187,Z1187⟩,(R Z1850 u108 108),(R Z2641 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3603,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1412,(R Z4115 u106 106),Z1412,Z1412⟩,Z2025,(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z854,Z3787,Z854,Z854⟩,Z1520,Z2306,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1069 6),Z3945,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1710,(R Z2484 u108 108)⟩,⟨⟨(R Z417 u75 75),Z3412,(R Z417 u75 75),(R Z417 u75 75)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4042,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1912 6),Z2658⟩,⟨⟨Z686,Z3651,Z686,Z686⟩,⟨Z1451,Z4143,Z1451,Z1451⟩,Z2061,(R u117 Z2783 117)⟩,⟨⟨Z886,Z3833,Z886,Z886⟩,Z1544,Z2334,Z2904⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3303,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1105,Z3965,Z1105,Z1105⟩,(R Z1768 u43 43),(R u121 Z2528 121)⟩,⟨⟨(R (R u76 (R Z575 u75 75) 76) u108 108),Z3489,(R (R u76 (R Z575 u75 75) 76) u108 108),(R (R u76 (R Z575 u75 75) 76) u108 108)⟩,⟨(R Z1292 u58 58),Z4062,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1947 70),Z2680⟩,⟨⟨Z749,Z3713,Z749,Z749⟩,⟨(R Z1479 u125 125),Z4165,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2122,Z2812⟩,⟨⟨Z931,Z3874,Z931,Z931⟩,(R u91 Z1573 91),Z2363,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3319,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1148 71),Z3987,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u44 Z1810 44),Z2586⟩,⟨⟨Z612,Z3524,Z612,Z612⟩,⟨Z1375,Z4095,Z1375,Z1375⟩,(R u71 Z1988 71),Z2696⟩,⟨⟨(R u1 Z804 1),Z3761,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1497,(R u44 Z2240 44),Z2841⟩,⟨⟨Z973,Z3901,Z973,Z973⟩,Z1621,(R Z2407 u43 43),(R u57 Z3124 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3180 u58 58) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z983,Z3908,Z983,Z983⟩,Z1630,(R u107 Z2413 107)⟩,⟨⟨(R u71 Z308 71),Z3325,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1156 71),Z3992,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1826,(R Z2593 u122 122)⟩,⟨⟨Z622,Z3564,Z622,Z622⟩,⟨(R (R Z1400 u12 12) u27 27),Z4101,(R (R Z1400 u12 12) u27 27),(R (R Z1400 u12 12) u27 27)⟩,(R u71 Z1999 71),(R u117 Z2729 117)⟩,⟨⟨(R u65 Z824 65),Z3769,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1508,Z2276,(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3232 u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1035,Z3928,Z1035,Z1035⟩,(R u65 Z1679 65),(R u44 Z2440 44)⟩,⟨⟨(R u1 Z370 1),Z3376,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1204,Z4012,Z1204,Z1204⟩,(R (R Z1875 u5 5) u53 53),Z2647⟩,⟨⟨Z656,Z3612,Z656,Z656⟩,⟨(R u76 Z1417 76),(R Z4121 u106 106),(R u76 Z1417 76),(R u76 Z1417 76)⟩,Z2039,Z2766⟩,⟨⟨Z866,Z3816,Z866,Z866⟩,Z1528,Z2320,Z2887⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3292,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u6 Z1077 6),Z3952,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1725,(R u57 Z2490 57)⟩,⟨⟨Z440,Z3441,Z440,Z440⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4049,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u6 Z1921 6),Z2663⟩,⟨⟨(R u7 Z701 7),Z3670,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1456,Z4149,Z1456,Z1456⟩,(R u57 Z2081 57),(R u117 Z2788 117)⟩,⟨⟨Z896,Z3854,Z896,Z896⟩,(R u91 Z1561 91),Z2340,Z2910⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3308,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1120 7),Z3972,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,Z2542⟩,⟨⟨Z580,Z3505,Z580,Z580⟩,⟨(R Z1317 u122 122),Z4082,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1958,Z2685⟩,⟨⟨(R u76 Z772 76),Z3733,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1484,(R u44 Z2132 44),Z2824⟩,⟨⟨(R u91 Z942 91),Z3879,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1584,(R Z2380 u106 106),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3198,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z3914,Z992,Z992⟩,Z1637,Z2418⟩,⟨⟨(R u71 Z312 71),Z3333,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1170,Z3998,Z1170,Z1170⟩,Z1832,(R Z2615 u59 59)⟩,⟨⟨(R Z631 u69 69),Z3581,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u91 Z1405 91),Z4106,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u71 Z2004 71),(R u117 Z2738 117)⟩,⟨⟨(R u65 Z834 65),Z3776,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1512,Z2297,Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u117 Z1043 117),Z3934,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1687,Z2465⟩,⟨⟨(R u1 Z385 1),Z3384,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1213,Z4034,Z1213,Z1213⟩,(R u117 Z1886 117),Z2651⟩,⟨⟨(R u70 Z668 70),Z3616,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u76 Z1421 76),Z4134,(R u76 Z1421 76),(R u76 Z1421 76)⟩,Z2045,Z2771⟩,⟨⟨Z873,Z3825,Z873,Z873⟩,Z1532,(R Z2326 u125 125),Z2891⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3296,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1093 70),Z3956,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1743 u106 106),(R u57 Z2503 57)⟩,⟨⟨(R u76 Z450 76),Z3456,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1269,Z4054,Z1269,Z1269⟩,Z1926,Z2667⟩,⟨⟨(R u71 Z721 71),Z3696,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1462,Z4154,Z1462,Z1462⟩,(R u121 (R u107 Z2104 107) 121),Z2793⟩,⟨⟨Z905,Z3861,Z905,Z905⟩,(R u91 Z1565 91),Z2345,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3312,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1127 7),Z3976,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u107 Z1786 107),(R Z2565 u58 58)⟩,⟨⟨Z590,Z3510,Z590,Z590⟩,⟨(R Z1321 u122 122),Z4087,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1968 7),Z2689⟩,⟨⟨Z781,Z3746,Z781,Z781⟩,Z1488,(R (R (R u107 (R Z2219 u75 75) 107) u108 108) u123 123),(R u117 Z2834 117)⟩,⟨⟨Z953,Z3883,Z953,Z953⟩,(R Z1611 u64 64),Z2385,(R (R Z3103 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3205 u122 122) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1001,(R Z3918 u106 106),Z1001,Z1001⟩,(R u1 Z1644 1),Z2422⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3341,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1181,Z4002,Z1181,Z1181⟩,(R Z1846 u108 108),Z2623⟩,⟨⟨(R u6 Z641 6),Z3593,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 (R u76 Z1409 76) 91),Z4111,(R u91 (R u76 Z1409 76) 91),(R u91 (R u76 Z1409 76) 91)⟩,Z2017,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z845,Z3783,Z845,Z845⟩,Z1517,Z2302,Z2865⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3247,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1057,Z3938,Z1057,Z1057⟩,Z1701,Z2476⟩,⟨⟨(R u65 Z402 65),Z3390,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u57 Z1226 57),Z4039,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1900 u69 69),Z2655⟩,⟨⟨(R u70 Z676 70),Z3633,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1440,Z4139,Z1440,Z1440⟩,Z2054,(R u117 Z2780 117)⟩,⟨⟨Z880,Z3829,Z880,Z880⟩,Z1537,Z2330,Z2898⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3300,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1100 70),Z3962,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,(R u121 Z2522 121)⟩,⟨⟨(R (R Z496 u12 12) u43 43),Z3472,(R (R Z496 u12 12) u43 43),(R (R Z496 u12 12) u43 43)⟩,⟨Z1277,Z4059,Z1277,Z1277⟩,(R u70 Z1941 70),Z2677⟩,⟨⟨(R Z735 u75 75),Z3708,(R Z735 u75 75),(R Z735 u75 75)⟩,⟨(R Z1476 u125 125),Z4162,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u44 Z2118 44),Z2805⟩,⟨⟨(R u91 Z926 91),Z3866,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1570,Z2357,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3316,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u71 Z1142 71),Z3982,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1800,Z2579⟩,⟨⟨(R Z602 u5 5),Z3519,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R u91 (R Z1372 u75 75) 91) u123 123),(R Z4091 u106 106),(R (R u91 (R Z1372 u75 75) 91) u123 123),(R (R u91 (R Z1372 u75 75) 91) u123 123)⟩,(R u7 Z1976 7),Z2693⟩,⟨⟨(R u1 Z798 1),Z3757,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1493,(R u44 Z2234 44),Z2838⟩,⟨⟨Z966,Z3895,Z966,Z966⟩,Z1615,Z2396,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3209 u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1009,Z3924,Z1009,Z1009⟩,(R u1 Z1659 1),Z2432⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3357,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1194,Z4008,Z1194,Z1194⟩,(R Z1851 u108 108),(R Z2642 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3606,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u76 Z1413 76),(R Z4116 u106 106),(R u76 Z1413 76),(R u76 Z1413 76)⟩,Z2028,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z856,Z3789,Z856,Z856⟩,Z1522,Z2307,Z2882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1071 6),Z3946,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1715,Z2485⟩,⟨⟨Z421,Z3413,Z421,Z421⟩,⟨(R u121 Z1249 121),Z4044,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1914 6),Z2659⟩,⟨⟨(R u7 Z688 7),Z3656,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1452,Z4144,Z1452,Z1452⟩,Z2064,(R u117 Z2784 117)⟩,⟨⟨Z889,Z3835,Z889,Z889⟩,Z1549,Z2335,Z2906⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3304,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1110,Z3966,Z1110,Z1110⟩,(R Z1772 u43 43),(R u121 Z2529 121)⟩,⟨⟨(R (R u76 (R Z576 u75 75) 76) u108 108),Z3491,(R (R u76 (R Z576 u75 75) 76) u108 108),(R (R u76 (R Z576 u75 75) 76) u108 108)⟩,⟨(R Z1293 u58 58),Z4077,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1949 70),Z2681⟩,⟨⟨Z755,Z3725,Z755,Z755⟩,⟨(R Z1480 u125 125),Z4166,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2124,Z2813⟩,⟨⟨(R u91 Z933 91),Z3875,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1575,Z2365,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3320,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1150 71),Z3988,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1812,(R Z2588 u122 122)⟩,⟨⟨Z613,Z3545,Z613,Z613⟩,⟨Z1386,Z4096,Z1386,Z1386⟩,(R u71 Z1991 71),Z2697⟩,⟨⟨(R u1 Z806 1),Z3762,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,(R u44 (R (R Z2245 u12 12) u43 43) 44),(R u117 Z2843 117)⟩,⟨⟨Z974,Z3902,Z974,Z974⟩,Z1622,(R u107 Z2409 107),Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470952 ok2470952)
