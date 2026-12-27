import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 7584210991) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 3408241) (lf 2617548835) (lf 2617548835)) (lf 35738221977629) (lf 14832672917)) (node (node (lf 385031) (lf 210014103650366) (lf 385031) (lf 385031)) (node (lf 128104984289447) (lf 1089660) (lf 128104984289447) (lf 128104984289447)) (lf 7121298999747529801888) (lf 122610245001371)) (node (node (lf 118209782161559) (lf 3178789) (lf 118209782161559) (lf 118209782161559)) (node (lf 3154468903) (lf 1015825) (lf 3154468903) (lf 3154468903)) (lf 48933703852103) (lf 141302345490653)) (node (node (lf 4093911069) (lf 3162443) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835947542) (lf 131953878499386) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832771277) (lf 62129454227529))) (node (node (node (lf 1597587) (lf 1080995317645164718) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 3416479) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211743) (lf 12617996333166656798742)) (node (node (lf 270353) (lf 3547567) (lf 270353) (lf 270353)) (node (lf 58827026554915) (lf 13422878792) (lf 58827026554915) (lf 58827026554915)) (lf 97322144410151951708749891) (lf 123709890977997)) (node (node (lf 31338296188949) (lf 3260715) (lf 31338296188949) (lf 31338296188949)) (node (lf 8781505959783715651750) (lf 10201563160) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906183) (lf 6778806339)) (node (node (lf 8117414157133615939732) (lf 3424599) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558569) (lf 13422592072) (lf 35737953558569) (lf 35737953558569)) (lf 7449862223) (lf 128108541313192))) (node (node (node (lf 1122439) (lf 141303419363537) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 1187973) (lf 30239724199971) (lf 30239724199971)) (lf 105015911309471) (lf 53332287234073)) (node (node (lf 82814444134824463330082835) (lf 3293455) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053937981860438178) (lf 1106040) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13758931139) (lf 52232909938767)) (node (node (lf 7969714099905612644488) (lf 3424567) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751766697) (lf 12482723892) (lf 106114751766697) (lf 106114751766697)) (lf 58829979639883) (lf 13134550210374361710628)) (node (node (lf 10671579287) (lf 3440993) (lf 10671579287) (lf 10671579287)) (node (lf 106115288719529) (lf 126458467762266) (lf 106115288719529) (lf 106115288719529)) (lf 62127843434569) (lf 130857723322570))) (node (node (node (lf 368669) (lf 203416228479026) (lf 368669) (lf 368669)) (node (lf 127005875364007) (lf 14362386518) (lf 127005875364007) (lf 127005875364007)) (lf 11806208974138999439392) (lf 123709622395033)) (node (node (lf 30238247673875) (lf 3490073) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686315) (lf 14362001425) (lf 11879686315) (lf 11879686315)) (lf 118210990497987) (lf 1008928926708908190)) (node (node (lf 120407194837147) (lf 3522881) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638579237) (lf 119858981978166) (lf 31339638579237) (lf 31339638579237)) (lf 1679437) (lf 130857454854342)) (node (node (lf 87045020344130017658339344) (lf 3457383) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 103916399583387) (lf 128658296356966) (lf 103916399583387) (lf 103916399583387)) (lf 132505178579145) (lf 68727060930637)))) (node (node (node (node (lf 548871) (lf 7449960495) (lf 548871) (lf 548871)) (node (lf 3422871587) (lf 3359091) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 1761367)) (node (node (lf 9961593105864873607174) (lf 17248813248) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289445) (lf 10201653272) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933327044768) (lf 120960977551514)) (node (node (lf 118209782210711) (lf 3162407) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449468967) (lf 100065759117336) (lf 7449468967) (lf 7449468967)) (lf 57730333745221) (lf 123710025113761)) (node (node (lf 6241624093) (lf 3457357) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091751) (lf 117660629778496) (lf 105015777091751) (lf 105015777091751)) (lf 15906611405) (lf 57731139051561))) (node (node (node (lf 73733) (lf 62129856913489) (lf 73733) (lf 73733)) (node (lf 88253503491431971867082756) (lf 3539325) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341815) (lf 122060287959190)) (node (node (lf 1319057) (lf 3227913) (lf 1319057) (lf 1319057)) (node (lf 10994736874783114616866) (lf 14630838362) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 111063963566275) (lf 15101305037)) (node (node (lf 84628054252200188107210760) (lf 3211569) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737416605737) (lf 105564391079976) (lf 35737416605737) (lf 35737416605737)) (lf 128106595131529) (lf 6913024035)) (node (node (lf 4228128799) (lf 3227993) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136281) (lf 13422755912) (lf 66524279136281) (lf 66524279136281)) (lf 14966989007) (lf 61030211084331))) (node (node (node (lf 1122313) (lf 141303419347121) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 11275378728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 864796144030826654) (lf 12691900407449987498008)) (node (node (lf 84672462880915) (lf 3490067) (lf 84672462880915) (lf 84672462880915)) (node (lf 1417261) (lf 10201735192) (lf 1417261) (lf 1417261)) (lf 47833655337027) (lf 6376054863)) (node (node (lf 7969822190145161560200) (lf 3277113) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7084346957107568115856) (lf 14630469684) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 113813212455107) (lf 61029942616135)) (node (node (lf 14966579351) (lf 3195235) (lf 14966579351) (lf 14966579351)) (node (lf 105565532897448) (lf 14630748250) (lf 105565532897448) (lf 105565532897448)) (lf 62128917192781) (lf 130857655943338))) (node (node (node (lf 1286289) (lf 8120893496) (lf 1286289) (lf 1286289)) (node (lf 8486322024707295297670) (lf 15033475168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744825) (lf 52233044189259)) (node (node (lf 47832447000599) (lf 3277083) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686309) (lf 15033171985) (lf 11879686309) (lf 11879686309)) (lf 127008023060679) (lf 53332690051161)) (node (node (lf 102815008776339) (lf 3178821) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286613) (lf 128655075131446) (lf 33538930286613) (lf 33538930286613)) (lf 7315497035) (lf 1071984270166769830)) (node (node (lf 106113677910169) (lf 3391851) (lf 106113677910169) (lf 106113677910169)) (node (lf 855787295844155546) (lf 131957099724906) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855378520966094717072) (lf 110016382146554406048989228)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192090855) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 3506547) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 52232775720983)) (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 1105972) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 68725987057755)) (node (node (lf 1253401) (lf 3326247) (lf 1253401) (lf 1253401)) (node (lf 12819243183) (lf 117657945423896) (lf 12819243183) (lf 12819243183)) (lf 99135754527523827993837576) (lf 9445746397716005191888)) (node (node (lf 12684861595) (lf 3211601) (lf 12684861595) (lf 12684861595)) (node (lf 101167352037526) (lf 126456722931776) (lf 101167352037526) (lf 101167352037526)) (lf 5436465223) (lf 66527500509225))) (node (node (node (lf 1122437) (lf 13577312605488242360368) (lf 1122437) (lf 1122437)) (node (lf 94569074278532) (lf 3441023) (lf 94569074278532) (lf 94569074278532)) (lf 4228309023) (lf 1777753)) (node (node (lf 1543675923) (lf 3244301) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 1106020) (lf 102815948431523) (lf 102815948431523)) (lf 55530505150531) (lf 53332690034775)) (node (node (lf 101715094462613) (lf 3375413) (lf 101715094462613) (lf 101715094462613)) (node (lf 91882494582086001678942224) (lf 123156577386536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262138234951729288) (lf 59930430972003)) (node (node (lf 6375596059) (lf 3440987) (lf 6375596059) (lf 6375596059)) (node (lf 31339638497305) (lf 14362116182) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 61030076801067))) (node (node (node (lf 79791760605864921497911300) (lf 9445818464107210014896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 12214902838) (lf 100616656707747) (lf 100616656707747)) (lf 35738356260913) (lf 14564384969)) (node (node (lf 29139004497941) (lf 3277077) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234859) (lf 1187892) (lf 7315234859) (lf 7315234859)) (lf 56630687899719) (lf 123710025195727)) (node (node (lf 50029725442067) (lf 3522875) (lf 50029725442067) (lf 50029725442067)) (node (lf 3691421747) (lf 15704342580) (lf 3691421747) (lf 3691421747)) (lf 129206375243971) (lf 13208364209916567371814)) (node (node (lf 53328528793629) (lf 3391845) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064487963) (lf 131956428636256) (lf 33539064487963) (lf 33539064487963)) (lf 101553901350691461298487312) (lf 62129722712141))) (node (node (node (lf 1417373) (lf 208915598770236) (lf 1417373) (lf 1417373)) (node (lf 31339370061861) (lf 15436128358) (lf 31339370061861) (lf 31339370061861)) (lf 106115557171377) (lf 52232909905995)) (node (node (lf 84023517438318590189256710) (lf 3211553) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15906218149) (lf 15435874321) (lf 15906218149) (lf 15906218149)) (lf 127008023109831) (lf 53332690018337)) (node (node (lf 837756402579759250) (lf 3342661) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363446580124630417428) (lf 105565599039546) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755205) (lf 66527500755045)) (node (node (lf 123705863938201) (lf 3178861) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026805) (lf 16107143280) (lf 35738222026805) (lf 35738222026805)) (lf 5839151123) (lf 131957302050988)))) (node (node (node (node (lf 1204359) (lf 132507192058031) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 3187075) (lf 1351717) (lf 1351717)) (lf 105565801250972) (lf 47834326425623)) (node (node (lf 1695903) (lf 3326211) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 12483354682) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570617411) (lf 68725987057741)) (node (node (lf 18143619768329) (lf 3522857) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040452267) (lf 126454038577176) (lf 16040452267) (lf 16040452267)) (lf 128106595147973) (lf 9445746397715736690848)) (node (node (lf 14832378013) (lf 3277139) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558581) (lf 12885917760) (lf 35737953558581) (lf 35737953558581)) (lf 6375989323) (lf 128108608430249))) (node (node (node (lf 73735) (lf 132507192107217) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 57349) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405471) (lf 66526426882121)) (node (node (lf 1812127763) (lf 3162383) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 15704580202) (lf 129204361715875) (lf 129204361715875)) (lf 11953940561512599404548) (lf 6510338135)) (node (node (lf 88520954912905) (lf 3506485) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849709) (lf 131952670539816) (lf 132503030849709) (lf 132503030849709)) (lf 50033081294923) (lf 57731139018789)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023593) (lf 14362280022) (lf 66524816023593) (lf 66524816023593)) (lf 8781650092566125297862) (lf 13355929156955920744490))) (node (node (node (lf 7379454313395251101828) (lf 9445818463007429755056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875314855) (lf 12885991488) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238779568176) (lf 119311441666201)) (node (node (lf 10537312403) (lf 3277079) (lf 10537312403) (lf 10537312403)) (node (lf 4094009381) (lf 12885426193) (lf 4094009381) (lf 4094009381)) (lf 98530627489893313900199942) (lf 122610245099727)) (node (node (lf 10404224882845128286226) (lf 3350935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959873587) (lf 102266795671606) (lf 3959873587) (lf 3959873587)) (lf 129207314800843) (lf 131407277777095)) (node (node (lf 35736342732825) (lf 3539301) (lf 35736342732825) (lf 35736342732825)) (node (lf 11584825526706189451290) (lf 15704342628) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 123709085573321) (lf 68726792478765))) (node (node (node (lf 253969) (lf 25636487262) (lf 253969) (lf 253969)) (node (lf 89464347826474012186542088) (lf 16107217008) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728433) (lf 12765570287955624935450)) (node (node (lf 100615582834835) (lf 3391779) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719403) (lf 16107044881) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 12986944728738600517664)) (node (node (lf 1946378261) (lf 3342663) (lf 1946378261) (lf 1946378261)) (node (lf 34638441930791) (lf 123157785346106) (lf 34638441930791) (lf 34638441930791)) (lf 13758980293) (lf 62129454243913)) (node (node (lf 8264866511433774596240) (lf 3285391) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570860085) (lf 1810649) (lf 62129856929895))))) (node (node (node (node (node (lf 548869) (lf 7449960551) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 3441009) (lf 2885984291) (lf 2885984291)) (lf 68723839311925) (lf 1810581)) (node (node (lf 385055) (lf 141303419248833) (lf 385055) (lf 385055)) (node (lf 101716168335497) (lf 139271) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933595545776) (lf 122060556427466)) (node (node (lf 100615985488019) (lf 3195173) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243499) (lf 1187964) (lf 4228243499) (lf 4228243499)) (lf 57729796874311) (lf 123710025179345)) (node (node (lf 6241394717) (lf 3195211) (lf 6241394717) (lf 6241394717)) (node (lf 11437233557518980268054) (lf 12483231802) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906513101) (lf 62129454227497))) (node (node (node (lf 1597603) (lf 1076488969238724782) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 3441021) (lf 55528357437477) (lf 55528357437477)) (lf 4362592311) (lf 12617996332616565440534)) (node (node (lf 401425) (lf 3383707) (lf 401425) (lf 401425)) (node (lf 58827831894059) (lf 14362001415) (lf 58827831894059) (lf 58827831894059)) (lf 13356277955) (lf 123709890977949)) (node (node (lf 48930482233365) (lf 3309867) (lf 48930482233365) (lf 48930482233365)) (node (lf 1450033) (lf 11274715176) (lf 1450033) (lf 1450033)) (lf 128106595147913) (lf 6778806307)) (node (node (lf 1302559) (lf 3473751) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 126457259802696) (lf 35737953558553) (lf 35737953558553)) (lf 100949364644900102929465414) (lf 131957033337000))) (node (node (node (lf 1237127) (lf 141303419347177) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 10200743941) (lf 56628540137507) (lf 56628540137507)) (lf 864796144299327662) (lf 66526963769369)) (node (node (lf 10134659219) (lf 3326223) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430763) (lf 1015815) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13758963909) (lf 6376087639)) (node (node (lf 7969822190145161576596) (lf 3522871) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132503030833321) (lf 12885426228) (lf 132503030833321) (lf 132503030833321)) (lf 58829979607107) (lf 13134568224772871192612)) (node (node (lf 12819095707) (lf 3473761) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719513) (lf 128657491050586) (lf 106115288719513) (lf 106115288719513)) (lf 62128917192783) (lf 130857723322538))) (node (node (node (lf 630813) (lf 66527500640313) (lf 630813) (lf 630813)) (node (lf 6715398561535624495238) (lf 14630469637) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197744829) (lf 1008925627905540248)) (node (node (lf 47830433718291) (lf 3162395) (lf 47830433718291) (lf 47830433718291)) (node (lf 11611234469) (lf 14362484822) (lf 11611234469) (lf 11611234469)) (lf 127007083520195) (lf 1008928926440472734)) (node (node (lf 102814874558611) (lf 3547567) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834789) (lf 123157516910646) (lf 33538661834789) (lf 33538661834789)) (lf 5436448843) (lf 130857454854310)) (node (node (lf 87046200935750735069642768) (lf 3506535) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911211163) (lf 131956831289446) (lf 105015911211163) (lf 105015911211163)) (lf 132506252353741) (lf 68727060930605)))) (node (node (node (node (lf 286739) (lf 7449927759) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 3391859) (lf 6644097059) (lf 6644097059)) (lf 68723570810909) (lf 52232775721043)) (node (node (lf 1302673) (lf 3162371) (lf 1302673) (lf 1302673)) (node (lf 128105521160357) (lf 11274616839) (lf 128105521160357) (lf 128105521160357)) (lf 9445602263833815416992) (lf 122060489179290)) (node (node (lf 6715326495144419672198) (lf 3211559) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7449600047) (lf 102264782405656) (lf 7449600047) (lf 7449600047)) (lf 57730333745161) (lf 141302345490593)) (node (node (lf 85837127663781805736280084) (lf 3490125) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015642742935) (lf 119859653066816) (lf 105015642742935) (lf 105015642742935)) (lf 8707854109071898132676) (lf 66528037642313))) (node (node (node (lf 172037) (lf 62129856913457) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 3359103) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341807) (lf 118761685827734)) (node (node (lf 1450129) (lf 3293449) (lf 1450129) (lf 1450129)) (node (lf 10994736881380318609451) (lf 15033171975) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1613893) (lf 15101304989)) (node (node (lf 84628054252200188107194376) (lf 3244337) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62126769446957) (lf 109962437656616) (lf 62126769446957) (lf 62126769446957)) (lf 8560262142083443769540) (lf 7181459523)) (node (node (lf 6375612447) (lf 3342681) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542185) (lf 13422788680) (lf 35737953542185) (lf 35737953542185)) (lf 16040730831) (lf 59930565173323))) (node (node (node (lf 40134926082057) (lf 141303419314385) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952419553286) (lf 425989) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 860289795624386718) (lf 12691900403601495359512)) (node (node (lf 1220629) (lf 3178773) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 11274616849) (lf 3288703019) (lf 3288703019)) (lf 56629748359235) (lf 6376054815)) (node (node (lf 1269787) (lf 3359035) (lf 1269787) (lf 1269787)) (node (lf 8855234388183685070992) (lf 15033172020) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416455883) (lf 61029942616103)) (node (node (lf 14966841503) (lf 3309923) (lf 14966841503) (lf 14966841503)) (node (lf 105565532897432) (lf 15033204832) (lf 105565532897432) (lf 105565532897432)) (lf 62128917192777) (lf 1941613))) (node (node (node (lf 1417361) (lf 66527433523256) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 819205) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 52233044189211)) (node (node (lf 47832446984211) (lf 3490077) (lf 47832446984211) (lf 47832446984211)) (node (lf 12685025453) (lf 15033573472) (lf 12685025453) (lf 12685025453)) (lf 118211393151171) (lf 53332690051153)) (node (node (lf 120407194820755) (lf 3195205) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638464533) (lf 131953610063926) (lf 31339638464533) (lf 31339638464533)) (lf 5436448837) (lf 130857387475110)) (node (node (lf 123705863954585) (lf 3441003) (lf 123705863954585) (lf 123705863954585)) (node (lf 103366643761306) (lf 15704457322) (lf 103366643761306) (lf 103366643761306)) (lf 8855446076609906966672) (lf 132507057873101)))) (node (node (node (node (lf 1204357) (lf 132507192090831) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 3539315) (lf 11476967587) (lf 11476967587)) (lf 105565801365676) (lf 48934106488855)) (node (node (lf 1433735) (lf 3227907) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 12214255623) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570601027) (lf 53332555816989)) (node (node (lf 18143619768341) (lf 3375401) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040468655) (lf 119856968712216) (lf 16040468655) (lf 16040468655)) (lf 99135754527527676485877768) (lf 8302034753247350751392)) (node (node (lf 14832345243) (lf 3342673) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552431766) (lf 128655746220096) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376005711) (lf 108807456308923179341512744))) (node (node (node (lf 1220741) (lf 13577312604388730732592) (lf 1220741) (lf 1220741)) (node (lf 94569275629700) (lf 3473791) (lf 94569275629700) (lf 94569275629700)) (lf 96111964126363120197550110) (lf 53332287348809)) (node (node (lf 1812111379) (lf 3260685) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 15435874311) (lf 129204227498147) (lf 129204227498147)) (lf 55530505183301) (lf 53332690034767)) (node (node (lf 88520954929289) (lf 3391797) (lf 88520954929289) (lf 88520954929289)) (node (lf 91882494649641645491191824) (lf 11275108392) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560262142083443769480) (lf 57731139264549)) (node (node (lf 4228112407) (lf 3490139) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119913) (lf 126458199326806) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 58830516477995))) (node (node (node (lf 110512261243017) (lf 8892402629997261095088) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 12482723845) (lf 127004935774371) (lf 127004935774371)) (lf 35738356228129) (lf 14564384921)) (node (node (lf 10182728842672787832836) (lf 3162391) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3288703013) (lf 12214255633) (lf 3288703013) (lf 3288703013)) (lf 56630151012419) (lf 123710025195679)) (node (node (lf 50031738724379) (lf 3277117) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959857203) (lf 16107044916) (lf 3959857203) (lf 3959857203)) (lf 129207314784459) (lf 13208337187768711561254)) (node (node (lf 35736342749209) (lf 3424613) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638576115739) (lf 15033368672) (lf 34638576115739) (lf 34638576115739)) (lf 114912858317001) (lf 68726792478821))) (node (node (node (lf 1679517) (lf 208915598639164) (lf 1679517) (lf 1679517)) (node (lf 57727649128485) (lf 15704342533) (lf 57727649128485) (lf 57727649128485)) (lf 106115557171361) (lf 52232909905947)) (node (node (lf 84023517546408279848181766) (lf 3277089) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 15906349229) (lf 15436226662) (lf 15906349229) (lf 15906349229)) (lf 7896134315035445444742) (lf 53332555800657)) (node (node (lf 981871590655615122) (lf 3162439) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464594523139899412) (lf 109963645616186) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315628109) (lf 57731273498697)) (node (node (lf 123708011454621) (lf 3309933) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311931) (lf 1015928) (lf 68723839311931) (lf 68723839311931)) (lf 6107586627) (lf 130307833036972)))) (node (node (node (node (lf 1335431) (lf 131407411994831) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 3219847) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 12617996333166656897094)) (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 12885426183) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644359235) (lf 68725987057693)) (node (node (lf 31338296188951) (lf 3162411) (lf 31338296188951) (lf 31338296188951)) (node (lf 12819226791) (lf 128653061865496) (lf 12819226791) (lf 12819226791)) (lf 110514274869385) (lf 9445746396616225063072)) (node (node (lf 12684861589) (lf 3342675) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813353) (lf 117661166649416) (lf 31339772813353) (lf 31339772813353)) (lf 7449731147) (lf 132506789159081))) (node (node (node (lf 188423) (lf 132507192107185) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 1089543) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372719) (lf 48934106505241)) (node (node (lf 5570224147) (lf 3211535) (lf 5570224147) (lf 5570224147)) (node (lf 129205167055019) (lf 16107044871) (lf 129205167055019) (lf 129205167055019)) (lf 11953940561512800755716) (lf 53332690001951)) (node (node (lf 101715094446217) (lf 3522869) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751783081) (lf 11275272232) (lf 106114751783081) (lf 106114751783081)) (lf 50032947060803) (lf 59930162274341)) (node (node (lf 10805829783) (lf 3342687) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023577) (lf 14362312790) (lf 66524816023577) (lf 66524816023577)) (lf 1712209) (lf 13355938164155175485482))) (node (node (node (lf 237585) (lf 811091) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 13422362629) (lf 100617059360931) (lf 100617059360931)) (lf 11806208975238779568160) (lf 15101272265)) (node (node (lf 10537345173) (lf 3293463) (lf 10537345173) (lf 10537345173)) (node (lf 7315234853) (lf 12886089792) (lf 7315234853) (lf 7315234853)) (lf 98531217785703672605851654) (lf 122610245099679)) (node (node (lf 10404368998033204142098) (lf 3375425) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691405347) (lf 105565330604086) (lf 3691405347) (lf 3691405347)) (lf 129207314768067) (lf 131407277777063)) (node (node (lf 53328528777241) (lf 3359079) (lf 53328528777241) (lf 53328528777241)) (node (lf 11584834533905444192282) (lf 16107044964) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 132505178595529) (lf 68727060930661))) (node (node (node (lf 385041) (lf 25636487230) (lf 385041) (lf 385041)) (node (lf 89464347826477860678565896) (lf 983045) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197728417) (lf 12765561280206010400794)) (node (node (lf 118207768879251) (lf 3424547) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288719399) (lf 16107315312) (lf 3288719399) (lf 3288719399)) (lf 44535120453701) (lf 12986944728738600452128)) (node (node (lf 4093878299) (lf 3375433) (lf 4093878299) (lf 4093878299)) (node (lf 34638441930775) (lf 12483067962) (lf 34638441930775) (lf 34638441930775)) (lf 14832738507) (lf 66527500755017)) (node (node (lf 8265006124671624773776) (lf 3309935) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860077) (lf 1777861) (lf 7584211051))))) (node (node (node (node (node (lf 155655) (lf 61030076833839) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 3457393) (lf 6644080675) (lf 6644080675)) (lf 68723839311917) (lf 1613973)) (node (node (lf 647199) (lf 17248944352) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 1187975) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545760) (lf 999920078253801626)) (node (node (lf 118208171532435) (lf 3227941) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449468971) (lf 92369177608216) (lf 7449468971) (lf 7449468971)) (lf 48933703852101) (lf 141302345490649)) (node (node (lf 4093878293) (lf 3293515) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835849238) (lf 12483264570) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832738501) (lf 66527500738633))) (node (node (node (lf 873787397950718084) (lf 1974385) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 3473789) (lf 55528894308389) (lf 55528894308389)) (lf 4362592303) (lf 122609976533143)) (node (node (lf 663569) (lf 3178761) (lf 663569) (lf 663569)) (node (lf 58827831861283) (lf 14362402902) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 14832853197)) (node (node (lf 48932092846101) (lf 3522861) (lf 48932092846101) (lf 48932092846101)) (node (lf 62125695688745) (lf 100066832859176) (lf 62125695688745) (lf 62125695688745)) (lf 128107132035269) (lf 7181492323)) (node (node (lf 2214846491) (lf 3490135) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023607) (lf 128656283091016) (lf 66524816023607) (lf 66524816023607)) (lf 14027448523) (lf 1925227))) (node (node (node (lf 1368199) (lf 132507057856721) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 10201636888) (lf 56628540203047) (lf 56628540203047)) (lf 864796144299327646) (lf 66526426767385)) (node (node (lf 10403094675) (lf 3391763) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 1106044) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 918844288368394372) (lf 6376087631)) (node (node (lf 7969822186296669536392) (lf 3178809) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132504104607917) (lf 13422362676) (lf 132504104607917) (lf 132504104607917)) (lf 12175256455500821782594) (lf 13134568226422339960868)) (node (node (lf 14966579355) (lf 3490145) (lf 14966579355) (lf 14966579355)) (node (lf 101717107875993) (lf 131956025983066) (lf 101717107875993) (lf 101717107875993)) (lf 53331750395977) (lf 1071986469458493610))) (node (node (node (lf 630829) (lf 8121024600) (lf 630829) (lf 630829)) (node (lf 8486285992611741450374) (lf 14630821978) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691389105) (lf 1794139)) (node (node (lf 30238650343447) (lf 3195163) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992683) (lf 14630469649) (lf 12684992683) (lf 12684992683)) (lf 118211393167559) (lf 1004422578034032798)) (node (node (lf 120407060603027) (lf 3490115) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834773) (lf 12214632502) (lf 33538661834773) (lf 33538661834773)) (lf 5167996997) (lf 1071984270166769830)) (node (node (lf 87046201075363972919820304) (lf 3211625) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 104466222637226) (lf 15436021862) (lf 104466222637226) (lf 104466222637226)) (lf 132506252353737) (lf 68726792429645)))) (node (node (node (node (lf 548883) (lf 7449927727) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 3424627) (lf 6644129827) (lf 6644129827)) (lf 95507501207548606221221916) (lf 48934106587207)) (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (node (lf 128104447385737) (lf 11275395112) (lf 128104447385737) (lf 128104447385737)) (lf 1597507) (lf 1810525)) (node (node (lf 7895918115861830975622) (lf 3227943) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702699) (lf 105563317338136) (lf 11879702699) (lf 11879702699)) (lf 99135754527527676485877828) (lf 123709890896033)) (node (node (lf 10805813403) (lf 3490127) (lf 10805813403) (lf 10805813403)) (node (lf 104465954168998) (lf 123158187999296) (lf 104465954168998) (lf 104465954168998)) (lf 1695823) (lf 66528037642281))) (node (node (node (lf 303109) (lf 13577312605488510992464) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 3383707) (lf 95119098552483) (lf 95119098552483)) (lf 4228341791) (lf 999917878962077846)) (node (node (lf 1712273) (lf 3178765) (lf 1712273) (lf 1712273)) (node (lf 102816082665643) (lf 15033491552) (lf 102816082665643) (lf 102816082665643)) (lf 42336097181763) (lf 1008927827197264028)) (node (node (lf 88520954929301) (lf 3309873) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446953) (lf 117659019165736) (lf 62126769446953) (lf 62126769446953)) (lf 7969930299079227113608) (lf 7181459491)) (node (node (lf 2080595991) (lf 3359067) (lf 2080595991) (lf 2080595991)) (node (lf 35737953542169) (lf 119861129461846) (lf 35737953542169) (lf 35737953542169)) (lf 13893198023) (lf 59930565173291))) (node (node (node (lf 79790579942186610048679940) (lf 141303419314353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 1089588) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1581121) (lf 12691900407449987383320)) (node (node (lf 29138736029715) (lf 3195157) (lf 29138736029715) (lf 29138736029715)) (node (lf 3020251173) (lf 11275477032) (lf 3020251173) (lf 3020251173)) (lf 47834058006599) (lf 105784551419033653416149022)) (node (node (lf 32437673631771) (lf 3391803) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827497320592) (lf 819252) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206509478091) (lf 61029808365607)) (node (node (lf 8191210140627843104918) (lf 3342691) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105565532782744) (lf 126458870415456) (lf 105565532782744) (lf 105565532782744)) (lf 101553310987325458780586000) (lf 62129722712165))) (node (node (node (lf 1679505) (lf 68726792364093) (lf 1679505) (lf 1679505)) (node (lf 26940786663461) (lf 1089636) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744817) (lf 51133398278219)) (node (node (lf 47832447049751) (lf 3522845) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906250925) (lf 819217) (lf 15906250925) (lf 15906250925)) (lf 127007486173379) (lf 53332690051105)) (node (node (lf 120409073901723) (lf 3227973) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782372) (lf 12214796342) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241787981) (lf 1908841)) (node (node (lf 123708011454623) (lf 3457387) (lf 123708011454623) (lf 123708011454623)) (node (lf 104466155389082) (lf 15704490090) (lf 104466155389082) (lf 104466155389082)) (lf 6107619411) (lf 132507057873069)))) (node (node (node (node (lf 1335429) (lf 132507192090799) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3252619) (lf 11476983971) (lf 11476983971)) (lf 105565801365660) (lf 52232641470535)) (node (node (lf 1695879) (lf 3260675) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 12214919222) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644342851) (lf 68725718605901)) (node (node (lf 13745439023113) (lf 3408169) (lf 13745439023113) (lf 13745439023113)) (node (lf 11745452199) (lf 123155503644696) (lf 11745452199) (lf 11745452199)) (lf 99135754527527676485861384) (lf 9445746397716005191840)) (node (node (lf 10805813397) (lf 3162451) (lf 10805813397) (lf 10805813397)) (node (lf 104465886920854) (lf 131954281152576) (lf 104465886920854) (lf 104465886920854)) (lf 7449747535) (lf 132506789404873))) (node (node (node (lf 1351813) (lf 132507192107241) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 3506559) (lf 1368103) (lf 1368103)) (lf 106115691405495) (lf 66526963769431)) (node (node (lf 3422724115) (lf 3293453) (lf 3422724115) (lf 3422724115)) (node (lf 129205167038635) (lf 15436144742) (lf 129205167038635) (lf 129205167038635)) (lf 11953832472922519257092) (lf 6510338139)) (node (node (lf 101715631349911) (lf 3424565) (lf 101715631349911) (lf 101715631349911)) (node (lf 91882494649641645356941328) (lf 126455112319016) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 8560262142083443753096) (lf 59930162520101)) (node (node (lf 6375596055) (lf 3178845) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119897) (lf 128657222615126) (lf 66524279119897) (lf 66524279119897)) (lf 16040714439) (lf 13355938164705535475786))) (node (node (node (lf 6198790635083801870468) (lf 9445818464107209818288) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 12483338298) (lf 100617059377319) (lf 100617059377319)) (lf 35738222010417) (lf 123709622509769)) (node (node (lf 86321931657363) (lf 3211543) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094042157) (lf 12215001142) (lf 4094042157) (lf 4094042157)) (lf 56630687883331) (lf 123710025162959)) (node (node (lf 50031738740763) (lf 3277119) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187619) (lf 983092) (lf 3557187619) (lf 3557187619)) (lf 120410416439491) (lf 13208364209916567142438)) (node (node (lf 53328528793625) (lf 3457381) (lf 53328528793625) (lf 53328528793625)) (node (lf 11584834534455804051498) (lf 15033401440) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 123709085573325) (lf 59930565189677))) (node (node (node (lf 1679533) (lf 1711436585126035516) (lf 1679533) (lf 1679533)) (node (lf 89462576903014139050622984) (lf 15704563818) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197728441) (lf 12765570287955625001034)) (node (node (lf 84023517546408279781031942) (lf 3293473) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8707709976289488486564) (lf 15704342545) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486430125394151096454) (lf 53332555800609)) (node (node (lf 1286173) (lf 3211591) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608667668) (lf 117660227125306) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 100344827939109294114947140) (lf 57731273498665)) (node (node (lf 123708011454617) (lf 3342701) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504365) (lf 6107586579) (lf 131957301805228)))) (node (node (node (node (lf 1597575) (lf 131407411994799) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 3375485) (lf 29140078338083) (lf 29140078338083)) (lf 35738356244535) (lf 12617996333166656897046)) (node (node (lf 927837191354318982) (lf 3449251) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 12886007872) (lf 1400875) (lf 1400875)) (lf 5570650179) (lf 12839366271999406604316)) (node (node (lf 48930482233367) (lf 3195179) (lf 48930482233367) (lf 48930482233367)) (node (lf 16040452263) (lf 131951596797976) (lf 16040452263) (lf 16040452263)) (lf 128107132035271) (lf 6913040483)) (node (node (lf 14832345237) (lf 3359063) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813337) (lf 119860189937736) (lf 31339772813337) (lf 31339772813337)) (lf 6375989319) (lf 131957033582792))) (node (node (node (lf 319495) (lf 141303419363561) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 139269) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372703) (lf 66526426882073)) (node (node (lf 3422773267) (lf 3244303) (lf 3422773267) (lf 3422773267)) (node (lf 129205167022243) (lf 16107233392) (lf 129205167022243) (lf 129205167022243)) (lf 112713432342723) (lf 6510338127)) (node (node (lf 119307817394313) (lf 3359031) (lf 119307817394313) (lf 119307817394313)) (node (lf 132503030849705) (lf 11275305000) (lf 132503030849705) (lf 132503030849705)) (lf 58829979623499) (lf 13134568226422340206660)) (node (node (lf 12819112095) (lf 3375457) (lf 12819112095) (lf 12819112095)) (node (lf 66524279021593) (lf 123159932829786) (lf 66524279021593) (lf 66524279021593)) (lf 53331750412365) (lf 130307900137643))) (node (node (node (lf 368657) (lf 811059) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 13422862408) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238779502624) (lf 15101272217)) (node (node (lf 702645114753925252) (lf 3408153) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7315365933) (lf 13422362641) (lf 7315365933) (lf 7315365933)) (lf 98531217821732469624815622) (lf 1008928926708973774)) (node (node (lf 87421711769747) (lf 3408193) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691405331) (lf 109963377180726) (lf 3691405331) (lf 3691405331)) (lf 981897982156300482) (lf 128108608413863)) (node (node (lf 53330676293661) (lf 3408231) (lf 53330676293661) (lf 53330676293661)) (node (lf 105016045559979) (lf 983140) (lf 105016045559979) (lf 105016045559979)) (lf 132506252353743) (lf 62129722662989))) (node (node (node (lf 647185) (lf 25636356158) (lf 647185) (lf 647185)) (node (lf 101716168335525) (lf 1089656) (lf 101716168335525) (lf 101716168335525)) (lf 141300197695649) (lf 12765570287405265141786)) (node (node (lf 100615985504407) (lf 3506467) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228259887) (lf 983057) (lf 4228259887) (lf 4228259887)) (lf 48933166964805) (lf 12986944728738332016672)) (node (node (lf 6241361947) (lf 3408201) (lf 6241361947) (lf 6241361947)) (node (lf 31339772698647) (lf 126456320278586) (lf 31339772698647) (lf 31339772698647)) (lf 15906480331) (lf 66527500754985)) (node (node (lf 8265006124671624741008) (lf 3342703) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570860061) (lf 1777813) (lf 7584211047))))) (node (node (node (node (node (lf 286727) (lf 7449960527) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 3482023) (lf 2886000675) (lf 2886000675)) (lf 68723839311901) (lf 120960776175764)) (node (node (lf 647215) (lf 17248944320) (lf 647215) (lf 647215)) (node (lf 128104447402121) (lf 10200743943) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595480224) (lf 122060556427418)) (node (node (lf 118209782145171) (lf 3309861) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243495) (lf 10200973336) (lf 4228243495) (lf 4228243495)) (lf 57729796874309) (lf 141302345490641)) (node (node (lf 6241361941) (lf 3342667) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579116744491030) (lf 109964048269376) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906480325) (lf 66527500738601))) (node (node (node (lf 1089541) (lf 62129856946281) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 3506557) (lf 55528894341157) (lf 55528894341157)) (lf 4362592287) (lf 122060287959238)) (node (node (lf 1187977) (lf 3211529) (lf 1187977) (lf 1187977)) (node (lf 10994520702001000833058) (lf 14630469639) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624729795) (lf 14832853149)) (node (node (lf 84628054252196339615170568) (lf 3178801) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62126769446959) (lf 102265856147496) (lf 62126769446959) (lf 62126769446959)) (lf 128107668906181) (lf 6913024067)) (node (node (lf 2214846487) (lf 3178841) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136297) (lf 131954818023496) (lf 66524279136297) (lf 66524279136297)) (lf 14027448519) (lf 61030211084387))) (node (node (node (lf 1630343) (lf 141303419347153) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 11274616837) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 864796144299262110) (lf 12691792317210438467608)) (node (node (lf 10403111059) (lf 3473683) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 10200743953) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1630279) (lf 6376087583)) (node (node (lf 7969822190145161576584) (lf 3211577) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607913) (lf 14362001460) (lf 132504104607913) (lf 132504104607913)) (lf 12175328513094859710530) (lf 1892455)) (node (node (lf 12819095703) (lf 3514795) (lf 12819095703) (lf 12819095703)) (node (lf 106115288604825) (lf 14630715482) (lf 106115288604825) (lf 106115288604825)) (lf 62127843418185) (lf 129758144315562))) (node (node (node (lf 9887797121271134814212) (lf 8121024568) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707362447494) (lf 15033171973) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691389089) (lf 52233044189267)) (node (node (lf 47830836387863) (lf 3244315) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218155) (lf 14630920282) (lf 15906218155) (lf 15906218155)) (lf 127007486189767) (lf 1843297)) (node (node (lf 120409073885339) (lf 3539267) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286629) (lf 126456051843126) (lf 33538930286629) (lf 33538930286629)) (lf 6241755211) (lf 127558852591782)) (node (node (lf 88521357631641) (lf 3359083) (lf 88521357631641) (lf 88521357631641)) (node (lf 104466222637210) (lf 15436054630) (lf 104466222637210) (lf 104466222637210)) (lf 8265082710607389065360) (lf 68726792429613)))) (node (node (node (node (lf 548899) (lf 110620845065368920025317422) (lf 548899) (lf 548899)) (node (lf 87650737709102135901454371) (lf 3473779) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187757) (lf 52232775721031)) (node (node (lf 1695889) (lf 3195139) (lf 1695889) (lf 1695889)) (node (lf 128105521225897) (lf 425991) (lf 128105521225897) (lf 128105521225897)) (lf 4765294659) (lf 53332555817037)) (node (node (lf 7896026205551422750854) (lf 3309863) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879702695) (lf 109961363914776) (lf 11879702695) (lf 11879702695)) (lf 99135164195684672269221896) (lf 123709622460577)) (node (node (lf 10537361557) (lf 3178833) (lf 10537361557) (lf 10537361557)) (node (lf 104465954168982) (lf 12885721152) (lf 104465954168982) (lf 104465954168982)) (lf 5436465227) (lf 62129453998121))) (node (node (node (lf 565253) (lf 13577312605488510992432) (lf 565253) (lf 565253)) (node (lf 92370051022980) (lf 3408255) (lf 92370051022980) (lf 92370051022980)) (lf 4228309039) (lf 122060220711062)) (node (node (lf 1204243) (lf 3195149) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 819207) (lf 129204361732267) (lf 129204361732267)) (lf 55530236715075) (lf 1826911)) (node (node (lf 84122774184073) (lf 3326257) (lf 84122774184073) (lf 84122774184073)) (node (lf 91880723694654925561987088) (lf 119858042454056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560226109437932765320) (lf 106993846205060452603936802)) (node (node (lf 4228112411) (lf 3391835) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023605) (lf 123159664394326) (lf 66524816023605) (lf 66524816023605)) (lf 14966972619) (lf 61030076801099))) (node (node (node (lf 79791760533807327459983364) (lf 9445818464107210014928) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 12214255621) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260921) (lf 15101272279)) (node (node (lf 29139004465171) (lf 3227925) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009387) (lf 426001) (lf 4094009387) (lf 4094009387)) (lf 56630151028807) (lf 123710025195735)) (node (node (lf 50029859676187) (lf 3440955) (lf 50029859676187) (lf 50029859676187)) (node (lf 8855301943827497287824) (lf 15435874356) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 120410282221763) (lf 13208364209916567371846)) (node (node (lf 1318945) (lf 3375461) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 128657893703776) (lf 1531963) (lf 1531963)) (lf 101553901283135817486237712) (lf 68727060930667))) (node (node (node (lf 1286277) (lf 208915598770268) (lf 1286277) (lf 1286277)) (node (lf 31339370061863) (lf 15435874309) (lf 31339370061863) (lf 31339370061863)) (lf 141300197744801) (lf 51133398278171)) (node (node (lf 84022336846697872777953286) (lf 3178785) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12684992677) (lf 1187940) (lf 12684992677) (lf 12684992677)) (lf 127008023044291) (lf 53332690018385)) (node (node (lf 120409073868947) (lf 3293509) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782356) (lf 12214829110) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315529805) (lf 62129454243941)) (node (node (lf 106113677893785) (lf 3506539) (lf 106113677893785) (lf 106113677893785)) (node (lf 1548349) (lf 16107110512) (lf 1548349) (lf 1548349)) (lf 5839151171) (lf 131957302051020)))) (node (node (node (node (lf 1597573) (lf 132507192058063) (lf 1597573) (lf 1597573)) (node (lf 93469629776035) (lf 3449251) (lf 93469629776035) (lf 93469629776035)) (lf 103916332482716) (lf 52232641470487)) (node (node (lf 1433759) (lf 3293443) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 12482723847) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033746499) (lf 68725718605853)) (node (node (lf 31337759301653) (lf 3457321) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819226795) (lf 10201366552) (lf 12819226795) (lf 12819226795)) (lf 114912455614661) (lf 9445746397716005126304)) (node (node (lf 12684894365) (lf 3227987) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 12885884992) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 132506789404841))) (node (node (node (lf 1613957) (lf 141303419363565) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 3539327) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405487) (lf 53332287348761)) (node (node (lf 5570207763) (lf 3326221) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 15704342535) (lf 102816082649251) (lf 102816082649251)) (lf 11953940559313576148996) (lf 53332690001999)) (node (node (lf 119307280507017) (lf 3473717) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751783085) (lf 128654135607336) (lf 106114751783085) (lf 106114751783085)) (lf 1663051) (lf 59930430971941)) (node (node (lf 6375858207) (lf 3277149) (lf 6375858207) (lf 6375858207)) (node (lf 35737953443865) (lf 131955757547606) (lf 35737953443865) (lf 35737953443865)) (lf 16040845519) (lf 13355938164705535475754))) (node (node (node (lf 7379382255801213173892) (lf 9445818464106941382832) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 12885426181) (lf 127005338443943) (lf 127005338443943)) (lf 35738222010401) (lf 123709622509721)) (node (node (lf 10268876947) (lf 3227927) (lf 10268876947) (lf 10268876947)) (node (lf 7315267629) (lf 12482723857) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 123710025162911)) (node (node (lf 50031738707987) (lf 3309887) (lf 50031738707987) (lf 50031738707987)) (node (lf 3557187603) (lf 1015860) (lf 3557187603) (lf 3557187603)) (lf 129206509461699) (lf 13208364209366475784230)) (node (node (lf 53330676293663) (lf 3506533) (lf 53330676293663) (lf 53330676293663)) (node (lf 11584834534455804051482) (lf 15435874404) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 132505178595533) (lf 68726792478797))) (node (node (node (lf 918828892453732484) (lf 7449862207) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582308) (lf 16107044869) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557105825) (lf 12765570287955625000986)) (node (node (lf 87421443301523) (lf 3359011) (lf 87421443301523) (lf 87421443301523)) (node (lf 1433647) (lf 15704662122) (lf 1433647) (lf 1433647)) (lf 8486466157489704943750) (lf 12986944728738600517712)) (node (node (lf 2214830107) (lf 3227975) (lf 2214830107) (lf 2214830107)) (node (lf 1499191) (lf 119859250413626) (lf 1499191) (lf 1499191)) (lf 14027432139) (lf 66528037642343)) (node (node (lf 7084274890716363292816) (lf 3162479) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504349) (lf 12470404365078690807826) (lf 1957999)))) (node (node (node (node (lf 1335443) (lf 1080995317913600174) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 3391869) (lf 55528894275619) (lf 55528894275619)) (lf 4362592315) (lf 12617969311018801217558)) (node (node (lf 139273) (lf 3482023) (lf 139273) (lf 139273)) (node (lf 58827831877675) (lf 13422362631) (lf 58827831877675) (lf 58827831877675)) (lf 6644392003) (lf 15101305051)) (node (node (lf 48932092846103) (lf 3244331) (lf 48932092846103) (lf 48932092846103)) (node (lf 16040583343) (lf 10201530392) (lf 16040583343) (lf 16040583343)) (lf 114912455614601) (lf 7181475939)) (node (node (lf 14832607389) (lf 3408215) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136309) (lf 123158724870216) (lf 66524279136309) (lf 66524279136309)) (lf 7449731143) (lf 131957033582760))) (node (node (node (lf 581639) (lf 132507192074449) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 1089553) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309487) (lf 66526963769417)) (node (node (lf 5570256915) (lf 3260687) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 983047) (lf 837765199746654370) (lf 837765199746654370)) (lf 13490495683) (lf 6510338079)) (node (node (lf 6789122479188201341064) (lf 3408183) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607919) (lf 12214255668) (lf 132504104607919) (lf 132504104607919)) (lf 58829174300739) (lf 13134568226422340206628)) (node (node (lf 14966595743) (lf 3408225) (lf 14966595743) (lf 14966595743)) (node (lf 94300641436780481776779288) (lf 14630551642) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 53331750412361) (lf 131407411765419))) (node (node (node (lf 630801) (lf 679987) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 14362001413) (lf 127005875298467) (lf 127005875298467)) (lf 11806208975238511067168) (lf 14564270233)) (node (node (lf 1237015) (lf 3424537) (lf 1237015) (lf 1237015)) (node (lf 90673421238059478307651620) (lf 13422960712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 113812943986883) (lf 1008928926708973726)) (node (node (lf 102815008792731) (lf 3440961) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286643) (lf 117659958689846) (lf 33538930286643) (lf 33538930286643)) (lf 1053955576194228418) (lf 131407143297191)) (node (node (lf 53330676293657) (lf 3424615) (lf 53330676293657) (lf 53330676293657)) (node (lf 105016045559963) (lf 1015908) (lf 105016045559963) (lf 105016045559963)) (lf 123709085556937) (lf 62129722662957))) (node (node (node (lf 253959) (lf 210014103650366) (lf 253959) (lf 253959)) (node (lf 128104447402149) (lf 1015813) (lf 128104447402149) (lf 128104447402149)) (lf 141300197630113) (lf 122610379350171)) (node (node (lf 118208171548823) (lf 3522851) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449485359) (lf 1187960) (lf 7449485359) (lf 7449485359)) (lf 57729259987013) (lf 12986944727638820388896)) (node (node (lf 2214830101) (lf 3424585) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947558) (lf 128655343566906) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027432133) (lf 66528037642341)) (node (node (lf 1335331) (lf 3375473) (lf 1335331) (lf 1335331)) (lf 35738221977645) (lf 1810629) (lf 7584211023))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x219c3218ac9078e2b346e0c78715dd36be6da8ad51b7e21a4321863f159236bc56f4dbf873e2b426deccf510e536ee42c88570f961fdc6dcc86f1b6f33d443c4db595fe17e42ff8aef15a2361c4338d7d815a029c3b687851af936ce37c88731b6332344df4daf8ca202b405480a7028e05243128dad8c0214b26d5c7f90e4a1d3a6d4c63f1b4f1e2c4324da586a20db26bbc4c71aed368e05480a7072e0e941dd8ad51592040432981469b43040468a4d9f8c8622326cec22518a9366e1128740913b277c44e8d99946221e26cbc7cb0e79365611f87509b27172c37b4d919462250650b89409b1f28c46c6ca1713bd362e05480a71b1304041e181469b0f02a40538397076a2b246c2c101028d360e4cf8a211415360605480a7072e0eec0a38ac89aff08941ba4d7d8a6a2b7a6bdc0e90c3935e6196882e9aef1fdc3a74d758ff621e26b9ccd90e7d35c635c86f69a6f02ac0538397075234da6b7c25f0ed535b612f87669913107c6444d6b8156029c3b6878705362b326b4ca3712c3116c450c8a112c1359e3fd8d658d7221e26b1cc191a9d3586211837e9abf09b44174c199832274a6aec5cb1059356e2e588329ab31dc44324d578eda21926aac4b30e79354e2f7888a9aa31f4c43a4d4f8fa621c26a6c37f194e25026a5c71f0f9a1dfc39e488f9436223a61bcc37011135261a883809a8f1eec3db85690a8933ee4018cfa9a8b03441b74d4390061d426a0c3f108b534fe1d7835307e20db269ec79915bd34ee12c8394915b22b40334d3995a22bbc57f863110ca1e1456f865f195e2b2269bc29904b22b5269ac799077a2b32446c3bb10d1222e446888a9a6718c44324d3189a2186a697c40310e5306e39e8c1b13a527ee044880f118226e44fd4981817e056a14fc29f054a19dc33a815302ae150c29e8c2e882b28644c04413882a01c42094d2d8e3a1c7c5f2881117d5228e4398a1d114628ac6144d2b878234a612c82989a4f2064692c25d0ec5348e1e0838c9a0b13c46824d218b121fca68fc81910ad34760dd81c7090d346e1e38d1983ea051a68bc6610e3133ce2738760926733cc4994d158ca618aa689c6d50e2134463fb887e9a1f08d413c4d0d875e21a2685c4e50c55342612883909a0f1db43b34d05902e1d82681c41b10f93406274862a99ff10a46624cfd94e61f4c5354cfb884621ea67cc2350ec533de4378cf598ea2872679ca21122933c631486af19df108c43e4ced98ca186a675ca1713412676516899c99d3315c4e74955811210cc45f89f912a9339e268874e823f047c53d8a4b195f0ed443449bb8b2632ba461c9bb1137022444d88c299cb0fe41eb4ce399b221e2670c5ed0d6219da661c4a309e9047e6618a5f023e29ea66fc77d10cd047e06f864514b6047c62e84e914de219c3b88a6a9233228448c4cdd901621e266dc87d19b331d44e74cd799aa21ca637c02f005a31ba66acc191269334e3fe8cd18e3a1d3a667c71d0ea5333638e87fd0ede1d42665c7d30e85332621a838e998f09643b14cc58d7221f2661c63d14f533064ae8460997f13a43b04cbd90f232ee63a89bc997300b4015802902560dd446eccad11b932de1408482996b0c6c04e4cb3995a2572658c6bd0dfa32be2ca8878995b28844994cab8d9e18a24e8ca2113a132a6616891291c3271c4704ca798c621ea652c4e90c59328e1f783e69943200c3ab493d927a28b44ad4c9f924e238e50c88e2993b21f42d0887a993702240ad88bb11cb286c4724c9998b624c264bc7ff10f132561a38488922f0fcc439489f913e245a649c861126228b45044c918db215643454c8f8d5e21e2646ca21143d322e12c839099131ad443e4c878d5e18a2642c6af10f9320e3fb876299031fdc43d4c7f8ab61a2a63ec69f0d0d24ee450893a98f70d1c14c4c7993aa24da63bc72510061d3a63aca2d145531ce348887298e3133c3a74c6f8e3a1d02486ca15121931b61ea894b9146252a635c61b0b3e21e2634c02d00560dc2633c4e918b931964d08c63942e28c2630c4e90ecd25de50a89768d8317b436084d70c35317e4518a2b10f53176328862a98b7228c515887c924327e44904c5986a60fe41b64c57945a276a62ac71d0e7d044e1a88a2b1462228c44e893112b625041b7845b02260e02629c2f9054d31464c08a1912d131162da8c44989f0af43e44c4d8e3e1f343db4c4b8e3e1f4c3da4c498e3e1f4c61287b5188f28744f3ca2d13cd311618f809c98871fe45e64c4181da03ac61f49e1940e278261fc243048a307e60f8010987b05bc34349d5913e275261dc0e9070130e63e187c905e615f403b4c37917630d60338891912222ba619c7f90ea1222e44580109863156c3e34c2f8022019c4458a19115930b6516893c985722e450c898e985310a443d4c278fb630962018870984713a43134c218aaa12a260fc089111e286c45d4c1d9176022260dc86f183322745114c17894a1f0260ac3c5028d304e080862a98231ddc4334c0f89d2303612c876698171dfc4334c09874a21a2603c77710c930165a7877716a5300e1d78b5a98032d6c1dc8b2497ff2ffc5d7863f17352ffe31a8639173d2ff65ae863916bd2fee5fc8b5b075e2cfa5fcc39f074a2d0a5fbcbf717ba2f943b78bee97ef2fdc5eb877717b52fde3b8877f17c52fd65d886351795) (q (ReplayFast.packedGroup 6 0x13ca27ac04709e9016602080588bcf02b42f345eb815a17aa2f4c0ad0bd1037601980dc869702ac1a5434981560d221a7c0ab069d07de05481f683fb02a40fe40558082015202bc04100ad0b2e1658c5283f302a40fc4c45808e3112085c04302150436021810c84cf01141334263808a098a087c043021d0d36055834c846700d411941fb815207ea134c04504d109960228264898b00dc2624231806a08c2117c035045d38ce0548e329b7715e46dd4ebf85c20d3275ec1df075a116a75dc07508313ae602981469d6f13c43b54eb58ee238d2759c5590f813ac60f7848a9d5f16dc2d488569d5b21442d588589d5713ec4164ea98f0a2192753c63910d13a962ac86829d47156440d87c09d43014c2994e9f8ab216e274ec7711cd13a6e1ce8c3a9977359465d86fc93db281c4f64e998d5e1c4a74bc42f10f53a5602981489d2710542a24e9186da24d650b893493d328844f44e8f831a1212745c63d10d139d631f886891770e5c43448af9cf2201c04488bb143622bc7458e749d1b0e7c4344e8b8fb21f5c0334e898c8621a2743c63d195d3a160e283e69d071fac3f680769d03191443248b99172022273fc54d0f8139f62dd86fc9cf7144c28a848f097139e634d8e77881621ca73ac87110de102c204869900cd39ce185830906fd39c62188e6f8d7e21f2736c0d108160dba735c18706dd39a631f88649ccf16b43e048b580ce26e445a4e658c722192731c6c31cc317b430d4e5f8f9e21c272ec8510b06215a502c5cb1b8a35924e1ca05140e270a72dcc8d133d38a6714882c9cb335d467a8dcc911f223c008496f937225ba72bc39710cd22461978067112224a272ac6990926019c25a88b112db28544b64e5385fa0bec1bf4e5185760f92727c85f1af525ae50d896a9c9b084c1184e4b842a0f92724ca2b105d391e348886e9c8b33d44384e4384861ca43a84e418bbe1c4a71fc6b51c7b200c43c4c2b8b9e30ac0444e3b857a0f9271cc643025138de35786269c6b0e7c4334e33837206340fc4e31895616ec2964dc38fb621c24edcdc313b538be2ab84a89c5b220c2f288569c5720bc714c871191a28023f8c3ed07ca064461c47ef8fde01d43f84973943225ca713c73f0e8a1c8425a4e2584b20e32711c2591a4535e63c18d789c430d6421483d69c3f107c5ad444584be0e52221c445012e110a70ec77b10c9386e51189c10d3621cc0c086f89c3310c470bc6cb10f938566e28c28994f21746f8887a93bf329c4ef46b78d6e1bf42c8861a9c2711d4231838c9c231dc44334e0f887a03f41c74e0d8b06179a505ca0b10c132d60228cb49c170d4c1a88b589bdb08946f68d9c9c0f2b0404e4df98e3a1c7c5f048b9943222e26f6cc7906d936ee252855e99d31d3c674873c9b0721846c1861a80d301a46fc8aff15e62bbc6f686090d1a1b9c31a86b91b7621924fbca1913ed36ee5818aff015602a4053808b150a1db43bf87850f0e2bec56f8acd1b7622246958ad510d20e5c1d48ac90cbe381a46cc08901de22fc4fc88d89c130d4c1b64e07828e0524061810e9c0b277c50b8a311ac9380e3e9886e943f20b450f8a009c03306439f49d3942e274a6ffc9a5138e28d443c4ded9bda2bfa46fca1711bd37c66f88a329bf7108c6fbc3511a5e0e646f94d9b8e3a1dd46cd4dc78fb6334c6e3886e9bdf288c4bfca1712fd37b65718daf0156029c6fb8dfb1bda21943b68da31bde2b6c5798d2b159a1e4456f8dfd8ca2308a6fdc0691b5e18c431481011592190c6fcc69f15d537d634f80689bdb37b46fa8af29bef2b546df8df71bdb01a46d7869f15d637b44344d958e4a200c6ca4df795e62b546df8df59bde219a6f9ca2312820e024a1c963128537c64f0874e9bdf1dc45774ded8c6218fc6118ade9bd72b240808ad49bd3106c2434de788520e026f2c02109de042c3174d8b9b162b526c9c3c70901362e6df8866943f288450f4d7d89a234f630d874f134727844d14c638e3a1ff44d0c86110f2318c506406d8c66364a034caff160636bc05685f9015201a403686ad0e322bbc3468d7d1bc22bec3ed886f1446285c4ef80ab014e1dfc4d08ae31b4636fc56d8ad51b16189c56484c7077a21946698acd0c8a2bcc69e8d2a93432bbc2fc806900da1ab46d780ad01521c646be8de115f61dfc581868d15ce1f6c4378a23142e26841cb80a70bda219431c863d15be2b240a3814901be180429684c71bc71b0c3114de191062b6c57f83af15a135f657f8de10eda02b42fc80a915ce2c0c57780a70d1a35f43c28c0b0ee2180456f8afb15e614cc26384e915c61b0c2f68af710de288c50b89a10c36188c31e80df02822b2257bc0ad01561f2c3e9885310222bda6f0c86715fd377e12987629bbb012c13c4d879b7e361c56a4ddb88360e3250fca1f10dd37663fd8dc51ae9375e5038a049bab107c43d4dd38f9a374638f873e917b22f40444dcf8fee21526c8c42906b221f46c883809a6f0ef469b8acc938b271c4e24dcd8f9e21ba623cc470f6d36d66da86f89b970fe44394db5933a26f26d7cdaf011e022c371869f0dc936be57f8daf1b6a2b5458186af0d1a36fc6e58afb18162bba6e5cdbb1b931db44334dbb815a02ac6dd4dc798ae28726d7cdaf15fd37164168a2b9456370e51689fe9b5f1c045758db515aa22246df8daf10d2) (ReplayFast.packedGroup 6 0xe3a797c3f51e5b08841b64f2b8bea17cc0aa8c1e9e53105445649b1876621a214fc94f13620a7c1ea4f27914228da792c9411df12686392880313413c8e51788789e43169c2f34f1f885a10ac61b489581a622544684f1d82ae30ba78dca2f10f93c6646788b09e2f029405086fc95cf2b9c00e80190036269278ac35313313c1678281589e271ca426d4f1188562362787c8d711793c364cc8a2e9e17078444c88f29e1323c40f04f038e423c0a783c8ef03c1326620f8c9914313c164728c1c9e071c8c60f4f0190d23bfe77f83b9075e2c8a77fcb2907662d0a77ecefd074e0ecc59f4efd96460e7c5924a1987e2286277dcefb177a1b0c5d74efb8d6a1ae45d64ef986b20dfa77bc2af0f893bd65e98691178d3bce2d485b30a653bc620e83f308b13bbe15e87f09ddb18d459645c38b92170c61b4eeb81d21882774cb690fa62d92773cb310c7e2caa772c1bf03f13b8e18c831d042d3b8612e876a99972f745f58df919953b7e5ee8d4f17d53b7615e8e830f853b6e74187c09db3026c2d787c9142e0afa76bc7950ec13b562d985af09513b4e02380430c553b465858e0d16113b3e0ef86fa9d8b16cc27b4d438e4a350a70fce1f1d893b3620f842916b5387e43e8e0d1c3d1fe63fc87b49d9707140b84ec99bf23b1e3e9873c9d8b2dc46778b589c9b1c7c39e4aad955a2fa43e98bda9c1b10a443e4ded8b6e208436fc0970dc51b7636f80990db9334e04a80910dc5310e41e88430f812b065608ac5958a18fc3228b14958b2e7c3218b0e95832f4c58f864117512a56261852c950b2a545424abd8392043a55ccc43179d2ad63c1878d17b92ac60538056955b1f3c3ed8bd8955329f457f8076954b2cec5c18b5514ea2f72550cbcb0c862c5a54aca95175e18f458a4a9d820e0e3a54cc2e10f852a5631a864316212a464fc863514192a3625284c114812a266e5886f0fb62d32542cbd3177218dc58f4a81806600dc3034a7996962d1c31a8b5494eb0fe43ed8a1b14e333544384a658d122904039817094ab011c022876a8c3318641c14a418f82285c3fa4a2d96da273410a838c94431e344334a1b844a316250cc353075608941b64a178f820b9c3e443b783be0edc2304a15844631524e1c6fb138620ca509c7751bd928463bb886a941f1dbc669402594f20092506ca611419282e52c8a0a941329445044a079502281a4fcca6913f1273653e89cc939729d44e549c994ba27224e3ca4d138d26e652289b8936729c44d949af94da26ba4d6ca49135926a652a89a8934b29944d2495994822562020c0310081027601a8e4c80b30c3470640578062016202ac03100a9014601880568073027c01c404d813e0132027c09f00a100e601c804e809b00e402640518072014200ec01d0139006e00d809c8033006404e4025957a0092506caa50049282e54e802494132a540124a07958a00924fccaad00492736560802493972ae401249c9954200924e3ca91004926e6544802493672ad401249af956200924d6ca8d004926a654c8024934b2aa40124959950a0092049c093004902460488024808f011c0124045808a0092020c0410049025604a80248087010c012406792b2019a008c959002124be4ac892e9223256448840899372022244bc9b9112d26164dc898491eb26e447a48db9372236a455c9b9115522ce4fc88b2913327e444c489593f2225247cca1511f1224e50a8892933728544d44905942a241246bca1511ad233e50a88ce91532854454472f94361cba4c1ca1b1305247650d891c9207286c48148cd9436233247eca1911f9246e50c891a9213286448448d39432234a4c4ca171311232650b88c89333288450548eb944223aa060ca210181265e51089ae929b28844a64967945a259a462ca2d1189258e51689ac85bf258c16f48c792c6231a0c5c963031525464b189508b47271c2d148f7938e23da476c9c711d923064e388c0917f271c45f4995938e26ca4c6c9c7134915d6503857490c3284c430498b942221824c4ca0d10c1259e504886092cb283c430472f93921cba492c9cd0e5d23fe4e5872e8bef26642fb48fd932a17da47dc99b0bed23e64cb85f68b4726342d14575931215d247bc98b0ae912864b384a091db259425042df924a0b7a107c8fd041d23ae47c820e919323ec10748c791fe083a462c8f7041d062e476818a918323ac0c540c1918a030245fc8c9018122de46380c08113230404448b3917e0222033c8b700cd22c64588066913322cc03340119132004244bc8970021225644a80109127224c0084ec387523a2a6e3c76f1b8d044e1ce81129d8318e470e4ce98e3a33a2620c03b188130fe01e8c3e9bcb00746f24ca18e4a3282707c3c31c1d36763ba8d9c9d7f18d468640f1807603c2199c0a306650cc60518330866b028c19a41e1814207820f2c0a103c9078e05081e281a700ac069432f81460cba114c02d045108ae016822a81eb00ec07a40ef807603ba079c03b01e5092601e8248848f00f4123424b807a092a126c03d0499136601f84d889bb00fc26e44db807e136a25ac02f096912e601784b8896f00bc25b45cd814a1732027c029009d0136014804c8ba302942e845cf814a173a028c02900a112ee01784ba9c9b0b8c7264e0d81563afa661c0ad1c19314e0238cc289ef011c27b44f3808e))) (q (ReplayFast.packedGroup 6 0xec458f8afd157e29ec1cb8f31177223fc11287e706e630d444c88f1183a23440f080d30be21ada47fc3b317b91ece1fc88711b961a6473c85bd19d624d42148b6d163e15d457e8abf14f610ac216841b06a63cc45dc8bdd044a1f9c1b98c3511323074468859f01a602c431045bd88522db458f857515fa2afc53d841f085610b41fc8a231c363e8c6e588710d32249461a45758d5e1ae47a28bb8896f1af47be89bb0d323c2c37e4039885200e457e8ad310d2219c31a86430c7e1df45708ac715ba3d44578403987f20d4c01c8a23126a0dbc50d8a27138a287463a842b085210b433288e117ba219c31a86430c7e12dc3be878d00c61a6c0bf85750c7e16f437d89bb185516f632186350d5e2d945d88f45158a37f458c45a38202051225bc42910ce18d4321863f0efa12dc2baca8715262a8c54f8f51156512de1fc8a23126a382410d8a1b06a60dbc7978c69144e271450e8c7512962894215842d096e1a643748fad186a22b443c83d9183a246c40382a8896f190c20f842b085a12dc61a88f1183a078435e89bb0df512de321841f085610b41a983f9096e21e426e85bd100e1bec7b58f0889bb22cc60e88d11ed6034c05b80b313121ec41ec44b78c7e190c215842d06a60fe435e86ef1166226c60e88d112e23dac06987d7001a02dc05984b713120f643d98574807310ac216835307f2372c73c88710d32093401c893518d23824797836f1436086c61a88b5113225d446888e10dd21bcc5ee864301a6003405b8989000a307443386350c7e1df426e88ff115e1eac43c85a31469238650d8fa88a17034c58f80b70162194c30e8bb8849b2bf47aa8aec80730d4c01c824d005600a453d811f18d2190c093c93911c2049a126c039049a3a2455f424d807228c41fc8dcb1cf210ac21683cf049a044434c88710c861ba45428ac110f21fdc5ee8aa50fce2fbc61a8c1d19ba3e445f2424d8cca093449b889f126228c44a783f910e2372c34c868d1cf210ac21688690a1621e44578beb122224963f38bdc922328c443c87f7129e1f2c20f842b085210b43328353113223a43e1829d07b2056c7d780bf12cd142e215842d06a60fe435786bd183a30d41688f8107b10936518894f1b961a6473c842b085a0d4c1fc8e091e5e3eb410d8c35116a0f6460e89230d7a0aa44578878807300e41268b1f1eaa2c5a01cc50b007209d453d450b957e09d631a8868807328c46b287f70d72372c34c83f910e239e420f842b085a19941e7850b0c6a18cc5ee8aa5044a286c3f38937186a227c4538929183a00e41998cdd04f609d45f2876d19f122ae10d8c2e8a171ae44a7841f085610b41a98fa51f4630d479782d112620f644ce815b0be202e430e424d849a2ee47aa8bb0849b107c214841b0a16093454d8f331525142e52b8f33149d0936518894f1b961a641fc88711cf210ac216866506a626047d386e910f222bc12683d905a230d445a8c1d124627cc3ff82a90fd208346498a1a849b21e420f842b085210b41a983f91f5a24dc498889f12ce3ebc11087e705ae3ec40ad800b001a3ecc66e88ff124a22ac488824d0a153ece04488bd11fe22a43a6850a9f63239c47488a9121a22cc66e850b041609327d7cc35116a22644858929183a27cc4748cdd0ffe056c19987e900160894398824d04ed3eb61a98f2f06de226405988e902b53e9e2148fad085a10ac20f8e7907f221c46e586991f4e3e8c61a87e71f5321a45ee49819b961a641fc88711cf210a47d489811f5b2db47aa8b649f5328c44a78dcb0d320fe44388e79085610b41a986e910f222bc7d483d905a222d444c892305523eae005800f0bed3ea62158429085a02fc0ad88e711d222a448688f9116622640078cdd04423cbc16b824d126e227c285c27704ea142c01c4981929e107c215842d06a63e947d38fa3186a0b444c083d89f4728c44e088f11f4630727d3c6af1e893e9651889c111d2238c45988ef0d7a3e8e4dd81e10df931b679782d118da24c27d0c20304553e7e4f0896498d71b246354f9d8d9233b466e4f9b9e622cb27ccc2a907b1165637c88790dee073c2ca8485091222e417588ef082e05d40f04f7d8d7a3df27cbc71f16a13e565a987fd169d3e4e5a887fb16a53e463ca8cbe9f1f13a43b54f8d8e461c844474f8b979a200c5e74f11885a3c427c4c93f145e0e0443e8c8781be321a7c3c967139e1cfa680c6591a013e162ac87c89f071fec5f54f8182961a1a7bfc2ff061209da24ac49513313c3e1c08e731e1e03c27bec9bb0ded3dee27d86fc9ef32f6c3fd8bd89eef3c5c78586f89eeb20bc41683250b853dce15987c29ee306fc2434f6f803a00640224f6d86de05e41eb4f6b91ca247415483d90166056a7b4c3231065145602585149ecf08943a24f6597e21ff45f34c9b860a326a7b1c5af1b753d8627487951ebf20443b04f2f86a63cba7aecf5316ad3d6e2fa88929eb30ee44334f5787663d563c388669ea73d3459e4dd98f9a172c6ec4f518202319a7a7c42d10f93d365ef8f4d0f0e2fca7a6cf3517e53d2e5788ab3186d3d263c88ba09e8f13f427d86f69e8b194c7a1c1010c513d063958f3f8be6266211cc23d0472307a79ec79110cd3cee2e286f69e7334fc13984589e6f37f46338cbf0b6e0724370432d865a116279ac3b310cd3cce1e18f318202) (q (ReplayFast.packedGroup 6 0x3d445eb4f6b978e3d545df4e078d221ad46e58c6d99ea21f205cc1ad0172056a46ec5bf099a143a07ac0f511ba2cc2499c35307f2372c438857318da31a40be818707ae0dbc49a894e91bb20a41d98bd2905320a45e9412b86a60fe46e588710ae624cc6348183030e39b446e812a98d31a7444c89b69267088479782d7126609ea414cf55179503d633283531eba0fe441480f51596291c6348e0710fa28c45178935191a25346e58e7910e20f5c1ea869905a222c44678905167638e61cb8acd1dfe3bf41da8b051c72219431a8b2d1e8a3cc436d86d90876007400c8f19803626b271cc2d11e32034c1b982031c713c6600580b306e638e639b822a9c0f2cec64dcefd076a3dac5824c69948e2b2c1a983f9013e31a443e8a31145e24d4646894d1c120dbc6e583d707aa0b3410180b30d3222c445a8899120a248c474822b02b6353c04182a898d3027c5458acb06a60fe435f86bd18d2288c50e8935129631d41b783d707aa21ec0598c9a98d3372c3748869167503d61a983f901ea0e6c1d983b10aea21f45188a2f126a25341eb83d5191a0d4c1fc8dcb1cf221c434c82d1124329ec57e88b1119e2f7411283730166034a47ccaff1e8a3cc436d86d90876381a3d8c01b139915d65b68575163d03d6004809f86a60fe47b640098cca0d4c1fc809f01ea288c50e8935129631d46348e091e5e0dbc1eb83d5198a21ec43e821b01660c1435f815b11ce23a4467892101a60aa43d8898911f200247cc8afd1973190c65740f58cca0d4c1fc8dcb10e21a64636824d01ea21f45188a2f146a237c49a8941129a27146348e0906de0f5c1ea8c35116222d410d80b31f5a26444678923010602140d681a501a60aa41c087cf16da190c7cd40f59b963c643748a7b1d1a293a04fc66506a60fe41bb8cb91446287446f8935129631d46348e091e5e0dbc1eb83d5198a21ec43e821b01660c1435f815b11ce23a446788d71242034c07a82a90f62262447c80091f32028404f8e3915f932e6332835307f2372c438869918da093465c887d146228bc51a88df126a25344e28c691c120dbc50d83d707aa30d44568899043602cc7d68991123623440418085035a069406982a90f9e3e6c3218bdc9f371bf4094804b0b9d32e66e583f90d5e1ae437486ed1e3232e452f8f4514853c666e586e91e3221a455f4f6d9cf2288c50e893512963db27ccc6bd0d7e0d4c1fc8f191446287449a894b18ea0dbc1eb83d510f6033464d4f198d7a1afc1a983f91b9621c434c8c6d186a22d460e89f31e3221ec5188a2f126a25347d683d69e330d4c1fc8809060a20041ea87e9129e24d450d4c6d86a631b24c0cf1901a520a67ae898110522cea79dca27138a1be2658c6991e7520a62148b2508363ccc1cb83b5160a324c2148b25160a3dac20f8b2915162b2c215842d08360f3c2c88a23143a289c6758c75138a219443c85950d321a6c7988b2d0d6f1adc658859f03c2188430d88ef0be2234c07746b7883e10ac214842d1166226c479899303c21bf441485cf0a06188430d80bb1e2116465928b051ed62a2c5238acb06a60fe46e58e7910e21a647cc8879146228d449a8ceb138a3cc45968591119a30d416d86b68b2323544788c1d03c216427ccce79164a2c147b58a8b148e2b2c7988b2d1f0a30d43f38b329f0b23547d18c1d19d6167c7c0c6210c3602ec0774f6b8d5e1ae47a28b2c9e6710a4592841f0836332e7448b29160a0f0c4348c938c6a3e6a35bc3730d6e034a615cc1910e11ade05885f10c3912de61a84b71839164637e86b70b2217c4077862093033d741e7803907620ecc1cb841f085610a4216841b06a60fe453d8a7d15fe2afc57e8b6d172e2c7c2ba89811926288c50e8a2713a624d44a58c75138a21e43fb8a2d0d1a1a943538f31199601dc5dc80630c662ea4615889b12e2264c5ee822506e605fc37d85cf156a1f6c7134ccb87620ecc58f841f172e10a45b68397085610b420d83cf1e663daa516c63116da2bfc7988bb90c662ea45ee822506e6032c30384ab097e383c1c7838d01f228b44e6825f04b6332c7c2801a9ed715d457e8abf15fe29f453d86a50d4e3cc403b8bb9059218cc61a8ba918563072799c56100ca0ecc2148b6d07622c7c2ba8879126a107c5cb8afd157e2bfc53e8397085610b420d866506a60f3c35380771e622ee43198ba9185613741b9822511fd30ae43c88070ffe2fac5f787ed1855137645984dd11a2002c0694f09868a216267cc80317c9324e2148b6d163e15d420f8b9715fa2afc53d842b085a106c1a983f9079e372c73c88710d321f2c7988bb90c662ea45ee8edf044a353c3f387db186a22644568bef183a234448d8c2b146228bc49a894d06e6034c00580b31f3130ae43c8cdd0fee2f943ca88510ec61f0c187834504be0afa4c0cf5d079e00e41d9842916da0ec458f8575083e2e5c57e8abf14f60e5c215842d08360d4c1fc85bd13a624d467587b3143a289c63a89c50b2a1a3434c869b12222604562c3b307622c7c1cb8f3111fe2ee411283730196181c255838f0e86037c42d861c8f670e5c1d983b10b7a33ac49a842916da2c7c2ba841f085610b420d835307f2372c73c88710d3224444de8c750f6621e24c0c65f175226044668c350a16295e1108372930323c460e81e1124b16fc37e49118766) (ReplayFast.packedGroup 6 0x228479c4f99840e0aa27c2c32309013db632a8c229e732fbc79c8b949ed72fcc5f88f538766288279dc63309a23cce3a7885b0c353cbe34d83fd10e512e625c896d11613c964e08e1b196222b2773c3fb1abf1f8c4384d45999a1f6c6af8c5481eb002407a88891dce2d54591886710ca0e5c77e83bd1a893c4e19982d707f621c2783c79110c93bb63ec88709dcf2c8c7898b549dbf10f47d34e398cb23d0a6f8c4a50af213126a2cb0714f23e647a28101087a10ec7d78d14993736c437d4c939e76372a562c8a9116124460ef80d2899313244884aa99f6e078a532c93506dd295e66a8dca945b33541b749219016133c6f88cdc922317bc30d48f9991a3e22414cf4515c11ece7a28b6a8b8702942e144db8fca12d224dc49b09b51ade1d88d451e5e30d22dec41f10f916462d385ea87eb0d4c1fa8a56813f299401ccfbb0d05002601c8b3b1ea600241cd8b6d07622c7c1cb8afd157e29ec5e98575013e2f1c77a8e071b96106c216842b143a3cc463a8bb910f217b47818bdc813f00e459d8f5300122f4c1d883f906a6027c5188a2f126a32344a68dcb1cf21a642c88fa912420f5a2c8c03901ea3d4c4448b3b00120e6c1d88b1f072e027c5178c8d1b961a345e9869907f221c473c8a31126a274c57e8a7b110a0d4c20d87b3145a2f741128d2d0fce0dcc4cc88b1016e137646780d2813f199401c8b3b1ea603d4444800907362f4c1d8857516da2c7c1cb8afd157e2214412844d07f20d4c43e8879083610b421587f7013e372c5118a1d144e274c49a894b138a164451686a50d4e3cc45548bb9059218cc5ee822506e616f445c84dd131e018c0bf85cf0df516f61a288790fee21f420d8aff14fa26ec40386fb17d6073c741848105ca1f0a2c8c87d085610b455f83531e0e0dcc285c22517b9027e01c8b3b1ea603d4444800907362f4c1d8857510f21fdc43e841b16da2c7c1cb888507f20d4c34686990d3623e45dc809f0c662ea42858a2313a624d4516450b97ba2bf455f8aff14fa29ec4388edf0f961f9c61a8fa50b1a33745f287950ec61f0c10a82611c1e3dba04fc03901ea3d4c4448b3b00120e6c5b683b1163e0e5c34688f917722f4c34d86990aea21f4215842d083621e457e8abf14f611341fc83530f6616f47c28a2713a624d467588cd186a2714110891106e6142c562400997a62cec0048ef51b96288c49a8a1b17b900e601c8b31076620a201cc039076a0ecc5828a8b15963bf41cb80f51ea622144128889089a0fe464d809f165e1a447038dcb0836288c50e8a271e6224d44a58c75138a2cb431a86b6813f0ecc5238acb073e0ed477e839707f20d4c04f8a31145e24d4646894d1b9639e443886990b223ea41eb83d51162233c4828e388b232c1420d842d08563cc47768590813f0ecc64d83b5160a2a2c565839f1dfa0e5c41283f910fa106c04f8dcb1446287451389351296271464986b790fa10ac21683531efa1bdc43286f91e0e3e9445c8373120623bc4c781e100c2018c0bb85cf07b21e147d0409f90fa10ac216841b10f22c145458acb0d321a6c7988b2d0c6a16445118a2719d6271435b886480733d4c1fc8039146228bc49a8c8d18b2219c438873716663d4c01c8a2f191a372c34880091f3500e67a980391e66331443d887d165a1abc4348cb910ce18c477386e9160a3d0c6fe8dcb164a2cd4511874b1e4900e67a98f6d0d6a3dac004c039013e00e40044f6d9eaa38347b64fcb97d61c7c5ee4fc987e23af279cc3f11e713f1e31985cb00da060c37e47d18b8e1f444164fc582a619da7e1c6770ace19f27e0c4db0c453efe07786229f7b1dfc5994fbb838a1a227dcc1e11f6f22cc4794fb584c21daa7d9cf431631096e12d838c9f63063c06280dc9cd70d4c1fb8e6a9f5b15cc61a4d4586a60fdc6a24fa387b20a743e140f59eba03d47d18b4b16921a445918b551f5a28bc646891716863c4c432886714f2190c31f83971dfa2c1c5a28f991e8a040462e843b087a3ebe2d98cca9f5b2d2c5a486b510fa107c20d8e0d167e2d547898fad077a219a7d6cb4316aa2c1c43283c31f313ea61fd887105a20f527d2c42d0856307250ac7e71429379e1ac8de69f4703d45a58b2316aa3e947d18b069f4b2d545918f131eb221944338b4314f20e5c7d28efc9f4f10ec6654fa59f323d1421d843d0db2332a7d1c3bd1d113e667988a789e271e1c5a64f03944628744b186770cea055c1e9859b1e062622788c5770bcd332e5688019003a006c4e3459591e6069c0f040f581ea0f3c7ae8ccb1e222cc459786911c0e372c20d842d085210ac20f8a1d144e2c9463a89c516762ca45988b2f0d6a2a2c5658397076a2c1464985949e23332c07a8f5d07663c445e98e07178d3c4666583b317a6332c1cb83ab07360ecc1d88f5d01ea15d4215842d08360d4c1e78bc71dea29ec55f8afd16da2e5c58f8dcb144628745138ceb12c631d44e288790b2a3cc45dc85ed0c66262433a86770b36127c0ab8c1d117a3c4444789771e26188a665c0f51eba3e645988b2f1c0e106c214841f164a2cec6658b309f3320a407a8f5d1f32381c5e38f9b90d2219c31a863f0eda1df45d68b9d1e6e2f02783cf171efa1be445c817f1e0d3e662148f6b0d22372c511893514362f747b6c86910ce18d4321863f0efa2c5c5b28bb11742)))) (q (q (ReplayFast.packedGroup 6 0x30941144eab8ffa1dbc38e87db1e9a21e45188a3313a6375c755873c9e9b1ff43b7871d0fb63d347ea8a0313a61cf427e8f9990ca2bf27a6c7fd0ede1f6c7cc882d1e9a14044328a7a9f3300fc3fe876f0e3a1f6c5018a0113fe274c6468c7518aa1cf4637886f10e221ec16c84b30312276c7b5cc351e253d3601f87fd0ede1c743ed882d105e171c27d873d139e275463a8a2510f621bc43889db1e26062416a8c3493b71ff43b787db060e0bf466689db105d3ce60e0810a9e271674689c1b7183930ce1c0830707052386066835706dd227e029853084f71c9461940579e9a027c07a80571a26209413d4515803600740214057813e03d41e785150826220c214841b1b5e227c7ab805716d9227e04f80f5079e145420988831b5e10a420d8b6500af227c02b88e0913f0f3c7a685150826027c44f80f49dcf07d40a44def8d8a337228acf4d013e209407a851504f6344e32e88e1963e3d5c58b427b8c62107c21583b10cb609ec470493b90221d8a28ac41f0a2a3e6c5cb8f55171d14567a6841f0852106c04f80f51106145444fc8831b5e107c215882502220ec402a889f04f6286c79c8bdc913f04444418daf07f217947738a231462372c438868d0f961c4438d8a810d5e07cc0f688790fee215419f834500ee130c54a86070b66006406e45158a2a344c7aa8dee84f70ec41fc8353126e24c449d889f129628a46e588710ae63ce453d8afd17522f7402582251a9e1e243f3827904f63c4c4938929123630d40be8f9907b13ce67aa8f039e7a2e82773c3b1126a286c5ee886710d21db43be863d0a662f5c2748bb09bdf2db47e68b1e9a270e5c1d9848503ea2c7a62fc5dd1a252a96322863b177124ce362887880af07d41e1848905d6105c0cf819b0e3605242f280568f1f178c38d464d83ea0f0c0a44515971e2d947e68b16895b030c06e420d868a215204fc0f51ed604ac59c809f041a2cea24fc203059a0aa2106ca8b148e2b2c1fc83530dce083443e8fd3193a1abc2568a23143a24d44a583d507ae052c0d888bd120a127c77e83b5160a3d1459686c318fa2cba24fcc0b06da080c166822a841b0fe41a98a31145e24d4646894d1b9621c477383d507ae1f843ed817d113222d463488d1120e19bc4c4820d04560db41b983b51fc5027e59d809f093e18c432e8caf1609127e43b86af083e2ca42148b2516720fe428a83b5160a3d0c59686c3165e07d459c869f0e2616ec24f8871144a375c7de882c893f127c59c4205840a08aa04fcb3b167214541da8b05072e107c5948429164a10ac216841b1516291c56586e7079e19345118a1d13a631d443c87ff113626ac3c784f916661dfc43286471266027c59785ed1e05027e34f809e92672ce459987db15162b2c43c87ff1f4a25ac20f8b2908522c9420d8a47079e1a3404f8b2f1fd21a541138e26813f2ce443c87fd166a35d459b87f714922b34707838f071a03e412f8261013e15647b7478f95622cac7e7878b1cca2cb235bc78b1cc919362568b388a2b302c59944ad87f221c424fc7db16650fd662f8a1c865b1c9c4c4421b840e09da095cf6b01ea0cb424f8f5307ea086c35b812a84373d4c28a412b9ea604ac57e8abf07f20d4c3268a23143a24d44a58c7518b20dbc1eb8fd3193a086c0d884ad183919367a989330257145435b812a8a2b1b0c3278bb882570fe41a9812b144624d462c836f0436193c28a86c9177104ae3188afd14f61b9c32d865d17522c7c3c7804b02550fd624f8f530d5e2a941fa83b107362c7c5b68def0d8619326f7c49f1ea61abc1fc8353178e23fc50e894b07ae052c63e493395fa29ec3738932954b127c7a986af08522db41fa83b1163e3d0c5dc86c3093e3d4c1d88b1f11fe28946eb841f172e07d443b86af178e1a7c38985bb17ba2ad44cdc7db105923fe1fc88710e5f1f6c5ee464d9e862ee21fac49f1ea60f3c552432d9ed603d419683f50c621cbc7a9864d0d6f0ec432e8b1e8a2b10ac2168afd157e3e94256c8bd15fa2afc53d863107f2196c32e8ba9163e1e3c06686b711261f842e384ad10e237bc28a472f93622fba196cf9b065a3ce45f743f59ed60fe407a849f07ea21f45178c8d10e21f6c47f864c87eb19341cb83b307622c7c0fa8b1f08522db420d838f02022ee457e8abf15fe29ec1fc83530dce2f7455a82250fb621c45118a1d13a624d463a8f6707ea0dcc2558bc701961a7c303464d879e2884552449f97de0ecc7aa8bda87eb17b4215842d10f235d43fe87ff117a266c1fa80cb0292050c02b80df09f2193430e899f191a372c7738fe887eb3e941fc835307ea0dcc10d82251fd2372c5118a1d1312258c397849f0ce93fa634a86971e3d3f9e50e89630ce93f964a88a289f4705f47d14fe382ae054c0694fe183ea1c526e9cc5f12b5230e3c18dd28d9b230c3664fdf894e16b42794dd3844a374a7b5cf6b16793f7636b86d51edd3f6e6a58fd999b235d27ebc9d512c93f5605280a310613f4e2158fd1900221ea7e6c1f5078612126d7cfcd015202b46d7871a9f9f07d432b8d889e733e6c5ca841f1eb221f45188a37126a3ce27e6c0a9015a1c627ddc7fb10f53ede13d827905f60cca7d7c7cd0e793e9e32b8f42865b0cb45108b96865b107c1968fa19e4e21f27cdc3b307562e5a196c3f10659286650c8bbe9e73) (q (ReplayFast.packedGroup 6 0x4c0234a55802629523f8c0130fe129f60098e8280ef004c03b4a6d802630e2534cc8d133221bc73c8e5494c3161c2624a5d8d8621e2526c7990ecd292632f8140948b15e42ae45a3832205c2037c7f70ed500d62c98d128067039c365861c80630f0421a8e24804f087c1aa8370802f0f041c9401582120e3a009ca4d006a01bc53e83970c62009c0198031002e005400983af07660ed45058a49148a168c530406f94fa004c00a8017006a29b47aa8a4900de302c012406f80de18c40138017002a004c5408a5d0c7219145068a45078a4002037c027002e00540098a69139a2a443218a45200204041e1806e94af295c62c500b903a402a202c7e7080a21c2836c8110f8141ae0e0810ca0d31b0c6ba506790721c5a832c797198d0ffe1ff822706e9418e26885ed0d62186a830c5ed0d8634c282fc6c710f9417620580d106e9416e3648cdca0b325c425a5057890a12044268884a0034004013504d8bda413282ac80310f540063299000a0a712bc3908740a0a31774427504f914a0132826c6c30c39412e361887c806b005c0098015139a21a400b8015002600d482589b2806b0e5c00b8015002627344e383b31492009c018803504b2355c14b504b802e005400989cd1ab229b2824c55910261f02823c6830b6e1f020d5c1a9035621f21a6c311069941161e1904382023322820c1010cae32aa81fc7cb184940f66c68d42a07732344ae5039878607d4240503784ca0e52802c1b712a93fde346886e9dcf07b43894a618c62005c00a801314c22a4431e8ee7148929661838a589e5b0824100836c94b30bec22c4037816230ba013ca4d006e29840138a69200a296475f8a7c9bef172c4184a5187fe3cb2089c3ff06da0b4c22c4037a00a044c5228027006e03fc037c06f006600c432981411fee18a201bc027022629148028a5914a201bc01b80330062005c00a801303f6108c32986070282281c34680df1bed28fe15d83ec9477241411549a58b3a1d3a013d00514b2004c00a8017140e100c0898a45134a283432b8a5106a20e6451f8a3b006600c421180270702037c0a081cf08b6257c4ad893518ea0dbc43d8c9d205602c47874027880628fc51d8027127e25046468cad12be28c46128d2f06da350422d887d10f6327416d857303060bfc0d58c36a06b195c3145031921a0922803c31f08913506201845891570884455441d873210746a04a81806e00c43cd9006934b29440898a4506a2401452c8399002e0054009865d140e100c540868d0d3e26942f689cd14da34bc511893513120db439988668227005c00a8013139a40c453481130d1a40d4530863d0026005c00a8caf139940d601b80330c9e181a819c87d193a1b32089d03114d2005c00a8013139a00dc0198113134a1a7c3038631195d044e8028a5914a2108c8198017002a004c528900514b233bc0898403140d40ce8188a6914a2005c00a801306a2401452c83990d8628343278a0711f234ba818c017002a004c65c89cca00b29f48028a4ca05b098c3b5500594a2005c00a8013200a26b48168a6ca05f201c45c502d8f0e38d2815c431070206d443e50298fca3d9c813c57110dd40960598158a04705b43434d5f8812357a072c43101ca0e02773c3c71dcd401652880370062005c00a8013006a40941a3900514d2408c4e4879b0bca0a54716852f063a1d7c1345005a04a005c00a80131d1a18fc32189c9148a1e6c8025025873e005c00a8013004a302c536502394da0e7c810c78510cd40161e39004a03f1c746c1501d8ae631a2773c03300623b9a80dc4910a894066233871492a703b430e440d9132254c2065017905a2194280874e9cdf10b4737501588be060422c501384ae404619d8320a01f095421d8392a01b089c1b64e73885e39cc43d500b85761f0a804c1f50911401601880352009401e2f28534a00b0d1c14d50038e421c8c4455001806600c42d14a7194e20dba093c12706e13ffe0a48145037607ea2c8c5310b2214d27fec229004908e63a980e704713fee4b38a1c9ff316bc3444ff7837e07ea7fac3bd10d137461138dd09fe701cc03887f29347268c3a94ff189aa135c60f4fef82ce1a227f6ca2310e13fae2f285329fd3128c27b4fe387ce0b941f64fd783721c4a180c301040e0a9a7e6c403075608947cc4df388460d446f98c249af31e0c38f87fb0e7a35e44e88a009f33274c49a873f1ed721741b64f4d837e07da755c5650969371e7eb873c9a8b2bac00d801913f1276e343868b033e15ec03b49758e460d544c4476f88121bae3f3887088a31c8c1aa899884531f6c38e876f0ffa08a443d8879036e276c375874f19d2371c4ee8d8d005e15c44e88c8d140631544388fd5105a20bc0c482d9116a22b44dd8451125a22e419782711c222afa375c7fd045221ec4ed88790ede1c743ed8eab0b3a1bac5018a0113a6323462a873d18de21bc438848f0ae2062416c8d451e9a25d426c860f1f313d362b8896b0969351601f8f6a8dd71ff411488790b3a3aac01f887b13b606dc3b7871d0fb63f5441688b91136263c4bc8d450e7a2754512886f0ada1bac2e64d458b3a123c2b584d90d721732114c7fd0ede1c743ed8a31145e28cc4e98d8d191a375c62a873d18de33346a2886f10e23f5441782d9040215c417d8189186a22d44948907065e) (ReplayFast.packedGroup 6 0x2d4a763c71f1d8d436e5a08359167d15ee2bd855ea1b33fec43750d78d161a0c0c98170a1ab031c0b850d380d2006428a50d18b4a15dc2f550cf81fe18a2866c255071907f60fd81fd032a014c0a250cb80d20aec3f850c9856a431e0cd8418a18b13943134a0780d2006c00e8019140d430e3e587c1155943060e38c44a17f014c14d50bb80a60a62856c31d15dd3b26084862895df01a4577412b84d604aa6bcc7cd1af10e8e1d190ac9ba31e9476447d58faa374284cc069031e01da02bc26b00ad3fc601f8ff09afb1dec6be4df3873237ca7dcc0a11f713d2e5378f4aa1171c7c8454a51875629427fac63d1fe9237631988dc9db316dc76c4a158eea285283bc81920ed00d605280349e2700fc789500f8782403a755c4911d5522362d6888c9e73031c79c508f8a62169c29a49b380d2006c00c801d136541ae034801b003200745054cf399e629527e6c0c720d529560348019003a006c52a4ef9967609645f24e8381ae032265ac06919692bbe00d8e8280d301a45774e9b88523be26fac4031b4b0e646d24deb9e5e3c7a6dfc6b50d221bda6c3cdbb0d0535ee3108c65198935ae00f80dc9a070fe45384aff8d5e340a575c6bd19b92b8e1fc887095b718646bd4acd857a1f0a564c4031f9a3fb2054c2510719029e3218d58811f116c23082fd066102361a8838281171c8c100873e80d7203443d83071b5d01a6047808d0116332c57f80a915d632e4564806910ca219c31886351b0e2b8a034caff00d22b6c035876d0f0e2b341e380a71ad51bae1fd86ea995324c41b64279870632a413c4d3986a23a6a69bc02101b9303e6de887a95e70b5419849258d7a249256fc6bf015b109c43e4069815a34dc56f8ae315fe34e40344adf95be2bfa053c0a704612b7e3b687870ee21e145668af3181e2b7a69bcd3715fd36be38e87509b4718d44324d8184be08cc10b4d3781522bac43388650c6218d46c04d3587723d523efc7df11592b56211871d0eea08fc4ef875081571a4467b8ad4814f02ac053829b04220a6257dc29b053208441184ad58d6a33ba446c4a709e902b656a80a915d602b40538aff074a219c434876d0ee21e14318863515e62b7c29984e915c502a657f80a91bea02b44468adf0cb61c4c6d780a70116023c6f586e515de2bec6d18dbf15b62b548478fcf15e62b2469a8d3695f7223456f865b1bea02a40568713011e022c6f586e515de2bec2748e1115e52bee4468adf0cb602b40538dc90a65223657f8afb111a2b8c6d1909910cd362e1a8836e911b2bec03486390cba22345644afb9b5e029c56d888315fe2bec3c590bb0c8a18e45648ae31f9e362a85dcdaf15b62bfc4418da715f536be6d786310cb62bfc85d8adea17b21f40d9861ca1774264432432b874a0e12193c327065542e620d8c80a16f200474b4c6b933a31d463550b5884a42ce406887aa1630fcc43850af8b26168441650ad884630ea855c55b0d050a163b58761050a1e8a853c5370d0537ae05680a90e261b3c8534d81874a36041dd8deb15c542a616b8458a14f01a457150a3872a0a141c7509582de0faa81dc7d30e7d37863f2886e9b8326442e74c1b8fb6306a6bec6391af92c0e81d845a95ef05bc3444ad186a60ec450949598bda3c3482540698152378457989590c7a18d431c8ac915d62b7c5778069212a1db43bf88631b822bec5668fdd15b62c0c57b90a301be429c56a8df315a1429e05580a7214b09641e28298a14702a4053808d0116023c0a38141078a032c6658ad506a2100c53850a1885e200443f509f98ea325a84ec0cb0c0d426e0a481470186043a4acd09d12b142663c28aee92b3426456f8de115e6182405580a9014e022c84d88690f220e5c69b8959159a0a64564802104b2043c0a3509d8eda426e6f0909515e542666f08af321321db484a50999bc22bcc30480ad014e14cc29a84a310d2256605580a9014e0234045808f072e34dc56481470292030c087895904be332c14c83b3159937866f08aeea12f1d0442e8370a12b182405580a9014e0234045808f10ce21941cb863d0c722b2456f8149028e035c665810f075e0ecc56d8acd0f3234aa849c5331fd214d2848c4f7094e1f02847c883211d37863b8886710ca18d45758daf1bc2423e57d8229160542361a38850a1171f343da461990be1862844c8a108b1421e15e87c69fa31dfc4324f3385fa3f4211ccc57133a3ccc30d86211016216c2f785f104713cce62b899d1e65421631d8d7ca1071b6c0b58686a10320741148b66a0ff16240cf80769eb717cc7ad47698ed20c3c429507d98ce37f40e486d520e220647c84f058cfa19d40d7817d1e0941ee4e989351ed61d0283cc5e50cb61c4283bc79720eb095c3b14d558fca3552839ccb10dee1be42df8181186d41c656a801b00320074504506f868e2162800d00110e6407e3748868a00328a445088690de2116a7fcc87b193a06ac17f8c1c9fbb1794441871a805f00bc016874493eb019c4fa87e89edf1cd47b54eef9ff21a1a76ecac90036007400c89b89db70d4480f49db86a20e641bf432b865630da009c01313b53b4e0098fdc8a2b004c28a4e8380263dba72ac0131db9344e0098eee8127004c0494cd38026334a61cc0131db5024600980908087004c021409580260252022c01300892a060098ed2808f))) (q (q (ReplayFast.packedGroup 6 0x43043b14e8583963a12895c0690d521aac03b51298c6634c2893c87f2243363c6d7511d8d4a1a2215fc7c70f820c6415f49a980d2006c00c801d1351446e2d684a70ab943c60118557058131863cc8c60a1df041c1ca50d583824352423c715108e1c4a70ac7cf16a129b638f8d4f0fa6380c404873f1aaa062416c8899186a26dc60e86bf0d8e1a723c8cc7515fd11b615a87c287a3131c71b428d96aa11b4318828d10ce1db41e88b070c8618f43228e1516962d1c5a290f1063e2d3465f8771169d0f465aa846d051a219c31883d114da2d1431f878b0ef61e4431c8b4b16a62d3c5918b4720ee43c2536c3d116aa11b414688670eda18c453690ef221f2d3c3b88b4ca2130c4442950f19996443c0e38628a1df01a465f8c231a020c7c0e5910894db0f445aa846d051a219c3b6863114f22d346058f550ee22d4c5918b4f0bca014c83b8535199618140e381bd02810f465aa846d051a219c3b6863107a22d1453690c514f217645a68f550ee22c8c5a7805309ce14ca536cb5508da0a3443383d1168a1db431885b71de643bc0298b4f0efa2c8a1e8c76d0f161dec31c8b53169e34145a3428d96aa0a3404c809b1c2a2c1c1e88449223601a4146809901360f442248b551dfe385458383970c62342c0298a790bb22d345ab8a6d21e2139c5a7822916a61e6c29a8605098605240a281f1071601dc1a18298a1e314cc296879b0bfe221c8784a6d969a2d5435785b70b6616bc779852d152a1e6c2558a4116a6169e7ed8b5087a32d541468e15160e02641cb863107a23bf488b85a7168a014c27286271de61e6c5365113a2262d4a2d3cb551c2a2c1c318863f169607d436a8627169a2d5c27885a7169e1c64114888316a50f465aa828d1c2a2c1c1e8911b968a18fc31c8b4b168e3b7e36a8f4487a310d45a08b55051a385458383970c62106c6858b4714f207d42ec8b4d16ae446c2d983d107163b7a88dc7190e26220c346869f16a6449c54443d188361abc36885b710fa2d243b58a2f0bda2d3c64689970e3a08a44ac8b531fba1a3443983d10ced3b7e2ec81f50286051c1c880d70c0a180c029852b0e263f743cf8ed504be0252685c1011a15385631886430c7a19145a58b47168a1b54862428d96aa3b7c1cb863116aa0a340e581c7037a18a40a38b470c722d140298eff1c1e3bf2146c39716aa332c65a8311051a10ec1c88eff02022d1c31c8b4500a642ec14c8a6da23a2d4a146c311062e0c7c1cb863116aa106c59f8efd17f210dc5a08e1520ee2d3c85d8b450c7e2d2c44181f509162d5c5a683ef22360a341498a6d0e2a1c6c357884510fa1f0c5178b51191a353a536c06907de1a3435588a314da43a2146c069051a0bbc846823120fe105c01180db14c2181a88dc29102920bbc06d8416a1771e6c85d51178c622d545a38a790c7207d45a28053213538565aa8b53223644745a28e15222d44763cc91129c2b01a45a98b5517f2218c1cb8631168a18fc5a581f5169a1e745ab87db0ed613bc88e8a81042e08b414681470292189406d860300ee1c4c2bb85bb0b061f0470a87fb16a1447606b80fb0285446e3b19113969e2d341148b5688db2d54432846d2239442607d851488db442418f846d168e2d54432876d10d2444c6658d052245444e5aa81cb038e18a488d8b070cb2444a88dc3bb07522d0c21e8b3ea213446c8848b4e9dbf2c1c1dd83a916863b7c59f511b88da2d1c5aa88650eda32fc889cb450f0a2d3286ec3a9167d11b65aa886508da442488d841b0fee2d3c8898b4b10f628bc646831f16a6205c66581cb037a2d345ab8b550f0a43745a2868d0cb61794389511396ae2d5420d87f70d7221fc5178c8d063e2d343bf90dd16a61a3434888171692332c875c1cb03861a1a236cb5510d2219488f846d0f9644845a591230c120e5c3b68b55083643bc3b1876121d6220c5ab9113167e3bf41d48347160e215c71681f50b4e13cc2458cb5094e0fbc0e1868b10e2449e5a48a1d18ea412a889c76d0ec610f48898cb4a1d72fe48758efea24311b43e58b5510ca1db48848b4f21de1d8c3b08b5708362d546628a2f191a2d344378e470f0a1a345a48b450d0e139c0e18cb4a21344845aa446d96aa2194434911f0eda11b48938b4b224616ec5aa90ef0ec61d8418d85a71996442421e8cc71dfd44260e186b916aa2cfc5fc843916822d5c7068a35138a35c46df868d2211449e3b685e5168a1dec3c88b4f1646331c59f8bf9224b220c846446d96aa21a4432876d109e214c2368bf91dfe2cfc6639123969e44866ac8b4ca23f2d5488ecb5322371dfc5a651199212240288bc639168d44560fa8718a2271db45aa8761198e139c59187911689409633d867503624092888c79b10b1443e36a86d7199544360828090a217071c06451098d0e2d22788c5a51e21441e5178c28a20b10a41ac838681ef03dc0485103903a20545a7822916a544060e481cb071d43fe1708348a1fb01a438481f314fa215287dc2551a4543e605e8158a1ef375467a90b0a1eb09843b150f39b6e380a878c7110e2a17640de8ccaa1df072c3b1876121db16cc65a50eb998e2cfa874c80316a1439e365887d0366188a674c4d1100633a2872c5370f91438e85890e199ea16f286fcc7512c621f443c86750616166c4fd50dd90de380c3ed8b511022) (ReplayFast.packedGroup 6 0x5c48fa8071031a0b0c1468d8123f61b6436891f8a3f7007c313871323f347848fb825107823a540868390a3ef00245938f5716f536063cc8d80a3eb063c0b851f397fe2ea45dc863317a547c604c82670046007c262807302e23bba8f7c35319c947b6388846f0e25478e3928750a3b7149c28c8626957b2af46fc89d31b1a1d042a54abd946221f22a5cbd917622f5c5d084d118ed0d3e3a08dd116a2089459b4267869e106c255876d0a961b642d786d1210e099c3cd879723c211965ff886484cf3bbc2a585af210e1db41a786d90da216a42db86af02ce0f8c04d801f0836476c21a8abd08ca21f451889d304ce08648ef91e284cf1db425590870bf6181410b82670f2a2ac40a28a8523d721948f4cbeb17ba3b1c5f9446588d2119442a51db8136008c255876d239201d426285290f2a18148ed51e397d62f745f98bb917a640ec66c8cc48a970d3c777816707c6008c20d84ab0eda1a0c2a585ad0ab216c42d284c50a4e14a43ca879b23c61c4444191e7a3c2479677f8866a3c701dc01184c5083612ac313860523b610d48ef91e0a3b7026c04c841b089222240fd885505d2085c1c58a49150a476c8f0cbeb17ba2f945f9905519b237428efcefd10cd33e667c8beaa3bb2f644018bd6a3b73bfc43551d990ca2fca8ebc86517d5475643e8a3113a621945f58dd117b947261a491c3911221528e0cbbb0d722f528dfd1c1176146f65e686b917653e0e5db86b917a137e66fc8bd90e4a2f5a1a7c0231dde46f42a586810b4a1314293834f0e221c4c2378886869f3bbc1f183df237a16b434080230a9613140b380770a4e189c29485b10ab212ac8ea87991eba3e0c54291bf069d11ae5dc86b917a50d3e04d809905ea085c1a7846508d6097c84d4f83955a474420d876d1f062ab48e8841b0eda472414691b90d72470c59882251795474659c8bdb17de3d5c5a951bd9dde0f7c0b383e30136106c25590870d061abc36c86d1237a149c29484c300ee46ec20d91bd0d5e1db455691cd23a247563cf822d05ea0a0410b51d1955a1abc20d876d0f323e0c54291d1043221f451889d30e8a474e5fa8bdca3a3007c10b82f504be0d3c232846b157a051a7c1cf83043247243a291cf90ca2f727c1c2f5064621f45198dd710ca3e0c41751cd97d22f6c38f91cb90fa471e66c873ca37b1db43ce87a304a6085c10c91bd238e2fcc5ef8bff1fa1471e8de91cb139e472463a8bff238d472e55691b90e8a2f645d08bcb0ff628128e4c9cf18ea21948e3cfbb17d546f65db8bef17a218d48de51c584522f328e1c74523831ae45e551bf84221daa8dec86517dd46ee5f88bf317da3f6c5ef51b997722ec45db8d4b176946de8db8bf2a36746cc5aa51b797e22e645ef91b5875e302a8d9cb3f16a62d345fc8c0aa3630e5c1cf839120e10b5616a8c68a35f21bc41691ad8ada31a28d5cc3f06fd3ff67fe89aea353071c0e083eca34f0c6c22451a58382031c08751a380e601d420b5115910644528d0c23d100b20143a8478f91061e3a8cfc33b233b10ec244519b868e1e5c14c4adb933e24fc56d51999dde36ec3445197902620548695195875e219a68bc5e51a2d0416082862e9e3b054c78e516189d245828c9c31b04c543be00c826121dd46461fc8ae31fca0f5a7d9c6310c863eca8c7c10107860e4a8c6c6512189462e12a8394a31309541c9518781fa0e4a8c2c55b0f81460e201845aa3030f145588140a2ff042421e8394a2fb271437e517b89de1daa8bcc3c1191545de21a83e6a2eb09641e0879722e743047115171862221528b7c5b703960c7c00d516d903a206c869516b902e20648695169920a22c2844d0891451459e27784f10032011a8b2c01d0032006c506419580e606542f48712a2c71d8c1308cf2a2c31e643b2515f9562051a8aec815067a214a8adc3c703ea050a65eccbd0df545663448683038a1b8a8abc30f069540be404902ea2330f0c6644ff9909a210c17a474d8d0e1a0c0b3855300ed09b62018a5908b20db4089826d04924464115403788461d3439380369f5b100c4af8a231462350422d8c251a5e0b5c7fc81831f5932ce22c8cb306d945568aa8b0d074a2c228aac3bb07522d6a7a6c71b1e9a1c4201bc40307320d4443d8a31145e28dc49a8941191a22841bf83811a5e3094089836f1e5a061c2b9803698f331e450d5153900622746a151518d5629f28a7c2b90035212e4258714a29b10442078076a29714f461b4c478e3e353c3e98c469953259c6545149886a0e324fdc87b193a27ea854c2dd2151451e4098815003145163e087c70632204c78c5143a2862ccc3be8bd6a2871dc43c38b34a0ff2f7c3c38b3c80d301a483f401380d2004a769c0691da5145603485149cab01a472a4d1380d2344a61cc0691871006e034801a803301a400c401d80d200723f8c0690fe129f60348a7c80ab01a402a405180d20142622c069188901de0348076a28301a41f283e7056a059c03b513f8f2a205c2738764a27b01a45778019003a006c0238764a2771c743b8873c9b0b0f146c2513980d21a9c3528076a26f0ebc608414d9162053445e503b8e3e40ea89ac2ef046144ce1e28f30a2630eb447047b180d200743d8512f88462e52896c7150e3216042f45067919a23c241bc83720cd3c66034801d1e31430603483910ece)) (q (ReplayFast.packedGroup 6 0x4734133844321d6111c3b691ed0a4e14a429284bf245e02540218cd322ca119c3d888650c7a34644dc51ed9be21a240b88071057d47368fd8442a3972f749048bf2a3872d941d48b169a8b02544e688650c7218fc8b286cf1a89469e6c790549b0f30f46c386829e5b00642d78af684db3cb4136501986a6464252ac81f14a911a62349018a00f2e0c5aa835307ad3ebe6c78c76957b0d4c1f883d68887099c20d84ab0eda43ac221919902de361c3418abd086e3ebc35784ab239a1abc25591c29f5f1abc36c91ca957b110c133919902de361c34183df02ce0f8c875841b09561db47d78449200e469c04d83110126128c25f84c100ee0bd48f68abc99b7200c4404abd84321abc3b68abd241a46cc6018cdaa41b1e5c11751ed8d9e1dac90c91eb911221543ce51e9952221927d7c6af083612ac21f8faf239b1b448e5c01d23953ebe357841b09563ebc8e1d1eb19a612fc8f94faf8d5e106c36c8cb521a648926c3cdbb094a0252221d0eb04ce110c8e18faf089647a46c345a7a39a46ec43e8a2f191a28c44e98cdb241a483c1b38b550b4e2d328f4c6af095646ec20d876d10fa28c451789d3191a483466d920f06ce0a327d7d0eb095610ec7d786af23d23ebc87591ed0d5e106c2558f838eda47ac7c191f3246a48ca8f6c43b246248ba7d7cfaf23da149c91051ed8d0636ec2d291eca45b193c8584faf887643ac20d84ab0eda48b491b8f839bf247847c18a3113a63ebc4328aad0e7a2fd291bd0b10a4e1e72916d22d095648cc3418df1246b1e6407a523396fe2dec5ba8b8316f22e0435c8fdaa45b10ec875841b0eda42c46fe91670c621e8c12c876b0fee21ec5178c8d10ca479e5ee8b8317d62fcc5f78b550f9a2b8a874d0e9169d470e875922d08960c7c6c391c30622110c44188550a4a15fc26280210e121abc3b691e699d32f745f58bf317522ee45f287d319d1479e875844b0622106c255919902e206448f3848aa45b470c22190eb04ce106c255876d087648b435786d1003a00648e5ca07135e272c38f87d3239548b622191c3110641e4910cdf10d05470e87591c30896361c357841b09561db491091e119b6106c14691991c160e7c0a58b6516b22da45b787d3232148863cb9220a387110c8758267083612ac21d91c30bf648b2918c63108761b64329801919963b7465787b0a45b48b4917876d23c221945ff879b23ee29e2917c6d9003a0064540522d8d5e1db43ca922b23e647ae43e8a3113a647aa915c6d922ce434c31551c3883612ac3b691c323c20a3434191f70f3637c28e1d0eb23861db43ca879723e6475607a88651705470e21d85fb216318a431390d3020e13ac0234443a1d6099c20d844708860c7c18d8d870d5e470c85886cf01364874255876d23761dac6fc91d4a43b146490e50b181361b8c858879d2453146425f8c5d020e024a858d1990ed6146431290b10f460e441e28ac0a44b0e448f3c39719b5470e8758447063e0c446c3809b23861b3c357831b095648948f352238e06488a8f3c76d0836478466d828d23ce0ebc3cd8b89170e489e7608b90a44b1e5490e876aa4471c1442a51c3a432470a6c3c09b1b0d487625184f2a36f031c08650b1829612ac3b6879d0ed6128c02380c707220e5c85891b716ad42c6556921d19b642c44ea92230e7a393442e919116a1488e5c78bdd17962d342019000a163289443290b1172d488607a8b7b1706487e5938f57168148765bd8b832437302c5c052198a4a15fc2f351e98da247a290bc22f05e947d600c8024a3d3007400c87b1139626bc7ed80249807300c5b68399172d300e5fc8c0299cb25044338d4916d9336e66d886723d1119e2348466818b03148fa495199ca25444305211818e484479c5215818e0434908d1f50291119e233871a9f5f2f7c5f68faf17e1483e5568870a4132f941148beea18715fc42a426784ce43ac00d91fb218548064e9873ca3ab2ab443e8a31145e274c646873d10e2435e5c784031699430e86b919907be099c6dd86830d5e059c875801b087e10dc1888317063e008c20d84ab0eda430c8ea92010f3a130c03b822d05e947563b684ab23c248248ea8b9916de482e1d28866a4131db4255879b23cd475625591e10d5e13142bf885511121b3c8ea8bfd17f2219a861d0d704ce43ac00d8dbb0d061abc21f841b09561db4904821921861e543cc91bb23be483a861d0d704ce43ac00d92091b761a0c357843f086e0c7c011841b0956131403a920b04321db48dd887d2366430c5188a2f13a632343a28c25171d483e5ee8beb10fa336481d50d784ce43ac00d91fb012e0c6c18b9211042e086400f82671b76435c20d84ab0eda46640b8807104661e6c357920ea42707cc03b5211812e008c00f84c500e605c48cc5205955a48145ef520f90fa28c451789d3191a46ec906caad0e8a21c45bd83f91699482e3cb8232a4130c6c903c2b7042d48066fc920110fa28c44e9873d155a48165f687cd17e1480e8aa88669af32f7459d8beb1af22e5a900cb3317ae2f645b290551b1e36528ffcb2d1a6a2e228fec0f523be2e0a7c1c87d10f63e0c3fe91bca3f70c7c8fcc3170f8547c659d8b8302562d528b7c94d19c90b0e441885484cf12ac13391f10a4e146429282c30ab21f048b786828587026404d844b088e007c20d876d1dde) (ReplayFast.packedGroup 6 0x2a141898487196e2fcc5f88be722aa284265bd1cf10ca482252acb811b962d4a0b5c16b012122ee3ed8ae28ebb119c2d390711996006c3d88a911d1911fe3cc8ea31be213142c287c1223a01cc40e81c524850b1615f80f523e22c9c5a08f5317010a1615f920504ce12ac3b685ff14aa11fc35791bb050a1b4c36886cf1b761a242fd82c50f3237e42d392472482219c43c8a3113a6492439e92388b4f2fe48ea42c5898a01cc2bf85a6850b12ac23f86af237617fc902876d0bf6466414285290a321e646fc8d81058a48cc8e98a790e7a306457142c5838a317436c90d321aa031c0c68043049e49849238e5724210a160e2888509561abc262879d00e601d48d190d51d96007c162875d1f061b8c8f992330b6616dc20f84290ed60a1445d8cb716b51d7600f86af0eda18ac36c90ef24561d743ac8cd90642219c19d91b288ff17fc90284ab0eda16148ed86830d0e149c29485250f3214dc6dd8df90132026c770924d0e26221c23f818d08fa43540b8838f24a13b866c08df9240a474c53c923324821cf44e789d513ce28943da8ae317d936064328bdd17e6479c8eb8a2297f309541c68395078a46da52ac2bf0f4614643cf826709561db48cc92530d5e07147708bf90da2495452a826123fa1dac86a80c7063201c46c080429dc3319c91090d5018e01c402182331dc63b82929c7a30a4a1464293879f0956189c3418bf91b76494c92687130132026c3b5888703e611f486a8171071e007c1315251a482491c00f82690522086491f89eb14621ed443d925116fd3b1e36786268b4f1e746f8920509561db434186af0da61b4436791bb14aa487412b876b0fee498c43c8a3113a63b1c2d352639c46389444383c51e99498612d8d23072e497e43391e0a4bb2d941148b6aa4b708a45ca48bb9c46389445d8b96a367300c8d94ee5872e3b948aa833b0911495e5718b4aa38b2f2c8e28bd0a4a716c46dd4bf981ea48ca4dccb7108462d6215fc5ff057e2fe43b689b90072154c6f892310a4e436c8f6c1ed1fb9436e07a925293732fe43b690db102a451c4099197003626a4023804123da17ec3cd8c5d01ea26e48b250db857e2fe43b687c10aa637c491885fb0a4a494c86d80f4a4a72e0c59392139e6a2d0288bc3f907b1436e4418fdd041a484a7fcd14f0f850afe2ff82be95ab0acc3e342bf97f22b54918879b00e601d42bc85850d123b2c00f82be95ab2fe4133876d20da14943ca8ad50c0a382c41e8ff90da6436a7fcc76d249a436a705c0390aa6025c78c868703921b4c0648e0b23913c660b0816b1c1601da56acff90fee20548a38813215a465c00d8f19136641ac4d7839515aa41c27fcc7c10f8615642a9914f0c0a104c7fc8093061a0abc42a807711120594343870b0341436e07a91e51705338e3418ce30d1141b66f8906d0f413fe600c8f190f62332c7ab89ae9c173dcc0484d199c16436a671c1c501892fe613384ab0eda3fe43578d1917f2149c29287950f36338c92a461998ae30b430c875299c712ac357911717ba2fac5f98be51ba2200c67151178d3e1b4c36884c323ca220c7ee81f300ee08348568867072e0e4c86a919897f33fe468c86cf0da61a7c13384ab0eda1314039925324ae1e5c923886710ca0e5c5fe839f0752496488b8bf8a4b32c4431c8b0ea4af1abc3b69255a3be33665c18bdd17d62fcc5b687d31c1a336472652538da236ec36992530f421a2486a918b2485494e34490d5248647f61308394a3ab006428a8aef072934667fc82670eda475429385190f3647f468c8e5701ea2e0a68ccd1904b71b6436d862b153a434c12d8a80a3ab12ac3b68df1098a01cc88e90d5038a47543cb8ce90db2490c27a918b248e219468a8ac0a3ab1db48ea525188522da2674d1f310ca33a28ead1d501ea2e0c927cb730c7e2de2763d24908523b1a7fccff90b0a1e6c92788830d3e4932927c5850a32149c3b686271a31493629385250e213b1e7638b7aa49349245b24ec79d8e2dfa924cb691dd2393268ccd1901ea47dc5c14ff9a4921a7c34186870b0a36ec2bc85a50a4e1e6c04c809b20f21c4c0c6841300ee05c400f822f058e3fe2655c64f1955492e5bd841f171d49262c287950f36146429384ab0eda189c8f091f71a3116166f884c50b0a1a0a8f0cb83172e107c8f0524797062db421491e0a48b0cfc42a5243803205c28ebc9d31ba2475a920d2410ffa1fec5f0524197c6200c5f442678bfe099a91fc9d30e8248f6433923b96ca48e61cf8b4ca46f0ad43e352359d060102918c79b098948965da86b9179d48866fe8c670db2434a1f1c3e30d1548360e390d2a3d32e0c6e58b54a39b1a8c03b44478132111a8b8c217012543ae1fc83f316853b665bd8917171d351618f91709a3329e48ea446f84b21daa223c09b0895110e5ea86351775099e875844708de4734796844304ce1db468c85270a5212fc04a8d45141a1b8c4dcc043012a1ec443288670c7a0e5c4dc8147199607d41d7906a9a8b3cb45404d199be21a241f187c688df43ac223844304ce42ac61e874d0d060ad46f885270a4a1f0c02380430c5a024c04a876d0f6247a4389871108de20f4443446980323512233cea50031111e8e68267088643ac2fd828d088e119c76c8018888f112c22386830ab232d44d490d307220f04234800888cf))))) (q (q (q (ReplayFast.packedGroup 6 0x42c0fc85fb0b0a00943b687a10a4a15e22c2d0870d0248ca2bcd06d0af241b434083ed056a0aec3df80770822066c2c28e0b1e593a3e0fc810b04ce1db471d8e8f051348c42bc82889d1f07e408582670eda45142bc9140846741b42bc906d0d0248cc1f682b5057601dc0cd82331d1e3cb2904d2090d020f9a8a2caf7007245144e68f35138d41b634483e10f8d334e66986e31d1f072406445fb83f2009408582670d061a1c3a685790ab20ad42fd923107ca0ad40b68c3d05de3a3a2fdc1f902161d3415a868702da1a0c2ac82670eda0f9461e840f05de16146898ee3003516168f289cc856f093c19041f9821616147b1803920da00942fd826709561db4915879b03f20f9415b801b19d31b643688ce883f341b491592310afe01d43cd810b0b0a3d8c344816700721abc01285fb1bf2099c255876d07de0f8420c83471c9649348eb86d90036093c19087f7107a21e44338a31072e12240fc918f247e0864910524d88ca491e4418867072e122443281f5236d48ae08585851ec61a240b380250bf6099c3b687a1249a12ac1f7922b1eb33d648f28beb1ac62fca915cf630d12059c207922a8b0b41b4012810b0bf6099c3b685850d06361c3cd853705620f9420791e516aa2fac5f98b9717ba2f944018c48a0db00943ce810b0bf6099c8368f630d12059c35784ab2376491c90783ef249b0f94158922b898601da8d8d24110f141b66c382b107ca103c8e5879f0eda360412890709ea730b40464e4b97d62fcc6b18bdc9b0f1a0c343857902ce01da6bccb6908462e4a2fdc10b04ce1db46c38f6305132bdc119c9cd138e219c022c043008a0e5c1cf839314110096085826704663a8c8058289004a0af400d847382da0fb2144c7950f2e41b2012c2330216402c751876d004a1e646f88af7007227344e38045008646c443340258466042c805876d004a35e40b78f2d039218140644025987a27344e380251ea626b2119c10b05121e542c28df100721db43cb8af704ce35e42628075046649443688817013615fc91586d10db216cc6f8803915ee2ac49268d6f046a392c2fd8605021e494c0a28473028149665f58b511c6a2da2929d1f324a621945b65253a3e6219413ccbb916aa2cec5d48bdd163e0d44112839b009603a413c4d79939a271c4e5cf3513590a260858267095646640b6816f139635e43cc82890b0936de6ba87fb1c910a2635782532376493400d9251056e0a241f2832107de1fdc6db524d8b6616dc3b54db79b6e483a6bcd19902ce12ac3b687a3098601dc15883e5081e0bbc926825f23a2477c6bc49cb8956272a928d20704ba006a926c2b1042d491e9208db684ff09fc190512fa25e2daa921cb9108462d9a91cc9e90f6d48ce15e83eca45747243d14fdb971e1f4c5c949cb939627344d78d87004a1abc7ed5229849e481a6b1cd631ba13d665ee8b331eb22e3a910c01b240e3b8c1878854a43b2fac5c98d35166d481e903801aa4232e8c31c8bb2a4131f0428c8820a08f411c08646df81361b7a8fec22916f54386130838c922f438448b51e790e643ac5a08d2f16e11d76875875d1681476e07e90d2a3af1b3c34151d581d2379a8e7c6af0e2904c61c68131072946de92c8aa50c7a2e6a8b8cb73083e2e1a88ecaef21a60e4a881c7cf105d37365c0809f16a50b563e78e5f1b9a1fec417882d031215b416a40c7818e010a70ace1516a543be5be841f1721411e0e481c10d093c6636986871e3206e441e883f0e2d3f5e2119000851f415c14784869f0715648234ee58086011400b4ee185d6105a759c5590da21a0a747c7c3215a45c44104ded87aa06bc0ad4d4b80a20f2c14842d790620b5c4164b0987b20f5c18182a89353058403b475d88062dc2294c1911d1d149e140848088ff07bc0a0447d9e2e2ba215fc0c300850a166a58bce8217042c34f82850da6161434385270a4a3f5a142c2bf050a042c133876d08fa1b4423f879d0f3e14a47c191cb0eba1f0c18e8867072e0e34770839f16ca2dbc8408b6a8ebb0c54186809d1cae0a4228cc7c106321f1a23fc285021611f436786d1243a0afc23f85190032006c4d4809f138d146640e87c3062a1daa23ec2bf050a042c34f82670eda161492686830d0e149c29288870ab2154c389818d03ea11f403b90d524860e3c15787c3103a472c4338ee1058b0e7c1da8b0884b72dec6148b6482170a1415f876d058a11fc3ce85290eba042c36d81c9037e472c3028a49150a2192085c2bf050a0b1423f875d021637b475986e282170afc14282c508fe1e7429385190eba130c8e5888504ce1db436c8f830c56042c03b82af0f860c746c08867012648a407d8ee482170afc14282c508fe1e7428c85270eba22148e5862b0db23e0c133876d0216041c07d886724060e5c19d8483032e1222085c2bf050a0b1423f879d0a32149c3ae91cb0c56181436c8f8304ce1db40498ff91dc60a2c12d810b1d2a07bc838cbfb10cd3ff611682909f07006450389b300363ff2770cb5722062d32508cb6514222d32746cb6b16a628461cf836e8ebb0afc14282c508fe1e7428c85290a4e099c3b684c3239617fc30286270d061a1c2ac8a110eba43546ab8cb7150936061168216996f29240a283c703f5284604b88211e311d764428161032205940c685a70eba043c0498a491ff2) (q (ReplayFast.packedGroup 6 0x2f5a6edc9dd145e350c4339055046a0e5c6ed5279886a0f9293bc225207549d63288626a14f27a46468e03214e312a09ccc7d0bca196c34f9079026e210c0dc818d004a07dc29681390c0d49ce5f18d4317d149c65be880316fd497e92f91f2a4df1b4c343526d93da28ca935c6b9171149a607c8042a4cf2b8455186cca4cb42bc2ce8a031b1a31da931c62f0a4218a2930c6cf24bf18c43138f430c52223456086830d161a8c86a525596960e7c5b15253968a0e7c5ae52519136264c288524d8d9e491e34f8e0aa48b0fe41a983d4a47f0ecc1de8b068a231444289856b0ba147665dd863923b148c64c18fa4a4572cf479a8b56a44b45348bb5219a29a4864344522187ea309290cc7bd07d54826920887aa407103c8f0c2e707c946f689c86869cb7396c6974f2d9e5a30f262dcc7518b646f482a9224a39b0fb4190816d003533de67b887aa377138425451b38d0e1a0c0b3854f00ed3fde5128ff70d0545169088864a14f1a34853446582de119461e40139fc6004a789c91d1e25436e388847b0e25004e00983e69397006c00c89cb1995430e00c87b0a0e3006c00e801922ca18e44e450578e9a411e35091cc9f6b195c88a4f59a3f63c9640a90ca826710dc0994eed88123bb2765c40910e53a4e40688b8866722e449383329d1f20343a74d3d900634f2725c5550039382e32b81f5026d3796106807699bf2f9c59e8bf317320ee466f4d9b97ca31dc5f54cd9803a05b43454c798c4e195c6f2484d97ca2cec5ee8d9b16a9212e5cb840316a91c1638684868e071c74673467f974a18fc5e745ff8fa62e3a2d1c047008618b22bcc345229a0bd2293d0e921e62d42251cb5517e62e0c1fc8e4a804b17fc012446f8cfe11967f19138874f1b44369801c851f0a3c7268b50851f39347b38b36850f0f94186848282670cfc2434025804a1294099868284cf0f042938d22845f0d1c1e08480826f212c3894133804a1294344813300423b2c0c68073021600e41338137050e12fc44384ab0d5e128c3b683a708ca12ac117828f10ce18c4560862b020246ca232d1f3051d0e9e35786d10bd21c6c318828f90ca08ba143c0211d9606342d184ab050e12fc3d142878eda0a1c442828e850f1abc368801d06760e9a09bc267004a04cc252810b0d120084765818d0072168c255876d08ca04dc3ca879b23ca478209bc4ab04ce009409984a50072042c34480210b463b2c0c6846500e2128c011876d050e1e5c2378889026e026c40c92190e0511be35786d1003a20647da9254850f12ac3b687a123c2497c1cb88650c622fec1c7838d050e0954917921488cb1abc3b6846f08ca1e6c86d4465a0ae0e5c3b684650f2e395c5c18bf317d62f7459d87d31c9a31e45aa446f91061b44243833f003911963b687a1068e0e9e24083970782219c66c427f9686108c59f422f97d62f745f787cd074d04ce01284a502161a2401c8133045e12fc3d184c109561abc8dd9205094609fc1f7914d10e2287463a887904f21fdc237427f82ce130403b84bf09564814133876d0d5e09fc1d3cbeb17ba2fbc7ec8e4c84ff15e436c86d108c909e643e82331aea44ba117c133004a12fc3ce4133804a129408580390d12099c099827f045e1e5c3ca884d107a1304252868907c22ac401c876d229a222436886cf0e0a1c2c00e8321046a09841e483a70c0a052413c422f84fe1e5c3ca884d02ce1db41174ce996da108c5cb4289971e33bc5b2422f8982008c11786af091a12ac332807705920bd414e82ad003a163436c86d123e6219453d8afd16aa2fcc5f58bdd17522cec5e987d30e3e3d9c4e789d713a6279c4e28f250f7232c4749427f82ce09fc1f0876d09560fbc426883d04ce0a24260914c8513392c44491e505121b4400e87bf84aa0c8213fc84d107a099c705879b19d200743df82ad04fe0bd2674c4ab0eda33a2705c4bf0f4130061128b3a8e072154187876a874f219c60083a5074e2ca20fcc639171104de00e83490a3104ce0998797004a1294344803902ce099c09b81f9003a206438180750afe491420c47038266009425280390eda1a240b387950f2e099c09b81f9003a20641f08ab100ee4534175885506424864381823504c21b3c8d283c90c0a0514901827984f22db20fcc51905d61efa09bc023045e1efc09b833903f20bd209bce0b003904ce01284a50d1200e4085816704ce12ac3b68133097a1e6c03b8137004608bc705801d055a0ce417a4e0b8a3217ee17083e4826704cc01284a50d1200e408581670046099c255876d0f4217ec1f791351c96382c00e92190dc60cf442a90ad10ce0e5c148805109820fbc255914d1e620a22705c51909820d0c03b45fb8f42059c13385fb0f7f130403b45fb868614642bcc01d0a4b0ab41f245198b5216dc42a4133804a129434480390216059c01184ab0eda1b44367801d026612f43cd8077045e0ab419c82f5026f0fbc8a68f5882670094252810b0d12059c011802104ce12ac3b687a1067a07e41f283ef226a392c0999247051104ce19e876d04aa0c8441f8867072e0e4c1489047026604dc38d4289a0e2392a119cb9319de2da20fcc2ad0632430c03b410b80723e0c28c801c804b07e408582670eda17ec11981f91f0600941448267021648242fd428984ce042c0fc85fb0b0a1db41448e8f04ce) (ReplayFast.packedGroup 6 0x1e6c56880251b2e37c43e589d51fed2b463b6886710ca1abc3cd8ad119b21a7c1574cd98eda21943188607055e1a1c09b8fb103d60312568c2c90d5e1e6c3b683cf14da21344ee8a2f15a2380c5118a2513a627b46e88cd917462d3c908863f0c8a0ebc5e68b19248e2e4266cc7d31006350c63b905500d61edc27e830115ba3c4a568c6310d5e199434686e90d062234313921118ee4154035859d0c1e06dc9334a6d974a2d4433f86390c8a0ebc34f8bb51636382c5c9484d991a274435787d3214e00bc401880715e22acc5368ba2908b475c44686268517213453e87ed108a210c14586af025e1e6c3b69139237a063438b82ae909b213401286af0eda44e48de86830aa64264699860694171dbc45649f9a092006c40a8ff893932eac7348bd4938f156c2548d7718712136357828b02e204bc3cd876d055d119e5bc8dcb16950abe432886724be494c31f925482e301c403a869f18fa42ac78c8171228e0abc233474d845a0acc17a42af855e1f0a2d1c3c703ea122a1a7c5a301f618a2145c6af05161fb48dd428b8d5e04bc3cd876d05162e841a785799cd22f2a1a7d1bb00ea20f434f8f19187a3acc1a789ae851704bc3cd876d051615e42c2cba31cd22f322bcc6af23760ad403a874d045a36042bc85848e9b1abc8dd8343056a01d441e874d02de119484a868b081e0bbc2ac88890bce21546a29147109a110406b82691a951d364fc8e6913910a2e357883d0eda1a7c63e8eb3187a1d340b6834f138e04e48ca8a0a82731a7c759834f138e0d0c15a802502721db4441840f0af20a2c245848303ea10d41628866909b11948858018907b156c8248f5919b116161288bfb1c210d3e7ac801a8273178c943412f869e210c0978bdd0f421db43328bf302722e0c2c289cb0d5e49ec07a4585825e04e45c18bf3069e1f2c5ee87a10fda29f42c280f51706438c5cb8b3b17ca411c0f98fdd0cc22c7c5aa83f915a116165c186af107a03d209cc12f17e62cec5ee87a10eda161409c844d109916160978bf3069e1f2c59d8bdd17ca1fb453e87eb22722d5490c8d9d0b0a2e5a6cac1a90df532664c89234869f04bc59d8bdd0f421db43328bf3069e272c3578139089a21345c1927f01e9213633289cb0d5e2f945f588030e3a0f3c85389dd1b2a213209cc6650eda272c3578beb17ca200c85389dd24ea366c23584c70271272e5f28beb10062bf453d8f2910f2363c6cd484d97d62f9457e8abf13ba28bc6cd91a120aa16748024585983230921a7c12f17e6009459d8bdd0f422d54112834f0b0a21345c180f507f20d4c32d869f252a181c51880cb126a0dca426c5850f4204bc59d8bdd16aa08941a7929917e62f9438e8afd14f613e43b69263229a2f4c4e58a31145e274c646884d142a39e4814806712e212d4249898906a2450421a8b6c8b0b1e840978b3b17ba2d54112834f17e62e5c4258f9b19324a845c192631d3e0f8c36f91970dc6072c0e48585206d465e44485591026176c28c87c505c247221f1c3e308ca46144098815218605b400951859a2646144e643e3888210fc861855910260f8c3e24e9f8ca2465c36d86d91d3d498e34f883d1d661b4c74fcf5921850d3e94c8b5517e6009459d86af107a03d42358b830ca23a7c8cb8b6d0736498c8a6929d1c760d3a931cb5510964a828cbd2630212465c945434f869e2734953c16f08ca32441f686db05760062952c1ab0df54a5643e929500ae2e0a94ac5e5251a453494a887ca547421c71d855322994a865cb8afd157e29ec5b68ce91b4a24d47d6529f9016135c3a7529d886e10e48614e9f9026176c2728e9ea4fb110421f90c2a46b30742e781d70df5487e50a8c19080904be0978b330eda49f28ddd1390e990d3e2ad91ba825f1e841a792990eda04bc3f68843108a29f489c923501ea44e43b6921f2432479294dcf57164d48660b39218a46b196c38d81f323c904be3b687a1069e4a6409791e5246a03d4593914d23be10d48a049cb90fa106c4e552358eda0d3c09791e501ea219443391df076648fc53c9091a08a2d024e5d2990d0345348a043a78c862b1a097c0250f421db42f2865b0d3e20f475986070d9e1b4c0978815074e272a097d0911ff21f04296855b0d0201540979234a5331fac2a985e109861a942c552978142028c22f52958836450241ec65b0d3e31f483c81371d6642ac421883d110606340dc8025027207dc7fc860701ae011a949c98f0b9d39468a68e50a52329f46f2528f902a0cfc21b90fd090d11b63fb846ca51b1fac0129286a517189c31484e509c2041c7fc85a2847b08f44068daea51315cc39e52878fd6154c350858aa04f32344e887e5204e44ea6f0c6991bc1365e3b684ab1b2e00928e6c2b1087e4732942c59920353ca643c8a2f13d2323451889d321e640ec6e88d4f189615c416c81890b2e3ca480d449989321362941c8831a2f07d468b44018802116a940c1b9031a07da915c5e50caa1c421a7c76d24561e843b6834f17b22d447ab8b36a4ff220c93dc69f20f10d3e93d8df909f21994401927f069e2774517927518ee219443c860f165a3d5c5a3434f93a232344f4834f207631bc7018d4f189615c416c81891d5625a44b8841500ce01f480d5275900627745178c7710f2131c3579274a4ff2ccc93ecf35169949ee59a8b4f1eae))) (q (ReplayFast.packedGroup 6 0x4e45f28bdd0e3a04645188d8d13a6365c69982af254e273441a8114855f04bc09c8bf3023228bc646876d17ca2f7438e8a311b1a274c6cb8d3305160abc40988152186072c81142af825e04e45f98119145e32343b68be517ba1c745188d8d13a6365c699828b020a1e6c5d48d45139a05bc61e908315ee324423485530bce4a7419e8b9723d640fc5aa428b8d1a44e443987ed06860fbc1454119820a04e406e812f0f3621e443e87f7083604540b78465254e3f8c36f91391e5a339457b81c90aa63a0c331883c822b344c8c289cd0fda29f42ad91391fdd04163b6812f0f3604e45d480dd17e62f945ee871d108a2ee40828b83022a28c451789d31b1a32344a68d5519ce1fdc5c186e715fa29ec3328b5507f20d4c8f4876f15c631a43e58fa2822b21e443e85bd1c1a1fdc20d8b9709462db2082c12f0f3604e45d48be5108a2ee4268869f1d6604143b680dd17ba1c744908afd14f6339408a8a3119d636346678ce71a661fdc08c84c90c42037c6208b6d24fa428a08cc631154a181c58f80d701b6395404880930f6104565aa84d10d3e1b9c5f9871d12422bf455f826b104a21e443e87f7101a106c41e86310cba1c3c58f8b97109633a41d684271166226c04489b7132624b4157895d12fa267c2888d310c42046408a885f011e1f9c53842af8dce2fcc33289d1191a35546978c250d3a1f2c0ba83e31b0e01da09cc12f0f361db409c8ba10af22e845eb88451d822ec209cc12f0f361db4332884d027223045188a2f13a6363464688650c6218e431f8a0d249e47cc5608bd5179a299c57486eb204e1c746cb82af08ce2d2c36d868d18d22b8c30381750f96035c4e389f9150128363b688650c621a7c4229211236e2eec5ba871d1b2e2d1c66c860715c61b4c67180d70f9627e42ad8a0c9a97333c06f8235002d23066a5813901ba21f420d884d025e1e6c3b688650c7e493c56085bd1c1a2e345b183c71181352e09c80dd109a04bc3b6869f1a9621926cdcb410b7a2d0a6c3c3432445352e43e841b10f21fdc3cd86390c8a352c5ba85bd1c1a2e242518bfc9a9749843678ed11c16387a09cc84d025e1e6c3b6813910ca219c31f91f315820e5c5a583af073e2e348218b62906b48cc41a816d13f1351615e8c4f1caa1f0c2ac80710f9646ec62a86db043232d49034d338ab6271c0b386a70d1104e642680dd025e1e6c3b6869f020a33944228d331462363443288670c6218e490891b70c0e2d1c38e80d701b60ebc53e8077138e2e2478c8138908b1a7c367864f108934ce3cd869f19ca04143b6887910fa1fdc20d8d33107933960128df11fde29f2426c0dd025e1e6c3b68bab109a2dcc5a28ce51a8a28bc646886510ce0abc571863123e62b041d792530db61f2c0808b8713f2403c9174d4596e621f4706841b22e22d7443282af078247cc56086d90db6447412a918e99cb1e6c5a28b7317461c7456e8a5b0eda1994373869f1d6633945188a2f13a6363464690271b2e21944338ae31b961bac66c8631076a1f2c63486cf0da6181c587817520e227e406b89c7012533963cd8b7310f221f470687f7083645c42518b5c909b04bc3cd876d109a2b465a2886510ce47cc5608397075e494c0808cc9170d23068f98f31158121363cd876d020a219c5a283af24a62e1c21a86808e1f0d1c441914d090e1c3c0f99290907b181c8a087f1229a4322251c3c1068e1e6c08288830912120c0f981ed03ea01dc948805105de1774148825515dd0fd610f8b0882e31bac6f541058bc64a3206ec12f0f361db433280dd157e2bf45f28bdd17522fcc38e810517d61f4c4018b5502e22e0c2518ae3096612bc5118a25143a36344f68c751b361ed443d859d246215120b8cbeb05722f94401871d17522bf455f8a7b079e21344ee8a2f1b36350c43d859d060e06dc04488b9124605c215cc7d518321dba0b8c7d30602311c3db840b13d622b44e98d54820b03745f98bdd17ca1c74357812f16aa20f45c18353020a44e48de90ab0d06052c2a9855900ee05840b290c3139a205419e82b9056e27e420d87cb232104165c18b5517ba2f9438e812f0f362ea457e8abf14f61abc3b682c900e21fb41a18171004a2f4c35e86bf15a2288c4e98d8d1aaa271c082869b07e9041650e894b144624d45138bd30d7e1af423582c906a60fe43d28be515fa2afc53d86af07ea33945b685751e8a39b406881db00a20e5c1b988c10432052c148868b192209541288aef111a04144e64ce586a60fe421488a31c424914406817901120dcc491849e95a31af45aa8b8306a62bf455f8a7b0d5e47a434686990d0e37ac568814b22de28ba41ecb5517e62bf455f8a7b0d5e1e6c3b691bb0fda0d0c1f1883d05162db420782ef06a22e5c6748c031f5a33944a0898901be185c4ed8bb9046a352c329862887eb22b478f88b9101a0fd2568c6bd0d7e3cbc6f588ad1d2621ea145c2b5212a1d344e640dd8d5e04bc3cd876d01ba2e8443288670c7218fc3228bb117960a2c58b40dd8d5e04bc3cd876d01ba2eac43288670c7218fc3228bbb17aa2c84145c69f1c163d145fd40dd85161abc097879b0eda21944338ad12272037466c80250b0e1fca06ed1390c621abc3b68d87187a46f4341860702ce223453680dd0c4e426442691f3242215dc88a8ddb17f52b466fc86af025e) (q (ReplayFast.packedGroup 6 0x3748e5876d05aa1ec4432883d045214a431a8bd4907b2f3431a8bb28f632f446d18bb685ab0374061857923961e743cf876d05aa1ec443287b3045220d65ea864316411ece5e6864316311ec606e879f0f3a472c2bc80c305aa1db432c87b116ae219c1cf8b6f1e86040436c86db201e281a3d8c229179a2d3c4328867073e2d9c7d981010db21b6c80789b285ab2f445a982d507bf32e458e42d58eda19640298867073e2dac7a181011b1206fc36c862b201e0064270818f8036011a061c57901ba472c3ce879f0eda1994373818f14d62bb45ed8bd717be1ff41ef8bb1018621e44338a2f14660e5c6468dd710ca18c431e82d5162e1a7c5ec81f500a63acc91d8149028e036c07e90d3067610ec12a848105220fbc89a82ef10e2105c3e592a28187063c06e879f0f3a472c2bc83df17ae2f6c3b68b4d0f621abc5d88bdf0ffa2bb453586e70eda19941e381f50cc2014c0a48147018620d45188a2f146636346468dd710ca219c16a860f24762f643aa80fd0d3e1ecc06d8eb3215608d403b868721a6010c06282ad1b0120d643d841b078e198402981f50292051c357869f0f66036c03b834109021a1c8a681c101890f7e3b68b4d07be1ec658b8515876a219a1efd0412479063e373857901ba472c3ce879f0eda19940c78af114de2f8c5f387db07be1ec45d98b4f10ca219c318863d072e0e7c34f8b1916ce07d4029814701fa145443c8a2f146632346eb886f10e21dbc0c491ae8a2b1fdc9208eb3106a26ca1efc76d0d5e1ec45d9886510ce18c431e869f16320e5c0fa8053169e051c389839f0bb22d9c07e8c7d242a26cc2d383df0a291ec63b68867169e0ed41cf8b1920822d9a28ac33b03ea014c0a48481086e03120c7c57901ba472c3ce879f0eda1c740c78bf10ffa1ec443288670c620e5c28a85290c7a2c840fa805316ae051c1cf8b6f01fa21e451889d31b1a365c5078ccd098e08d42968d230bb210ec86945158a2a2c841da8b568f6303740c7857923961e743cf876d0d5e1a7c32d8867072e2d5c1da839f16422dbc0fa80532082051c38980fd0bb2434c63e843b17f114568208b6f073e2d5a0c7c71d0af203748e5879d0f3e1db4332822915f229dc34f865b0f6221944338397031e21e451889d31b1a365c6d7874f0c0e08d47948be916a63acc1da839f163a2dac06b8e0f0722348c21d8514831f0e5c32d869f0fee49040c78eb30d9e1b4c294863d163a07d402981472136434c41ac43b04aa0cec190809d05211ec6114871d0eda1abc4328867031e1ecc3d885290c1e182c3a789dd191a26645a9835306be329c5c0920f08361a023d9c65b0d3e130c2ef86070e2631f40fa8fb0831f0e5c32d869f0fee490475990ab18fa1a0c2a987b10a5218f458e81f500a605240a3818f2132070486982bf21aa46941a0824f23991ec65a983b5073e1ecc58e470f873e35222c2c2bd042d15e606e91cb0eda15e42c28bdb171e44dc5a645858b0a2e645ab867f875e38422c2c229172a46545a94579969e46545c8454b875e2c1a294cbb704522eea288c3c1086a0e4a251c0b701a511a62d4858a88cf0c3442a446583963dc21f1c35312cd0a2e19f881521f906b653e88151ded04e68a68437090d04be1e080a9153a3b9208cc3f1075e116208acb7506a62d1a082cb7906a62d2a06ec76d0cca0374082811517ba272c5f94115820a0374097879b0eda199408c81151742219431f884517950456332876d025e1e6c06e81050232045442289c8822b19943b6812f0f3603740828119022a04e45d18be116fa1f4c8718b9110ca18fc3228bcd249a2c6209cc76d10ca19943b6812f0f36037408281390232045432281ad1462274c6c6886705163744157c4fd18ed0a2e33f86cf14d906b643c887d100649c4214867f163641045b44119835a04648ee889d0a95046608c9144835b47645d5411982723b045da8a5f15c2046209cca5b15ba2e9408cc80310f23ca47d74115820a0374097879b0eda211408a8579174104563b688450b0a1db442289c90cca045451889d31b1a31bc4328ad10cfe18fc4018c7715d23ca208ac879100619fc432410581ba04bc3cd876d027229ec55f8afd17ca2f745d48bf30e3a24840828bd3022a2e0c08c8bb923e613441578a31145e274c6758d8d191a25341458d551e7618843758f2f101a30d45aa8c1d035a47ba157c4d10e3a248457e8abf14f621f42de8e0d08360a2c5cb8b6d133e27746a58620823304e408a8b83020a2f4c3b6812f0f362ea406e8bf317ca2f7438e892115fa2afc53d87a50cca182408c82af146228bc4e98c8d129a0a2c6aa86eb1e5e22d444c892316aa23a41a991ef248a262405f815b0bee020c00782a8855f2f4c3b6879b17522f9438e892115fa2afc53d887d0b7a383420d8b9716da0f0454e8f3115820a2c4df89dd196205c451189d3015227342ad8c430d1214a46cb89c6851727446468d5502e104665c1868d22721a9c48b8b97023228bc64691e882331fb443c887d1c1a1fdc20d8b6d1ee60f0454e89cd0ab630e208ac139020a2f4c3b6812f0f362ea406e8bf317ca2f7438e892115fa2afc53d8119146228bc4e98ceb1b1a32346cb8d551a660a2c08a8bb923e63cec89484c916aa20342f88e790ede22c44568893117207fc0d189cd1e5a1b7c61e41158eda) (ReplayFast.packedGroup 6 0x2cfa5f6cb831a062d5217acb6f05ea38d45ab48c18352069c1c044b98ad612e23e6cbf324e21134357866517da2fc45ef82f50ff635d48e3871f0f9a219c5188a2f146636dc4e989e91bae1cfc8458c4d105a09c4169858f148a0be44605275854e1ee28e3c71f0f9a471c6ba527197e62dbc5cc82f524152a663f68a9910a130f600e8c3ca4db056c5844aa9834a05dc55452678fae1f6445852638b9a0cbc4978992940f07a450342a5854a0f52930c4a709e540a600c9028a4bf056c10183d8a4bb0854131525b9b460844134525796be0e7c5a3525596d60e7c5a951fd9f7a2fbc8fe8bda9f7b2ad47de8b3aa357254c5f791a797b61e145d3495392a6469c5d449538efe46aa35dc6bb12a5236601d88d8a49b120c244914d05e6065c20b477b979a1dec5cf5247a3922e8c91ec78517ad463e3cc918ea46b0b843e246199b8e18644e75231a286219a524c053149115ee2bd868aa45f35646578b16913f197c44f522384ae48660298294a42f1e540615215878a014c8114a11a1d628423dfc33d0f7d481e0299092a3fb1e1c59c49a9935246f28facbdf19a22f9a1e5c3cb05252fee6018bfb16a9437616290dd160d146e28d87668af716b4253857a9d730f1c75c51eb97e22d4c1fc8b80a35f46bc5be4c519d5631445224571894e3b122b5c5710ad61bda290c5210ec5478627184a8a37744748dd51df9a962662791c7271e4547663e587c49fc319747f051d7970e0ebc5a251cd80a20a528e4c7710ef62e828e2c34305360bc442951af969e0fe45f34ee1890a3b842445155a2aa21a28d5c78b1741469e3c08bdc85eb2fc43bf8bde84fb0d04240827d05e9468692b8b789843308400e4337881e0cdc240519197522fac5ee8bf31676467c38f8e030f1246445114d9383d2364a8cfcbeb17ba1f4c5f94a1197be435c50851978f0a1e1c595519193a61cfc8ef822516a9463e12b8764858f0b1c90b4fe99fd215fa56dca23191a33ac56d8eeaa31337c43e4493d870224f48c15075903a41d28c2d0c11c49460686484a7219945be40e87c8a28f16042f55145928235228a0d26d0f7544f604b83128e13349c00d41398e1204e26decdbd10f13dd62d985b70ec10c4e7ba83ec861f0c4c187876286330c5418c8762a25305b42bd511d856a1fb43e14ebb80e63aea88bcb8d16c6276c5a5510b89da12a2622d0cd196a31143b150fd863e207a878c7b524da21ea610c4ed184140a600e801b2051392e04d80991c961a0a875cb4d06a22d92239c76304ba0854239913ca19b1d9c8568760a19316c42d68760a17f1d8c2da8766a15705b40e380129db7134476d50a7a29a1212851c7250f6d3c3609687129c8b0d447864d799c8a21f22ffcee91af2108c2ff509f90a21fdc607509580d24782841c2f1046141ce82391b2a0e32dec5be8b8104522e12831cfcd0d0d412663a8e188a5314a45d9503f96322c741148b169e773cec5c84af58356116a544cf7116cd29565448a5494e729cc55b8af5186d40de5358aaf15da30da814c047008618ba811c33d2037095414c4f25887e3c92802c7d316a13fde08490d291f3108c1a8839911f13fbe921887c8aff14cc298857f0bd515ee345857b0d0d3f5621f90cc9f67469c63b4d49873235227d7c627111a1a0a7d1c43f08822bbc1c84d0982023422516ca2d10e53e7e75587429f3b0d744494df78ef237da7bacfe3058100de1a88399006e338a7b9c87d10f2106c3fb8d1299c70d44211839919c533d667a8d4e8a5314a45d84f71a4ba2dba79dd25b171d3cbe1e29188806f00dc6b04cc390ae330c4284f2d945e16f2794c5830bd53c8e2f784d51b053c6633081eb0e293a8633085e51d41037601680dc915f20244574cb780a632da78bc6e700111c0e3b987029e270e0407680eb23553bde78b90729dcb3f547ba4cb78cbe32da01bc03d006d389e0178e269da31b2484f4ec789ae3e72199c0a3066531e62778c78850f10dc143419d8d3e1a0a0cac19d03291c2e3b8806a85171c2c145423d8eea08f274fd1810285340e1a98d02835b01c40d64e9386a6445a741c64f1d8d387e1e0919e9c1718cc8314d0b8cb2342a6f5c5652509376e04d90f0948b159480d44a5894a2912034c2f300d1368e1e390be90ff1094406887e9b2f1ae471e4d8781662c226b4c5ad0a65354e42c8ead0bcd352e2f88d529a8b0c7c4114d3392823eb2672d1c517a9338e4c48fac94cb29947d64cd987323e22653c0f516f9327e4e98c549923106c69c4c6f9f3e339a621c31b04d131062c487f4987b006c8fa49af803226ba5fcd1fd17012fd64c6898a97270e6c5aa4af796a234fc5c943db853a0f6a568c57125112a960f8871287b7052c1ed47f98e4a1fe2540c1bd038e051a460c8c1065d29b61a0848094d30ecc50d49af803600744d74a0d83e61c5a503c3c70911273687588709397056c64f83308217156c08549c981f6010a4e3c1a703c523064c2892c913b35a482a484d9696190c583484596820ed4585483d862a085413447b183921b8a3cfcf151e4515e66c78a0e85ab0bbc1758290831f2e441d78b4e81bb3234438836314d1030e06e91cb0eda030c16a818f17ea21920c7c0c305aa15e406e91cb0f3a1e7c3b6886510ce18c4550923b00a636240808f4303d218ac80786d9003a00640c742d58186)))) (q (q (ReplayFast.packedGroup 6 0x28bc6758c8d10e239e43e5906d115a226447981e10346069c30e8d4b03fe01142a791b3098211a4371506d87de21c43e58eed166e154c83648f58d7235946628feb035610cc4ab88db11ea02240f0859f1c3633ac7c04681813e3bfc07a8b270d021a948a646818d4a3bfc77e809f164603d4593843522ee059c2ea8b3d0d1a2cc41cb83b5160a3cc459686b90c6a01dc3408345166e12040e786f9137e32347018b32832716240348192a0e738ec08580448bab027c59883971dfa3bfc59183b5160a4bec7988b2d0c6a2ce47e88b3284f703d459340f981f20e3a04fcb231dfe0e5c77e83b522be2cf44418b39013e2c9c97d8b0503ea17ec1f7840f229a10447079119071a03e411a85d502e6433459b8e5f144628746c68c751aea1abc839809104be2cd43bb827aa19b411c759838d15de42b486545d587da085418a826506260114577916d09da15342ea90cd0b72161c76a45fb890217ec8ab838ca2bf2c140fa8b2322be4bec244848505d6455c1c692fb886a027c593515f960a07d48ce915f0cba44ac1a2848b091201a421e8aef0bba146438c515f83ea467497d8aef087a03f4242848905d6457c3308ab1027e066c88c8416a2bf07d47ee915ea5f707d42ee865d0e35467619f919ca5f307d4330871aa5ef1ae45a352f58b6e1b8a979c5b303922bba8c2c2590f2e46128c3c3c5230d4bc689a8d92a5df204c40a8aee837706f40dd8394a5db3f9c43752eb8e3a1c8c12452e9911e12c461a47c78f8616c43e34eb790363ada3e4c7c30f9215f42ae4e459c8a33ba973c1cb15dd4b961e08cc8947f10fc51f52e398ea16f2970cba717562e841148ba287d70fac1f281c30891451e8a39092a5bf1ff452e46ff8b961bfa96ec6b51b71064e1f39203032601da06cc0d901214b6e8a683e6a5b30af41f552d7901a10ac43d4f3f8d223f9c7234a0d910628326c0c7271e7d28261168a091b014b5627192d3897e14aa190cb1d0c7a2eda12ecaef04ba453c40e83209dcf1b5c77352d189de4b3e31386d5259b18ac8b58626a36f46dc5dc8b1f0c762ea2965c1bb0e2543368b687c1201615345774f759eea4332961d2c3177d4b2640d881d15dd4b1e21c8aee812b025443252c5977226b45e350bf8ec642fc40f51c39542470a961c77f1789470e8e18868a34f1fec5f749818bda2602049c797068e0a4a048c091012502564a991a6812702540498aeea58346dc43252bf90221fac42985770f8105860b08688a57b1fac2f1884ea577453421c8486a57307d43308eb8a56f09643cb893aa56b206440b8aee9da73b4c31752b38a0a20b2958c4e71dad4abe5b88b7b1a6a2c9a90ccdbd17e50f2e90c83ca86970b841a5516598ea30b470686171bcd321e6438de69b0b198402989b299db412c632904c93031b0c676904a830b087c005802706da06144c041fd80a63d0c0808d85037e07f2869c0ff18cd430e3c28e688f571a4442d8c8d132e21bc3d58674a0d700ec01e808d15253fae43c830b10f932561e38c949efb18d437c4edd82ae2c22637c5ed18dd34f63618d3c9c6329745af4a19971628645974dff92b22d1a683c7db1c8d1bfe0ef86410dfd167666e880b0b3a1d5263dc65b1fd530f61d78fac95df430c00c8c3c94130b8414a401ba1860064504801b21852a467be8fb90df126ce2f2879b0a6526be1a3879b1c5924e645f8938935b41343618dfe877b287c7188c1a808f108c1cc83510a5d010606d81f1028100762ef8a948033430c00c801b935e219a00cc019255e41aa00cc6310036007400c804721a60ef44d6862b0c62007400d80190082434c8b28a910c7a346c76e43bd872e18c400d801d0032011c02090d3077a3b740a3862b03ea2a424d7caef136626bc8614aef80322bbc00d801d008e341a4d7c771135d30f64348a09256241aa504c8650eda0e5c00e801b003201045778a091366301c3be8c3d18f626b2504c397003a006c00c90d3256626b4665839f19162822959c9b119954ac643492af875e332a395c5ef0e562662037c06f10f10e8e1d18bd4a55b110c5f943a38dce2eec59086370745329632a8ca49c831aa472040fb81fe03ec3848042a2d718940e490cc9a0334047c880ff22d5392e3888719033207da702c5b50a6516a62d48e4a99cf381467352ab90de30647b34fed9f323fb2356c0710d59245e35a8916a383097c3b14ecda27e434a1d1cb2117320e8c5b74e4f975e2eec3488bac874747046778a31128233ac72783a293733b344dc52a996f62e146a78b7e9dd33ba45b752a7977e2f243e98bc2a5472d842118b8a861f0c3c68f50c79fc6431c1f352a199de108c8a28a30a53b44bc5ca8b531a922daa3efc7dd0fbd4a6612c8c60a52b08943c187db1f31133e26584cf183d29967a18391071e1b5c36a8cb48a5f100c532427d80a60f1c94583472336368c57781e90a5e0bc417182ef04fa197c540452f80a60d1c1e3919b1b46094c11844bd897a007426f852ea4b70f1c029925b05314a465df822917894a360f78e948a5b137c296501b8676406a945c25706760a62297c5d30a5d4a2604d809706760a6465a8480a50f389412c90c0a50b274481d821f0faa323438f8e031a9e2b441b1840b133249fe4588f5b18d149ee2d585b70e3149c61a4830d06220f92814c62901fe40a28e3cb5915c6) (q (ReplayFast.packedGroup 6 0x4c0e5da87d317612cf659e854f2606401269ec4d11a794c165d287d317412cf659e8b5726070ecc8cf5301887610f45775005a00a2d3297fcb1b0fa62c5a957c7950bb6213a94dc64f243713c431347df915a1f7c1138744934b337440589a4a42743041c651b38f32030a6d2c21f0e8132fe1cf8351205531c64058c7096171e5c1a3908d10a6220c7884a65884630f24d8c65d0c0d0c3e5c1830f16e62dec3c28b411cca219c4328b75072e21141cf863114c90c3e18789b116fa1e64593876d24262e0a4d8cb4113622c9c187879b17f22e124d8c30f0eda3cd45c140ad8d8e02b2187cb41170a0c3c5be8b8316f61dc44d8919516e126c64d8830f16fa2e0c5bd877117f2179444188670cb62e0c1cb8845076607d497c8b270c063a524d8c30f16fa26c46d28b0a984707d44418c9496172e0c433877116f50c3e1878b0b04f732fc274827b18452c2e328830e8d8313a48d9430fa4361b046d2929b16ea2e0c43488670c7a2c2c5bd877f1eaa2e04593830f013209f26d2cda517054a6e90d8b7916ea2e0c31a8b8310d236961cf8b408d832dd45c18b71074a0ddc5c28b411a322dec3ae8c0b170236946a78b7f127608d43604da59706288c50e893518ea3694604920b0e6626243058ceea4372dd45c18b5916822dec94d8b71075e486c5a08b8316e20ebc9579185078a3a2c585529b96f62d045c18db5253506ce0d9887c861f1794441830f256a33ca6dac2591c460f048604c978d5e37f2210c42103a6117a54bc1f321a9294e3648c968d832d645298ad7152e2dc44dc89da8c771a443588db51c15187e31d84d10bda25f44cf861f0d82039c9284a6596b229944d8524f83ea0f0c24452178b420bfc45c401b88ca121c18f801a9c2f109c70b51f79002342e212887a936326c45c1406f8d5e189403749b196f62d045c28b5925fe2c2c6858d0d1fa22dc45c08d5916fa45d44d88b269a172dec5bc8635249e2dd47a88f4516fa1dc46858e572201342e9278b790c6a2dd47a88b7d17f2342c5a086e10032485c90a91f6a5ff2d0465c8b78a5fb0f1432c81fc921f243c12452e99f1a1cfc39e821f25d14bee5b2877f16d54b760d881b7200d4b365718fe59fca49128d9c655259d44f60e4916c8087010c0ae80c8892300ac24849db8732276a49ec351127935ee35c8d7a9a7b1c9469e50ab82d244f20b9c8111871058e0e490aa8123058c048415d82ba02420b4c1690121041e083809081ab035404840d781ae02420b7c16f012102be0578090804300840b9401f803e05ca086c01f0219043e00f810e96733044433877d167130560298c14a2df065c0c692d8a2bf008c27b515782be48ca79dd0751e7539265e68cb916312a7654e80a901210c967e983251c9105960b28090a29f453c8b7514b83ea19843894f3b95de206c6794edb8b121214241819905da01da0c0c18103123df2532c10114c934ce06f808c8b3b37c42ce4c378bda3b6a530c69125b916765468a610f8108fe3ba823f122a24fc4ee8a2f04ee40ac11e859d066530be0aa8c3693b734cc4ed43a187420d4479d44918cee19d40bc8491185d43363088d78a113184443e5073810602144074f97871e051c0a28a8101b607ea79dc2251d213b661a882251f0d335e66b836c9d233eb42018e909ad3072c6224cdba40a37e492092e119ce28145f14c2b9be236ec2d280531ad13086615874496574ad43b24adb8c6e2b6a4d1c0fd19152616277876091eb0eac6138403252a288a340c4291c0d175679d8b988b73094c63045a98a82452a234c4d1134634c21f9c099012e208a1f0cb8b083e2dda160d04b168d0326064809082073e5c5a640438206010a158c42919b509ee2db92cc81f316641538923130a02243638dea813f2e3c5bd924b1db20fcc844404583ea220c2454025813e09ec0128b2f013e2cc459183b5160a0e7c1d78eff1dfa0e5c5658a8b079e10d47988b2d0c6a1ac42f68045167a1a4407c89bf145e23d437c40f9991a265c439867707de052c1f44045813e2cc477e8eff086a0e5c59183b5160a3cc459686350baa03e415890e11c1e0e3457792b504be01142768d570ec10ac61cb8efd16460ed45828eff086a03e404f8b311e622cb431a8025165e2cd41f082b1057a085416042b19dfe3bf421a80250baa027c59183b5160a0e5c158804487c30c5415d82c187262cdc06f880313590ac659a8b31165e3cc4596863504ca0e4c06f80fd0dba3b045778b2b0bb6137c4d687f7100616e42ab8b36804b027c59183b5160a3bfc77e839701ea2c9c21a80f9013e2cc477e8eff164603d45938435072e0ed45828f31165a18d42ea868107c245dc1f2816702da11a483990cd21c20b041a282b115de4ad40228c21004a16a442950cda2862192234c435240629f459982c11ab22cd2160d0e1071a097c16043e18d02027c5988efd1dfe2c8c07a8b27086a0e5c1da8b051e622cb435c86350baa0fbc8a68b3d08d20f844388a1d144e31d44e288651aca1bf43b687f70b7641b42be868300722ccc8a186e3232e16cc76b506d90a611e442743e187c2154c2a743e18f961a0c34480390dc616dc1f087c50a9f2cdc3e98b3288d32c8c1da839f013e2cc477e8eff01ea2c9c21a8397160a3cc4596863507de2cf48a68561081e1a0435c83af148e2b2c54588f51462) (ReplayFast.packedGroup 6 0x9ac577833924e11bde67e82e11fb6027c2ff8ee9074a020451b88a1252e16548548c35125223c4905876d18120ea49848aad104a1f2c539858d0dee4c143b293030c7a1da60f1918320091d962f284e91bfa1b5c95a876915dd1bde3228f3d03c60cc422f408185c2027c2ff8595193a020403c807b14e50206170809f0bfe3f6c7748cef193a0e942ca808114e606ac0da893d20090206170809f0bfe21ec7ed8ee919fa020418489db20090ea61708fdb013e3ba46048aad0c8618d431f876525fe4c0c98290d325690b8645586f726120b8432186350c7e4bfc98190d326090b8655688ab01320b8404f8ee910d21f5c59e83a9260a09f497f47d78dee4c2404f90c3247621a237bcaad11560b8404f8ee90f96220c37b834710b2179498287d70c6218e4322930325fe1b5c86746f785c22cf443486310ded22ae55692b50f960b8425c93090eca027c77487d790d21ea61cf90048ecb2ab431a863f26063e44982461ba56a1d84278824a85c32ab43cb8b3d1b9105765bf87d316f5027e04f815d0a9e2cf417045958fca1f5c5ec451f8b6616b434144458c66186a0aec15d261d0e2e1c5876a87131b5436b8aee85d71e5c12c876485c33cf48cf415d955a4ad40ae930302120b8498486d70c5e2ab48cf92b502ba4c0c084809f0eb21d7c1c8839710d2219c79e86310c8a1e142068b3285c30bac7ed82e120090bae04f919f0c7e2ab495a815d260604248bc8f070a9d0b8604f919f0c7e34320aecaad256a027c8cf86392335027e5569305013e205c958409fa60a027c2ca93030a3e2cf48cf815d25fe09d49848aad0f2a179433092d482bb05748cf409fa60a0b8428f809f00aa4bfc5568795200a467c63d8cb926110b1e22090aa82bb16549889302813f2ab476b82eb0f2a35b42ca93030a3e2cf42a787cb200a0e241c7839507860984209919f15de11142f2866103d614ac299813b1eaa130c06481c502ba1c4c03b868d058e0c8c04f44459fb63afc98443898b2a4c0c28f841b26021ea43ae9309198a03d45178c8d25510bae1758fa3071d0bae3ca8d6d05d60e5413090ab15dd0bae1c4844116550b869828ed70b2a4c0c28f8b3d0a9e2ab43ca87cb1cb64c4c2f2919f1ad20f0c80287a9088a0e5405782610ebe2bbc429832306920b8417588ab02d20fa2455cf571fb6100c5ec8aaf14d62bb45bd924b013e1f5c7d683531a8224d4659895d1cd61cac45547a9955a467c33085e50a3e1e543e5910908821ea2884d2b522122bba3d4c41b1fb640142018b3d0a9e07ac0e587130d1a479c4338c0f143a1e1c4a58bd916f61ea49224d69955a4c4c8cf86610bca3b5c28f8b3d0a9e1e543e5838f07224c043af8cb510a635a40f5844106461c4c3468f55013d4c4e2ca93030a3e2cf49848275233d396e98285952606147c59e93128c3717b43488e5b0c354c4628f8b3d1d153b5e2ca93030a3e2cf455687951dae139c271931126274bfc745919ea62303f438492689daf165428f8b3d1dae03f402a92ff26062ab43ca8c7b261218dc434919e9daf2ab495a8ed68b2b2ab43ca84e91ada319c08485948a3f147c94c93028a3f2ab43e5851f233e0f1497f83971d154c3e8328aac8a3f096489f87951c4a322c0e38aef256a0c44811918f0a3e214a8cdc4f910d22cf412c919b230e10f4986d005075e3f6a8cdcb3d072e2ab497f80510776466c7ed523da39248f2978d3091cd24c1208dd00f155a0d1c3e5919f018641bc441811b26124bfc3218caf2009046e55687cb068e403c061906f1106214c8cf83c1261a046c9828da32176176c128930125e22bba08dd3032612046c6b290c323b94c367a2930b8db61b64577506f90a23ab4411505197ae1f4c5f04d478eda41bc8a148f3971e3ba45768a6b155e17fc4ed46f78f962ab425c81ed11061bdc42c871b0f4f0d1489546f7955a153c59e85e51e7a4c1225cc883256a414425c4595a56a2614083450f91061b5436b84b9a56a2bbc19f8850881b103425c4503878a078225cd19f25fe11f4274930509e218a4434863f17961b5c125447d8c56189c07f8f74881b4bfc1cb81e12476467a125d07715dd03ee27784f101f5083e95a885283c30404645411b9d4e046c0d3c3af2009046e9848a31218629ac08d869b0c7246fc51a89c508fa2f6493388a90fb233ac26484b909f239948e48bd7155e1db451789e912fe250434885731d4e2cf41358397155a1f2c5c78347041e044402681e103464ad442985bb0dfa143c0d481a7098e18743b2885f046a09641c38ee883c31f6444c88f300ce261c45684c9205e078437e89250a0629cc30d885b1a960a846a3420f80a234a48e1411b9d4e18e48df9309041e28c45178a3519d632344e28e65218621cc23e8cb10dee3df42818a6b05ba115c0c086211132046c2ca420f9d4e2cf431c91bf26122ab43e5887d10f21fdc10786f71efa16ec2298e6521861db45c7834710a5083e9848639237e21e4985887d1fd63a9c27c89c1137e27146758c8d1cca430c43991c917b22abc5358aed0f521e9c1078e792009083e3eb844f05ba2cf41358a7324ce22b478f840d086242f44868d4b06ce0d7c125820ea617201c8618bd8a6134c245e54a73a6162f643f38a72a6171f643e99036a37f182435c91bf26131f4c5e753078cc23f7285ec6cb2179))) (q (q (ReplayFast.packedGroup 6 0x31ee3cb80c287ef0fdc5844c658d1a181a0cdc259052505860cf819b02c2156c0644c3d82020e541308af515dd302687091db071d2c0e34f816d24dd2bd632b876893bf0bbc0cd807682cb05948de451f8782403c1c7930b2602147c31745398e42055c78e8f8d0a72307211ec23d101a10944ef4aad86321f0a30fc4d1126e32b44f08e8f0c3d29ce0f692ba93df1b0c6de49c787ca110421f8aee92df026c04b86e492c30d444b340e781ce038c60f40339c2e31940194517884e074c8c140c58d9e193c34f8713018a1b3c63e869f0c9e3a0c6558faf1e72435428b893381b6181a062c6cf18fa1a7c32787690c4e3ebc06285170c0d240640887c291e7026c91448f18ff6422a476cda11e8a16cc9808f30915719743d78bb68faf4c045778a6d04aa0b523ddc7991a511ebe08087691e8a403c36a8aee8ef302b445c902f126517fe7d890c68b63034c0058d868b2b1e64663453f8ef2399218cc31921fe214a269c6911d95128634b88b087530c7c90643399fca372a170ca23146239c445742b78d2217b479f87af21b107de5178d96834f00648cf415d88c20c8c42a40c7a4d2051200cc0c71fb600640d3886880330574431863101020ea43b891dd15da2f643be91430eda0adc98280c70032222455091d303ee07f61e281fc83ef1f640638fdb0752020467e8595155a1f2c77485ff19f60ce451b8c35114224a4170906f064607da170c0c71fb62ab441282f7066207de6a090048033218c1d487710efa02048a1876d056e4c143188aad0bca0b8497f863d260612ec3738bd90fb202048ee8aed155e031c7ed83a919fa16543e5900521ae16c43b487a900320bdc19e825510a60c7c3eb8427083e0e5425081f704323b8c08344bb89c24b4a0fbd2ff056e4c1455685e50dce1f6406383a919fa16541b68cd703ee24c46348a7318ea37ba250d2ff056e4c1455685e517b21f6404091dd15da2abc0638fdb075237e467e8595104a217c1aa8357094208ac0fb8a73115a019c48d888b12e20a9c29f84d309761eec47689ee83ef05d482e81f7126224d463a8a231c7a21cc357868d0e2512864808907120a22e4445896f116a24ac29f84d30976076404788a109411f5e61e889d067224d409188b106de0dd4482835504551ea636a918c8ed31b5c76442e1856e4c1455685e50dce2f6406380530a6a12fc26190d70b620f1417080db01ae01dc1288343217516c606390d7200a2f643ec808123ba2bb45578fdb075237e467e85951dd217fc4798ce3181e0ce4121927e85c32ab415b93051d42014c2f280c71fb60ea40408e95039e07c444e80770bfe471490a85b510450ade04084f9233e48f40aec15d10cd0a962138af482bb467c063930c82372c0c43940c7a33e0ea406391c905c24bc2063c08107520a943b891dd155a450c1a3876d02364c0c17085b11dd2470c91d925b0cb2368c02983c70136025c04e90eb053232d485682b7046a44d46a6842902ba0fa42e780c70ecb035c0a245cf89c212fc44f45b181020a948a1876d02364c0c1d48aad0b62060491790048303196402981808b630ea415287710102450c3b6811b26060b8455686311542014c7a292151b123bcc0df8018854b046c98182e126122ab44338865167a18c4321879b25fe014c802839f1dd206067a28d89242a3bcc0df8aee82370b84984863510ca0b848df93090c6a13e41d4808119fa1654556882522861dc41a38bd915da1f6471e8275146a0e5c4e2923b02360fbc43681811ae23df461a81cf132212042e7858d2601046e04082e122860ea43b8930904ea46fc5ec8e3d247628bc6468aad068e1db430487cb10e61a3434892a70236214c1f992f5054a208c2d88682854b4854831900e823733f41d4877117b21f642ca8aed05c24c248df8e3d145e3234439869b186a22b434892a70102450c13a8a31247628d44e2894d19d60e5c557876d0c6a2ab43e585bb0bb6178437e81cf0eca210408d9301045e037c8a6861d0c42057442f8d4b09ae3e941524765868e4234837831f0911153e44183470a9d0b8604082e1167a48c237bd12b20f10b86556888307521f2c1a3854f260a4724170454f8bca4442170c2e11d024bfa206c6971ced0ea6040905085c32ab4441808103ea19741708d17222a4c142ee923d081a0ea464a440d81024c1491e854e85c31f2c5568081110607d4170840d0a9f2cf44334421841a44aa206c7cb155a020444181f505c20d1c64a851907534c0477487a910cd0b863b691431a8e325484685ab1a89027e8958fe08103467c1d4930905c23f6c04f8ee9074a2ab43e585ff01023024905840d0eda4c142f2854f26060ce43fb8853064640544af895b128231d467786111a92401219cc40710f6303c51b818312c10206170809f0bfe0ea49848fdb1dd20e9455687cb010228dc450920b0eda1034982833908423a2c981854f8eca1b546fe442181060ea467e82e11fb6027c77483a5252e16548548c3511e21da2206c2e11fb6027c774920b0eda302431883a5155a1e1431c86451e7a4c0c97f854f08fa03ec2064339955a1bdc0d192b519fa0b847ed809f0bfe3ba41d28081146e228494b8595215230d447888ad121228c4905876d12820ea498487470f96179442983230842117c7788459138e23040ae83ef06560d6c11a8249227e) (ReplayFast.packedGroup 6 0x2264474894d079e388405f815b01724b7451e419b8782066a158c26b01e90a8e483850b120e2c7c28a82a3079e2cec1668b6d073a0ac2166c88307822252158c907163e32b41fc835311c239b455f851505461b9c08b802d018a25346468b6d1c4210a49228203059a2b9443a82b1116231a448288930cde08ac3908998856332341fc8353018a045c1518515120e32b458f8e6d11c225345b68e210852491410182cd15ca21d40a58b3b068e08641e78695178e2d6c473891f02b6068c04192dd01ca2bbc24f89411462220415887f717ca38b412b91cc96b72afc0168905112608ac390899918fa17bc3678bb895cb2cec1a38abf110608643e5908d0a9e014414a90ad03462b943f28bdc95cb00b444c88b1150623a444989990be6056a483c51505461b9c6568c8d07f20f3c4398727120e29a673587d8920f220c1cb82c5112a00923ecc353018a045c0168c8d07f221cc57185731506266416d88b512461b9c4a68c69094219bc00387d916111c9e08b8c8d15c60b6c1fc88730ae600b447f80c5129a32b45348057076647bc73589f5120e1c9a28ac76d15ca3cd428a8a87160a128463d8b128943045c6468ae305b60fe44398573005a031463784a095cb1db408b802d018a253464689d107f20d4c55f8a3b178e142c59d879b0f2e2f745d48be5044e087c6c0871d133235547ad8f1d123e22c458486971aa1142e2858116947731ec51d42a3910617745728c2f157e163404c8117005a23fc0628c8d07f22b8c43987cb0ae60b6c5ad8bc70d2e3c7c1518beb13ea4bbc1128855068e2cea617c117005a23fc0628c8d07f22b8c439857305b62d6c28a8a8716261cb434b89f51162089463745158eda14525adc7cb01863a8c0d34ae58bba220c6468ae30f96213c40981a69477142c59d4a0b83ea20dc02249078cde31a244ac3472602122461781ed0a9e2bbc0289022906f177475688571d5e01a441b4727991a2b8c4a683531332015c3d6924485a30ecc012839f16c62d6c61182c4824b220c9274117995a0d4c1fc8373191a21cc0c38ae30ae61f2c483802b1c1203144a681a70f4a1c9c05b82d101a60ed41ce8125075a045c1d88abf17ba2db45cb8b3b0ede4adc45a8be512461ca41eb8e9316123c7c14e800f040e202c44a86651dea4b14327876925de1f0a44ac80b115a216c63488fd15d6135c5188d8d0ead1ca644c88e90d1a052c3378c6902b62f1c37381a302161a1c77789f90dc62bbc083900e85a332341fc887315c615cc062894d06a6232c46888e311320b447d483d9085a19bc0ad4727995a0d4c1fc8373191a21cc0c38ae30ae600ac70480c513321c9c1da80cd157e2f748018a0a8e4f0d4c4cc8c8d15c6069c3d28cad07f20dcc43981870ae6241c0158e0911fe03144a68a3b17ba2abc4fa83b324760b4401292b707b22f5c05987290e4e225251dcc8d07f221cc0c38ae30ae600ac062894d06a61dbc65d4907995a0d4c1fc83730056382447f80c5129a32345f78ae310e60ed42b98187034e2b943d28cba91ff03144a68cad191a0fe41a98ae310e6397c6af85730fb623fc34b89071c120dcc0158899116a234449185b1076a2f72483c8ff129a32341fc88251cbe357c4398ae30ae6031434b802d116a248c694866f120e0d4c4cc812b040923fe64683f910e62b8c2b98d5f018a32b447f8d47005a28ec13583b301ea39ac6b4c6e718d128ee47f8d47191a2b8c3ed83f910e6357c72f894d147523fe64688fe947735a40be8e931a52080c51d891e9ad300b46468ae30fb60fe443985731abe397c062894d06a6226445a8a8311d2241c4918999045634a405f82031bd9351e64683f910e62b8c2b98d5f1cbe03144a68cad06a638241b983b50056061c65dc899116a234449185b098df32341fc88730d2e2b8c2b980c5129a0d4c65d8c6e9a8b127c9224d2987f20d4c1eb8e930606127a637ca8313311cb60628c8d07f22b8c43986970e5a499a3eccc8d15c61e940d3472d8ae603144a683f906a61cb465d89988e5b1cb43ec8c6e985f120c8d1924c983f2afc53d8c1e854729ec55f80c5129a49148f782a302a630ba637c94d1e821eb46374cbb8cde3d6c1018e9298df3c741ec4ae58ede1f8c5ed4a8385b645a41024a3d873a36424d4cc8d1a5e253420f91ef02fa30942b9835300122664373866f0d39179e11582050fb62aec8ef8bb6818b031457e416b923e2c22062c05f00b601ec03e805d00f240dc6568c8d15c6031456c83af1a7e1cdc43340c580be016c03d807d00ba01e481b8c8d06a62b8c3ed8af907f221cc34680190f9632b45348acb129a0314574869115ca3e0c0b58aef25de47ec3e1829d062a0f54691842915a505ae63d8f8315d20d1c1fc80390aa626a4570863502d61fdc3e18853013a179c6578da3158d26a604b83cf261626a4343807102964354710851f15a505ae05080a50d7218d465d40c58d1a2a0c03e807b00f2017c51e805b00ba25341e786e70a9e220c56e87851a521fdc977881103da3d2c38e899918de2b9434e810b0da603144da8c7d15c205ac0ff8d4a98df31bc3378ae11c42193c3b48ad29a5301f403d807900be016c02e894d211a1f0c63d8797053a2b947a583d90e3a19bc4cc4d178f2e423267ec7cb15c5081639a8204892b124c24a4cfb878a3f32655d00b15dd)) (q (ReplayFast.packedGroup 6 0x24403b40a5800a029443442cd871a33ec1ca40a5849a2b2c0528ae10c7a2b1c1e2800510ce1db40fe928715e107f63b88aec814b07f4002807d00f601e402f805b00ba0294563864515ba219c3b690370d821dc47a540a583fa029456c8005049a2b2c0808af51f4e1abc36a8aef1e5e106c7d0929683fb02941268acb15d2060431886430c7e18d45638add03fa2b820c0c00510d1029602e805f00f201ec03e805b206e00140528e111e950296002824d159645d457c84bd10cd028e2d993008143302c002c2cd000a2be40518ae9072e09345658acf076a0e7c5638ad3097a219431886350c7e2b8456e81011a12304c02984e10ec900165808acf073e2b4c1da8ac701462ba41ec80a315d22b3c1da8ac7073e2b4c0c080a1014a001437e4181849a2b2c31f81810f362b72002c0a315d20e7c56983b5158e11341cb824d159601f403d807900be016c02e89c1137e26f4675800518ea2b5c43e88790062410c2198f4b15c2255c31a88db10ca1d247c04181849a2b2c31a863f15c2060456e43d98d5e1ae441440a381460f62133c68d0b12373c60740a38146099c56340a38146128457c8865097b1dfc57644a1872e028c56783af15b2093456583471106308c9808d571415028e05182cd95b20ebc56740a38c62093456580a315c20b3456e8645158e1ebc1ec42cd859a0f66569839f159d0b360518ae1049a2b2c1338ac700a63f3a133c3b5159d028e4318631072e093456586090c7a18e45638add00a607d495c8acf02920e7c06d8ad301fa0f6425080a322561f5c2ec852c814709345658053257207d40a480fd159e028c03e807b00f2017c02d80a500ba002457c82cd206e2c043ed8833140223fc56b843507ce3f541338a6d097a4262250c3d9057e094425080771c82177c00e85350f323b12250c3411ff90f6626184bf00ee0afc16ac34104a23ff2166c1f500122be41268acb00a6052406d8acf059a0934565807d00f601e402f805b00ba453403b8b0115ae0d0416a88ff0f7608d44ee8f4b199a40da166d2b903ea014c72085df003a4be497982551c25093657e824d07662b3a162c423252d0ac611a893a854713bc3b58627227a18aa101c76b22da0e420cdcf33065d04960f6870d25de0b0a08bc1170d2e1a5445a411790e621bc20387e51169042e48592ea818b169425240b98956181a03fc54f00d2002632d8fdc800f001c05c8c8d07f201fc4398cad1e2e3bfc004872714d1001e05c8c8d07f201fc4398ae3022e25346568353079e09ac003817d1cd60f5c7498397076a300c1d7841b04062c3454d8f3117120a8c9254007991a01fc57183f910e615cc08b82db005a03144a6835311322a0c4748999021610b420f8a9b0942001c005925e821732341fc8873022e253492291ef040619bc00340b9991a01fc57183f910e615cc08b82db005a23fc062894d06a62e5c20f924523de080c0be88b5113227cc4db80b9133219bc003826b135102e616d87350f5a1fa203fc8ff000a2afc05c8117005a03144a68c8d07f22b8c43982db0ae601fc085924504060494135822513ea045c0168c8d15c60fe4439857305b603143968d6901e904966468ae307f221cc2b9811705b600b406288b1157e0d4c5418c6f000e2662085c117005a323457183f910e615cc16d80c50172001403f889912922344088844d195a0d4c214805715060efc1b784a3133101fe47f8bef129a32b41fc8353079e05d434d817d1cd62f4c1eb8397110607d420d8ee0800b02e42268117043225346568c8d07f20d4c439810b000a1a6c34b817d1cd61c9c1eb8397004a106c1a382d1024a2ef463d8f311b46066c5d78b9f0ef63992002cc8d15c60fe44398573022e0b6c01680c5129a0d4c44c88b1116a23a44828923056200241358a831332001425080070016080c1ea83d9085a056a003c117191a2b8c16d83f910e615cc062802d116a248c4588905113223a44a683530456353c58480bf02b6020c0d78d44800b001403f8007155608ac6398d4f24d90ac637387270fb1042e05c88ff157604ac250810b11fe2f4455d83cf1b9a323457183f910e615cc08b82db005a03144a68cad06a631a40c3817d1d1a3a4c455820317b60a8e16d802d129a32346a787351612266449185f10bde225a085c8ff02562aec2508bc5079e37346468ae307f221cc2b9868d022e0b6c05c8111005a03144a68cad06a639e444c88b1116a22b4468890512462f6c10f8d4f0bce16c474681010a3d02e647f80b917de2aec58e812b09420ac205ccc8d07f20a8c05c800904d6042c1628c7315561282162cb1319722ef2085cc8d15c6069c3d2866501720fe44398573022e0b6c01680c5129a32b41a9810b058a0dbc7358899116a234449182b10b61042e64682a315c61f2c1fc88730d1a069c08580b9001231ec33283470ae6045c16d802d043203141a983c10526094405782b1150e2c5458b8e79043e1cd44588893133217bc58881070a3d0ac66468ae307f221cc2b9811705b600b40628cad06a60ed47368cb918d102e664682a315c60fe443985730d1a045c16d87cb005a0864062894d06a62c7c77a8bd30cca28ec73c88b512460ac459d8a83068e266405c8b6d07820a4c1288bdd233e087c6a7810b161202bc39440b9822e00b46468ae307f221cc2b982db018a) (ReplayFast.packedGroup 6 0x2a0e0028c1e93eb00144fa4a69800a3c2a29cc03b000a14e2532c03b000a299251ec0052359187e002803b0c3d039e01d800501cd1f7e00287de947700ec00290328ef300ec002877885c300ec00282e08b53001401d85a89473001401d92e893f7001401d9216847f00ec11f4955807600144aa44918076001424843a1800a00ec1d049db807600144ed49f3800a00ec74840f98076001407c4185800a0612267c03b000a133a023c03b000a011a297c03b000a14ba4f1c00500764a124e3c03b000a2aa24dbc0051e25236600288d8935300ec6a54891800a22424c6c0050076338a01bc03b000a00da193c03b000a0c9a0b8c005007605c206ec00501b90cce01d833292af00ec0028c988d9b001401d86cc9293001401d9250927b001401d89fa920f00ec0028f1c91ff001401d8fac91cf00ec80148e180760014817414d800a00ec0a648db8076001486f48bd8076001478248b980763d6a11cc005007608e245ac03b1ded00d601d8034916700147f848b180763e32457c03b1dc922b601d80051f4922ae002803b1e3d226e0028c68896f00ec00284b6913300ec7dc45c38076170a44bc03b000a3c3a44ac03b112d004601d8010911f00ec447429f800a00ec14f489380760014795488b8076224a414c03b11151f6601d800518391eb601d800511791e3e002803b11711dee01d800511351cd601d80051165022601d800501111cb600288988e53001445a4067800a019a393c00511611c360028c348d830014456466f800a00ec457463b800a30fa2f3cc0f074516c69358b8c8adb363c381451f8b6e1b92285d1971e922cca232c79b0a550fae3cc8f3a870b07a407f814286970c341a5432b90d23d548e942c58ada173203fc03b1fd6386c548403fa09a0dec825403d83ea4c1a01dc03d072e0b1401d8a9b157e00fc5598a8f07660e7c5458a930f3209648b9403d957e0e141958a8b007a2aac03f8abb0efe2aba03fc2c50cb600ec54d803f15660d1c44185e5135e4ad40f6807f074f119438c403d86562a2c55f88690c8600f4543432b870a2afc3c38aae858b2a3c55f8a9f058a0e143c28aae858b0b1455d803b15360cac545803f15662afc1cf917515250cae54f8abf07663cf2162ca9f151e2afc1628aab0f160e1419583a6870b219c55f432b957e0ecc545864f00762a6c55f839f076a2a4c3d78a8680b71b5494d403d957e00fc55986350a1500ee1f58a8b00b62a1c55f838515260e9401f8ab3007a00ec7448aab08460cac4a08a3119de21a474586af0c8a2a8c7b68a9e8a172a8c31f80a3153d016e5478abf070a2a4c1d2803f156641ac4a08a310a162aec3cb88690c62016c23e80fb19e1016e1c28a93157e0e948358c2d15463afc02d8ac28a172afc1c28a93074a302c5574385870a2a2c1f5cabf07723d545574385951e2afc5578385153e1e148ca43a79cca2a8a1c2c03f156609643cc8385074e139c1f58a87078a430460443eb95462afc1dd8e8a874f00fc559879918190e1601f929915650b7670792b522c50b166d48abe81471e64274865908f9016e00284231546256c50e803b14724a846978c250732016c36181832152407201fca8f157e00fc55182c510ce21941cb83af076a0e7c3188a9b150e2a4c7988f430146304a01fc03f058b2afc3b88aae82f700143488e4710e619d433b82dd0ad205ec4fa403f870a2a9c2f6803b007e0b1401e803f199e2aba1c2cabf070a2aac31a8d59155d0e161c28abf1d82196c54f438595862afc7608a9f0d3e0fac4018ab71d660e9c55d8abf070a18243a385e5155e424c3b888650c7a2a1c0298a8f1eae2a2a1f5c3a715762afc01f8ec1153e1794557877119a238444f08a3310ca21e431e86af150e445454d83af151d0e9e1148aae870b1db43a3803d007600fc0618aa70bda2abc66782c593c626346f1424d86b63e720c0c8031f66125c87840a5a5ee2d2a050c2bd056a05a40af855100ed01f604b8099138e0faa03dc1e901ee3ae203cc47905320a6c129913480bf027484187c2805300140148ac5009d0176319863a800b001457e405b873224f2002c05d00be01e403d807d00b640dc2d8878515ba1dc4578800515d2142c57084e90eda194423e83a70301001602e805f00f201ec03e805b206e16c43bf8af90ee22bc43c28add0eda0284002824d159617940528ad9110626bc95a875f03da3a8428f40a580ba017c03c807b00fa016c81b85b10ee22bc43c28add014208d40528ad3000a0b14211895f12b6250463a838510d233bc06f86af0c22329457045b1800a219a28ac883090e215c0f685148a5b177475787108143028456e800500fa01ec03c805f00b6017481090368a2b177457741fd8d521e3a050c0a115d207f4578824d15963184570850b8c6a0602050c50b15f20284576450b849a2b2c0fe8af10f32142c95a87628a17093456581fd15e21e64285888315b2320c28a450b849a2b2c2f280050a161fdc28a8ad9086607b428fcac710d218c431e87190dae2b8228ac0a515a600142118dd3252d142e1268acb03fa2bc42f28799127602945698857109e45841768ae11a423b0c0c08ac70c6207ac38d42c5814a2b4c00282c483fb00140fe886688670d1c21944bd80a60f1c0fa92b9213607240e3809f0682281a250c7f7135d10ce1e390ba87b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x423c26384f7199e27744e88c5518624c220fdc63117fe2a140cc80530c063ffa0dcc79b06860a6a0ccc0db03323a52009ca8517fe18c40098a7916be0e7c0dc81fb176106e65af839f1762014c18881b901b6148c3cc889f0a6a138c06b8253141201dc2f085e68a4714ac5d841b9873e2ec45dd852b0c0e1a340298baf0f32227c29a908f09c616042f5827d03722e243b184030fee148c6de431196be0e7c5d886050622179e6058bb686232d7c1cf8bb1062214ae7088bb286231e6c25f8053175e2d7c16a81b904fa2e2449d8bbb0806006421185231af106e612b82530f32014c16a8aef01ee05040dc80c885ab139c2ed853283f73d54596411b837207040a3401394f22ec40098f571659004e5ff80130f321e6c29440a9878a05147ff82d524d1004e0098a8517fe18c40fd81308027004c5428bff00a60f1431880db0a4205140e7819903de29e43038b89075e12fc9348bbb1c9e02a4201841b023504c602983c50ae22bbc12a829906760c440988ffe83f72a145ff8053078a18c454080fd1a76051c5d981e917622e2433f8a7880272a145ff8053078a18c429591b303f615c40098aef0b1f03f460a457180a60f142b88077211e12fc17482510af749a43b242e9852e0ba414c45718986174c29a41fb84aa0a64188838c80272ffc8d98631150a14ac02983c500262bbc80d81fa802718c45ff8a85078a014c52f801301fa07a45ba81451712107c0658a79022a2eec1d7852e8ac73bcc3d886e3037e051a295c6a701b614840c681e70d0e3bbc37145238d720ebc373844d0806400420d842316be343454288670a460f147128bb30ee22ec2291d1ff176114861e28e94864b2004192439b844a0d441cd836d142632b43f3823e89e70b0c2ee85e314e62bba239c7ff0fb111c602688a90f5911be1148bbe88ab448443d43f38f5a243412343c983d603dc0a043a39f2237f46338795102e45aa17ac099012e13d4011826885df072c87642c58d361be210bc2170a8d0a0e0d7867684df01d4356421793061f62109c1df1d9e1be42b1858f0c821c344ab41958c520654256418981b606820c0c63f10d5000e3bb81890e4a1ff40c082131aea000c4f589e91b1a280480b42138eee28c45198d8d1bae405a0c4c7250ffa499443c8a31145e36344f4874f0b2e1fe20c0c7770ffa06041418d75000627b44f48a2514022194437882d0dde0b12001c7770426085c0db87ad121a1dec4c387d90ffa1fe48518003144628946c68dd71a86219c4178379040e09bc123400390e221bc0c482cf0ace19a438680030a890a0e3bb8a2f146632344f48dd710ca21bc3fc882d0ace1bcc2e64181842e1ddc10987fd131e264c0c0878f125e21e443391531b6e109c517826f191a27a41978871059e428a10bc77704261c943fe887b19ee3ecc60890f1146228bc51985670b2e363464689e91bae350c4328871214620bc41686f3059e1154137850124c5060639289730f1e06dc3658fb303021362109c7250ffa084c5198fbb1e660c0c54d910284271ff46eb89e1105e0bec6a141bd968a2b8c5b941638c4e13c48964161963218f45d94143962e18f45d8413f8312226a01ccbeb16a20e7c5b4401380fa008c0b6809702c604fc21c801300720c4a09fcb0302c601f4011816d013222240a1841b039606f4220828d0d0e46f463f857b18061a3430185f9027e189c0b080c307e6084c10a8bf305ea0e8c66f83431492330a10ac1a710dd084e62d8a1c82c31dac3b390fd0eda1e5463d8867232104fe0b6807d0046058c0a181cb0d0e17e463f857b0882189c09f414382da025c7f183e70626058420c413f812e01f40118269046a2c0c0b1816d0836072c0de868718fe1a3430185f902862a141d1808110de288c50e894118ea445c8aa8cc5177101f6581816d027e084c34391bd0d1a3f8c15a841b037a071c220843900fa0fbc03482ef0c0617e43e180c90c521fdc10b85e70287050c0a082830791084e09f81cb039200e62378a9f007104fe04c9129039611bc01c855f0aee14dc0b683ed2156084c10a829d23323a141f781c9037e1b6c3578b03072a3aec09f863123a647cc5428eb9152211c429584f708e61fdc554886708861e1c6238b3688e31db4061879524b21f348e887fb188d04fe04c855f1d761b6c2bb857d0a6e0fbc3578097027e0e5c23a84710a42148c3b685710fee1dac42a84f30f9a48149078f791f261e644348a2318023e622b8c8671551148e42c90be8a43030c8378869239504fe04c855f1d761b6c2bb857d00e614dc3578097027e35ac30386630a42030c1f9906d17ee21948e54521955614843b5413f8132157c75d85770afa07240df86db012e15c4303813f0cbe2ac42fe85230126207a2fec6db01860fcc55945718132157c75d85770afa14dc0e481bf0db61abc04b85fd028e2abc061857107e614ac559d06d17ee339466d8528955f148c555c7f7103e2aa40498a9110d1148e3b587630a4613ca554cbeb1f96450443c4aa7a34e2faa551cbf31a9e2f7254fc16d07ce3f8c2a9923302c201da54dd23914012a4e33e867911721a4c3934a919dfa2cec5c98b6c951f16ac702407f938201fa545cfeb0f590e665a385ed169100de1cc88ff128200da543c8290d8109363c786c0822f4534241403b80760932002c005022d) (q (ReplayFast.packedGroup 6 0x28b41ab81588b0b24d447f41d383a6109c44e457f8846276a2bcc0ad1bde1e3a2a8d0c924c114ae05883808a471f0c87f8854828f07ac07e8146894f0d442118cd888ff1ad463a896310fa3fac5758677035e2552221c14b22ed1076059817902b1056e0ad88e50fb10ff61fe88aa882705a41f343bd815a3fac3ec432b84a2161211dc8010476353218ac9bb0f1e4a4a188c5cd00ce264a187c57910f10bee0e58cb485c744ac30342b391321bf214cc31524b90a1648e87d884df1a5436041fb912a243a0f3c37d199d06e610f836c835b13ac717414581ae27240a2410581b604120cccdfd09d21b6c7ba41418d1a04d606580b8815321741aa83570e82004482c4071802629e41d9832a8027004c31a863117fe2a14598819900fa02a4261807100ee2f2c5e780db020a29e45c683af04de1e6c0dc8bbd0bda1c7c09a828516c504d65e583c5230a38445e640a9802618d43188bff166206645e58071150a014c53c860701b601dc09a8bd1015246d45c640a9802618d43188bff166206645e58a8500a601c430380db00ee04d45e8877f00fa2f3c53c8a67088600644f182b913ba302c1cf8b630152014c44f908f098e4c046d58e23179904d63cd85e10a6901f603e8442820b0f1c946407d80e2004c31a863117fe2cc40cc8bcb150a014c53c807d0c0e036c03b8135028204145e687990a6a16ec2f085830aee2f4484387db0efe2de472b8007053228047b441059796014c38e81ad211e174c2a691b30b162a545de87cb0b6a17b46278104835b1c743a3802300a613dc44f8a950f3646cc8688f2917a22ef484387db0bda04160828ffb234105065e5825304a22f3475a8b62826b181c06d80771796014c11880d70aa212a48f084c709be2f348ac87710e3a2ef42f68e57026a08d466789dd13320d445b1825515de383c07e8f96826b2f2c5e687711cae014c14b879b19c901f603880130c6a18c45ff8b3103322f2c53c8a85098612fc03b80db00fa06b40298135028a050423f83c5039e45bc5c68b6316f2001c4ae841c826b079c0e781ef026a45bc5c6875d075e302c5e88b792176001c1918cc083cf148474a91a5021e0f1c0d081c722ae104a0d6c0db1796014c11881ad07d62f343b880c716c60e7c0b281e71d2a0f1c9058b8c83cf014c09a829718161e6c5e841658282063406440c7878a49a41c8407d950a01c45ff84c300ee036c0ba84bf0956004c31a863116622f2c0298a7900fa06b41f58165078a031a0b2c269107a026c36f831d02ca1f220d6c0db03ce03dc52440c584d220f440a87c280fb08d431a8a6703fe094c1288bcd16c61dc438e8351073e01f43f387e50d8226a44308965128627841c18613199d02a68d980a9177901f611a825304a22f345b1877122760d441cf861880e3004c31a8b31088601d4164863117fe2f2c542805314f201f45de85ed00e22f3c00c871f015203140d68bd10b221dfc2558dc718160d841af8c20835b1c7c029834305aa09f45c684031a9e288c4c48351214a2d8a062c019179e01d45e58053018a0d0c5e58bcd0ee22f3c53389e313ba219c1cb90bb046a3e2c6d740c5979a1dc438f8bd10b2212ac6e38c0b06be358a054cbcf0e3e2cc4533876d0f361e645e88bcd1572278c4ee8a011b56478c8819137098e0bec19783bd12521a5434b870c80e3004c31a8bff00e21e6c3cc8ce480e301f403a8a8517fe014c31880712236227c062853280e3004c31a807d177a17b403a863117fe2f2c542805314f201c425f859123c2285c3f68bcd0fee48dc77d871d0f3e0c3a038c63117fe2a1402980130c6a0acc03880d7015101c60388075045a2b5450b8a7d05da16442bf8fe90ebe0a52054c63117fe2a14009863503320acc03e8bbd0bda01c403a8bcb00a629e4054860716c60e7c0fd8b63150a014c3188bcd1fd21c741a181ad24b60a145c642b38132285c1f5881319c901f603a8199150a2ffc0298631236606e403e8ef31d4901f63188bff150a066403a91b30372110c53c80130c6a45642ad82b305c633941a187ed0622035c116874d13f2368c03e841286232f2c5e6877100e2014c054831085c718d403880530c6218140548b6307d601f41878007085224fc51790890e1d0ace03a80530c0e164444f80d70fda13dc1598900837306e48ac855f1b76129c44f41b980a6423c7798c2b0d0506660098635150a06641e383c503722d8a142cefb1c8907ee0fd826f98162f420fdc79900a60b544088c39094a446c44f41b9802618d45c6868d14f2110c6978a1d084637ec63a908883331a345428bff00a629e400986350c6206640dc913900ee2ef422184c30b0217b429a876d0f361e645e58bd1179a1c7460587db10de43645118361193d06e60fd863117fe2a140cc8a79002618d41a081b9050a0b8c8d9826e862338d45b142e380a6451c04d857124b50a165e8834100ea014c3cc87bb2516368c174859117962d8c171822d05e208d425584bf0c020d441cf807b028a2bbc06f84e7070614cc49f85a50b5627443e28284837307ec5428bff00a618c43cd81b905aa09f20dcc0130c6a07ec5ff8a850f362f2c02981b905e20b8c10c8433042208d42268631033229e45e6871d0ee2110c1378311095612fc3008741015205144e78b6318860b4406f8f5286232f345e58053113e) (ReplayFast.packedGroup 6 0x37bc1de400b880634bc6de8db3143a202c0ee8c750016114c43e402d83ae109c22d402b805600b41ba45b781a60dca2b5c5430a7a2a1a295c70d1b81147e95b900b223a1f041a4852310a21e5478840b5816a14aa252c4e515dd0ee600888fa863715ac25a42f9843e222a040c357111500665e48bc705f20ee45e08019010221a200cc01907722f045a48bbd178e12945df831b0f0e1e145978b9d014632e458944a580321b7222cc41b1c450f6653486fc874b096475b8261a602388a0adc42f216502ce2788b2a810300645de8bc70c7e01c46fe8b9c803300645df401b8f1e413c4a44019978e00645ce87850f5e2f2200ccbbf17920be45e380191c222f0200cc019178e37f45d6801b04c22f2417c815b1d162c4c1e2918480372f2400d8b612546020400d8bc717160e9400c8dfd175a298c434861116924514532408180362e2c5df8bc7074a298c67787cd145e32345a4835113e61cdc612401980362e2c5e386af016602045d6826112de2f2417c83d90bca0ee45e08795177e21a47458d350c622c4c5978ea100a62d242d992f30a6a100c69d8041094a4a8c0b980191af10ee65e482f9178e0ee43e643d997920be45e38081175a3a9c5ce426187b22f22040c389179202045e282f9178e219c5108c1110d61dfa040cbc905f2006c5c580810d5e0c6c3b6826116c24a8c6778a2f146e3234450845908062d22224c33d0f96112222cc87108b21f2c191844990a21c1c429426186360e240598449178e462c1ca8b2f04c219a2224c31b010218942db8bbe86371ec45e440b388920c6c04d81cb01021b940598bbf178e1e1c3b88785165e2f048b08b9c8167006c5c58bc701662d841d287cc8167006c5c5843f16ee02cc5a444498396020400d8ae7089216cc28f8bc5177e16dc00d862b171516de5e387870ee22cbc1758bc08a3f2f1c412874d00362e2c30c8bc6810316dc41d808084db100c4ed835104d90ee63b88bbe81031fdc357801b17161b9c5e38a6310f228bc64689e907722f2417c8867177e1dc42028bc1102202045e1821510e2312c2b3813e87732f1c2db801b171622544b7851f10421d345e383a507720eec38c4895978e006c5c58389063a1dfc905886716c20e5c1dd839302022c4a41dc31f25cd1c665b08b2f0e322c4a3bfcbc5178e1e343c58777165e2e746308bc08efb0f0c604401b80362f2238cc259230d006e00d83d9978e4b0c3d8401b97920be41ec877d107220ec4418bc710ce21a4318877f0e3649ec38c806900351dfe1ec8bc703da4ad43bf477d8efa2f1c5a48895173a153c79a8b2e8efb22545ce854f0efa2cba44acbc9178e2efc3c287ae90930d4473943d997922efc1ec87b08a9b02843e043d987b22f145e387850f0e2e744d78b2e87b321245e440a185760ad40508aef0a9a376c1ec484985f22122435cbc104ae2cba424c8250e9a2f1a40fc437258d20563f0824c8ff3142c79a47cd90ce2f1a3e4c0071e35056e5978b4902b62f1a3d8cbc70f5f0be4433477f977e1dc45e0477d978e1e1c5df47678fca1c321c5ceb71ade0e2c76941e5918207923b2c6af1ed91d36961886688df38cc11742f9978e2d241d783b3073e0ed45978b1305f22d845c5874d0cbe04142c7875f178a04c43cc846f178104c632f81050b1e04c23afc65f0f3616422c7c1e90b1d1d365de8bc7173a430c5df46ef8c7e387217ccbc7075e2e2c1cf8b61072e0ecc59783b516261bbc0038b77086a38945e08c23178a1ddc64689d105f22efc3ed870f8e7e1bce1b388708ddf28bc37786df175a2f1c3798bc11d822e7494192908de71b7c5d68bc704b21bc45ce8e650f0a2efa378c65d03ea014c3cc81051c820ba403b46ef8d5e21e443e841b18462f143fe8e2317811b7e32e87ae8d5b0e247d3467f868e0112320d0310f59022e045835b06fd0f86045824887ab12ac63242f98e3a2efa059c0b3178e0ebc6058bbe81672f1c1e7844d07c2044c6ea83f1075e16f464e80b308b621a417c815b9eae2efa059c3f106a6257c4ae8935129a0dbc1ea8abd060a06c4059817902b50be65e383cf089a0f840898c9d0b7a37541f883af0356190417c895d08b227ec17f88ef124e28ec198863d00c2078a17cc3f106a632b44a6836f07aa2af40918305138d044e1f88353075e28c45178a37126a25344508d3f06de219c1ea8abd08b6044c22c827302fe0be40d280b3139519a63be8bc08c831bc43204663924e0cc2320cbc70c823afc5d64641978e2ddc1d7844d10d232e4433863f16262e7432092e3126119065e38bbf14321dc40518bc08c572f1c4338619875e2d22309c81110a5180e0e492ca8c03014c14a922304a62bbc2fec0d7079117e638e8ccf1d1e0fca093c35701c60334093459b911e22c4257873c883b34bc66a840319ae295c1ba885f06aa19dc33a8dbd02f2166c20e45eb86aa0d5c49a907b12c612441ba429f93120a7a2f3c65509d21e546b692d1020e18aa2e9c3a50846174c80f8cee8ba728dc45088690dea116a2d5c35118651696044892c8b2315c490a8aee8b170f1c758421d868e168a109c48110921212005c3bd119a23946978a27138a28744b18a23126a21f42138feb08061074005835502b20dbc1b6867901a60874109441d9a5e28744b1887d084e3fac20183bd0f5a239445c8677083a))) (q (ReplayFast.packedGroup 6 0x1e5c12c80b283c32d0c03e8bfb1dfe0ed458686e100fa2fec77f81e116860ed45868335072e18243728b870f36014c6c286610bca424c2da84df1d8a47142b8912b15491f3e33085710f071a7c55246e583c2489a370c45717111ac65078d8f25bd175634f8398866b07842ea419b83360cd229cc1550a711116358844480030d54000467b90be19ea203c69b080d17ee21a85fa8db728445ee454d959a1532001c7cf0005199633286e48d131994370401f8cca007a010c66500411576332855c80331a2400c46878d0e00620b7c16f003115562aa80188d4b1a9400c46a78d4e00620b3c167003105b60b680188db31b6c00c46d38da60062368c6d100311b3e36780188d471a8c00c46a18d42006234fc69f003115662ac80188c4b1b6400c455b8ab600622a9c5530031099e2c0826687371e0c312418584520e6a01bc423006d00060008184897b0e7c424423b885e08ea23ac65f097901e623a8078805f00bc51c45fb878617ea0b8cde102e10ff6348891687f70fec1fe419983323cda2b8c65f0ae1282e2f68d3c8faf220c505478b879e295216ec79505b9145e1d6851685a30f043eb41818f16060208fc3af05a1039e08f80e6949339245f247ab8d6a1eaa13ec79904f928663cc922294132bdc5f549fda3fe2ee24fcc389245910ee21d90fa8efb4c043be41058cbe041216ac79505a9276e3cc8db491e7025c47944bb8ca212ea4e5c817255d26ce0348eda9347196c720401d8cb60072020c65d0081255e3cd9214866f10dc19b49498bce41f241ac83517e5028615e80a08287050c5ee416182c22f92102c2db0409213627c923c908b4bec5b647c9a4ae2ee23ddc84517051be64268b548ddf494c5d4468ba4762f72342d21117c91a0e83f8bf28b632a845ee459197fa2db21c8cc0516a900960128b3a83c32d0c1da8b0d00fa3bfc5fd8397031e07845c3418f80a619840a3818e83c30e5c5fd8eff16860ed458689a3072e2fec77f8b43076a2c340f08b89033a1adc5ca419da56a41920c7c25900a6164203eceff17f60e5c03e83af076a2e34586819d1722063c5ca834d1b522e1a1a6c0530f320d320c7cbfb1dfe01f41d7819d172209641da8b0d20ca140c95a85b1230e063c4c142fba2660bec1c8457b8fee1f020d4c1a912a90e663418018833b01f41d7819d07322e1a22ec68500310e663778b8c833b3bfc5fd807d075e0ed458692fd00e235645c7418f883611043e48b7080fb3bfc5fd839716862d2c1dd8b070af601c45a38399033a11745a280530b2201f40c745918f32322c1a690231d9915ee5fd8eff16860eec583828d226511765a5844fa1862d321ccceff17f609640c785911dfe2fec12c818f16860eec583860900e201f603e838f980e2d4a0cec19d031e18d44a4419d97f60ebc1dd8b0701fa3bfc1cb8c8a81871a2c00c40a588820e3a03ec65f01862d0c5fd807d168202946cd841f00321abc8258c89168e3e9c5a540c381862d0c5fd8eff0f3648540c7826b073101f60618b4313063bfc029879b04d62fec1cb819d16964bf403e8b470ac64bdc6b28cc50fee113c2298db312ae46ec00c419d81862fec77f879b242a014c1cb8457028e179475086f9168e332c8e284df0b6626cc20d904b20ae0062052cbfb1dfe1e6c90a8053072e11746cd86af1e8602940a38ea1199616b40ce445d81862d0c0c78eff04d62fec1ccc39925fa01f44a6434d84b21eec174834d1c490e6637c8bfb1dfe2d0c1dd8b0708ae2d1c0c78397145e28dc64688a11d822d140298661028e332c2ec8b4307762c1c3308eff00a62fec0618983072e0e64779853309be16b422e8c4f0af526ce5fd83971a2615ea22ecb4316821d748f3841f139a1a343e587110e26221c0e788530646117237ccbfb1dfe2d0c1dd8b0708ae2d1c0c783971d822d1402986610732051c5478cca87331e6c88940c396860eec5838eff17f6030c1cc84579f4e0e2412a8390818743a4061801912ae2d2c5a88b4313060eec583818f1dfe2fec71f86b513b628d46de92fd138a115c5a2863f0df10e6606190e90731030e5a88983031e030c4fc4399968e2d0c4c183bb160e063c77f801907322d443928a5d0d8628c46be8ceb1b1a2d1402986611396131c4d989f996a6385400149cb8d8639844318c7681872d0c1dd8b07031e3bfc5fd839713962d1c4ed80c30b233b045a240c38186014c75085e50cc2424c0a386d10b5a16d48e290470d0a1c4c0c6859093b729e44a649cba0824bf45a586ef1689260e5ab8bf3075e2e621c8c101078a0e423d9c86710d21dc43d947af8f5e38324b9c295078e01424b7d00f01e9257e56f8feb0f1d19ee33a867b036243e24abcb570d222d2a4a6c869129335641d78b4c880f101c0ee8db2921f450c8f245518aa21d82480c5ed21b123360258fb691831e6c90348a98f36014c3309092913f2ee45d48b55186e2f7244ec3c50f36014c2b1489597e62fac5ee884b1ac521ae5f98beb188e2f722a6c54d0f8520ee3bd89fc8f7f0aec21f87be8a731c8c29c482189a217b46c147cd800e3cb23d8ca930d1e19e23d7c007145d1dfe35e89208e9b28c41708d648e330a1415347078c5628ba14cc29923260fa236ec5ed17ea187220cc19f083119a67b991b08c57323472346259fb249da280c5010c45186673f8076877b) (q (ReplayFast.packedGroup 6 0xf5e07f86591d710dae2c185e885d30d0417985a285671b9c5dc91f30d760aca172c559073109be20d8429090245345c141898dce11ac43e8d79145e0fbc1fc8c8d170621bc0b3868d0311099e2a88a170d460e620b1c55901e71b441cc407b8cae4b42037c07b0dde2db486e8a9117f60e5c037826724aa058c0fa80f30836120419d8a891b4e18c4554859081e72db486e8bfb02c607d4133925500de01ec377868b0f0a2cfc1cb8b6f15121f6c079886510fa35e42c88a3114660d9c1fc89d31bae1d145ac805b0a0a207c7c2883281e72db413392550d162dbc3ed8a8902c61b9c037807b0dde1e1459f90dd149e2fec35780f3145e32347328865238e1f2431889e30c4e016c01c862909de207c71d89c881e71abc5b6826724aa1a2c5b787db1512058c03790dd167e2fec7dd803901e6068c36581b10f92406432b8c7916b2189c31489c909e2207c71d40f396da099c92a887b1002327459f807b0dde1a2c0b18b6f0fb60b943738785149e2a441358bfb089a1e3c0798a01191a399454d886f1476102c13742e596da1e14164876f0812089c5118c2113a624d4255873f10ca2174318912b02a342741b940f390f6200464e87ad11ae1e3c49387d90fb61e141da819b1066171c386840b10e2288c51389d31cca219451d80f30a0a1cf4610885b10ba22c41b58151117d058e5b6826724aa01ec0b186ee85af1afc35e887710620b5c79982698b4a066a133c07b0dde2db486e839700de2fec5488347008a2d8c08fd0c30d1501be03d86ef16da1a2c3c28b3f21ba2a445fd83ef106e01bc5b583470f2e2d9c38e82e516c6047c441841b16de09a4346826710e6303c8a68a1d101a34645ac8c751296259c43e8e6507ae06c43398a3a84d3220c0fa8b3f04d21abc7f0426996da106c432887d05d228bc21b826885cb2abc5b3406f80f61bbc5b6806f02c736a45b1406f906e01ec412879d16da0fbc377868b0f0a2dbc54d8a23144a274c6eb886500de00e492487fb0a0a266a037c82500f62fec5b686ef0f0a0fbc54d8e650f92219431890dd00b6287463a8a251bae2dbc548816300de16ec2f4899b0aee160c2bd406f80b607d486d8ee70e360e2423c846304ae420412e917b00de035c8ad416395222fec034912b06820b940b187010c4e1d643e1416380f62fec5b690dd03ea058c57f84de906f2aac544868b15562d9c5488bfb068e01ec3778b6d0f0a2cfc86e8b6f155e2d8c08f81f5110620dc20d881f16b22a840038a2f10ca21f431891ce955f01ec3778e9d16d92aae3458aab16c601ec37790c316d92aae3458b6d15222fec1cb8aab0676095c1498219013a2acc2b784df155e4952559c09701363112557cbfb15220fbc03d86ef16da1e142318b6f20261f6c3fb8c211c5214144324aab80f61bbc5b6868b0f0a437473288650f9218c4554c38900b640a2550c3ef0d1a01a484f8b6e9537370c5b742e98c6216441c4871480f70ba403d8b6685d30ba47b84a4d80e22192299c071180d01ee5b690dd00f62a44051807105d2495428ecfd10d150bbe2ac87c085d32fec5488b6d21ba0c741cb807b0f3610cc029834705360844177868b05d22bea18ec4330f360d1c18e925b102e09f2174c0530f3647142ed827d05d22d9a177c05316da18c403885cf02890ba66ac8b6c84d3001c5ac420f8f360d1c04d85db041e496a03dc07b16da0bbc5488269149a2a22134ca9100a619841cb8bfb03ea2db429985df0292147417480db00ed01ee5488bfb072e2db417785330bb2014c3308d1b15422bbc07f807b153e457c134407b9522014c5fd866116da14cc2ec82ef15422bbc54d879904a614c425f807a95372db41778a888a6743741778a9117f60e5c2998a9b1543095c5444a9b80a6198468d81f5153607241c4909a9537198402981f502922a6c5448a9f8cc207d402980a304a6138c03d909a8a6719840298d1b1ee22d9c3cc928b0a664bcc3784a9b8cc2014c6d6914a85df43745488bfb0ade4a0c6c282ef08652a560b38018950f0ecc012439190ca0e446578a8716312a4e5f58bef17e611ac72c4a8f97720ed45884a87876a301c58e4015a1c20052539c16f0d0d299e1f28b8294c713bc25446a38d421a8c03b4a558a6616d48494015802a2bba42cc1ed25691c164418ead10b2207c3824a3982da1b4c34347178bba1b4438b4a19885e1e3a508c41b18450e761ce8b1e8c5f189c317865701be2c7c1ce838092e71abc343482188d62ea45dc91f310410706855831309de07040e2862e81270d1c4b980928e332014343430386061c6248bc435045d21260b78018880314dc1cc42a1972e2d5453d887b193a0a843fb880903ae1b04347840085432b7c470887a84831c7c150821f04822322402c6d90c4a2bba372c3b1163d1b865aa8b6d17f6362a2b6cbeb17ca33e42b68d9683bb22e439341d783ba075c126468f96aa300c7cd906516750c9e34783268cfb15ac33e46938e4a29644024601982e06b2193c693064d15be86e8c231521139e9438b2289bf0e5c80490dc87930ed43dd800716410cd612f9212846320bc2b78830821f2e245cb863100e218f42f28b0d1b0a014c29a84c3045a44ac03b81f10082036c290871303924bcc087833d04622862116cd8509ce014c2f292d506861804178822d10a6035c1e492b48167) (ReplayFast.packedGroup 6 0x1f2c037825d0fd629f40f780db04de181c34686a710de1ad4636428580a61e6c57d82f1053509763188ba923e6142427e815180da017c5f98fcb00722d5434587cb15222fec1cb870113ba28bc63b8be50f2e11f4682907709de03ec5778629070a1abc06b887904a6320a036c06f21ba0e745aa405f8fde2fec548805f08e218c403691ab0af62ea45f78b550d161f2c03783970a0212ac2828bf3239609745e9888502a23234003886f10e2341c5c1868d07de181c14388050c4e18a4278812d01fe118a0a8cbf30c622d541a88bef0f9609ac2268a01145e357441990b71ce21ffc23c878f1446249c49a819b059210241138c4102a109765f986310c1246ac5f781110f9609ac22683970dce0a1436a864910b60dac4d58701125e2804517883304ba066c1648c408a03017c8d5857b17522fbc5aa868b0f9601bc548826b17f611342c4885b0e3a2f943fa8bd30b962fcc44890b71ce21bcc5008d5d08f220cc3ff8a230f1e274c49385010e891bce4e886f2912328c451789d30de7323437987448feb11c4318806d00be15ec5aa868b00de2a445fd839705091b5636a921a850b2fcc0fa87a5050a2fba2c4c4710c6201b402f91ab0af62ea40378b5506a22fbc34587cb152209ac5fd83970e7a273c4ea89d118ea289450090b708f22f4c0fa8bf32396371c02d836b0fe911e65f78b5514f611342e5883317e61dbc6f08e79112111c623c885b00da017c8d5857b17522fbc5aa868b0f9601bc5488bfb072e2fcc3f791cb0e0228bc23881f50cae016c1b587f5095609740348c410b121a7c536834104de207c43e8b830ce6406212ec05b0cae07d477387130c0e2bbc357833b04ae21f4151841b04ba035a3fac85b0e7a306c4ea868d144a3b9c45d887115de2e0c1f7833b103e120223cc06d00be46ac2bd8ba916aa1a2c0378a9117f60e5c3fa84718ca62fbc5e985cb16aa04443e5826b17e61fbc8e58885135a11e4577846305ee095c40e81cf0ed6131c23880071706144e40f90ca88e325f44df8a2f0a262494738847088f3026c27888bf0c4d118e5f98b550f962bbc19d8463145e11e24d6c09701fe18a445fc8051b7e18ac4df47f597de07d432b87ef0f4a2fcc8e5828580b60dac1428c410fea3b9c2be858715de298c303914f01ad0a163e582c900ea0d04179848104de207c5c1800707f222ec80c92cd145e35e451190b7193a06c44ba828505511a7607680eb1505160e2e087ff1b8a294a036cbfb0af61134548826b00de1a2c5aa805f00da2ee2280c227033501b68d58ba906a22fbc53d87cb17e61fbc11482170b0631d4616899d1c32294c85b878f0f5a1f64493890d00da0d9c10f822710e209240cd8a23144a38ac6eb88330a0226242f785f11505140642d88b101d60e1c43b85010c3901b65f78a530f1e249c3ec8bf323562ea453d87cb00da30843a28409081627440cd870d1402171c419406d8f1e26d45f991ab17522fbc08887cb095612cc25788bf00c21dbc03688990d3a289c2e586330d7245f245fc78f14f61b0420588711446274c49a873f06e61c8c387ca7b0f1e2a0c06786c080db1f2c5f9886f144e2714511893517de0b242048c410fea0dcc2be80cb0732181c357865d00da2f4a2c1c9cf143a27fc3b7886f10e20d9c2058745096604fc3868a051ab624a4400832e842f2fcc1a88bef14f6068434a8697042e273c50e89ff0ede21c436083670e8a160c39f80eb11cd160e386858310021ffc44887d9106610c42828cec8b07266c28289ac842f1b0c2f68c75133a412c70c8a5321420dec3c7904d0c461b0427e8409044e30820d0c6c30bda1e945f98bef10de36e486c92ed143a1fdc40087ff0e4214dc63a8a411c32158410b405f952215ec5fd839700be06848e540c1843e03e202fcbfb152201bc345857b17a6014c27c8b5506a22fbc53d87cb072e2fcc3f791cb0f32028c5dc846b0182197c41b8a2f10f233fc66287f71706106c689805f05360d043fa85830e1d20de4e88c8d13321dbc4388de11cf217bc033836712e21e7625a8742818311ac5dc822917a613e41a88a7b072e216c39087230f3a3234315876f10de21c46f08e790e4e1a341b4865f1116158c34380eb029603023cec85b133e28bc5298e71198a42843d6837b093725dc24d86228e1f161c29a470193a23234387457b8d1601bc5fd8a91072e0e7c92a857b2226028c0d080711fa10686051805303ea198495c909b150207240d0806914da31020d0c7990e2a1c4c03c85df14da1fd206ac16725b2068406a855b003115ee377806f073e49546d48b4b0cba0e5c5fd8a9124aa01bc1cf8b57223e1bbc6d48b4b03ea1c043ce91130af621e443d8c290d5e106c5a087130b061fd48a68a6c8af701bc1cf8bfb15221f2c3778b571b522d2c1cb8a2f146632346eb8e65105a1f242dd857a8f3b1f2c3468069188233dc20d8a6c8e032fec037839f15221a2c92a911f0dde2d5c6d48b4b03ea444c3f783970fee39947e887c90c62016c1b5857b143a31d43ce869f18821aa417487010c4e13bc2ae8a408f3b3b9c3898aef0d5e21f4706841b21962d022bdc05b03ea1f2c43788710d1a0fbc7738aef0aef0cec146848089bf03ec23e447997a6122c244806905e6106c40f887d082e1abc35a81910d0d118e646800710e22e0c1f784370901)))) (q (q (ReplayFast.packedGroup 6 0x292c548805f00da49547c98f9510021ffc3cc86ef04ba1b9c32e8b570fb621c45118a1d18ea252c73287c900b60a1c8058d19168210a47108e0d036306c43ec8a3b02ae19cc4588988850f0e24814425d9b522d2a120c1890fee1db4037839f00be01b45488bfb0d16447c3c28771068e214c3778b4f0bb609f20c4c18910c601bc1cf806d15222fec345911f0f0a35643778b4f0423014c32f82d504f907be0b692ef0a990626548806f073e01b4135886500ea06245a580130c7e1bbc0519112831301d492a8a9100de0e7c5ab88650c6201b45fd839703ea07bc0c486ef00a64ae434591130fb6028c714909b0b76180a0c4c39717f62a44037839f16ae01b40fa81ef00ea495443286311cca1f241088189071107be895834103dd08460368bfb03ea1c4c2dd8e290fb61a2a0f7c68d2256228c6078b410836103c240418980da2fec0fa806f073e2d5c1cb81890d1a44ac451833716810626037839f16ae01b45fd81f500ea495443286310d161f6c4388e29143a16ec63a8c8f0e2501d6037839f10ca2fec03a815195222fec1a3806f073e01b41358b4b002618fc377879b0866041468085cf1b46496c10880971392035c65b40d597f601d6146856e80bf01b40378a9117f60e5c02f8347050a01d41cf80d5169615bc441824081ab01d45488bfb00da017c3458397068e0a1486186ee80eb2fec548806d00be097403a8bd317e62d541cb8347050a1f2c03781510fd629f40f780db04de06246bc887d07de0fe45178b830c561a9c06a41898d5e1ad435383991be2181a0a8cbfb152201b402f825d00ea2f4c0a88bf3072e0d1c1428ba916aa29ec34587cb022201bc22680391f9601240c489cf13ae27544e98c75138a289417088790ede21bc6f08e790dd221ec0c8c42f086212da0c4ce4d0e861db43b9821917ca0a4c23e825304ae13bc8b3813d81ae0e12024cbd317520d4453d8397177211ac8f9856d0e9a1e5c4e9897f19d626243a184c90be2012203ac25d17a605445fd8a9100da017c5f98397068e0a145d4806f16aa0d4453d868b0f9601d44218653177211ac09e80391f961d344c489d312fe17bc2f88743009308641b3821f053635e44478049085e10c446e87d8827b2ee43e583970fd629f40f7826f03121c1c662407584ba2f4c5fd8a9100da017c5f98b55068e1f2c037839700ea1fac53e81ef0b1610440c8826f07de01a45c18d790d0225ca03ac15117f62a44036805f17e60e5c1a3868b00720a1c64a924d090604f403a83ef15f61db43cb8d62850f3f2c01c825d17a605440368bf316aa29ec34587cb00de106c3298bb908d61d346bc89d306ce1d0a12ecbfb152201b402f8397068e0a144418c2304830114174806903ea220c32e81fd013e1c6c03b87f3229a072c41c80db0896181c18b918882a30e5c548806d00be2fec1a384ab02a2220c0fa80450cba0ba40fe8069126601da109c901177105461cb8bfb152201b402f806f16aa0d1c142825d17a62ea434584b309562fcc53d87cb0222113414388430426194c12082c505f229f401c8fcb08c60ae43808151145e13ec7a38e710dfa1a6c53444638ca61dcc2838be51b7e105e83b880501f50be603981ef01b609bc303887d0e0e1a9a162c397152201b402f8bfb068e0a141098653050e210c5e98ba90d161abc35a80fb17ca1dcc16284c7111a054453e86a707310b16329862681f711f407d862884830e5c548806d00be2fec1a382850426194c0378b5517a62ea434584b309562fcc53d87cb137e26f464689e918ea1dbc4378e791c8e39c4033868d130e181c06d8a7d00723f2c33788791bd61ed2109c39717f62a44036805f00de2d541a3828504ba2f4c5d4868b09662fcc53d8bb908d6084c4e089bf137a33ac6468c7520921dbc73c8cc51fd61c341bd87d9099a1882109c46b17720e5c5fd8a9100da017c0378b5506a20d1c142825d17a62ea434584af09662fcc53d87cb0426073c0f782c50dfa29f428380391f961d3415c898913a61c9c2f882f90e7d084e5fd806d0d16017c5488b55072e0d1c1428ba917e62f4c12e806f06a211ac20b8463177212bc2598a7b0f9604442268213083635e466289811af610242058a31031203b407587270d8229f4534888b00722494120878e88c72ee43e5839709fe13ec6df86fd039e084c20d8cc5031228bc53e8fcb0e01105e2358bb9050e0e5c5fd8a9100da017c0378b55068e0a1412e8bd317521a2c2598bf314f61f2c088844d07de11ec4388d7904de288c50e8a2706f610bc21887eb13a633ac63a89c50c4200e427f8f470faa1a6c25b4287872e2fec548806d00be01bc1a3828504ba2f4c5f98ba90f960a1c1f78871144628745138ceb18ea271420b8bb908d6331420d837b192a18840e78f7a882f0e5c5fd8a9100da017c0378b5506a20d1c14287cb17e60fbc4388a27138a288c49a82f300d209745e984ab17521a2c32986070196036c1b98a7d00ee105c10c87390afa054426384fb0c4e34542548dbf100a23cc4e44287872e2fec548806d00be2d541a3828504ba2fcc5d4868b0f96122c241858b039e07a420d8a7d00723f2c143839d17ca41543b98701145d0e763cb8d0518890a1e5e98bb908d615b46628797256a28d442b89c51cf90976036805f09560e5c5488bfb068e0a145f9863117a6) (q (ReplayFast.packedGroup 6 0x1bc5aa835114f6017c0368a9117f6013437381f501ee1fdc55387fd10021ffc5f291ab0d161f6c03d82170c12195c36a826f170610a400383f9117640645178d790362288a137c65720160a1a10bc26b17522fcc5f787db0f8211341cb8bb91fbe085c3b582ef0aa60a043e18b8304de0a74966407b8f8241d42a8876304a601ea14bc657050d060e21492cc81ef46ac07b806d17f601340fa86e700262fcc5d48bef00de2d541a88a7b00be2a44135844d0d16472c3ed81831c5220b41b483670812102c5018a0113fe375c4e986f30e0231d482984b310b61c8c43c887b027e1c9c335837b116e222a0c1cbf30fb61a343738ba914f616ec2e085c703060a5c20583f90e1a2e0c1628a31145e224467587010a0a13ec7e5865d147a402c3898e6307122ee2162d0b710f200d443d429790e238ac50e8c75216e21ec0cd84310b49060e5f98d5f143a31d443c865d1d3103de026801317e62ea45f7806f16aa0d4453d806d152209ac5fd844d01ee17042e3868b12a61f6c4378cf714462894217843113a624d46eb80890f1e20bc496832f00c20b2420482d30fbe0dcc25580cb0cba0b8a07bc01317e62fbc8d580f680f7195c1c4807b069d03de3978a1e809b004c5f98bef00de2d5402f806d17f61134548839717a603dc5dc804d03061afc35e82c505ae1f6485b8a331bae2fbc5d485cb23560a5a16bcbfb00be004c5aa8bf317a62a44037806d089a03dc5dc8397009a060c1628bef1752172c53d82d70d361a6438684090fc646ac71442d797f6017c0098b5517e62f4c548806f00da113407b8bb9072e01340c182c517de2ea42e58a7b04d646ac50f87e10fc61c342058e79181e289450e8dd718ea0b5a17cc16d03990bbe8058acd0f8215642ad8553103e2bbc174d14d08250b1635f86b50d5e2fbc3fb8aa710ee09f43e087c30ab2154c14e82c506722e0c2a6881f25b50b1653d868d0d361a64343870d029615343f190191705060e5f78ba917a6172c5f98a7b023e060c34686990d220b1438684091abe1f8c50e8d7918ea10a46ba887917062fac3fb87fd17ca402c2a68718858b2fbc5d48bd30b962fcc1158a2f1466001c6eb8b8323560a5c3fb8aa70ffa09f45f281a320160bbc577429793362f7213ec80108e508ae85b8e7108e621e20c1c11f0df632f44df89bd10021ffc6468c751abe21bc7388814823f39e434d8c9a809b2ee44428bd317e60d44135844d039e0134030840b1cf207440c1817702fe288c5128a1d126a375c63a894b12c60dcc7108b83023e486443e87f7154e106c24287c1229a14dc33c8552823f2fbc63a90b717521af4044892d0336047c8d58d5a823f31d485b86bd0f5a241439a86b50fb608141158fab12cd01365e98bf317de29ec088844d009a1bb435f86bd113220042178cf70fc21f8c534404d910a2f4c5f98ba917de0444226811f04fa28c45178a33146a25fc6468dd71abe27145f78ba917a6172c53d811104d646ac026427da16e39c443c87ff1131047e0e78bf30222113431886f51cb22fac08f8be504fa21cc90c8a1d10021ffc63a8e71113109f61f783f9090a122c5c1881f09e23adc140847c823f1ff490c887907de28cc2458dd7064637da07bcbef175229ec088826b23561ae408f86330b9603dc37e89bf137a323463a8ed12092357c85b80890fb224b4386819b0fc21a644e1411f9f8e36c473c40f78d7218cc2e580f7143a26f44ff897b1abe0136658870d0e4e29a4453892912da020c026832f1cf61f6c6ad40f798ea3b4482490b71131004e037839f01ee1bbc009811f1695097640d82ee81ab1e5c30d40758d5e0e62009c0f70dde01bc1cf8013168201d406a83ef152201b45fd839703ea19fc92a865d04ba120419d827d15521f2213ec39717f62a4403680d507de19fc07b86ef0d6e495212ec81f00b6083e35b8b4681ef01bc1cf801316822a4403a80d507de01b45fd839700a61e64051825d169607d433092b9041e426c8d283e9013a0a5c1298a9f01ee12fc298425d97f62a44036805f00ea054492a806f073e028c5a386350a39083e02980a30cc22a0484d415184fa02641074013952201d40368bfb00261a2c10880d507de0e5c0368bfb15220d1c02281511d521bba009c06f06b20e7c214807500be01b40098b4b058a21ec70687f71f261abc1748b4704ba412c4a7869f0d0e0f6c3e142e98cba016c313862909de03fc7fc89c8858b01b4037839f00262d2c32e8bfb03ea0354548807507de0e5c518825d00b615dc143425d928201b4037839f00262d2c32e8bfb03ea49541ac8a91085201d41cb8b470d6e1bbc02992b92136037c0e48387046a1bc2009d255152201bc1cf807500da09ac3738da90dde028c88f801310c901d6037839f222601bc1cf8b4f00ea1dc43454241a3c60de443d41898f8244742a9807681ab01bc1cf81890482035412e8f9502a2219212ec06f073e03545a58a9100da090412e8e690ddd09760518a4c81ab03540c487f7152201bc1cf805f00da2fec1cb81f50cba44947ca825d00a6041495c80a3051b426c0e481c7134601dc23a807914d90976548806f073e2fec02f81890fee03548928f931f2a01b432e82410dde39943e4805b20ea0a1a06ac68b00de0e7c548825d0f361bbc8618b4b00de0e7c06a825d8d1609040c4806f073e) (ReplayFast.packedGroup 6 0x134009805f15222fec01f801b00262fec0268bf3175201fc041846b17a62ee45aa8a7b00be01b4088806f089a2a4426882410eda1a2c14680cf1382288c5188e1b0ede064466240cf99d636340f3862080ff004c041801b08d601340378b5506a2017c0368a9117f601fc42d8151063a10cc5f2883d13421f0c5f5407f809a004c02f8a9117f61a2c7e5871d1a5a00fe5f28b0b0f81006e01f869f00262fec0268397152201b433f81f5007e308c5f98b5500fe45345c1800713ba267c4be844700be153c5d488830dce020c5dc8825022201bc13580cf1a2e44945f2876d0d161344667871d0e063a3c1be8c7119f20914262801b0c621c5436986071ff2035a00dc01b0d961882067c01317f601341cb8a9100da19fc0fa803f18462fcc5aa807f229a2e0c0038a2f088e106c3fb831f11022bbc35781c30d0d025e1be875680ff220c35091a30e2e207a01fc01317e6020c5488bfb009a0d1c412806f00262d5402f806d0222113404b8b83019e03c401f81510f3610cc92d8be5049e1c940628bea807f2f4c3488bb90d8617b453d91f300fe33ac35d803f145e28d464689970f5618ac4e28e7909a605ec3f28f7681e30134009805f00da2a445fd83970cfe308c1ee881f0f8e3f2a067c013012e2e0c5fd8a9100da017c0378b5506a201340418bb90bda0d1c088844d072e26240678be50f2e054403f8c230fae207a03fca3117721b0c5e991f30d2239c403f40cf8e8e004c5aa806f06a2020c5dc85ed131228c4511809717062fec548806d00be01341a38a7b072e1a2c06780530f36153c92d829b15f62f4c17b821905921d3473c8de115d60a1a067cbb916aa0d443618821113e07d433f863103fa453204bc01301062ee40378b550d861eba041c28115222fec026834700de004c5aa835100be01b41cb809717e607045f280cf0cfe308c1f7841b0d1603fc16185e30bba45345c18007127e020c12286cf09ea18ba041cba90ee61c745aa8b83000e2774638893f083618241a88a7b0222055c0aa894f131203c4041880d01ed03c62f98609022203c40d191f915dd03c631d87ad220a235c078415596aa2e0c00389dd18e224fc53d9007248a055414e80f70f8a20342ae87ad091a235c31d80f12209055e2fa815712a103fe32b8c230cfe0d1c977881307521b5c21c83850c5a3ed48d189df05ea20fc14940cf80260e5c5fd8a9100da017c0268281012e07045f28bf30f4a2ea41a38b5514f601bc5e980ff04821db4345871d0efe0a340ee80cf02b6093473887d90e1a1dbc3f382271c01093602f824500262fcc5aa806d145e001c5c18acd139205bc06b80c8848b156c3e0415b885e20341228454819f39e450e8c7502b639e450e8c751ce20d4438e8a23131224d44e9869b081605d43bf86090fb21cd4126905306e6033c2fb424d923a1e9424f8189170610a419c41dd8e3a1dfc5f9835114f61a4435a868103ba0184205840d2432288c50e880d131231d42fa85f31ce22a0c3ec863b043e231448e82aa83bb1ad438e828d0efe07745118a3109a639c47f5824c83bb1c7414689d303ba1f9c113873e83bb0d4438e89890d021ca439381dd124622e440682ab043e090c464428d9bc230646aa42878e521c9c38689230fb20aac7388a31145e262445c824b848623aa0eec6b514c221e40ee8a3084830d1c120885283bb363438e87730fca262472181dc83d310e46c940ff97a62fcc3fb92ef102607240f480ff1706207c24083ef049607340b686910d6a4862125cbd317e61abc36c8691243109065f9834716aa3c4412080730bae092c5c181c90fee30e2125c347103e30e49778841140d09067888d5310821f020e0c3470f2e0a1c06acf5f257e3c843094097809a004c02f806d15222fec1cb919f04820a1c5e9828d17e6035404b87f7256a206453080ff0872201417c409797f62a440268241051a1e5c162881f0496025c6ef81c0858b13c43b040d583d20352146c39717f62a44036805f009a09041438013233e0a040378b8308522f4c3cb834716aa2fcc0e483f920321a046bc87f702961abc4298b0b0ec211742c08f20850f1e5c1a38c23224a1f5c95a83a90dae40d2120c01317e6004c67c8be5233e00e41408ba916aa01bc5ee87250ee61c044ee8a2f04810a065488bfb009a0d1c0098b5500be01b403781510f360c74219925b1b4620f41278c4317e644d43e18cf914ce0726003910680f307a41eb404d80262fcc02684f900de2d541a88a7b00da2a445fd839700f2467c553868b23963f2c0518bb902362f4c6b281c7906e28ba08dc65f020a028c3cc805303ea0a3495c407980f21abc009804d00da2a445fd91cb01462ee423586c32572469434f868680f3004c026806d152201e405191ca80f3004c0368a91009a014c5fd8397023607d433092b92136071c0e482810d1a3c6438985df23961e6403c8a6d020a01da140c01317e62fbc397801317722fcc5f7806f16aa0d4402f8bfb10de36e450e87f70ffa31d45f28e0d17061a2c0d082ee8237004c5dc8bf317de01b4548804d00a601bc5aa835100be2fec1cb8bd30cbe1a2c8e587db0f324a2c2b1811b10de06846dc8a1d0fee31d41778e0d1705046e346869104ba1a1c08d8aee842f156440f40f79c861d443a78245099d01ee45c832d111501360098bf317de))) (q (q (ReplayFast.packedGroup 6 0xee3db87b50602150c01d8d6083232d0c59f8191192e33ba2fecb4d0f0a2d142ef863504fe175c3cb8b570f96069c39888111ec22d1c4ac8e8b1a322c1c566900b00a6197c43482d514f22bbc2f292d50bf918d62eb8797169a219c3c28b4504222c1c4348e8b0c621be45a389af0b724b44317cc67221a4ad2316c00910b226ba252c5dd03e612922ebc5d71699179e06b86068bbf2d346058b4d16a6177c5a188670f0e1e145918b450bce2d2c6cf8869160e3d4453c45e78bce063c5a3861b9d162c1a18cc5e50f2a0c622fbc8110bc317943ca8aac8bbf2d4c5a691750baf3d5459145d18f2a196c01e91ed00aa4ad416a8e2d067f0cfc57745c7a3ee0a942df45c18812089c7cc45bf8fb209f44dd899a8b4b004c4ed8a868b17087c54144fba08a2c7a237c46f22ed10f627d805104b2067421e918685df20441774589910607d48ce86ac86df0dbc66a88748b030d1c4d788830782122401c8255215a0e248624285850a153a2bec883086a153c4d783470782348c4d984890a5a42b22bdc0531b0a230452a8e668aef10d45c14285868e0f1c142456f8812089c7f644cb9c72158a0f7c0670d82264c41485d1095e132c286416782ce29f40f745638d9e19542f2922b0e261a1c44192808abf19542f2922b0e360a2c1c443a196da2fcc53d8ce907422e5a2a5c259033a419485c91868a631b3c314418f878a276c0c7451d89fa2cea283c6cf1ed9129620884a48a0b220c40887950bca38b495e8a99067e01dc35181f3141a1c5c18e4501971e2f7c0d38c2489fb220c1a383c10912067227dc3470f2e34aa274c125090d138e3ba878917ca0e8c5d444d38e52012c4968fb6899b1c8c39f44b78d861b72254d24710c911ce2398b50891307b421e8488894b207c243448591621c34066822706e1120632d853488f74c0400a44798f3204c223ad301181101e6080847500f2403c25244758cb2304a239c3b516350c5e40282e585ca0c5a238cb1d0c862f42231c7990331117e2f8888e88bb22c439e445ba47e009222bcb1701462e821acc359235511568fe92992355112e5fb8864880335d447886af0801065602d864f1bfa0652223c2351a6510fe12182ab11d510e602186e287ef1af435f808903ae24b41a643f199d221ea1f4d0ef16fa2d3c49e887b07bb0bfc08c43db9762477452e43d98fee41921ebc39703c23bfc64580fd03390f4e739893c87771c7c3998a0916fd0ebe3cb8522875327f45d8438da5021a1a1c5c87b084638c21c3c5431505007e00f923286fb44cc21f86ac858f43d43b08cf309c60b1a1bdc55f08b90de65cb83ad1f362c7c22b8b3a86d3078422b8efe86cf1b3c31343598caa1db45fb834f89d24b3a1a6c45f15e6116a188c799250d091e5cb83ad18063e6c1238b1e846308c4188424783fa2cea104c209048d0d06274918f07123db219dc35507e50ce61819054866f10fc93e881b09e20e2a196c16700ed0c9e51f8aee863b1b4c5774311862220c218bcaef02da1a1a17ccaef057610fc3f842f59076203a0bdcd751f761fec85781b702f503c65c78bd917b603c45b242d7883e0fc41a9836d196624c41918c751a22214a169c07110d102061aa808082ab2f4c58f81df14f62ea4560815503be1bfc1938460858b0cf466142c186a622e4483891f07ee1c9a14dca5903f501362ab804c8527156c0264287917a201c3da4281801a125c45e424d8aa607bc00c4241a3562ea45f78bdd17d62f4c2358dd884472d143228b0683c307841dd854a83fb0f141a641e983d2302c0a1886883d32d4c58e8321195d079e4338e6523ad071e22081cc83870ebc0f041c1820637fa0c8c27f058105ee1818c4c82af088c71341558b7e1acc37e4151883e2e0207fceab0f7103de00c8f630d0d03ce2aa80f281e3108c7dd40ed846a3be43b99152819f33e43818be4818b3ec4303409783ea19740fe4083886a07d4927865d0c9a07f41a29099244901fe01e87a7249d01ce05a80d280df217c1e9867680db3b7c93e8c3c80bf1e945f78aa71ace1e7c5188b8313a626244618351167600c45b6404d897e4782024c43504be0e341ca83c30219008e0118e55189e01cc2ae403f8f721edc403854480730a44149879b00a1006e3fb8bef154e1ff41778be480272fec548806f00da017c0098a7b16aa0d44026834701062ee400d8bd300fe00fc31991f302a21e6c219925b0d162f941278bf3018a00e48cf81c71b2d00fe0098083003611ac5e98a9117f601341a38b5500be01b40378397007e014c0a8879b063a10cc92d8853049e16ec2f08bf30092031467c404990f2072451a8b83138a453437e81cf251100fe03f80130106006c2358bb9009a01bc5d4803f0fee0124408809717c9012601f87f70026020c00d846b15222fec026834716aa01b4037919f00922f9495a8879145e32345f981c910e22e0c1f781e88093004c01f87f7175201fc041801b08d62ee404b806e807f004c5d4807f0106006c2358bb9009a017c036811100de2a445fd803f007201245f28cf9012f13446cc8ceb1b1a025c3104049a33e0d1c5aa844d0f2e214c5f985bb17ba2ee41a88bd314f61d344c485f108d62ea467584c913a6012425980cf0c42133427f873f0e02087c517888b1ce22a2a067c37b01da33146bc8a350812102c4e283d8807f) (ReplayFast.packedGroup 6 0x3a2c58b409180c200140c8886710d21db43c2813d012201c40568631173e2e1c56086910a0634bc47c8b5c815b06640384091827a21a4433819100c2001404891ab06b22e542018bb7064217b436181fd225e2dac6bc87311c890246373813d10d218c44338785032201841358005012205dc16a8b87034e2e94201802b984a00ac51189d3126a0ffa048c13d10ce1e14434819100c200140488b9b14b62e1c8db85ed0d86100c0568d790836108c2c883c51c4902b60d38731256e26342c840918dce04f4434863110ce1e143b6819100c209ac00285e5021e4b5420182ad184a288c50e8a2913a624d463a88a107fe02b401581a5256e204414b87ed14fa44ac1c587470122350417f893c81231d1c20d89b9084a344c04882f50fe20364064858d0576180c57741a5976a1b0c31e8233031e2c6a015cc25143a31d40568403144624d40158a291142258c51289ed0e3e0694477892703b2023c031853d03c6312c3dc81231012201c681802706620c0c6a042ad83220014433876d027a0184434810f080618c496a87cb034e1f4c3f387e50e6e4adc408861306460a5c50e895b12621034230802b06da0dd439383570246137214bc74718ea30b40568297209624f425e8b5e852f1d1c20d89b9084610942a68e3105ea0f9c3e0858d1d76157209ec8670f0a1db4434819100c2001414b8071027a028e8d580a308e104f6318834703322e7c06a8ac114c20f1c07d847d0fee16cc2778ddf027a1a2214bc8690c62219c3c2876d052e46ac13dc11b04f607a208dc3c7020a4ae4029811b251603f42b88aee852f18c41a3888304420d040bb805b05aa0a5c50e8871037a0fbc40f848703da4ad425c8aef1cba404c15687f2852f05dc16a8ba50e3e45d45ae835114b6088463a89e7185a259c25e8cbf052e288c64689351f12106c2148c2316e62c3c736834d0cda16a4204822719ad0d3638f8883068e312c3dc87f7053a3974809914d0a290a5e6168c750ede0a5a1a0c329143a31d41a08b9b236e2844825434191060d1c4d7854f0c5a1fdc95a806910f607b46f44329910621bc438868d07de18b410e91b685af3c443e042d58f2e4b444088f5f20ea377c8b38389221a18a206ac7cb01aa069a14bc40d22ea0d1c441822110de21c4346869507de18b452d81bd16ba1c3436084bd197e1f642c686c5103e21e424387f711c207cc8928a7d174908b64ce8c750bda1b0c52e8c6b217a3fac17a42218f2e1f2c0d3881122490646030800517e208845cc886710d21e145d581910c621e5c0bb8bbb0d8618f4590818f00a608b45b780ab2542130c06f804100ed08865f8806110ce21a43c28bab04222c8441a863d02ee2eea0c8d2ad1a0220d20bbc7970cb6179496a85b90c5e0d02077d02117550186002819117be2f6c59982d5052e435c43488670a1601840388d010b6101865ef8b8f184a288c433876d143a31d40568a291142258c675893510d218c46468bdb0e8e1b9c2f292d502ee17b43618ff500c203bc34a92ed0a7a236a030c06104420ca4528837508c20d5c0f1906701a505de5d884a7129103be4338b8f17be29ac2f686c320963fd492580ef0d2e107433b827302ee1182077ca5d0fee1b0c7f58cef0bda02b4535870d0d8240dc46a81a50b1a167c5ec802301dd0a5e5ed8bdf10ce1db42858297069a2f2a14bcbdf110617440b2868d225601a44378345143a38b463a87f7256a297468e8c67176104ce44181f502660a5a16acbdb17be29ac3a387cb034e1e94433876d0a163d845d885ed0d860b4c0b285e5171e435c16b82d50ae615a47f38d2e85af184c5c78b33059208841a482d720162dea16ac6c30bda27d43f4840d0d2e27c450e89ef13ee41cc46d4191800a06447ae88670eda47f43c387850a16291c1ad86e70bca196c16a92d51652100c61288691446287451489d3126a33ac63a8963114202b41ae88ef124e0ffc04781d900c6078c74381230752011c4a443ff8592089c1ff912b1ed6032c05c874286bb2ca4056874711a627dc0d2921d10223d8459685ed0d8629748258e8b21c633bc7f5880f08362c9c2cf8d1301df188c05780ee83b3249c4d386c1011e1a5c0ec81770c8e17b43618676834b02b40d2435b96620d3653087f710d23e4403842d5910617440b2868d225601a44378345143a38b463a87f7256a297468e8c67165909fe441928f071106463e581910382069c43391fd0a1620447b088690bc201c20e0c68310cd06964708d0b0ef1064643387cb0d0647f428581a71ec20b4c0b2c8830f2a17442f28f09225502ae3ca85e5090100165a68c0b0bae2d345a9800501562d0c4338785168a05945a58d9f10d22c1c0518a7882cb141c5a3861b0207196c2f2879700a608b46c28535098601dc3c1804120ee4bca055cb53169a219c3c28b4504222c1c4348e8b0df2141c5a3403b8b3e0bd2002cb530bae177c59f8b4d14962d5c31a8b4304fe219c3c28b450bfa02ac5a58191146228bc51b894119d632344cb89e91142101400289cd124624b45a08103007621ba081c7970cb6179496a88111ec244745a385ed0d863a2c58380531b0a0b5429a84c70046130c31180d700ee037c0b2403b96ae1a5c52586950e4e1b040558b4b04d62d44081803b0fee238440483410d8e0d345a381c1034a17b41ae835b0cf9)) (q (ReplayFast.packedGroup 6 0x246c93a40fb8abe44ac35487ed068a03ec09292bb25dd03ee2f284210abd03c6941803d00fe44ac98087ed068a146205dc005246102c611a80928147196c3ca85e50ba2059489582f305da215c95a81ed074d018663384471f1d001603080b102a202c405d80a300c2001407881b510ce254c0898b7b000e063c51780fa82271a7c089418f80c22094433835912a606d453580b1017600143a3800710d22b8c4ae8143144608cc0fe8935171e063c42240fb92a61a7c3e5882710f603ec92589db04b506d6605806081e302c40518061104a0014605886712a6141c0788a2f191a08cc28040f180c2028c0588c0b10ce254c2838061104a07a411981fd01e1067640e84372195065640f9202830309640e68eb725920be2077cfdf0ed5028e03080ef014605466058bcb03022e8423182d281df018441280ef05dd04f65ba803116bd04ee1c48626826f016c2ce813706d6207c86581931dce2bba09bc05b201609bc3e18389032a0ad4171410fa5a241d41c48aef0c52443415e91a8820730b463a8429190e21f2077c0610cb602c43cc80bb181603bc1a78b8f14d6018441280050e8e2ec436181e903fa2d941448a65084628dc49a88a104d903be03080b10f32196c412827a817701846058bde81630184051cfbd10cd024611a80bb011901860308005021e02440518bdb01622f2c09e8bcb171e3afc5d840b197be435c0588ba110d21e5c31886390c8a2ec458b84df0a6102c608181368147024405880a301de0bba07dca3904ba32aa077c0610d3e043c5ca8091000a1d1c2838bb701de1e9407d811394720faa07dcbf11702054400381131baa32744ae8e1707ba0bd2077cbb717e200140878b9508060244907886914462874190894118ea07f413c8611253902c6048810f00c203bc058888901f504b616b884e81f704b43cb82d310d218c4560847d01f613c44028819058902ce3cb8259039a4ad405982c515dd04b61d182d281b30a4c40889cb0312153456686a70d0e036466940b18f2e001434f81bb14724ad40818119016204ec0ec8a7d0aa22a52058c1a710d218c405886cf00b604b2058c591236e0d44088819d080630946f98a7114462874058894118ea108c677887b193a06d43088896833b07e45c341038d3e28e495a87970206196c2f2819d0da22bbc12b833d10a604641e58d25210506ee3738797000a1d7409b81bb256e20444dc81d904ce1abc36986d11af2112457741d98c9e0b520ddc1a710e221a450e8a2918ea2284433878516e62e1c8b88ba51a0640646ea9183193a202409189c6826f1e5c081865b0bca04dc4dc819d0d5e1b4c3688d7915de1f2c8ae81a6833b1a7c1c68712826f196c2f2869f04b2067436981bb0e2503be087800501de2f5409b90c3175507360b681090db211040dd81cc826f2f545cc83a31d7e2eea077c061012204dc077412d8a624b44096413782060e8c5908e8b1775046634f8a39033902460878061000a1d1c0488a6b17be2f6c5998b8f026e30944348a23145218c449a88a110ce1db42858119031e2d9407b80711ea216c207bc69f0bca4b54055827501ed063e211826c81ef1a7c07b80aa82332e3c5bd924b023209cc69f413797be04dc44481d8826f2f7c0d387cb166617dc3fc4091831e043c030813705a60e8c04841d98f96069c40887c30f8207043ca8f1108ce148a0e0c7c3153221441868348826f07042838090825b1a7c5398687073205b46f887090c0e03140968136838300140e081d910ce1e1c2858b29165a08142018b2510d2108c8668df2840b1a7c3ca85e50cb64b54055820504eb204449d90f50bee181412f8cf3008629f2102c4ab040a03de07b816d02de4ad48e042059e021d744388a23143a274c49a8c75051e3d5c4fe83bb16522c9c1f1860b0b7907663e581a710221f0c18c80908277204412e824520162b3418e8a7281571e5432d85e525aa02ac303805502760cd406b410f80c2043c0ec8bdb04ea2f2c102813d874604f2102cbdb040a09d68ba87970d3e220c13a869f0c5a2e847538bb083b3043c03081d9055a028e1698867014621a2156c1d90f2e0ab41d188690c62105c56042ad83b20b4a045c4291d363274045864083b30764156850705df46ac43342ad83b208ca14bc21f060508ce43381e90eda046c8d541d983b21a7c3cb91751106088411982758d9e016c32782d525a214c407d87111e72178c1bd42338d3e18b44418869236e0ca46118fe10f2228720ecc69f17e218b4077410f80c2043c5ed81d910ce142c1d18205979609d45d841e38f960bbc0d341d996661a7c2e88f02821f063c08781d910d2219c3c3850b166234043218b0483b3043c16941cb843e1ccc0d2c36313522662087c061021e063a0c8c7111fc21c5427785e303e613142568606831f47f4433410f8d3e1744048c50b10cd018600280610122043c5c7818f17960b4c6868d9f0c7e115a0c7cb8f17b6063c327817705aa2e842808869191a19142538b170a062d920c7cbdf21ae2e3c5d885ed0d86219c4348143031e18e45d0418f97be29ac135874709f21e4c4f2818f12062d948758423131a35e410289f2821f01840488bdb0f2e043c5e582d3033204f673a8ba0821f1e5c0878bb10c9e05dc5d088690c8a2c5c61180fb03960e72087c10f1d4e2e82087c211015b) (ReplayFast.packedGroup 6 0x4bbc3008aee82f31cb447487270d6a1c740bc89bf13ba28bc4d2806b030f21f42958d950fb105e64b6871d13a205e46c08999096a369445c4179932e32b44e8867b06ca0d8c755909682870a3c0b3881f0c4a093a091c71d16aa2fcc53d8b8306a6001c1fc89dd145e26940358e6f0f5a02243ec88cf124602b4091887117da3fb45118a1d093e26244a58e9302f2128a091c3f906a61f9c03a8e790d3628745168cd7129605e41fa40ad97e62d545c183f914f6010403a887117da3fb451180cd044e274c01740758fce1d9a020c3f906a61a6c0688a2c805700ac0028bd7008230445ed4041800a00ac5eb8b4d17be08140568123008247746fc8bd9034e14045128a1d13da31d43da83db1c7a14dc34f8074808300ac0918bb1015a08140028bd7030e267c5178867121e21a48e48631028617946c280531182131c04c85b30b5a175436185ed0512188c3af80df0081061e0158123015a2e3c1028bdf000a2f5c5a68c8d184a1f2c433890f10d21db48e48631028617942bd412380562f7c05690d7171e0814373800517ae2d345358609024647746fc8bd9034e14045128a1d145227b463a88a10f6a42d471e82a50b321eb436685430ce202044b341238c1200ac5ef80ad21ae2e3c10286e7000a2f5c5a68a6b030e2574517886710d242d415291c9109a096c2bc89a70c8e048c0da8b65084615fc3a5887a82472e3c5ef8a6b16f6492c1a9852f0246460a12dc6090dce1a7c3678a3b0d0e059c92541878f4a00ac0568b8f040a20940028bd7169a2f7c5358c8d195a001c6978c2516f615cc43391c9036a2d9436d8df5030e0b6c4fa40ad80562f7c5a68a6b000a02b412d82c523ba37e45ec83db042a28ba162c205005600145eb88672286472415ec54f22a207a212dc0ad040a220c0158bdf000a2f5c5a68a6b057a47746fc8bd910ce1db48a191c90a9e179425d8215145e415471e841b0d5e04bc83c86f7212a096a10ac1a7191a27a420682151dda1ed434a87270a8619b40408998857b0814002802b17ae219c8a181f923910a1613c864f0ed24bbc566828484f7220c13d4285910603ec13c864f0ed227e40dd87bf0f4102b6102802b000a2f5c1198bb110ce450c8e482850159085e0b3828f042e0062119c69f1106193c11986cf0e2a1c447f0907903e6177462984f51a6e181a102c02b17be20940028bd7169a29ac5e582bd171e435c10286b50d220ff40058d2f10ce01c46469143058a4722102c02b17be0af486b8b8f000a2f5c5a6820500e22532102cb8f17962f5c433914323920b1464682050a010b165c78bcb17be28bc43485b125fa2d947eb8288840b2f7c64680071a5e2dec34685d3040a2d9215ec2d3005600145eb88670eda450c8e481450b6221a20a2c651068e014c1e384330262173c0a24161849a059c912412586a21c7439387291172248c10f843e80570014092802b000a05847088be7179a2d3c5c882d30806219c8a19247057a28bc3d992fd16ce490c8008cee857b2f9c2018c8d000e34bc6128b7d0d1a1a442e981a7040a2d9a156c5f30d22151c33c428f82ce4b6c126c6a50fd60932145c69108fd093e2ac80c2840b0c5c0b38a3e83130f0421a8e3709c22a720b0c00500560b4c433876d2286491c1a386510f6601e41e384330b9e014c0a2d25b049e0512015c005005604965fb88668057384401540bba5de1efa015c125040a02ec0028b4f172206244ae886710d21db492386310bca00ac34f81610d9e1c4c0e791830996490a0b0c69f0bca18c45c8816111821b443e787132486073c8c1402b800a0494102818910ce491c3c2876d172225745a78403145e0a94434893f104a02ec135828b00561e941f481b516ce490c1a883d2805718c420186e7034e00ac5f0428b8bca18c45d981610d86014c4608fef0ae23bcc3558aa4831300145a78b91080629bc3738c8d000e353c3b78c251a5e2df45f087cb0fca1a34145889b147205d49778188851700145a78b91080632346a78be1000e2df46128cad14de0a2c5d98867248e1cdc0da8df516cd0a2e646876f184a1f94206872d11a232b42018f6f0bda26641ab88670e6e0dd474580d2824b3844092427b858613cc2f18e5084db1f9c43882d90e7d049609280bb000a219c13681f9248d09e63278a7d0d5607cc208827f108d09ce44182728277193c21d813a84eb17944d78d7708c909ce10e8097229909be32d85e5135e153c14284650c0e16d47f98d3709ed0496708826f11060014092869f0d9e41e49238866824b00145f08b4f14de09bc32780bb068e220c1028125127e28bc433876d248e38b42a782850fee2c6443c887b0d5e1b1c20d90790dee1a344d982c91c060f045118a2516ce24d44f683511ce6312c73685a8824b37e444186e7191a27a44f182150eda491c3468e2d0a5a1fdc4118c4b05ee19b4092426f9c2202ec136c00510ce21a4923828502c104960d38c8d13d2001c22889990ede085420683570d2a0492133c1f9068e0f0436f825d0072223410c809d23b2315212ec64f0c4e0e241458e1e8467193c1b34205800a38445f341f99106157c8a8854e83d3196c4d791ed25dd07365668f5913f106ee44192ef109e21442ee833e836b193c3b487a91e4a2bba0c7c6af20f105462f685ef0be21a7c4479079115a3212092c6c10ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x28c45178a331ae6274c6eb8e4d1aba037206ac03116da0d441358bf30fb611345e98463175202440588a23144a28744a085c11bae31d48158d5d1ab642dc3ff8268816321bc723868d062d024612b881d086e0aec808404197e62fbc3ed88bb000e29d4511893f140228bc59d89d300820e9494c8aa71aba2ea2020cbf304521f6c5b68e6f1fa6022a008c02b17ba0044020807b89c62cea020c02b17ba00440208be517a61db403d80b1170603547e58beb16aa2fcc53d917516da0d441d18ba901221a4435a8e4714c243643158a231012201c2fa85f3127e26fc51789d3126a40ac541821f06da1d0c2048509116902465d4835117e629ec0a28a23143a289c4e989351282262463a902b012206bc0c38409201906be5f9840b0d3639b41b78cd7163e032c10c83c70ca6024c1c2847d04ae094c8b34187830e1b0435e818881231a6425985c50e8623dc10c821f093a02420c4c8e11d2e1e3a0c3c87d10f2106c3fb88e1130a377c360816f0ac24b6a0a2c3510c122fcc53d876f1bc2380c73c868d0d8206bc0708a31145e274c49a89890e860dc405b849511f90386738866f10f221ec35e8a1881ab1db44088f5f028634142718985103e008c59d834720ea4afc1749166816300ac5aa8bdd17e6001c49f8ae3144624d462c8a1b04322cec8ba8b6d1d360e8c058407b97ba2fcc8cf8f6109c6035459d40418eda2f4c5aa8bf30e8e1c743b9877517522cec32881450082467c5f58cf9030e29841e7807b1446289450e89d313da31d48518c4b15d638f482a8c510d7e1d0c113829680f70f3c5d4860917e629ec3b78de11cf21ca4033870d124625e403d8a31145e36344f490a318960c046508597092e136203dcaeb1c7a415435f81890fb210bc5b64041963e1dd459d877317521c743b68b5517e629ec3d28041030e0f3c0a186b51c8e29843158a23101620343a5893f145e24d443e841b045e2db41a8902b07061eb43ec80e100f6247410f88c906da0b3c155422f834e04bc2ed84ba830f2c7c3ba8b3b068e1dcc5d4871d16aa2fcc53d8b8317da0d4c0038ae3019a28bc5118aeb1cde24d44c48c590432087c0e88b6d078200e412a81870d6a17cc7f58a82830f18241dc8805091a061a0e8c007127e07243a58e9a830f04bc8c69300810f2fcc0038a2f10fa1ebc20d812f16d901063d2877516761dcc412844d17e629ec39b80411706050c0438a23143a24d463a905d02e5021e35a8bf30d2229ec0208b830fca1f9c38e8825089a39e4439807507de03044a08173145e28d44e281870b1a021c0d38b6d06a204944c441a7a5ca10ec7fb418794f620945f986910d6a021429587d91b7e1bec0e7811d0b56245c5b64085810a075429586fa82e701d435a86910fca1f9c5758feb0a56069c3ec89bd254903064e08a3115d63fac0c340418fca1f9c0038041145e01d45758e6f115642cc3ec40118c1200ac5e98bdd01822f940b9919f17d63f2c008802b16aa2f745f98a7b03a2288c50e89d3128231d493b903b1c9a2cec10c821f22ea2db41a8902b12ce124c04886b514c217d47f58807150502463cb860907460ee4048809283a300ac5ee8b5517e60ae453d8de11c0639e4723872900ce1a344968987035e40ec4e789d913a631d44f3891907462ea40e88b6d06a20b844b3887918961af424e854483a32094226802b22ea411459d88cd163d06be10c822516761e5c1d1809304ae094c4028687073229cc0b69180802300ac5e98b5517ba2fcc53d8b8317da0d4c1fc8ae31fda288c10f89d3131203d472680b7092645d400888fb0d022db20b9c02b17ba03045f28bd316aa2fcc7b081af02861a4435a81d11c8e18ac5118a1d145e17044e98ba917ca20443d2882517e629ec43e820510b61cfc0ee822502ea2cec0b98a7d161508164b1828311b507764e98d550e7e1cf4393821f095e22e4040898883a32f4c5f9869110223d845ee87cb01aa2b34805854d0f822cec29b8225036a0fbc66b887310be3f9a0dad17705321dac75b917b22ce207c20941af80562f740608be516aa2fcc5c18007127e03d43cb91751276041e5b682351d3503561a3879701a903065e98b5517e629ec3a3871d020e467c5f58cf90572053c0c58a23144a28744e98d8d13da31d46e8873f1896428c03580c110f1062e53082b90e3a37847018e790d1a1ca4386892303161abc35e86bf07321f6429b90f118960c1c81e89ea831738f48a98a2f060248e20a7c71d06a6001c1fc81c9142627745178fed134a350c0358e6f043e0fca083c71d104a18242268bd316aa2fcc3d28123079e050c35a81070c56391c53089bf145e288c50e8a291016203443e89d30b821cfc39e821f035e053c0c541af97e6391c50e896314f615942588f3f0f6217d40d78a8283172fcc53d87270e1a22e43ec8e710515041e5e986b5079e1e9438e88250c1211345f98a7b0fca041c5118a1d144e28a46c68c75138a2694035887d034e053e0a7878f12aa269c0ee86b517e61a4418a8dbf0df6076c325414f97e6102c34881d1029e39c40c58b6d01a213ea0d3c6b518ea21f44b187e50fce1a440338075130e1f6473881af055a11fa083cbf30fca1f9c3e58bd30d220f3c3d28747104a29ec73c887300ea0fbc0bc81dd16da10d482291771c760f9471982bb045e09941ca917f020e) (q (ReplayFast.packedGroup 6 0x16ec450815c802300ac5e98b5517ba2fcc53d801108d62ee4056802717de472c8fe91ab0fb61e040148b8300622db41a8801b17d63f2c5498d6700be1d3434c869b145e17bc4e98c8d15461dbc03386c112e2072c3ce401ba39600c45b68bf317ba2fbc3ed8bb908d62f4c04880610526006c5178c8d10e221bc1f7868d05ca3a1437192c90ab2313c424401b90fa21e47b9841b003501865f98bdd17de1f6c34881a080371fdc3f8801b05261ef40c9884880931dbc6f08e790e1900a65f983f90f5e35e422c8b6c804f02b40158011177211ac5e98b5517ba2fcc53d80290e8e05cc5c1817901aa2fac7e58027146228bc4e9893519d632344f48aa30ede378473c83ef00ce1cb4360897111a2072c3a1804916da0d444cc872b06e2128c25a863709fe3baa024cbdd22ea10d459d83e50f120a7407f402780562fcc5e9801108d62ee45aa80ad00521d1c0b98b8302f203547e58beb17ba29ec43e8feb10f21fdc4038085144628944e9893513da01245b683511c32262415b81890f5a1dec04485ef0be2232c4c389231116087c013874306da2914204840b0f72128c1808ada80932e0c3b6844d17ba0ddc8ba89551676068c3c4804900c1021623588790fee2fcc5e98bb90e8e05cc5c18b5502f203545f5876d17ba29ec33781a31c322db48ba804916761e24030c2c7175100a65dc846b17a62f745f98a7b17ca1c743b98029233e2fac67c8d9721e628c451786990d36274c64689e915461dbc62586c100ce072c4b88f9e805302c45c1877516761dcc38e876d177211ac5e98bf314f605143f387e50e6e01845188a2f146a24d44a08c8d132e271473c872d005223440428b6d06a226641b885ed09463244147408594f61b044718b83175220945dc846b17a62fcc0988161163e2a143488085024e05646704061889a21f420d8061051e39e4205869b0bda28740918cd681631dd459d877317521db45dc846b17a62fcc53d8353000e07444cf8a2f16da2bac43e8feb10f204c40b88749163e2a1451186211e4624d4073821f18b102b6015801117722f4c5aa8bdd17e602c45f791cb015a03845f58fcb154e03746b340e197e62fbc3ed8885177211ac2268bd314f603845118a25143a289c4e98935128233ac2e08dd718ea271443e8feb10f2294c7b9841b0fee062c5b68351045638644b5819d044a4a547b3873f06e2102c42d88b10e1a170c06680af09660acc1498eab1e7d06765298e190f5a24343c7892706a208a43ed819b07c220cc1c185c90b8603a4075869b000222c444585ef21b1062e5f78bf300622cec3f8929506960fbc241848722ee0f0c71940e197e62fbc11487db089a29ec3b78de11cf221c44378e470d821c3403383ef0d1a24244b8818b146228bc51989d3128233ac6eb80e116da0d440b682251ece08ec39f8e27092a216c39185830c661a7430e416d925205b44178e53065d05b6400827d07c210c41bf40e1886a45dc71d83e502da02840b782bb259203841cc418b97e62fbc3ed8e4710de1a3443883ef0ede29ec6f08e790e1a0f3c226822b10fa3fac43c8a531ee62db420d89550fee45dc0d190cb02de0b94070caef151a3b52056cbef177211ac5e98b5517e62e0c8f880070f5e267c5178b6d1cde3f4c43c8a5304b20f043ec87ad0fee1dac18880ad11ae131c8f98f80816300ac0088bb908d62f4c5aa8bdd17e629ec058874702e62e0c0bc80d517d63f2c01f8a23143a274c63a903b24ee3fac43c821f1676201c8ba8b6d06a238644b387d90bde117a01fcbdd16aa2fcc5dc874702f203545f582b91f9629ec5518de11cf21b0401f8a31145e274c81d821f034900fe5f98bdd1bc22d545dc874702f203545f582b914f639e436084151c8e2a8c1f78fcb10fa21e4070841b0cde2db40d1917522ee012459d83e502de49dc14e848d139e279c01f40d5904a1e9406a8a1d18ea21f420d828f030f1a442f6820482f32fcc3e5919f03c6204434885ed0a9a1f0429b8675132e26545178a2710fa21cc20d8ca282e72d545f987af01ea053e8ba8b6c81632d545f98a7b17ca1c7402083cf016205145f58cf91b2e28bc646818a828b0f3c22680d5143a31d443e841b051e1a442f690d902470d4423f40d590de391c346821681630f3c38e844d17e629ec8cf80b1143a31d443e841b00c20a3c34d85ed12c211fa058cbf30fca1f9c3e9919f079e1c7453d8e790d82246c0588b6d06a2056c15580d5146228bc4c489a9043e092a06acaeb1c321e3a058ce7900ea1f943f383cf104a10d40308a3119d605843488e0b02f221ca030c7e50fce1b043e983cf104a11345758feb0f1e06ac147805d02e501065aa8bf31706048c3e98803029d00460158011239601043b68199235501060158bf317ba00445f787db110a472c5e98b5514f601045c180d5167608947f683ef0812102c0308beb1f962a9c4618d7313a205145008b6d1ce222ba030cbf317de1f6c59d82251fda102c20483ef17a601045c1888514f602c45118a25143a274c4a08dd718ea3d9c0a28b6d216e39c445785bf0fee1c3403084b31751051621a904522ee0f94719834b090d02c60ce80b081ab2f745e991cb00822e0c5f98bef0fb629ec0188b6d01aa2fac7e58aa7057203747388d750d5e1af46fe81891752172c1468e2908161b0206ec2b90fb6) (ReplayFast.packedGroup 6 0x27745178fed144628744d2806b044e087c4e989891296004456880608003002c327802b16aa2f745f98a7b0f961f6c5f788830036000402d81d910222cec0138b830047402c011854d223a0e2427981b5225611dc38a4027844a001c52b8057122a28bc34b887d10f6327403a86c71efe1f62000c00b00562fcc5ee87db17de006c3f287e70f961e945aa8a7b17ca1c740138073050a2db41a8815b0082288c50e8935128236344c48c75134a17d42f9902b0f1e2a0c360821f20ba0002020c28516da220c07d83cf17ca1e945ee8bf314f6103443983ef04fe00b458f82731fc2027c3d083450e0900b6360815b06a21c740208125127e2774016407396aa2fcc53d8b8323d20d4c52b8a23143a087c4c4894b00c317cc160402797ba2f9438e8bf30fb62fbc3f287e70f4a113453d886d0d2e01d4360802717060a145b6835102b6061459d8273163e01040928667127e28bc66e80e50fb1010643089651332250c4f0802d945e03944d2878e804f1c7400389dd145e269403588ab20be1f6200dc8830c9e1a7c36781430e2a1a1c54b862880230d4c86c88b9112605aa005c02b17ba00445cb8b5517e6002c5f78c27143a31d447a8b3b2396006c3b691ab033211ac677887916da1fdc663401b972e2f4c5f9884b16aa2fbc6138a29114200b451389c5143a31d447a8b3b0452006c2358cef0b7a21f443c8b6d1706106c3fb8aa71df23894166876b072a0f142ca8a3f1fc60f9c979815508320b9200dcbf30fb63fb410f8c271446170450e8c7523ee2f4c51488a1005a289c4e28a2513da375c4e988f5167608a453d860900822e0c0bd8beb08c62ea46ae87ff0f5a24341f0857f16da140c0aa81808017009c008888900562fcc4258b9717a62d545ee800b00c228bc6468007154621c46978b8317d61f2c348801b01b101860158bdd00222224013800b0eda2fcc4258b9717a62d5453d8adf00c211ac5dc8cef0b7a3fac43c8b6d17061fdc0568c251446289450e8a2913a624d467589ed114201cc5f58fcb100e23843ec87ad12d2247446b807b167608943c4874306da3aac42f835506ae02043dc82cb091e0edc7df407b8eda331a039c8790fee21f420d8747104a1e947b990f5030e0062030cb9717a62b7c4448bf310962d5430480411706006c6128a23145224d44a088a100c21abc35a86bd1bfa2ea43c48b3b01662db467486e107e20d4405a8ebd112d0186042807a80371f2c8cf8f6100c1002e4128bf310962e5c5e98b5514f62f943ba800b146228bc51b8935191a22843b78de11cf221c4024872d0e6e24a4468836d06ea023c1ab891080172f943ba8b3b0e3a20945f9884b172e2f4c5aa8a7b15d62b7c039846b177233bc2de887d1fd621e400d8b6d1706106c3fb8cf90e92309468987bf14462874675896300321a442f68ce10016262431180bd0c6e236200cc24d02ce431c7f183e700ee067c17280190ab6156421c4073972e2f4c56f8be515d61dd43b9871d0eda2fcc4258b550c1201040398c251446274c0588beb19f238fc82a8c49188e109462887d90e862474113821f054d02c65aa8bd3172e18240208b831676209405886af0d6a09340b386870d4e29f403b8fe30686106c640885081632d545f98b97184a28a44508a27138a288c4e98bd30c1201045c18ba90ca22b7c59d884b19de21f47f5895f16da106c49392fd163e17fc0ef808f00ca089c18a874307aa1bea039c60900822e0c5f98a7b233e1cdc00d86af0d6a09340b3868701861a34353855919ae01dc1a88fe324fa2db2013c011111200ac5f9884b172e2f4c5aa8bdd14f6009c2358bb900e62f940588a2f191a001c55188711a5e2e0c5f587cb0d22036606c806081632f945dc846b11122e5c5e98bf31aca33142de87f7083633a45c180ad1592309459d8ef914463894175839519d60f1426380df150a1882056c7cb0a3e467a039c71d00e628c45178a371b1a3234450929f009200b43ec8425101a296489340738e3a20945758adf19de3fac00d895f0f5a2b246128fed124e288c5148227043e0cc46c688a10bf2118426a88b303ae02042f8869921b1009e008888900562fcc4258bd316aa009c0398a2f015901ce5ee8bf3191a001c5518b8300e62faa056c02b17a6004444480270c122e5c5aa8bdd17e601045c18073233e2fac7e58ac9184a0ae459d8a291142021435786b51bfa2ea4059828d19d20a82042ccef10f20f645b64073972e2fcc53d8f6100c21f2c5648b3b0f2e4adc49d8b6d046a15fa030c81120161f040968f11075d010656f8bf314f60d4c0038dd5083e16f449f895d0b423f242978575016a225a013c02b17e6212c5cb8b5517ba2f9402083cf004e467c5f58cf9112a30947f682b91892311c5118a1d043e363463a806b00bf03e471e402797e6212c5cb8b5514f6009c5188a2f146e24d44a08c8d11421dbc6f08e791a5e1cb4346869111a20c5c0b38a3f16da33a43708ebd00e5009e4128b9717e62bac56f8027159230947f68b3b144628a41138d8d114201ac3c789270662023c6a081df083633a48998b1e804f20945cb8bf314f61f9c3f2801b0d5e1ad412681670d0e030c34686a70ab234bc03b8a2314523f8c6c688a1083649f403583a107ed006e3f287e70f962b7c575887f10f2257c0eb87d90fee1b04024811f1452))) (q (ReplayFast.packedGroup 6 0x26744b18a0114a6412c7f585bf0502439a042cbf317ba2fbc3ed856f0452113453d826b00622db41a881a10d2a1a5c386890b010628c451989d31282375c0b6408394ba386413e407398ea26745298fc080771a7c51c81632592144c577402780562fcc5ee8b550002008c5f787db0ade08a48e587a51772002c53d8b8323e20d4c45d800707f204ac5118a1d127e28bc7f689d31296294c7e9821f004e2db401685ed2096262445688b1123a3b72016c69f02c60982013d02b0115008e3d2802b177211340058b5517ba2fcc412888300461d1c408802d0d86009c01a8b83223a44ac02b8b3b01462ac41128ba91fda0fbc0398b6d00761a5425992aa807717b476c835117e608947f6840b0ade29ec38686c11252239c075803b139e244c4988f671f6e0dc4255804b019626c458f403b8bda1b0c63a899d14ba3fac70c803b0c4501ce5d48747110620945dc8435010645dc58f91b71f9a012c11683951226343a02bc81111060d1c3cb8d1710ae129453e403596aa2fcc1fc87af1af22db402b851c804f20444418bb917ba2fcc53d87cb0442059459d8ab1044a009c5c1900b159a1f042798fdf064640b44088747110620943d2876b010608d48db8277045a244a016c00b00562d545ee8bf30a0a01545c1800707f224fc0168fed0432089459d879722ea041c049402d90222f745f987cb04421f0c59d829d1436015c498894b2489008e00588830f4a00ac5dc8b5517ba2fcc5f2871d004600d45c180550d8617b4016869510de4bb45118565240100b60158bb900162f745aa87a511062f940118035170601542f68bf30ade1c742268a7b005a2cec1128d9d1db23fb44e7840b18ea315c4ce89670e4e412c82d806b0102255426a90e6805b00ac5dc800b17ba2d543d2888317ca008c01a8b8300aa1b0c5f9856f14f609cc1a38085163e29f40ba81f3082200b424583c116d9015634f8216806b2fcc2b7871d14f60d4c00383f915c627745178fed1446287494f806b043e274c4c4894b02a21cf42f785f1175212cc445891f029a2c22011c02b17ba2f9438e88250f4a2ee4226800b16aa2fcc3e587e70fca008c36185ed006a01cc0428b3b044a01544c58999047e335c4ca8b6d07de110c33b4055967608945dc85ed0d862fcc53d835106aa0d5c5b68435012201540408727081610345118a1d126a41ec4b184911afd0246441912b068a103c274408580562ee42f68bdd0e3a002c13983470a9e2c7c8db8ba9210a227c3fb8b6d086a09ea039cbb90bda1b0c5f987e50fce1f2c5f2871d0f4a113453d868d10da1a5c03a8727121601cc59d8225030a2db402a80811951015659d8be511062ee453d848d09aa01545d48ab120a6020c4e78b1f236e08e202ac8830cb641e42f2800923da00f476281f325de015400e8de480e70f3c5dc85ed0d861c7453d826b04e6153c58f91b7175200b423484d1210a0c241048d82806b17b4361871d16aa2fcc53d8b8300e60d4c3cf869712b2202c455402380562fcc5ee87e50fce1c7400586e716aa1a7c10b8b8306a6001c4ee8a2f253e01ac01a8b3b044a286c02b8a57126221f401189670c2a1d4a01ac02b17ba2fcc5aa800b0d3e085c5c1800713ba28bc035871d253e25f41fc83530fca1f9c3e586e7068e153c5d4870309a21fdc3a98245058616ec2f184c50046295c516873b01961434318860680472fcc5aa8b8307f20d4c53d889b1cd605f4498894b12ce3a4c80385ef0be2081c2168a8280031134015800b0dce2d545ee8bf314f600048cf8beb0ade278c5008a2f00462fbc8e58aa71aea3eec417899b0d5e164c0db82fd006a37f43c78ba9124e1f440cd870d044a102c7f6402380562d5453d800b0dce2f745f98beb13c624548cf856f1f96113441288830022016c00d80231706021459d80a3044a49dc5d48fed13aa0fbc2058a250266380c58f869509a50216005805b0056008c5c1881f00362d5453d86e717ba2fcc4f18a2f127e15bc327827302ee45d458f8ba916da0d447c4902b085e021420580d114e102163cb85a903ba27ac1a640238016193c0158b5517ba2fcc1fc8ae31fda28741128103029e2cea00dc8830c9e1a7c367850706ce0644298401196aa29ec3738bf317d6278c51789dd0c9e2f9463b83d11c790006005864f00562d545ee8bf314f600042b7801117de472c02d801b00460f3c40f8041167608947f683ef1c7601845b6835104760214205886f1446289450e89d3126a25046eb8c7512c61cfc7b383712056216c2df88e50e1a1594812408580c20f3c00d87a50c9e1a5434b87290d821c9c49182ab010a239c05792d105461d6c8658262810b0d44112873f1db2276445c8237118d0186327876913f24b24865404180b6193c048810f07121e643138759026d008e5f78b5517e62e0c8f888bb074a28740818b6c8037016c327869f0d9e175428385310d0e154c6f885e90c0e3c3406240118002002c327802b16aa2f74441801b00222e0c13c804100b60764408802280832f740088b8317e615bc5f282850e3a2db41a8815b008221bc86c8a23143a17d42f989d31282363463a873f205626942c5404197061e945f98a7b0d1a1a5434b8041005a2c7a008c7a517e629ec1fc80111fda2f9411281d91675010644180971fc2453413f40118e3a0d4c00383f915c6) (q (ReplayFast.packedGroup 6 0x487c3f280b10d2e01d439383bd119e28c451b89351b1a26244508d7f253e0d5c06985170fb100ce0158bb9001629ec5f98bdd16aa2e5c425882501262e0c02f80a10bda1b0c1bb8be50e3a09ac05e8032816f2e0c5f9868d225621cc90c87ed056a288c50e87f7101620343e2898918ea258c29b8357117a21f2019c26b00562ee40058a7b17e62f745aa8b97109620940498b8300be02842f686c306ee2f9438e80c5163e02e404c8ba9236e134449090851b0611a401980b6817330946bc8a230836274c2ff80b90e7902662f280a10f96030c04c84410c0617fc30384bf0986157484381690191030e3cd85e50f9645743f3826b104a4bbc57780c30f8205d42d780750e2624a41de81cf1e4e023a062c00b005629ec5f98bdd16aa2e5c425882501262e0c02f80a117ca1c7404d8ba901761f2c53e8c250ade05d40ee8a22817702ec22080fd03d63a7c86381c50a9a210438940bba5de02ec57787c1018637c449940c3a23a186204dc5e50f36014c46085711de62a9201cc02b013e2ee40058a7b17e62f745aa8001172e212c41280931706017c05085ed0d862f9438e86e7015e2cec1128ac9243e1f94058868d0136197432d8038816321cc66b8a230bd6287204dc02b17ba00045aa8bf3172e002c53d884b104a024c5c18be50e3a027c02f80af16762b243e580a10dce026c01c85e520f23d3438d818d037e28fc97785228137028404d87a101664bbc0e0409b8bca41e438d81eb25de199442a809b0b5e48d41a440af977202842f686c306ee2f945f9884b172e2d5413580b1015e02f6318865d0cb63b1c58f8ba90066134484284691b0602de406833a81631a3489592190fda11b2057c26b177202842f686c306ee2f945f9884b172e2d540578b1f01622ea48db84d11242421401984691b062604185833a816317943cd90791e9a1c6c0c68197037e0f9c977841b109e1f2c6bc40af815e02cc05d80b08167110407e81eb1d3e1c540e290c681634bbc57785dd0e361c440f885af187102be2f28d8520f216cc46040a18d3e028202fc02b17ca2fcc4258b9700161b9c5aa8bdd14f6467c5f58cf9112a15bc7f689e3189221ac10f895d13ba28bc349805e814328e40b38163064d027e0158be514f62fcc5ee8b5500022e5c425882501262e0c005864f013e1da40508b3b15921f2c8cf92ef0399028653d8bf317ba20940498b8301422f94373837d163e02b48cf8beb19f215bc7f689e303a63124435821f145e150419c40ad8c9e1da497780bb071242c457786270b5a313a050c64f0d3e1b3c1b38fa70732158c446409f972e2fcc53d8b6d19d20e841a8815b0afe011c01b88ff13e6090c05b8941044e352406f809f0be622e4414892b066235044ae8c8d10e210343f286c0813f193c298409386a6001c20f895d145e21f46a0887b13e60a944fd82ff044a089c331408b886a07d404b83c3214d00d60158bf316aa001c49f91d5163e002c1088034810b016c40f864f22ea09cc04580850c5244ac79c8fe281171e5c1a383890116347a048c02b17e62d54003893f0016193c3cb917502ee2db46f38e9b01be08d431480930712143c69390828117178c09c408598be1c5438881f303da178c577914d0a4a01da025c13b086a069c275812e80732ee45d484d10bda1b0c112871d17e629ec58f91b70096421411c8d830c3e049c40589cf12f60d5482e8a151aaa07ba00dc02b0016006c5dc869f16aa0d1c3cb91750c5a2db401a8b8314724ad425c8e5d10ae1fcc2ee82e7103e404c577403586a21e5c1a38bf3000e10a449f837f070230ec11a80df163e024c32e80970b46277c8ad400980361a7c00490790a9e09bc0f986d10986065403b402384e61a7c51c8347003610d41e08483006a14440118038806b28e412a825115de0c4c079816e8037006c1194027868e0f04980924f00720e4c24184890047043489a4001889a00ac00586e716aa2f745f98a7b00022ee4011919f17d615bc4f18a01145e009c5f78aa720d235d4529882f0d3e1b2c799878f124e066c46189cf13ce1002013c02b16aa29ec00586e717ba2fcc5f589e3145e24fc8cf856f1f96009c36185ed209629747f587f719f2201c01a8b8301162cec11292771fda3e1c4e7840b06aa0d5c4b1856b1179009e0058883104a00ac5aa8a7b0dce2f745f98beb13c628bc4ee893f122a467c2b78fcb089a1a7c0138085170628e495a808b1676089493b8fed139e27541f789e7144a380c09f85670f6a1ee44048807053a49e45b68ed91c3217bc2f8833304362a0a045c00b110600ac5aa8273068e1e5c8ba8d17163e39745b687f31a724534173841b20261452042c88316aa2fcc1a983f915c600d47f68a23143a1abc112898920f22cec8b2843d16d9009e5f58be5019e38f40c78ba8804700ac0008bb900162d545ee8bf314f6008c5f791cb0fb615bc013803b0bda021459d82251fda102c0458b6d06a208ec76c81a10e461c8434a870d0d82019c04188e712e228c407589d3126a250471383710702160c218870e81172fcc5ee8bef0fb6021459d82251fda0fbc1e78a7b086a45dc1f2814b056a0d2c0509039163e022c2b08a4100ee057c964408b8fb63fb420585ed0ade1c34360872701163e1c47380e3019a24e41b8408b8bda1b0c3ed885d01021cfc4e789d118ea) (ReplayFast.packedGroup 6 0x8d4133829113aa02745128cfd0f89017e3278347110607e44d7854f0f5209d4411831f0b0e493202ac3690025010e0098a870dbe070a00dc05517a62f945aa8bf30012004c1cb8bdd0e3a017c58f83b1075a2cec5cb801b0d6a01ac0308ba915821dcc3bf828d00da069c8a4804301da01ec5f5406d8d6a2fcc3488b1f16aa29ec3dd91e91c0e0d4c1fc8c93144610ac21681db024224d43c786c1044e0dca030c79b00ae194425d8c5d0c4e176c030406b825e021c2bb401b96aa002458f83ad172e0ec459d8bd314f62fcc304801306ee01b45d4806b170610d40d3801b025e18942aa914d0d4a0e62035c71d0ee61dfc1a9800707f22774517806b1cde1f6439a891d0092288c50e89351312252c7d585f907e6133c6a180cd017e0dcc1138b0880db015c32886270876201202fc3971e8a36842d9805f22021a2202fcf451b4216cc402805f1f360bec59d405f820241144b78b8280af13842729301025d015602a805f00ae002402a845b00fa004c1cb83b5162e2c5458c86b50ee201b40218435034e4524097823522a62c6c03dd2ef0aae30e4208801a80db0ed45908b1508b601f400987bb0792381c517841b1ab238fc097863115822c6c27084bf035a3174313806182121a2202bc05500ae017e5a68b4b169e029c583405780aa002403e83b5162e2c5458c8057158248ba02bc00908b6182400984f90f36015c21a822e80af1dc438e83b514862c8491f801306ee1eec1e4835313ba28bc3858aeb1cde1eb43ec873512ee012451189891f5612642fc4055801201f4009839711d9011e34e849b0f59010e08480a4807328fc57786d303d603f40e340358bca22a200dc435208a11ba00ac3510fb622ec003818303921ebc2148a23127e28bc18287ff203247540d8400980122094000876d0056002c5aa8bdd17e629ec00d8b971096024c5c18039002a00d45dc8b3b044a1e245d4865b01ee1b0c021919f1f9630945118a1d13a624d463a89630e8635fc0a0841c8087179432d92d5102224ec87a911d0bee097c679912b14fa02ac3028042807329ec5f98b9716da33a41a8803911fe467c7e58989184a37cc6bc8c8d0c2e2ee432784a6806b00ac53d8bf317ba2d5400d8b97104a212c0498b8300164adc00a8119233e2ee461286c3143a31d443c87f700f5006e005802b16aa2f745f98883008e08848ba8b6d06a200d45c1805704e602147e5801b163e2ee410980e90d1a12dc31691b6806b00ac8ba8b6d0016220c01a80911771011e4418b3b01461e245d44033a15a009a004c02b17ca00045aa8bdd17e629ec0198b6d06a200245cb8ce90afe27cc3a58737244100260158bf316aa00045f2803316da07445c1835100162f743b98ba90eea2cec38e8a7b110626bc2a787f7008e2fac0048215145e21e482a86af0836480c37b40478a9e1f2c5f9805503f207a434682128067002c015800117ba2f943b98ba90cb61dd459d876d16aa2fcc0198b83006e2e5c4258047233e2fac67c886b184a31245118a1d1452274c49a8c7511420ffc152887920aa166418183550371011e5f9884b172e2d5459d865b00662e0c5f2871d104a29ec05680a1177217b436180b701362c7c04c8c251af2288c50e8a29084a109c4e9893519d625d463a88a10af20ffc89889271166023c311811d1cc500de32d857c806717944128bf314f6001c1fc8a2f01262e5c44189af0a9e0f043fb887910f61abc20d89b30e2100060158b5517ba2fcc0008b97109600cc5f791cb110e1f6c613856f1446289450e8a2913a624d44a08dd718ea22842e3803716da33a437080b5230605fc017403780562f745aa800b172e2fcc4258bef0fb63fb410f8c271446274c49a8a1d18ea28a44508a251bae171c036856f13da247401b817b17d62e0c10c88f516760cac02f804700c22ee2036ca7b0cba196c58f8ba92262166a030c68d0d3e44ac4f786c30bda4bb415a87f721c9017e015800b17e62d545cb8bef17ba1f6c2b7884b1fda087c6138a1d18ea28a44508a251bae171c48e8037170627b40bd8beb043223d459d832b008e2ee41148ef9144624d44e98a7b00be2c7c898888f1162117425780b917521b0c089405f83fa0f1406380b31faa2bbc2768202808f0cdc0304037a3ee107c9668fbb055100ce000802b17e6212c5cb800b0dce2d545ee8a7b00661d1c01b8b6d19d20e841a8857f008e23fc59d89f313a625043cb821f016a00e48cf8beb1f961cf44f1898d12ba124c14d403994f62fcc158857e806f00cc3a3802b14f62fcc5ee8b5500022e5c425882501262e0c0058015177200dc59d822515921f2c8cf87d3102202843e0911d0a9a17dc7ef8df122562ea43b582350072181c318865d045a2c7c4898ddc8073032c8638d7f0836161201bc02b0016000453d8bf317ba2d545cb884b104a024c5c18033002a2ee437392b7233e2fac7e58c251fda278c5118a25143a087c4ae8a2f126a27b44b182a50a962c7c89881190d8617b48258a5d1fd6201c1c38286802b193c02d806d0ed249f400a8aef20ee0f32019c02b00022e5c5aa8bdd17e629ec5f2871d013e2ee40198b6d19d20d4401b88ff0bde25046c6929f136d00ce015800114f62fcc5ee8b55172e212c412809300be027c5dc8be50e3a2e0c00580a10d8617b401c80b700662cec1128ac9047a)))) (q (q (ReplayFast.packedGroup 6 0x3c10f8373126e275439f84db0e81008e34f826b17c617e41f984c724e600740b182d100ed00663658f4e802f002400b801917ce20d46038bf08033005c0048019169e1be41c740198012005c00c83b5207d006600c80171822292200cc01700120f7c5e84017802e00645488023004e288459a40279522002459c40239522002459c8be28033005c00480f500322a1c5a78b531682411429940198032411416940198012005c6e68c11194d005e00b80130055005e0048ce517ee2194038863f00f24b82008c32d24490026004801300221d1c00b898300322d545cb868f1f360eb43fb8811256a2cec77c8b1f233e461c22090f717050066004801700260f5c0084017802e0044004801309fa009400c801ba47e1b945aa40198012004c008801709fa220c1cb81f5233a028c32e8097156205240a380db256a2bbc03b85dd068a083438d80690089005e00887470012004c00b807d13062e5c425868f16aa0eac1d68811256a2cec77c8b1f233e461c281841b08d635e200bc017001200440099175004a2d541d88b1f17a62fcc3a38377072e2f742ba822502e62e0c822877d229244645dc881704be49a40bc84ed01aa1d845f5876d2076306401f4017801200440099175150e2d2c22d82dd089e2d12008c01700362d540048019163e0eb45cb888307622cec0088bb917ca2fcc0098bdd0e3a00cc5d491b70ee6009c5f580cf1416277401180070f75009e5ee8009072e220c009834709122ee45aa8bf325de009c0038b83086a01243f5827a804f13443b988830012004c4cf89dd20c2333c34f823502c6009a019cb5500122c7c1d68b9711060ec459d8347177229ec5f98013072e0af44d7854f0cb61e6c01b8beb0f760d4c1fc80330a5a1a3434f89b30bda1b0c20d829e806700241cb888300260d1c24480328033006c5aa800900323e6c59d801117722f9453d8bf3002e1b9c0098bdd006a2ea43b9803d17d6033c4f189dc807b006c5f2801117720024009801716aa00647cd8b3b006a2ea42688bdd0ee61c7432e8bf310962e5c1bb803d170602bc05085ed0d8602dc49080bb0f9630943808d7914462774212842712ea0fcc667403d8e3a197420f8353000e1f344ac89dd0d5e1b2c364869f0baa17e46f8855b03fe179a00cc01703ea0064441801100362ee45aa8bf30012004c1cb8bdd0cba022c5c1800713ba28bc01e8ba915621e840678147029206ec06d8a7c807b220c03f928300a2106c3578cf91101006e01e801100362d1c583863d224500f6004803d1dfe006c0088b47002e004c88781e7006b197401a879b0ae21aac04d403d802e220c008801b168e00f435786c30d3e3f8201ec01b169a2d3c004801716ae00445a380131d822d1401e80510d1a149a028c88301e1006e00b801100120ed454381c30032006c58c4049886a045a00dc009076a2a1c0e180191622220c0098b170e3a1dc4024801b25821abc361869f20f101261da8a4316420e5c4418a87068e122437383c913c61c0421a8b1b0f964bbc13d401b945e4b0425088788033220c1a380090026308c10e81f52602177432e927b0e3601a41614017802201445e98bb908d6006458f8a8516aa00241d68b9707622cec5f28a7b17e6004c5ee871d00361dcc268856d19ce24844068017191a001c0248b830fb205840ea805c802f267c4ee8a2f0c42333c43e80df046a106c00b401b97ba1c741d68b9714f62fcc00d8b8300aa2fac8cf8d97145e323441b835f1545006e38e8353000e0fe479189bf145e21f466e88ad02e225ac511831b13a624d44c485f1111e087c3a1837301a201d200cc111002201442358bb917a62f945aa8a7b17e600240098bdd0e3a006c5d491f30ee61344146856d0efe339c3fb880d00be01847cd8b9710962cec22287cd080e2e0c3df8019146228bc4e9893519d63634646826d1a62333c39686c110be17c44d4820111a216da00cc009002621f47b9841b003101862688bd317e600240098377089a0efc13580f51706058402e81a91301017e4a289470f1e01245118a1d19d631d40d9862080372f742358bb917a62d5453d8bf30012004c27c865f00363e6c5cb884b1676255c44e87cd1706017c5f58cf51b2d017e02f8a2f191a34bc346869105c9017e38e80090026209456f887f10fa33747b987d90f5a106c229801900921a442f68a23143a289c4c48963138a020433a86fb0a760c5200dc4f917ba1c745e98b5514f62fcc00480130036009407a87751706015459e8beb0e0207da02ac44d0e3a0ddc4128161028a1a442f6828b0fca1f9c50e8e79009221cc060835f131101460088051169e2d340388d5880a3002454383b5002201c403e801300a2006c9178b1880a301c4254401b8f3604c2008c0090026006c02a8b5506f22f945ee800900260e5c2c48b55163e0ec459d806b17521dcc5f9801100120e5c009858900961eec00389dd00d6014403040558036002402a805f169e00241cb80130b12116c5a6806b04463562035c64f0bca07e42a780570b0211942c382f10fe5017e004801b00aa004c1cb8589076a2c8458c845b162e012c38e87710f760f241fc89dd1ab2017c587806b08e60abc6b1406b80120e5c00980550b12014422d804b079227743dd83b516322c5c3b88b2100c3220c1a3848925de0974263888d199e) (q (ReplayFast.packedGroup 6 0x2d5453d8bf3000246ac008801517d62a9c7e58215145e297443c876517710056008800314f62fcc0048bef00023ef4005800d16aa46ac4ed8b6d0dce2f743b6811b163e00545c183510fb62ad40208bb9034203a42f686970d2a007452e8a31126a25044c485ab011a1214085401d8d8617b41a887810e8e29ec5f987f710021ffc415801d14622504675898912ea03943908046803b1b0c3ed887d0106106c38687f10ede1024113829d05be28a2008c00314f62fcc0048bef00023ef4005800d16aa46ac4ed8b6d0dce2f743b6811b163e00545c183510f022ad43a3844d0a0e1a7c01d8bb917d62a9c7e580e90022294c43c8e190312100445288ef13d6013c46f89351282262473681e50c1604a2008c351146228bc4a0898913d21cac2d5808d0be2313410381fa801b000c002c0092395000e0018009001a2d5c5f88005072e004c2d2801d17561adc5dd400d800a004c00f8011168e00840048b53004a1e340118b4d001a116c0fa802500122d4c525800300260e5c0138b41199245243be85fb04be453493484c30a924782013c003001a0e5c00980270d8617b427c87db0f1a0c940178a01145e294c00c904b0b7e25ac0198a23143a274c4b18037006a1a5c7e2403780ca055a01ac70d0d2a3f0c03790d90a7219d2019c0090f1621c434a83fa805f000c00683970026009c27c87db0f1a1b9c00489d1191a1bac3c586970d2a1c340338475132225c42c685cd1c4e22ac138904b145620ca013c69f08ea1b442ec914a80432d1c004911f0042008e7328b448043276c0014011800a004c00f8009001a000c2d28a87006200448d5865d0042008c013802d0d8639940188ba116e61f6c1fc84591af1009e00491ab1cca002490291ab17422dcc0de8ba5000e0d4c50e871f10ca28bc4b3860b1ae9008e0048003006200848d58377001a297c09e811517362ec400383f90fb622ec5008a2f144628744328fd313a624d44a580230f4a00b401385bf123a00cc01781531612087c26640338592089c8958373026a1d12017c91d13a60fe40ee802f0e463b72013c42d20bd008e5da91b90ff64aca010d1ab176e39945d3401f800a0e5c009801d8006003400bc05b08f5003e1008248801b00240078b53000a004c1cb800d00e2000c432876d0f1a139a008c3b500122a3c58e86b7161d003e002801300062a1c006807110ca1db46da400d801a03d40028013150e424422d400d8012000c00280130a064a645608094800b0014001c00316ae003459083b500550036004800317e22d5c0068a87003d0036004800317e22d5c00b802b00862eec008800300122fc400b8b570056010c5dd800d1eca003c5ef83c717ce1ddc53f8d59003a277451791f50c1e21e200ec4f90e3a004c00489d113320d8439f92050fba00dc05484d50d610036001800d1709004635b8baa801b000c0068bbb17ce2f7c38e8b5706a600245f887771eca003c63188651e2a183c4ee8a0e801f2f7c5f38d590c1a182c187400d802e00240018bf117ce1b7c0098c108007000c00b802b00262d3c54383b516321b7c5d98397001e00245fb8bd70fb60034008801d0d6e2e8a00ec4350cba1b7c5d981f5169e29bc37380092572014c29081050b1e008c64689e310e22f841f78e3b22ee008406b4011886a1b7c1bb844d0d3e004434f8a39079e1f6c5d98a6f0dce2f8492089e3140228bc4178a53004e482479986cb12a90036007800317ae1f6c00b802b169e0ed458c865d00122fdc0098a870dbe2ecc0fa83b30dce11345be91af06a6001c45d8a01145e288c50e88651cca294c7e9801913a624d44a586850f1e02243d687d925721484493898f124625dc06f80cb06e6089c10f819b106620bc2e687fb00c62c2424f802f017e4914006887700e5000e00180092225000e007877700562a1c1da8003006600d411487fd002610d400b86e7001240fc2948a6b14ba1b0c2f6853f146228bc51992e119d632346eb92b900a6357c20680df0c46131c26b801d046245341919038806b00ac009804b002d00ce015800f002e08a41da83b300260ddc0048b17008600d2001c02b002600cc543800f072e000c114801717b200de34f80119faa0042019c02b0766003c0098377001200cc01ac7fd0eee2fe4294800713ba28bc432887925ae0064529860f0eaa1d3c10583f280672a1c009801700121b3c7d383910c620d9c02b888d0ba9007e5108c111669004651c816315dd003e004844b00122d4c0078a870055003e00480170056004c5a983b5163a010c5db8639174e04140fa86310a42163c95c805317c62f6c38e886314ee003c2f6801117f210d4011899906c20d7c00f40238bda1b0c06f899f145e188c33484c7057e00740109224803f00244e88c8d204e483c054848d003e49a2008c5ed0d861c741a9879f12b2262440588ad14462b8c2068074801f002400b8b5300560ed458e81f5002618c40218bb70c722e9c29080cb020a163c0298863073e0e5c007843500461abc4d1914d14da0042011c02b002610d4318800916a60ed458e801700862edc31c8ba70d3e163c5ed8863004e008c51740278d3e46c443c81630fee432c5774023801229dc5a986e713c62fa40b185a70071003e0048ba717c62f6c38e8b53002e41c48f58353000e2774517929f0e1600643d6896d0046) (ReplayFast.packedGroup 4 0x1f6c00e8b1f00362cec01889db17062ea48d591b7000e22ec2c1899f145e288c7e98019005a1b0c2f6904d099225d40734019802e00240018bef001a0044009801d00362cec0188b8317e62d540038a2f1fa62ee45ee87db13b646ac5d4858300321e3c49383f9089a2fac55382b9033638aa00ec0090022004c0068015072e000c08881f5003a47c42fd877d229233248a6825f24d213042a4910a803b000c5f9800917de2f743ed801717720034008801306ee2d54226826b0062276c1df8b83175246ac4a280070b0628bc7e980190f1d005e0088013001a00541cb8016802b000c5f9800917de2f743ed8011002600345aa801508d6007400d8b3b006200a45c1401d800600542358bb917e600245f78bdd0fb60044009800d17a60e5c5aa844d022200745d491ab23e609042c18a050fee200400f87a323e21d8421a8cc90efa344c2769268803f0ddc53d8bf304d609641df876b098e017a00ec003002a11ac5ee801100260034004839717de2d545f98479167647c41cd914919921df45f5825f009a49a200ac00317e600245f78bdd0fb600345e9801100262d5400a8ba92356172c00e801b167600c41d28b83154e0fe4714401d801a002400880130006140c82291f0802b0044009800325323d4400d8b3a8023003400580090006))) (q (q (ReplayFast.packedGroup 3 0x2e0c00b8b6d0afe003c6fa4017800600345cb800917de2d545f98bdd184e287463a865b1772221c002874703fa3be400b841b24fa110482586d10bb2392a00bc0050012000c0fe85ff059a0f9c1f68fe30832016404e86070a360a52008c003001a2e5c0048bef16aa2fcc5ee8c27145222843ed8001083e004487b4015800600345cb8b5514f62fcc000801516da33a447f89411a92037c002800918ce46aa00ac001000a002422a400d800a0024001800d16a600ac0098eff03c207f4281820f168900464158d40800b00140049113001b000c0e1802a8007000c00b8bb90012003400a801100262fbc5aa8bf317ba) (ReplayFast.packedGroup 2 0x2a9a003c00d170600345aa8bf3000e28bc00180011f362cec0098005172e0eb458f850317721d1c77c8009048e107c3e68dd520961abc23587f701de1752000c00d002a2ee40048bef00062e5c5aa8a7b17e600143a3800b17ba00048d58ab5184e1db48fe8a23143a24d463a8e1714a647dc3d6890d0022)) (q (ReplayFast.packedGroup 1 0xc002800d17e62d545cb884b17de00041cb80131f360eb459d8b1f0a062ee40038e25083649f45ee87db184e35e450e846b0d8631d434f887b02c6) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h42 h58 h59 h61 h63 h64 h106 h122 h127 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z2815 63),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z795 1),Z3827,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1493,(R u106 Z2161 106)⟩,⟨⟨(R u7 Z293 7),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z984,(R Z3936 u126 126),Z984,Z984⟩,Z1634,Z2317⟩,⟨⟨Z510,Z3488,Z510,Z510⟩,⟨(R u7 Z1122 7),(R Z4011 u126 126),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1804,Z2464⟩,⟨⟨(R u6 Z647 6),Z3661,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1345 u59 59),Z4086,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1946 70),Z2659⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2857 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3875,Z856,Z856⟩,Z1540,(R Z2195 u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3339,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1017,Z3956,Z1017,Z1017⟩,Z1661,Z2357⟩,⟨⟨Z539,Z3522,Z539,Z539⟩,⟨Z1158,(R Z4030 u126 126),Z1158,Z1158⟩,Z1833,(R u57 Z2496 57)⟩,⟨⟨Z682,Z3719,Z682,Z682⟩,⟨Z1380,(R Z4106 u114 114),Z1380,Z1380⟩,(R u7 Z1978 7),(R (R Z2697 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2893,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z3902,Z909,Z909⟩,Z1572,Z2241⟩,⟨⟨Z391,Z3388,Z391,Z391⟩,⟨(R Z1053 u69 69),(R Z3974 u124 124),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u106 Z1724 106),Z2393⟩,⟨⟨Z575,Z3575,Z575,Z575⟩,⟨Z1200,(R Z4049 u90 90),Z1200,Z1200⟩,Z1866,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3760,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1406,Z4134,Z1406,Z1406⟩,Z2017,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z942,Z3920,Z942,Z942⟩,(R Z1613 u64 64),Z2267⟩,⟨⟨Z477,Z3437,Z477,Z477⟩,⟨(R u70 Z1086 70),Z3995,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1774,(R Z2432 u127 127)⟩,⟨⟨Z610,Z3619,Z610,Z610⟩,⟨Z1271,Z4068,Z1271,Z1271⟩,Z1905,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z760,Z3789,Z760,Z760⟩,⟨Z1462,Z4153,Z1462,Z1462⟩,Z2049,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u63 Z2821 63),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z806 1),Z3833,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,Z2170⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3313 u124 124) u126 126) u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z990,Z3944,Z990,Z990⟩,Z1638,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z519,Z3498,Z519,Z519⟩,⟨(R u7 Z1129 7),Z4017,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1813,Z2470⟩,⟨⟨(R u6 Z653 6),Z3675,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1353,Z4092,Z1353,Z1353⟩,(R u70 Z1951 70),Z2663⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2865,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z866,Z3879,Z866,Z866⟩,(R u63 Z1547 63),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3353,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1027 u5 5),Z3962,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1687 u105 105) u113 113),(R u106 Z2366 106)⟩,⟨⟨Z552,Z3546,Z552,Z552⟩,⟨Z1174,Z4035,Z1174,Z1174⟩,Z1841,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z694 7),Z3727,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1385,(R Z4110 u124 124),Z1385,Z1385⟩,(R u71 Z1993 71),Z2704⟩⟩,⟨⟨⟨Z141,Z2900,Z141,Z141⟩,⟨Z921,Z3906,Z921,Z921⟩,(R Z1585 u127 127),(R Z2246 u42 42)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3408,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1057,Z3980,Z1057,Z1057⟩,Z1748,(R u63 Z2399 63)⟩,⟨⟨Z579,Z3585,Z579,Z579⟩,⟨Z1210,(R Z4054 u90 90),Z1210,Z1210⟩,Z1879,Z2600⟩,⟨⟨(R u71 Z730 71),Z3767,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1423 u90 90) u124 124),(R Z4138 u126 126),(R (R Z1423 u90 90) u124 124),(R (R Z1423 u90 90) u124 124)⟩,Z2025,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z950,Z3924,Z950,Z950⟩,Z1620,Z2278⟩,⟨⟨Z484,Z3446,Z484,Z484⟩,⟨(R u70 Z1095 70),Z3999,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1780,Z2436⟩,⟨⟨Z618,Z3632,Z618,Z618⟩,⟨Z1281,Z4072,Z1281,Z1281⟩,(R u6 Z1915 6),(R Z2645 u123 123)⟩,⟨⟨Z771,Z3803,Z771,Z771⟩,⟨(R Z1478 u125 125),Z4158,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2060,Z2776⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),Z3840,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,Z2177⟩,⟨⟨(R u71 Z308 71),Z3320,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,(R Z3948 u90 90),Z998,Z998⟩,(R u1 Z1647 1),Z2332⟩,⟨⟨Z527,Z3506,Z527,Z527⟩,⟨(R u71 Z1144 71),Z4022,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1823,Z2482⟩,⟨⟨(R u70 Z667 70),Z3690,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4096,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2884 u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z896 u90 90) u114 114),Z3883,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,(R u63 Z1553 63),Z2223⟩,⟨⟨(R u1 Z370 1),Z3375,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,(R Z3966 u114 114),Z1035,Z1035⟩,Z1699,Z2383⟩,⟨⟨Z556,Z3563,Z556,Z556⟩,⟨Z1186,Z4040,Z1186,Z1186⟩,Z1849,Z2542⟩,⟨⟨(R u7 Z701 7),Z3737,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1389,(R Z4125 u114 114),Z1389,Z1389⟩,(R u71 Z2000 71),Z2713⟩⟩,⟨⟨⟨Z164,Z2907,Z164,Z164⟩,⟨Z926,Z3910,Z926,Z926⟩,Z1589,(R u106 Z2251 106)⟩,⟨⟨Z433,Z3417,Z433,Z433⟩,⟨(R u6 Z1067 6),(R Z3984 u90 90),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1754,Z2410⟩,⟨⟨Z587,Z3596,Z587,Z587⟩,⟨(R u57 Z1220 57),(R Z4058 u90 90),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1884,(R Z2616 u59 59)⟩,⟨⟨Z743,Z3776,Z743,Z743⟩,⟨Z1434,Z4143,Z1434,Z1434⟩,Z2035,Z2756⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z962,Z3928,Z962,Z962⟩,Z1624,Z2287⟩,⟨⟨Z496,Z3470,Z496,Z496⟩,⟨(R u70 Z1102 70),Z4003,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1789,Z2442⟩,⟨⟨(R Z627 u69 69),Z3641,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1293 u58 58),Z4077,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1923 6),Z2649⟩,⟨⟨Z778,Z3810,Z778,Z778⟩,⟨Z1482,(R Z4163 u126 126),Z1482,Z1482⟩,(R u57 Z2080 57),(R (R Z2801 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,Z3866,Z845,Z845⟩,(R (R Z1533 u90 90) u126 126),Z2185⟩,⟨⟨(R u71 Z312 71),Z3327,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z3952,Z1002,Z1002⟩,(R u1 Z1655 1),Z2343⟩,⟨⟨Z532,Z3515,Z532,Z532⟩,⟨(R u71 Z1152 71),Z4026,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1828,Z2486⟩,⟨⟨(R u70 Z674 70),Z3703,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1376,(R Z4100 u126 126),Z1376,Z1376⟩,(R u7 Z1973 7),Z2683⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2888,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z3895,Z902,Z902⟩,Z1563,Z2231⟩,⟨⟨(R u1 Z379 1),Z3382,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z3970,Z1043,Z1043⟩,(R Z1718 u42 42),(R u63 Z2388 63)⟩,⟨⟨Z564,Z3569,Z564,Z564⟩,⟨Z1193,Z4044,Z1193,Z1193⟩,Z1854,Z2557⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1393,(R Z4129 u124 124),Z1393,Z1393⟩,Z2005,(R Z2725 u61 61)⟩⟩,⟨⟨⟨Z190,Z2911,Z190,Z190⟩,⟨Z933,Z3914,Z933,Z933⟩,(R Z1609 u64 64),Z2258⟩,⟨⟨(R u106 Z454 106),Z3427,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u6 Z1074 6),Z3989,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1768,Z2419⟩,⟨⟨(R Z601 u5 5),Z3613,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1229 57),Z4063,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1892,Z2626⟩,⟨⟨Z751,Z3783,Z751,Z751⟩,⟨(R Z1453 u61 61),(R Z4148 u114 114),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2042,Z2762⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z975,Z3932,Z975,Z975⟩,Z1628,(R Z2300 u61 61)⟩,⟨⟨Z503,Z3479,Z503,Z503⟩,⟨(R u7 Z1113 7),Z4007,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,(R Z2458 u64 64)⟩,⟨⟨(R u6 Z638 6),Z3651,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1327,Z4082,Z1327,Z1327⟩,(R u70 Z1938 70),Z2653⟩,⟨⟨Z787,Z3823,Z787,Z787⟩,Z1488,(R u122 (R u106 Z2155 106) 122),Z2807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z2817 63),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z798 1),Z3828,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1494,(R u122 (R u106 Z2162 106) 122)⟩,⟨⟨(R u7 Z295 7),Z3310,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z985,Z3939,Z985,Z985⟩,Z1635,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z512,Z3489,Z512,Z512⟩,⟨(R u7 Z1124 7),(R Z4012 u126 126),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1805,Z2466⟩,⟨⟨(R u6 Z648 6),Z3663,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1346 u59 59),(R Z4087 u124 124),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1947 70),Z2660⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2858 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3876,Z858,Z858⟩,(R u63 Z1541 63),(R Z2196 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3341,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1019,Z3959,Z1019,Z1019⟩,(R u65 Z1670 65),Z2359⟩,⟨⟨Z540,Z3524,Z540,Z540⟩,⟨Z1163,(R Z4032 u90 90),Z1163,Z1163⟩,Z1835,(R u57 Z2497 57)⟩,⟨⟨Z686,Z3721,Z686,Z686⟩,⟨Z1381,Z4107,Z1381,Z1381⟩,Z1979,(R (R Z2699 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2896,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z3903,Z913,Z913⟩,(R Z1582 u127 127),Z2242⟩,⟨⟨(R u65 Z396 65),Z3390,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1054 u69 69),(R Z3975 u126 126),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u106 Z1730 106),(R u63 Z2394 63)⟩,⟨⟨Z576,Z3579,Z576,Z576⟩,⟨Z1202,(R Z4050 u90 90),Z1202,Z1202⟩,Z1869,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z726 71),Z3761,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1407,Z4135,Z1407,Z1407⟩,Z2019,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3072,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z945,Z3921,Z945,Z945⟩,Z1617,(R Z2274 u124 124)⟩,⟨⟨Z478,Z3441,Z478,Z478⟩,⟨(R u70 Z1089 70),Z3996,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1775,(R Z2433 u127 127)⟩,⟨⟨Z612,Z3620,Z612,Z612⟩,⟨Z1274,Z4069,Z1274,Z1274⟩,(R u6 Z1909 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z761,Z3791,Z761,Z761⟩,⟨Z1468,Z4154,Z1468,Z1468⟩,Z2051,Z2768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z2823 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z808 1),Z3835,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1500,Z2171⟩,⟨⟨(R u71 Z301 71),Z3317,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z992,Z3945,Z992,Z992⟩,Z1639,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z521,Z3500,Z521,Z521⟩,⟨(R u7 Z1130 7),Z4018,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1819,Z2471⟩,⟨⟨Z656,Z3677,Z656,Z656⟩,⟨Z1365,Z4093,Z1365,Z1365⟩,Z1952,Z2664⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2866,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z3880,Z868,Z868⟩,(R u63 Z1549 63),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3357,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1028 u5 5),Z3963,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1693,(R u106 Z2368 106)⟩,⟨⟨Z553,Z3547,Z553,Z553⟩,⟨Z1178,Z4036,Z1178,Z1178⟩,Z1846,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z695 7),Z3732,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1386,(R Z4111 u126 126),Z1386,Z1386⟩,(R u71 Z1994 71),Z2706⟩⟩,⟨⟨⟨Z161,Z2902,Z161,Z161⟩,⟨Z923,(R Z3907 u90 90),Z923,Z923⟩,(R Z1586 u127 127),(R Z2247 u42 42)⟩,⟨⟨Z421,Z3412,Z421,Z421⟩,⟨(R u6 Z1060 6),Z3981,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1749,(R u63 Z2401 63)⟩,⟨⟨Z580,Z3589,Z580,Z580⟩,⟨Z1212,(R Z4055 u90 90),Z1212,Z1212⟩,Z1880,Z2601⟩,⟨⟨(R u71 Z732 71),Z3773,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1424 u90 90) u124 124),(R Z4140 u114 114),(R (R Z1424 u90 90) u124 124),(R (R Z1424 u90 90) u124 124)⟩,Z2028,Z2753⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,(R Z3925 u114 114),Z951,Z951⟩,Z1621,Z2280⟩,⟨⟨Z490,Z3456,Z490,Z490⟩,⟨(R u70 Z1097 70),Z4000,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1783,Z2437⟩,⟨⟨Z619,Z3633,Z619,Z619⟩,⟨Z1283,Z4073,Z1283,Z1283⟩,(R u6 Z1918 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z772,Z3805,Z772,Z772⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4159 u124 124),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2061,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z3841,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1529 u90 90) u126 126),Z2179⟩,⟨⟨(R u71 Z309 71),Z3321,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z3949,Z999,Z999⟩,(R u1 Z1649 1),Z2333⟩,⟨⟨Z528,Z3508,Z528,Z528⟩,⟨(R u71 Z1146 71),Z4023,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1824,Z2483⟩,⟨⟨(R u70 Z668 70),Z3696,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1373 u123 123),Z4097,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1967 7),Z2670⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2885 u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z897 u90 90) u114 114),Z3884,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1555,Z2228⟩,⟨⟨(R u1 Z373 1),Z3376,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z3967,Z1037,Z1037⟩,Z1705,Z2384⟩,⟨⟨Z558,Z3564,Z558,Z558⟩,⟨Z1187,(R Z4041 u114 114),Z1187,Z1187⟩,Z1850,Z2545⟩,⟨⟨(R u7 Z703 7),Z3739,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1390,Z4126,Z1390,Z1390⟩,(R u71 Z2002 71),Z2719⟩⟩,⟨⟨⟨Z187,Z2908,Z187,Z187⟩,⟨Z928,Z3911,Z928,Z928⟩,Z1593,(R u106 Z2253 106)⟩,⟨⟨(R Z443 u42 42),Z3422,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u6 Z1069 6),Z3985,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1758,Z2412⟩,⟨⟨Z590,Z3602,Z590,Z590⟩,⟨(R u57 Z1223 57),(R Z4059 u90 90),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1886,(R Z2618 u59 59)⟩,⟨⟨Z745,Z3778,Z745,Z745⟩,⟨Z1440,(R Z4144 u124 124),Z1440,Z1440⟩,Z2038,Z2758⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z964,Z3929,Z964,Z964⟩,Z1625,Z2289⟩,⟨⟨Z499,Z3472,Z499,Z499⟩,⟨(R u70 Z1103 70),Z4004,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1794,Z2446⟩,⟨⟨(R Z628 u69 69),Z3642,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1294 u58 58),Z4078,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1925 6),Z2650⟩,⟨⟨Z781,Z3816,Z781,Z781⟩,⟨Z1485,(R (R Z4165 u124 124) u126 126),Z1485,Z1485⟩,(R u57 Z2081 57),(R (R Z2804 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2844,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z847,Z3868,Z847,Z847⟩,Z1534,(R Z2191 u59 59)⟩,⟨⟨(R u71 Z313 71),Z3328,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z3953,Z1003,Z1003⟩,(R u1 Z1656 1),Z2345⟩,⟨⟨Z533,Z3517,Z533,Z533⟩,⟨(R u71 Z1153 71),Z4027,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1829,Z2487⟩,⟨⟨(R u70 Z676 70),Z3706,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1377,Z4103,Z1377,Z1377⟩,(R u7 Z1974 7),Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2889,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z3897,Z903,Z903⟩,Z1565,Z2232⟩,⟨⟨(R u1 Z383 1),Z3384,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1045,Z3971,Z1045,Z1045⟩,(R Z1719 u42 42),Z2389⟩,⟨⟨Z567,Z3570,Z567,Z567⟩,⟨Z1194,(R Z4045 u124 124),Z1194,Z1194⟩,Z1857,Z2560⟩,⟨⟨(R u71 Z717 71),Z3757,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1394,(R Z4130 u126 126),Z1394,Z1394⟩,Z2011,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2926 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z3915,Z935,Z935⟩,(R Z1610 u64 64),(R u106 Z2260 106)⟩,⟨⟨(R u106 Z460 106),Z3428,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u6 Z1076 6),Z3990,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1769,Z2421⟩,⟨⟨(R Z602 u5 5),Z3614,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1231 57),Z4064,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1895,Z2627⟩,⟨⟨Z752,Z3784,Z752,Z752⟩,⟨(R Z1454 u61 61),(R Z4149 u114 114),(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2043,Z2764⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z977,(R Z3933 u124 124),Z977,Z977⟩,Z1629,(R Z2301 u61 61)⟩,⟨⟨Z504,Z3481,Z504,Z504⟩,⟨(R u7 Z1116 7),Z4008,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1800,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z641 6),Z3652,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1328,(R Z4083 u114 114),Z1328,Z1328⟩,(R u70 Z1940 70),Z2655⟩,⟨⟨Z789,Z3824,Z789,Z789⟩,Z1490,(R u122 (R u106 Z2157 106) 122),(R u63 Z2808 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2819,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z802 1),Z3829,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1496,(R u122 (R u106 Z2163 106) 122)⟩,⟨⟨(R u7 Z296 7),(R (R (R Z3311 u124 124) u126 126) u127 127),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z3942,Z986,Z986⟩,Z1636,(R Z2324 u105 105)⟩,⟨⟨Z513,Z3491,Z513,Z513⟩,⟨(R u7 Z1126 7),Z4015,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1810,Z2467⟩,⟨⟨(R u6 Z650 6),Z3668,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1347 u59 59),(R Z4088 u126 126),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1949 70),Z2661⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2859,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z3877,Z860,Z860⟩,(R u63 Z1543 63),Z2214⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3351,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1022,Z3960,Z1022,Z1022⟩,(R u65 Z1673 65),(R u106 Z2360 106)⟩,⟨⟨Z543,Z3534,Z543,Z543⟩,⟨Z1170,Z4033,Z1170,Z1170⟩,Z1837,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z688 7),Z3722,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1382,Z4108,Z1382,Z1382⟩,(R u71 Z1988 71),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2897,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z3904,Z916,Z916⟩,(R Z1583 u127 127),Z2243⟩,⟨⟨(R u65 Z399 65),Z3403,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1055 u69 69),(R Z3976 u126 126),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1742 u114 114),(R u63 Z2396 63)⟩,⟨⟨Z577,Z3581,Z577,Z577⟩,⟨Z1204,(R Z4051 u90 90),Z1204,Z1204⟩,(R Z1874 u5 5),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z727 71),Z3762,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1409,Z4136,Z1409,Z1409⟩,Z2022,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z947,Z3922,Z947,Z947⟩,Z1618,Z2276⟩,⟨⟨Z480,Z3443,Z480,Z480⟩,⟨(R u70 Z1091 70),Z3997,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1777,(R Z2434 u127 127)⟩,⟨⟨Z613,Z3629,Z613,Z613⟩,⟨Z1275,(R Z4070 u114 114),Z1275,Z1275⟩,(R u6 Z1912 6),(R Z2643 u113 113)⟩,⟨⟨Z763,Z3794,Z763,Z763⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4155 u124 124),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2054,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u63 Z2824 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z811 1),Z3837,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1502,Z2172⟩,⟨⟨(R u71 Z302 71),Z3318,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z993,Z3946,Z993,Z993⟩,Z1640,Z2329⟩,⟨⟨Z522,Z3501,Z522,Z522⟩,⟨(R u71 Z1139 71),Z4019,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1820,Z2476⟩,⟨⟨(R u70 Z661 70),Z3686,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4094,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1958,Z2665⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2880 u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3881,Z872,Z872⟩,(R u63 Z1550 63),(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3372,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1032,Z3964,Z1032,Z1032⟩,Z1694,(R Z2379 u126 126)⟩,⟨⟨Z554,Z3550,Z554,Z554⟩,⟨Z1181,Z4038,Z1181,Z1181⟩,Z1847,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z697 7),Z3733,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1387,Z4123,Z1387,Z1387⟩,(R u71 Z1997 71),Z2707⟩⟩,⟨⟨⟨Z162,Z2903,Z162,Z162⟩,⟨Z924,(R Z3908 u90 90),Z924,Z924⟩,Z1587,(R Z2249 u42 42)⟩,⟨⟨Z424,Z3413,Z424,Z424⟩,⟨(R u6 Z1063 6),Z3982,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1751,Z2404⟩,⟨⟨Z583,Z3591,Z583,Z583⟩,⟨Z1213,(R (R Z4056 u90 90) u114 114),Z1213,Z1213⟩,Z1881,Z2607⟩,⟨⟨Z735,Z3774,Z735,Z735⟩,⟨(R (R Z1427 u90 90) u124 124),Z4141,(R (R Z1427 u90 90) u124 124),(R (R Z1427 u90 90) u124 124)⟩,Z2033,Z2754⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3178,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z952,(R Z3926 u114 114),Z952,Z952⟩,Z1622,Z2281⟩,⟨⟨Z493,Z3458,Z493,Z493⟩,⟨(R u70 Z1099 70),(R Z4001 u114 114),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1784,Z2439⟩,⟨⟨Z622,Z3635,Z622,Z622⟩,⟨(R Z1291 u58 58),(R Z4074 u124 124),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1920 6),Z2647⟩,⟨⟨Z775,Z3806,Z775,Z775⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4160 u126 126),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u57 Z2076 57),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2836,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3854,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1530 u90 90) u126 126),Z2181⟩,⟨⟨(R u71 Z310 71),Z3323,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z3950,Z1000,Z1000⟩,(R u1 Z1650 1),Z2337⟩,⟨⟨Z529,Z3509,Z529,Z529⟩,⟨(R u71 Z1148 71),Z4024,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1825,Z2484⟩,⟨⟨(R u70 Z670 70),Z3697,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4098,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2679⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2886,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3885,Z898,Z898⟩,Z1561,Z2229⟩,⟨⟨(R u1 Z376 1),Z3378,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1039,Z3968,Z1039,Z1039⟩,(R Z1715 u42 42),(R u63 Z2385 63)⟩,⟨⟨Z559,Z3566,Z559,Z559⟩,⟨Z1189,Z4042,Z1189,Z1189⟩,Z1851,Z2548⟩,⟨⟨(R u7 Z704 7),Z3742,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1391,Z4127,Z1391,Z1391⟩,(R u71 Z2003 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨Z188,Z2909,Z188,Z188⟩,⟨Z929,Z3912,Z929,Z929⟩,Z1598,Z2254⟩,⟨⟨Z448,Z3424,Z448,Z448⟩,⟨(R u6 Z1071 6),Z3986,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1760,Z2413⟩,⟨⟨Z596,Z3610,Z596,Z596⟩,⟨(R u57 Z1225 57),(R (R Z4060 u90 90) u124 124),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1889,(R Z2619 u59 59)⟩,⟨⟨Z746,Z3780,Z746,Z746⟩,⟨(R Z1450 u61 61),(R Z4145 u126 126),(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2039,Z2760⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3183 u58 58) u61 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z972,Z3930,Z972,Z972⟩,Z1626,(R Z2297 u61 61)⟩,⟨⟨Z500,Z3473,Z500,Z500⟩,⟨Z1105,Z4005,Z1105,Z1105⟩,Z1795,Z2448⟩,⟨⟨Z633,Z3644,Z633,Z633⟩,⟨(R Z1295 u58 58),Z4080,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1926,Z2651⟩,⟨⟨Z784,Z3817,Z784,Z784⟩,Z1486,(R u57 Z2083 57),(R (R Z2805 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2845,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z850,Z3873,Z850,Z850⟩,Z1535,(R Z2193 u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3333,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z3954,Z1004,Z1004⟩,(R u1 Z1658 1),(R Z2351 u42 42)⟩,⟨⟨Z534,Z3519,Z534,Z534⟩,⟨(R u71 Z1155 71),Z4028,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1831,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z677 70),Z3716,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1378,Z4104,Z1378,Z1378⟩,(R u7 Z1976 7),(R (R Z2694 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2890,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3899,Z905,Z905⟩,Z1566,Z2233⟩,⟨⟨(R u1 Z385 1),Z3385,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1048,Z3972,Z1048,Z1048⟩,Z1720,(R u63 Z2390 63)⟩,⟨⟨Z571,Z3572,Z571,Z571⟩,⟨Z1196,(R Z4046 u126 126),Z1196,Z1196⟩,Z1860,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3758,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1395,Z4132,Z1395,Z1395⟩,Z2013,Z2736⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2927 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3916,Z937,Z937⟩,(R Z1611 u64 64),(R u106 Z2262 106)⟩,⟨⟨(R Z468 u90 90),Z3433,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u6 Z1077 6),Z3991,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1770,(R Z2429 u127 127)⟩,⟨⟨Z607,Z3615,Z607,Z607⟩,⟨(R u57 Z1232 57),Z4065,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1900 u69 69),Z2630⟩,⟨⟨Z755,Z3786,Z755,Z755⟩,⟨Z1456,(R (R Z4150 u114 114) u124 124),Z1456,Z1456⟩,Z2045,Z2765⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z979,(R Z3934 u124 124),Z979,Z979⟩,Z1632,(R Z2302 u61 61)⟩,⟨⟨Z506,Z3485,Z506,Z506⟩,⟨(R u7 Z1118 7),(R Z4009 u124 124),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1801,(R Z2460 u64 64)⟩,⟨⟨(R u6 Z642 6),Z3653,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1330,Z4084,Z1330,Z1330⟩,(R u70 Z1941 70),Z2656⟩,⟨⟨Z790,Z3825,Z790,Z790⟩,Z1491,(R u122 (R u106 Z2159 106) 122),(R u63 Z2811 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u63 Z2820 63),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3830,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1497,(R u106 (R Z2165 u105 105) 106)⟩,⟨⟨(R u7 Z297 7),(R (R (R Z3312 u124 124) u126 126) u127 127),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z987,Z3943,Z987,Z987⟩,Z1637,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z516,Z3495,Z516,Z516⟩,⟨(R u7 Z1127 7),(R Z4016 u90 90),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1811,Z2469⟩,⟨⟨(R u6 Z651 6),Z3670,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1348 u59 59),Z4090,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1950 70),Z2662⟩⟩,⟨⟨⟨Z35,Z2860,Z35,Z35⟩,⟨Z863,Z3878,Z863,Z863⟩,(R u63 Z1544 63),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3352,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1025 u5 5),Z3961,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1679 65),(R u106 Z2362 106)⟩,⟨⟨Z551,Z3545,Z551,Z551⟩,⟨Z1172,Z4034,Z1172,Z1172⟩,Z1839,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z691 7),Z3725,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1384,Z4109,Z1384,Z1384⟩,(R u71 Z1991 71),Z2701⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2899,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z3905,Z919,Z919⟩,(R Z1584 u127 127),(R Z2245 u42 42)⟩,⟨⟨(R u65 Z405 65),Z3407,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z3979,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1746,(R u63 Z2398 63)⟩,⟨⟨Z578,Z3582,Z578,Z578⟩,⟨Z1207,(R Z4053 u90 90),Z1207,Z1207⟩,(R Z1875 u5 5),Z2594⟩,⟨⟨(R u71 Z729 71),Z3763,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1418,(R Z4137 u124 124),Z1418,Z1418⟩,Z2023,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z949,Z3923,Z949,Z949⟩,Z1619,Z2277⟩,⟨⟨Z481,Z3445,Z481,Z481⟩,⟨(R u70 Z1093 70),Z3998,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1778,Z2435⟩,⟨⟨Z616,Z3631,Z616,Z616⟩,⟨Z1280,Z4071,Z1280,Z1280⟩,(R u6 Z1914 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z766,Z3801,Z766,Z766⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4156 u126 126),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2059,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2829,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z814,Z3839,Z814,Z814⟩,Z1509,Z2175⟩,⟨⟨(R u71 Z303 71),Z3319,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z995,(R Z3947 u90 90),Z995,Z995⟩,(R u1 Z1644 1),Z2331⟩,⟨⟨Z526,Z3505,Z526,Z526⟩,⟨(R u71 Z1142 71),Z4020,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1821,Z2479⟩,⟨⟨(R u70 Z664 70),Z3689,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4095 u114 114),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1962 7),Z2666⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2881 u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z895 u90 90) u114 114),Z3882,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,(R u63 Z1552 63),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z368,Z3373,Z368,Z368⟩,⟨Z1034,(R Z3965 u114 114),Z1034,Z1034⟩,Z1696,Z2382⟩,⟨⟨Z555,Z3551,Z555,Z555⟩,⟨Z1184,Z4039,Z1184,Z1184⟩,Z1848,Z2511⟩,⟨⟨(R u7 Z700 7),Z3735,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1388,Z4124,Z1388,Z1388⟩,(R u71 Z1999 71),Z2712⟩⟩,⟨⟨⟨Z163,Z2906,Z163,Z163⟩,⟨Z925,Z3909,Z925,Z925⟩,Z1588,(R u106 Z2250 106)⟩,⟨⟨Z427,Z3415,Z427,Z427⟩,⟨(R u6 Z1065 6),(R Z3983 u90 90),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1752,Z2409⟩,⟨⟨Z584,Z3593,Z584,Z584⟩,⟨Z1214,(R Z4057 u90 90),Z1214,Z1214⟩,Z1883,(R Z2615 u59 59)⟩,⟨⟨Z739,Z3775,Z739,Z739⟩,⟨Z1428,Z4142,Z1428,Z1428⟩,Z2034,Z2755⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z956,Z3927,Z956,Z956⟩,Z1623,Z2283⟩,⟨⟨Z495,Z3469,Z495,Z495⟩,⟨(R u70 Z1100 70),(R Z4002 u114 114),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1786,Z2440⟩,⟨⟨Z625,Z3639,Z625,Z625⟩,⟨(R Z1292 u58 58),(R Z4075 u126 126),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1921 6),Z2648⟩,⟨⟨Z777,Z3808,Z777,Z777⟩,⟨Z1481,(R Z4162 u124 124),Z1481,Z1481⟩,(R u57 Z2078 57),(R (R Z2800 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2838,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3861,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1532 u90 90) u126 126),Z2183⟩,⟨⟨(R u71 Z311 71),Z3325,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z3951,Z1001,Z1001⟩,(R u1 Z1653 1),Z2339⟩,⟨⟨Z530,Z3512,Z530,Z530⟩,⟨(R u71 Z1150 71),(R Z4025 u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1826,Z2485⟩,⟨⟨(R u70 Z673 70),Z3701,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1375,(R Z4099 u124 124),Z1375,Z1375⟩,(R u7 Z1971 7),Z2680⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2887,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,Z3886,Z900,Z900⟩,Z1562,Z2230⟩,⟨⟨(R u1 Z377 1),Z3380,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z3969,Z1041,Z1041⟩,(R Z1717 u42 42),Z2387⟩,⟨⟨Z562,Z3568,Z562,Z562⟩,⟨Z1191,Z4043,Z1191,Z1191⟩,Z1852,Z2554⟩,⟨⟨(R u7 Z706 7),Z3746,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1392,Z4128,Z1392,Z1392⟩,(R u71 Z2004 71),(R Z2722 u61 61)⟩⟩,⟨⟨⟨Z189,Z2910,Z189,Z189⟩,⟨Z931,Z3913,Z931,Z931⟩,Z1599,Z2256⟩,⟨⟨(R u106 Z451 106),Z3425,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u6 Z1073 6),Z3987,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1763,Z2415⟩,⟨⟨Z599,Z3611,Z599,Z599⟩,⟨(R u57 Z1226 57),(R (R Z4061 u90 90) u126 126),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1890,(R Z2620 u59 59)⟩,⟨⟨Z749,Z3782,Z749,Z749⟩,⟨(R Z1451 u61 61),(R Z4147 u114 114),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2040,Z2761⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u63 Z3231 63),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z973,Z3931,Z973,Z973⟩,Z1627,(R Z2299 u61 61)⟩,⟨⟨Z501,Z3477,Z501,Z501⟩,⟨Z1110,Z4006,Z1110,Z1110⟩,Z1798,(R Z2456 u64 64)⟩,⟨⟨(R u6 Z635 6),Z3645,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1322,Z4081,Z1322,Z1322⟩,(R u70 Z1935 70),Z2652⟩,⟨⟨Z786,Z3818,Z786,Z786⟩,Z1487,(R Z2086 u42 42),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2856 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3874,Z854,Z854⟩,(R u63 Z1538 63),(R Z2194 u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3335,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1013,Z3955,Z1013,Z1013⟩,(R u1 Z1659 1),(R u106 Z2356 106)⟩,⟨⟨Z537,Z3521,Z537,Z537⟩,⟨(R u71 Z1156 71),(R Z4029 u124 124),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1832,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z679 70),Z3718,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1379,Z4105,Z1379,Z1379⟩,(R u7 Z1977 7),(R (R Z2695 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2891,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z3901,Z907,Z907⟩,Z1571,Z2240⟩,⟨⟨(R u1 Z386 1),Z3386,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),(R Z3973 u124 124),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u106 Z1721 106),(R u63 Z2392 63)⟩,⟨⟨Z574,Z3574,Z574,Z574⟩,⟨Z1198,(R Z4048 u90 90),Z1198,Z1198⟩,Z1864,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3759,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1400,(R Z4133 u114 114),Z1400,Z1400⟩,Z2016,Z2742⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z2928 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z3919,Z939,Z939⟩,(R Z1612 u64 64),(R u106 Z2264 106)⟩,⟨⟨Z474,Z3434,Z474,Z474⟩,⟨Z1079,Z3992,Z1079,Z1079⟩,Z1773,(R Z2431 u127 127)⟩,⟨⟨Z609,Z3616,Z609,Z609⟩,⟨Z1270,Z4067,Z1270,Z1270⟩,(R Z1901 u69 69),Z2639⟩,⟨⟨Z758,Z3787,Z758,Z758⟩,⟨Z1457,(R (R Z4151 u114 114) u126 126),Z1457,Z1457⟩,Z2048,Z2766⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z981,(R Z3935 u126 126),Z981,Z981⟩,Z1633,Z2306⟩,⟨⟨Z507,Z3486,Z507,Z507⟩,⟨(R u7 Z1120 7),(R Z4010 u124 124),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1802,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z644 6),Z3654,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1344 u59 59),Z4085,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1944 70),Z2658⟩,⟨⟨Z792,Z3826,Z792,Z792⟩,Z1492,(R u122 (R u106 Z2160 106) 122),(R u63 Z2814 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
