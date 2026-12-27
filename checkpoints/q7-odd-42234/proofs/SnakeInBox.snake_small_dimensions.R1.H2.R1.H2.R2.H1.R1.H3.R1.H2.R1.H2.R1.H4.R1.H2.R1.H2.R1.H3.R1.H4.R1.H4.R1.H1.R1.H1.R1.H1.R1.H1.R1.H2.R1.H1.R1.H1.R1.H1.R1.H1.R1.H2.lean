import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192090799) (lf 286739) (lf 286739)) (node (lf 31339370061861) (lf 3457383) (lf 31339370061861) (lf 31339370061861)) (lf 4362592303) (lf 14698586317)) (node (node (lf 117110136283283) (lf 1153058410315186392) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686315) (lf 116559507521576) (lf 11879686315) (lf 11879686315)) (lf 6778560579) (lf 17248821457)) (node (node (lf 981871590655615122) (lf 3490067) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959840787) (lf 138552693194836) (lf 3959840787) (lf 3959840787)) (lf 1053955576194228418) (lf 135805726941351)) (node (node (lf 1008894837821505688) (lf 3408193) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 11584834534455804051498) (lf 6107586579) (lf 1071986469458690250))) (node (node (node (lf 147339658756124) (lf 13577312605488510795824) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716705222823) (lf 3408241) (lf 101716705222823) (lf 101716705222823)) (lf 35738221944865) (lf 1135026967093543068)) (node (node (lf 118208171548823) (lf 901214) (lf 118208171548823) (lf 118208171548823)) (node (lf 3154468903) (lf 123157382692916) (lf 3154468903) (lf 3154468903)) (lf 125358554316997) (lf 15504023779)) (node (node (lf 12684894365) (lf 3244315) (lf 12684894365) (lf 12684894365)) (node (lf 11363446580124630417428) (lf 125359358771296) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1679557) (lf 62129454243881)) (node (node (lf 12013854883) (lf 3162443) (lf 12013854883) (lf 12013854883)) (lf 855787295844221082) (lf 1540282755446358086) (lf 62129722662989))) (node (node (node (lf 3422724115) (lf 9445818464107210014928) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034107016) (lf 3473785) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171377) (lf 6376054863)) (node (node (lf 88520954929289) (lf 1157563659344281824) (lf 88520954929289) (lf 88520954929289)) (node (lf 8781505959783715651750) (lf 1966192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 126458200121538) (lf 13134568226422340206628)) (node (node (lf 10805829787) (lf 3375401) (lf 10805829787) (lf 10805829787)) (node (lf 35737953542185) (lf 136355146301546) (lf 35737953542185) (lf 35737953542185)) (lf 16040730831) (lf 128108608659625)) (node (node (lf 95119098552483) (lf 3359063) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311925) (lf 1108007568553853078) (lf 139104127639757))) (node (node (node (lf 46730922074131) (lf 16577781975) (lf 46730922074131) (lf 46730922074131)) (node (lf 129205167055019) (lf 102264782405656) (lf 129205167055019) (lf 129205167055019)) (lf 5570601027) (lf 53332689952801)) (node (node (lf 50031738740763) (lf 3383707) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751783081) (lf 119859653066816) (lf 106114751783081) (lf 106114751783081)) (lf 58829979639883) (lf 1062977070777794724)) (node (node (lf 53328528777241) (lf 3473717) (lf 53328528777241) (lf 53328528777241)) (lf 136901614280857) (lf 7584096337) (lf 61030211084331)) (node (node (lf 56627600613411) (lf 3440993) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021021) (lf 1794139) (lf 62129856929895)))) (node (node (node (node (lf 1335443) (lf 131407411994799) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 3391851) (lf 57728185999397) (lf 57728185999397)) (lf 11732417495893935505438) (lf 16980336797)) (node (node (lf 117110136348821) (lf 1153058409375531192) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686309) (lf 125355600674856) (lf 11879686309) (lf 11879686309)) (lf 5704884293) (lf 9445746397715736690848)) (node (node (lf 2214830107) (lf 3277077) (lf 2214830107) (lf 2214830107)) (node (lf 12550824099) (lf 126458199326806) (lf 12550824099) (lf 12550824099)) (lf 5167996997) (lf 9076870068535266394278)) (node (node (lf 2617548835) (lf 3522881) (lf 2617548835) (lf 2617548835)) (lf 11584834533905444192282) (lf 186922681647172) (lf 1071985919098699946))) (node (node (node (lf 13691617436) (lf 141303419363565) (lf 13691617436) (lf 13691617436)) (node (lf 128104447402121) (lf 3506545) (lf 128104447402121) (lf 128104447402121)) (lf 11806208975238511067168) (lf 53332690034767)) (node (node (lf 117658348617879) (lf 7382745150) (lf 117658348617879) (lf 117658348617879)) (node (lf 7449468967) (lf 131953475846196) (lf 7449468967) (lf 7449468967)) (lf 5839118407) (lf 15772475619)) (node (node (lf 1548445) (lf 3178785) (lf 1548445) (lf 1548445)) (node (lf 103915996995749) (lf 136354475212896) (lf 103915996995749) (lf 103915996995749)) (lf 5436465223) (lf 66528037642341)) (node (node (lf 8338730055520019054755) (lf 3342667) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1548349) (lf 12617996332616565440534) (lf 68726792429645))) (node (node (node (lf 3422773267) (lf 9445818464106941382832) (lf 3422773267) (lf 3422773267)) (node (lf 58827831894059) (lf 3219847) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728417) (lf 123710025195727)) (node (node (lf 88520954912905) (lf 3162371) (lf 88520954912905) (lf 88520954912905)) (node (lf 62126769446959) (lf 116560715481146) (lf 62126769446959) (lf 62126769446959)) (lf 7047094343) (lf 128108474425541)) (node (node (lf 10671579287) (lf 3506473) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119913) (lf 138555109113976) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 136905372803301)) (node (node (lf 125905692565667) (lf 3490135) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810909) (lf 136904298930391) (lf 132507057823917))) (node (node (node (lf 29139004497941) (lf 206716307046456) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944579064430763) (lf 119856968712216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644359235) (lf 193520556703776)) (node (node (lf 10404369013426501148690) (lf 3178765) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 132503030833321) (lf 128655746220096) (lf 132503030833321) (lf 132503030833321)) (lf 12175328519692063703115) (lf 13208364209916567371846)) (node (node (lf 10625756950164884652056) (lf 3309881) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 136901614182553) (lf 132506252353741) (lf 13355938164705535475786)) (node (node (lf 1324114368627269666) (lf 3539297) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 139101174472877) (lf 1558297154224209946) (lf 62129856897071)))) (node (node (node (node (lf 1122313) (lf 1080995317645164718) (lf 1122313) (lf 1122313)) (node (lf 89464347790445215167578120) (lf 3195245) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 105565935583390) (lf 16980385997)) (node (node (lf 954862087519273109) (lf 25502392380) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 15906218149) (lf 136350717116456) (lf 15906218149) (lf 15906218149)) (lf 11953940565911115702338) (lf 6778806339)) (node (node (lf 4093911069) (lf 3277079) (lf 4093911069) (lf 4093911069)) (node (lf 33538930286643) (lf 138552827412566) (lf 33538930286643) (lf 33538930286643)) (lf 7315497029) (lf 9076870067985174806694)) (node (node (lf 3422871587) (lf 3211591) (lf 3422871587) (lf 3422871587)) (lf 103916399648939) (lf 186922681532436) (lf 62129722712141))) (node (node (node (lf 148439304618014) (lf 132507192074417) (lf 148439304618014) (lf 148439304618014)) (node (lf 128105521160357) (lf 3473779) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421857) (lf 53332690001951)) (node (node (lf 18143619751945) (lf 141304224751809) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819243183) (lf 1572928) (lf 12819243183) (lf 12819243183)) (lf 56630687948871) (lf 15772442787)) (node (node (lf 4228128799) (lf 3359011) (lf 4228128799) (lf 4228128799)) (node (lf 101716973625493) (lf 131956697071716) (lf 101716973625493) (lf 101716973625493)) (lf 6375989323) (lf 66527500738601)) (node (node (lf 55528894275619) (lf 3162451) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311931) (lf 135804250415255) (lf 110016824881924623227781164))) (node (node (node (lf 10403094675) (lf 679987) (lf 10403094675) (lf 10403094675)) (node (lf 10994736881380318609451) (lf 3441021) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933595545776) (lf 122610245099727)) (node (node (lf 6789122479188201341064) (lf 3227907) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62126769446953) (lf 125356808634426) (lf 62126769446953) (lf 62126769446953)) (lf 1477237857751449668) (lf 130307766132933)) (node (node (lf 14966579351) (lf 3260715) (lf 14966579351) (lf 14966579351)) (lf 66524816023577) (lf 1712209) (lf 1117024664621465828)) (node (node (lf 125906229469349) (lf 3440987) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187765) (lf 123709622493337) (lf 139104127590573))) (node (node (node (lf 10182836931263069331474) (lf 141303956300009) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3020251173) (lf 128653061865496) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 123710025179345)) (node (node (lf 102814874558611) (lf 3293453) (lf 102814874558611) (lf 102814874558611)) (node (lf 1080961229026328744) (lf 117661971955796) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 120410282221763) (lf 13208364209366475784230)) (node (node (lf 106113677910169) (lf 3522875) (lf 106113677910169) (lf 106113677910169)) (lf 1116994424494424216) (lf 5839167571) (lf 131407546245323)) (node (node (lf 127005338427555) (lf 3391845) (lf 127005338427555) (lf 127005338427555)) (lf 7084401006900703232156) (lf 14967070875) (lf 61030076833839)))) (node (node (node (node (lf 1376393) (lf 62129856946257) (lf 1376393) (lf 1376393)) (node (lf 97318121824421) (lf 3162479) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260921) (lf 1135030266031145164)) (node (node (lf 1252017190694215698) (lf 17249050813) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 3288719403) (lf 105565196386356) (lf 3288719403) (lf 3288719403)) (lf 125908377247941) (lf 6913024035)) (node (node (lf 10537361557) (lf 3490073) (lf 10537361557) (lf 10537361557)) (node (lf 33538930286613) (lf 128657491050586) (lf 33538930286613) (lf 33538930286613)) (lf 15906480331) (lf 7047274597)) (node (node (lf 11476967587) (lf 3424585) (lf 11476967587) (lf 11476967587)) (lf 105015911276699) (lf 14295802005) (lf 59930565189677))) (node (node (node (lf 13825851550) (lf 141303419347121) (lf 13825851550) (lf 13825851550)) (node (lf 8560118009301034123428) (lf 3375481) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744825) (lf 6376087639)) (node (node (lf 10330428900450345582600) (lf 141303956250849) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16040452267) (lf 1835104) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 55531981545509)) (node (node (lf 6375596059) (lf 3309861) (lf 6375596059) (lf 6375596059)) (node (lf 828761849185206420) (lf 131956831289446) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449862223) (lf 7584161833)) (node (node (lf 55528894341157) (lf 3424597) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860077) (lf 1108007568621101254) (lf 132507057873069))) (node (node (node (lf 12013756563) (lf 1859763) (lf 12013756563) (lf 12013756563)) (node (lf 129204227498147) (lf 3383707) (lf 129204227498147) (lf 129204227498147)) (lf 9445602263833815416992) (lf 1008928926708908190)) (node (node (lf 7969822190145161576584) (lf 3449251) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11216124835161333661736) (lf 136351925076026) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1663051) (lf 1062977070778040516)) (node (node (lf 35736342749209) (lf 3309873) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703129) (lf 62128917192783) (lf 1117024664621449384)) (node (node (lf 1026919682362613922) (lf 3318163) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 103916399665325) (lf 1008925627905638552) (lf 9298240007368015970476))) (node (node (node (lf 99516071190675) (lf 141303956185305) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315267629) (lf 98967321215016) (lf 7315267629) (lf 7315267629)) (lf 15235375299) (lf 141302345490593)) (node (node (lf 120407194820755) (lf 3244303) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (lf 129206509461699) (lf 131407277777063)) (node (node (lf 123705863938201) (lf 3211583) (lf 123705863938201) (lf 123705863938201)) (lf 34638710399003) (lf 6107619411) (lf 131407411962059)) (node (node (lf 126455515504802) (lf 3539301) (lf 126455515504802) (lf 126455515504802)) (lf 9298010295745849426076) (lf 15101288661) (lf 7449927727))))) (node (node (node (node (node (lf 548883) (lf 132507192058063) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 3506535) (lf 26940786647049) (lf 26940786647049)) (lf 4362592287) (lf 16980336853)) (node (node (lf 99516339658901) (lf 1153058410315186360) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234469) (lf 117659019165736) (lf 11611234469) (lf 11611234469)) (lf 46734412128323) (lf 15101206689)) (node (node (lf 981886983952629915) (lf 3178773) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12550840499) (lf 119861129461846) (lf 12550840499) (lf 12550840499)) (lf 1053962173398221003) (lf 131407143297191)) (node (node (lf 1008911880453079196) (lf 3440961) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 11584834534455804051482) (lf 102157552558725185994768402) (lf 1071986469458690218))) (node (node (node (lf 1417373) (lf 13577312605488242360368) (lf 1417373) (lf 1417373)) (node (lf 97318121824393) (lf 3441009) (lf 97318121824393) (lf 97318121824393)) (lf 11806208975238779568176) (lf 1135030265628426396)) (node (node (lf 118208171532435) (lf 901182) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243499) (lf 125356405981236) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 15772459235)) (node (node (lf 1319069) (lf 3277083) (lf 1319069) (lf 1319069)) (node (lf 11363464594523139899412) (lf 126458870415456) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480325) (lf 8121032807)) (node (node (lf 15235080355) (lf 3195211) (lf 15235080355) (lf 15235080355)) (lf 855787295844155546) (lf 1540282755446358038) (lf 62129722662957))) (node (node (node (lf 5570207763) (lf 9445818464107210014896) (lf 5570207763) (lf 5570207763)) (node (lf 1400875) (lf 3506553) (lf 1400875) (lf 1400875)) (lf 106115557171361) (lf 6376054815)) (node (node (lf 101715631349911) (lf 1157563659344150720) (lf 101715631349911) (lf 101715631349911)) (node (lf 1450033) (lf 2031736) (lf 1450033) (lf 1450033)) (lf 126458200178887) (lf 13134550210374361710628)) (node (node (lf 10805829783) (lf 3408169) (lf 10805829783) (lf 10805829783)) (node (lf 35737953542169) (lf 138554169589866) (lf 35737953542169) (lf 35737953542169)) (lf 13893198023) (lf 136905372803303)) (node (node (lf 99517145063587) (lf 3408215) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311917) (lf 123709622509781) (lf 139104127639725))) (node (node (node (lf 29139004465171) (lf 136356019618006) (lf 29139004465171) (lf 29139004465171)) (node (lf 129205167022243) (lf 105563317338136) (lf 129205167022243) (lf 129205167022243)) (lf 6644342851) (lf 193520556818512)) (node (node (lf 50031738707987) (lf 3178761) (lf 50031738707987) (lf 50031738707987)) (node (lf 132503030849705) (lf 123158187999296) (lf 132503030849705) (lf 132503030849705)) (lf 58829979607107) (lf 1892455)) (node (node (lf 53330676293661) (lf 3506485) (lf 53330676293661) (lf 53330676293661)) (lf 106115288604825) (lf 12396716473473078771788) (lf 59930565173323)) (node (node (lf 56628003282983) (lf 3473761) (lf 56628003282983) (lf 56628003282983)) (lf 106115557138605) (lf 52232909905995) (lf 7584211051)))) (node (node (node (node (lf 1597587) (lf 1080995317913796814) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 3441003) (lf 57727112224777) (lf 57727112224777)) (lf 106115691405487) (lf 15101239501)) (node (node (lf 810733705035423890) (lf 2072701) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12685025453) (lf 126455112319016) (lf 12685025453) (lf 12685025453)) (lf 6778626117) (lf 1859683)) (node (node (lf 1946378261) (lf 3162391) (lf 1946378261) (lf 1946378261)) (node (lf 12550824083) (lf 128657222615126) (lf 12550824083) (lf 12550824083)) (lf 7315497035) (lf 8781695141208057757862)) (node (node (lf 2885984291) (lf 3547567) (lf 2885984291) (lf 2885984291)) (lf 105016045559987) (lf 186922681647124) (lf 1941613))) (node (node (node (lf 385055) (lf 132507192107185) (lf 385055) (lf 385055)) (node (lf 101716705222821) (lf 3359091) (lf 101716705222821) (lf 101716705222821)) (lf 11806208974138999439392) (lf 6510338139)) (node (node (lf 117658348609682) (lf 7382745150) (lf 117658348609682) (lf 117658348609682)) (node (lf 7449600047) (lf 136351522422836) (lf 7449600047) (lf 7449600047)) (lf 6912860231) (lf 15504007363)) (node (node (lf 1302559) (lf 3211553) (lf 1302559) (lf 1302559)) (node (lf 99517816152213) (lf 138553498501216) (lf 99517816152213) (lf 99517816152213)) (lf 6376005711) (lf 7584161893)) (node (node (lf 1351717) (lf 3178833) (lf 1351717) (lf 1351717)) (lf 35738222026805) (lf 122610110881991) (lf 68726792429613))) (node (node (node (lf 5570256915) (lf 9445818463007429755056) (lf 5570256915) (lf 5570256915)) (node (lf 58827831861283) (lf 3375485) (lf 58827831861283) (lf 58827831861283)) (lf 141300197695665) (lf 123710025195679)) (node (node (lf 119307817394325) (lf 3187075) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737416605737) (lf 117660227125306) (lf 35737416605737) (lf 35737416605737)) (lf 5436399625) (lf 128108474425509)) (node (node (lf 12819095707) (lf 3522857) (lf 12819095707) (lf 12819095707)) (lf 66524279119897) (lf 16040714439) (lf 132506789388457)) (node (node (lf 125906229436579) (lf 3539287) (lf 125906229436579) (lf 125906229436579)) (lf 95507501207548606221221916) (lf 123709622509721) (lf 139104396091597))) (node (node (node (lf 46731190542357) (lf 25233924152) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944579064422562) (lf 123155503644696) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644392003) (lf 15101321425)) (node (node (lf 87421711769747) (lf 3195149) (lf 87421711769747) (lf 87421711769747)) (node (lf 132504104607917) (lf 131954281152576) (lf 132504104607917) (lf 132504104607917)) (lf 113813212455107) (lf 13208364209916567371814)) (node (node (lf 10625756967207516225564) (lf 3359035) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 864792845361676440) (lf 123159329751244) (lf 13355938164705535475754)) (node (node (lf 96218610196643) (lf 3195235) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472861) (lf 1558295504352788506) (lf 7584211023)))) (node (node (node (node (lf 2751668233) (lf 1076488969238724782) (lf 2751668233) (lf 2751668233)) (node (lf 89464347826474012186542088) (lf 3244397) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105565935485086) (lf 16980385949)) (node (node (lf 1237015) (lf 208915598770236) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 138549740404776) (lf 15906349229) (lf 15906349229)) (lf 117111747289283) (lf 6778806307)) (node (node (lf 4093878293) (lf 3408153) (lf 4093878293) (lf 4093878293)) (node (lf 33538661834773) (lf 123159932829786) (lf 33538661834773) (lf 33538661834773)) (lf 14027432139) (lf 1908841)) (node (node (lf 6644129827) (lf 3227975) (lf 6644129827) (lf 6644129827)) (lf 103916399648923) (lf 14564368581) (lf 62129722712109))) (node (node (node (lf 1433759) (lf 141303419347177) (lf 1433759) (lf 1433759)) (node (lf 128104447385737) (lf 3506547) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744829) (lf 6510338127)) (node (node (lf 10330428900450345598996) (lf 141304224686305) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040468655) (lf 1736788) (lf 16040468655) (lf 16040468655)) (lf 12027736550504854511682) (lf 8634112179769926238370)) (node (node (lf 6375612447) (lf 3178789) (lf 6375612447) (lf 6375612447)) (node (lf 103915996881045) (lf 136354743648356) (lf 103915996881045) (lf 103915996881045)) (lf 7449731147) (lf 7047258153)) (node (node (lf 29140078370853) (lf 3277139) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504365) (lf 122609976533143) (lf 132507057873125))) (node (node (node (lf 12013707411) (lf 203416228479026) (lf 12013707411) (lf 12013707411)) (node (lf 102816082665643) (lf 3473789) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545760) (lf 122610245099679)) (node (node (lf 7969714099905612644488) (lf 3260675) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11215908654132681343016) (lf 126456320278586) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1477237857080344584) (lf 130307766132901)) (node (node (lf 14966841503) (lf 3309867) (lf 14966841503) (lf 14966841503)) (lf 66524279021593) (lf 53331750412365) (lf 1080992019110461608)) (node (node (lf 125906229502117) (lf 3490139) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187757) (lf 136903762026649) (lf 9298240007368016167116))) (node (node (node (lf 10182981046451145187346) (lf 141303956299961) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315234859) (lf 131951596797976) (lf 7315234859) (lf 7315234859)) (lf 15235326147) (lf 123710025179297)) (node (node (lf 120407060603027) (lf 3326221) (lf 120407060603027) (lf 120407060603027)) (node (lf 1080969475564880044) (lf 119860995244116) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 129206375243971) (lf 128108608643271)) (node (node (lf 123705863954585) (lf 3178813) (lf 123705863954585) (lf 123705863954585)) (lf 1116998273120665752) (lf 6107603027) (lf 131407546245291)) (node (node (lf 95668787273890) (lf 3424613) (lf 95668787273890) (lf 95668787273890)) (lf 9298023808194401697964) (lf 14698504347) (lf 7449960527)))) (node (node (node (node (lf 368669) (lf 62129856913489) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 3285391) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260897) (lf 1008926177527169180)) (node (node (lf 1252047977422446610) (lf 16980484285) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 3288719399) (lf 116560312827956) (lf 3288719399) (lf 3288719399)) (lf 116561924366530) (lf 7181459523)) (node (node (lf 12684861595) (lf 3522841) (lf 12684861595) (lf 12684861595)) (node (lf 33538661720085) (lf 131956025983066) (lf 33538661720085) (lf 33538661720085)) (lf 14027432133) (lf 57731273498665)) (node (node (lf 12013838499) (lf 3457353) (lf 12013838499) (lf 12013838499)) (lf 105015911211163) (lf 118761551593620) (lf 68726792478797))) (node (node (node (lf 1204243) (lf 141303419314385) (lf 1204243) (lf 1204243)) (node (lf 8560081976655523119240) (lf 3408249) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691323553) (lf 52232909938719)) (node (node (lf 88520954929301) (lf 141303956250817) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819226791) (lf 1867876) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 59930430971973)) (node (node (lf 4228112407) (lf 3211559) (lf 4228112407) (lf 4228112407)) (node (lf 846776247694688404) (lf 136354877866086) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027448523) (lf 8121032745)) (node (node (lf 10773132750418941878306) (lf 3473749) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723570860061) (lf 999917878962077846) (lf 139104127639781))) (node (node (node (lf 801725406134829203) (lf 16510632114) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 129205167038635) (lf 92369177608216) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 1008928926440472734)) (node (node (lf 7969822190145161560200) (lf 3482023) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97318524526761) (lf 138550948364346) (lf 97318524526761) (lf 97318524526761)) (lf 50032947060803) (lf 1062977070778040484)) (node (node (lf 53328528793625) (lf 3375413) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184565) (lf 6510223437) (lf 1925227)) (node (node (lf 1026919682631049378) (lf 3342687) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 103916399665309) (lf 1117012018962530456) (lf 9298226494919463764140))) (node (node (node (lf 117108257235091) (lf 141303956185273) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094009381) (lf 1376296) (lf 4094009381) (lf 4094009381)) (lf 1017924579749298371) (lf 15101272273)) (node (node (lf 120409073901723) (lf 3260687) (lf 120409073901723) (lf 120409073901723)) (node (lf 3557187619) (lf 128657088397396) (lf 3557187619) (lf 3557187619)) (lf 129207314800843) (lf 135805324288167)) (node (node (lf 123708011454621) (lf 3277119) (lf 123708011454621) (lf 123708011454621)) (lf 34638576115755) (lf 5839151171) (lf 131407411962027)) (node (node (lf 1384489) (lf 3359079) (lf 1384489) (lf 1384489)) (lf 9298023808193998979228) (lf 15101288653) (lf 110620845065368920025317422))))) (node (node (node (node (node (lf 548899) (lf 132507192058031) (lf 548899) (lf 548899)) (node (lf 57727649128485) (lf 3539303) (lf 57727649128485) (lf 57727649128485)) (lf 4228341807) (lf 14698586269)) (node (node (lf 117108525703317) (lf 1153058410315055288) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992683) (lf 119858042454056) (lf 12684992683) (lf 12684992683)) (lf 55530505150531) (lf 17248821409)) (node (node (lf 981886983818403986) (lf 3195157) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12148170915) (lf 123159664394326) (lf 12148170915) (lf 12148170915)) (lf 1679437) (lf 135805189808295)) (node (node (lf 1008911880453062808) (lf 3473729) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 11584834534455803985946) (lf 1744981) (lf 1071986469458493610))) (node (node (node (lf 1679517) (lf 13577312604388730732592) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 3457393) (lf 128104984289447) (lf 128104984289447)) (lf 11806208975238779568160) (lf 1826911)) (node (node (lf 86871620378770) (lf 770110) (lf 86871620378770) (lf 86871620378770)) (node (lf 7449468971) (lf 126455917625396) (lf 7449468971) (lf 7449468971)) (lf 5839052867) (lf 15369789635)) (node (node (lf 12684861589) (lf 3440925) (lf 12684861589) (lf 12684861589)) (node (lf 11363464596172608667668) (lf 128657893703776) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1941709) (lf 66527500754985)) (node (node (lf 12013887651) (lf 3260747) (lf 12013887651) (lf 12013887651)) (lf 846779546229620890) (lf 1540278906820018198) (lf 68727060930637))) (node (node (node (lf 1812127763) (lf 8892402629997261095088) (lf 1812127763) (lf 1812127763)) (node (lf 32438613270563) (lf 3539321) (lf 32438613270563) (lf 32438613270563)) (lf 106115557105825) (lf 105784551419033653416149022)) (node (node (lf 119307280507017) (lf 1157563658807279808) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737416622121) (lf 2064508) (lf 35737416622121) (lf 35737416622121)) (lf 5436399685) (lf 13134568224772871192612)) (node (node (lf 12819112095) (lf 3424553) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023605) (lf 136355548954736) (lf 66524816023605) (lf 66524816023605)) (lf 14966972619) (lf 132506789404841)) (node (node (lf 125905424130211) (lf 3424599) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311901) (lf 136903762043093) (lf 139104396091621))) (node (node (node (lf 46731190509587) (lf 2039929) (lf 46731190509587) (lf 46731190509587)) (node (lf 837765199746654370) (lf 116558433779736) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 193520556818464)) (node (node (lf 10404224882845128286226) (lf 3211529) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607919) (lf 125357211287616) (lf 132504104607919) (lf 132504104607919)) (lf 12175256455500821782594) (lf 61029942616163)) (node (node (lf 53330676293657) (lf 3522869) (lf 53330676293657) (lf 53330676293657)) (lf 136902151184553) (lf 132505178595533) (lf 61030076801099)) (node (node (lf 56628003266595) (lf 3490145) (lf 56628003266595) (lf 56628003266595)) (lf 106115557138589) (lf 1558297154224275530) (lf 62129856929871)))) (node (node (node (node (lf 1597603) (lf 1080995317913796782) (lf 1597603) (lf 1597603)) (node (lf 57728186064937) (lf 3457387) (lf 57728186064937) (lf 57728186064937)) (lf 106115691405471) (lf 16980386005)) (node (node (lf 954848893111279762) (lf 25502392428) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906250925) (lf 128654135607336) (lf 15906250925) (lf 15906250925)) (lf 6778691653) (lf 6913040483)) (node (node (lf 4093878299) (lf 3211543) (lf 4093878299) (lf 4093878299)) (node (lf 837768498751226002) (lf 131955757547606) (lf 837768498751226002) (lf 837768498751226002)) (lf 5436448837) (lf 9076843046387410583718)) (node (node (lf 6644080675) (lf 3391811) (lf 6644080675) (lf 6644080675)) (lf 105016045559979) (lf 1531270608053633044) (lf 62129722712165))) (node (node (node (lf 647199) (lf 141303419363561) (lf 647199) (lf 647199)) (node (lf 97318121808009) (lf 3391859) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421881) (lf 53332690034719)) (node (node (lf 1253401) (lf 141304224751857) (lf 1253401) (lf 1253401)) (node (lf 11879702699) (lf 138550545711156) (lf 11879702699) (lf 11879702699)) (lf 6912925767) (lf 15504007331)) (node (node (lf 2214846491) (lf 3277089) (lf 2214846491) (lf 2214846491)) (node (lf 103916265447589) (lf 126459138850916) (lf 103916265447589) (lf 103916265447589)) (lf 7449747535) (lf 62129454227497)) (node (node (lf 29139809902627) (lf 3211601) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026797) (lf 122610110881943) (lf 110016382146554406048989228))) (node (node (node (lf 82814444134824463330082835) (lf 811091) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 10994520702001000833058) (lf 3391869) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197695649) (lf 123710025162959)) (node (node (lf 119307280490633) (lf 3195139) (lf 119307280490633) (lf 119307280490633)) (node (lf 62125695672361) (lf 119859250413626) (lf 62125695672361) (lf 62125695672361)) (lf 5436383241) (lf 130307497681093)) (node (node (lf 14966579355) (lf 3162411) (lf 14966579355) (lf 14966579355)) (lf 35737953443865) (lf 16040845519) (lf 136904835899561)) (node (node (lf 99517413531813) (lf 3359067) (lf 99517413531813) (lf 99517413531813)) (lf 95509714830349899919622172) (lf 136903762043033) (lf 139104396091565))) (node (node (node (lf 46732801155093) (lf 206716307046456) (lf 46732801155093) (lf 46732801155093)) (node (lf 1417261) (lf 125354526933016) (lf 1417261) (lf 1417261)) (lf 97322144410151951708749891) (lf 17248821471)) (node (node (lf 102815008792731) (lf 3244301) (lf 102815008792731) (lf 102815008792731)) (node (lf 132504104607913) (lf 136352327729216) (lf 132504104607913) (lf 132504104607913)) (lf 120410416455883) (lf 13208337187768711561254)) (node (node (lf 106113677910173) (lf 3391803) (lf 106113677910173) (lf 106113677910173)) (lf 1116998273120764072) (lf 131955422773452) (lf 13355929156955920744490)) (node (node (lf 127004935774371) (lf 3228003) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971885) (lf 12765570287405265141786) (lf 7584210991)))) (node (node (node (node (lf 145138219417609) (lf 1974385) (lf 145138219417609) (lf 145138219417609)) (node (lf 89464347826477860678582280) (lf 3309933) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015844126878) (lf 16980287693)) (node (node (lf 47830433718291) (lf 17249050861) (lf 47830433718291) (lf 47830433718291)) (node (lf 8707709976289488486564) (lf 1474612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840311491) (lf 7181492323)) (node (node (lf 10478020867438799962132) (lf 3424537) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 29140480991253) (lf 125358956118106) (lf 29140480991253) (lf 29140480991253)) (lf 13758980293) (lf 62129454243941)) (node (node (lf 87650737709102135901454371) (lf 3375433) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399583387) (lf 14564368533) (lf 68726792478821))) (node (node (node (lf 1695903) (lf 132507057856721) (lf 1695903) (lf 1695903)) (node (lf 128105521225897) (lf 3539315) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389105) (lf 6510338079)) (node (node (lf 10330428896601853558792) (lf 141304224686273) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11745452199) (lf 1753174) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 1876069)) (node (node (lf 2080595991) (lf 3195173) (lf 2080595991) (lf 2080595991)) (node (lf 846777897163571364) (lf 138553766936676) (lf 846777897163571364) (lf 846777897163571364)) (lf 6375989319) (lf 8121098345)) (node (node (lf 55528357437477) (lf 3375445) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504349) (lf 135804653068439) (lf 139104396091627))) (node (node (node (lf 10403111059) (lf 2023651) (lf 10403111059) (lf 10403111059)) (node (lf 129204361732267) (lf 3506557) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595480224) (lf 1008928926708973774)) (node (node (lf 7969822190145161576596) (lf 3350935) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11216124826914795126824) (lf 128655343566906) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1477237857751449608) (lf 128108474179749)) (node (node (lf 8191210140627843104918) (lf 3178801) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11511056563710483300376) (lf 6510223439) (lf 1117020816129425576)) (node (node (lf 810742502202319010) (lf 3211615) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115557187741) (lf 136904298930329) (lf 9298240007368016167084))) (node (node (node (lf 10182981059645553156114) (lf 136905775456473) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3288703013) (lf 136349643374616) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 141302345490641)) (node (node (lf 120409073885339) (lf 3162383) (lf 120409073885339) (lf 120409073885339)) (node (lf 1080969475564880040) (lf 123159530176596) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 129207314784459) (lf 135805726957799)) (node (node (lf 123708011454623) (lf 3277117) (lf 123708011454623) (lf 123708011454623)) (lf 1531963) (lf 5704933443) (lf 130307900334251)) (node (node (lf 126455112851618) (lf 3457381) (lf 126455112851618) (lf 126455112851618)) (lf 9298023808194401697948) (lf 122610245001371) (lf 7449960495)))) (node (node (node (node (lf 630813) (lf 13577312605488510992464) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 3309935) (lf 92919941079177) (lf 92919941079177)) (lf 35738356228129) (lf 1135030266031145116)) (node (node (lf 87421443301523) (lf 140754468831420) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228259887) (lf 117659824472116) (lf 4228259887) (lf 4228259887)) (lf 125358017388738) (lf 7181459491)) (node (node (lf 1286299) (lf 3162395) (lf 1286299) (lf 1286299)) (node (lf 11363464596172608782372) (lf 136354072559706) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1712333) (lf 66528037642343)) (node (node (lf 15235063971) (lf 3490121) (lf 15235063971) (lf 15235063971)) (lf 102816351084699) (lf 1761367) (lf 68726792478765))) (node (node (node (lf 1543675923) (lf 141303419314353) (lf 1543675923) (lf 1543675923)) (node (lf 8560118005452542083208) (lf 3424633) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744817) (lf 6376087631)) (node (node (lf 101715094462613) (lf 141303956119745) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040452263) (lf 1884262) (lf 16040452263) (lf 16040452263)) (lf 117661570228418) (lf 59930162274341)) (node (node (lf 6375596055) (lf 3227943) (lf 6375596055) (lf 6375596055)) (node (lf 846777897163456660) (lf 138553901154406) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448519) (lf 132506789404901)) (node (node (lf 10773348923201055662114) (lf 3490133) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738221977645) (lf 1108007568621101206) (lf 130307900350669))) (node (node (node (lf 1220629) (lf 16712130791) (lf 1220629) (lf 1220629)) (node (lf 102816082649251) (lf 98966247473176) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 1004422578034032798)) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 106114751783085) (lf 116561118134336) (lf 106114751783085) (lf 106114751783085)) (lf 58829040083011) (lf 1044961022799544484)) (node (node (lf 53330676293663) (lf 3391797) (lf 53330676293663) (lf 53330676293663)) (lf 101716973658265) (lf 7583965261) (lf 61030211084387)) (node (node (lf 1026919682631073957) (lf 3375457) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139100906021045) (lf 1117015867454570648) (lf 9298240007367613317292))) (node (node (node (lf 99516339626131) (lf 141303956054201) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234853) (lf 102265856147496) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 17248821465)) (node (node (lf 120409073868947) (lf 3293455) (lf 120409073868947) (lf 120409073868947)) (node (lf 3557187603) (lf 131955623329876) (lf 3557187603) (lf 3557187603)) (lf 129207314768067) (lf 128108608413863)) (node (node (lf 123708011454617) (lf 3309887) (lf 123708011454617) (lf 123708011454617)) (lf 34638576115739) (lf 5839151123) (lf 131407411765419)) (node (node (lf 26940786663461) (lf 3408231) (lf 26940786663461) (lf 26940786663461)) (lf 1564735) (lf 16980386011) (lf 132507192090855))))) (node (node (node (node (node (lf 141841429446674) (lf 131407411994831) (lf 141841429446674) (lf 141841429446674)) (node (lf 31338833158153) (lf 3359083) (lf 31338833158153) (lf 31338833158153)) (lf 4228341791) (lf 16980336845)) (node (node (lf 117110136316053) (lf 1121531562716496056) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218155) (lf 123156577386536) (lf 15906218155) (lf 15906218155)) (lf 55531042021443) (lf 123709622460577)) (node (node (lf 1286173) (lf 3227925) (lf 1286173) (lf 1286173)) (node (lf 12148170899) (lf 125358687682646) (lf 12148170899) (lf 12148170899)) (lf 5436448843) (lf 9076870068535266394310)) (node (node (lf 1335331) (lf 3506497) (lf 1335331) (lf 1335331)) (lf 11584825526706189451290) (lf 46734814781461) (lf 1062978719843958954))) (node (node (node (lf 1679533) (lf 132507192107241) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 3482023) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238779502624) (lf 53332690034775)) (node (node (lf 117657945956498) (lf 7382745150) (lf 117657945956498) (lf 117657945956498)) (node (lf 4228243495) (lf 128654940913716) (lf 4228243495) (lf 4228243495)) (lf 6912794691) (lf 15369789603)) (node (node (lf 1286293) (lf 3490077) (lf 1286293) (lf 1286293)) (node (lf 101716973740197) (lf 131956428636256) (lf 101716973740197) (lf 101716973740197)) (lf 1695823) (lf 7047274537)) (node (node (lf 15235113123) (lf 3293515) (lf 15235113123) (lf 15235113123)) (lf 855786745484361882) (lf 1540282755446259734) (lf 68727060930605))) (node (node (node (lf 5570224147) (lf 9445818464107209818288) (lf 5570224147) (lf 5570224147)) (node (lf 58827831877675) (lf 3187075) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728433) (lf 123710025195735)) (node (node (lf 119309428007063) (lf 1157561459784024256) (lf 119309428007063) (lf 119309428007063)) (node (lf 62125695688745) (lf 105565599039546) (lf 62125695688745) (lf 62125695688745)) (lf 7047012421) (lf 13134568226422339960868)) (node (node (lf 14966595743) (lf 3457321) (lf 14966595743) (lf 14966595743)) (node (lf 31339638497305) (lf 138554572243056) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 136904835915945)) (node (node (lf 99517413499043) (lf 3473751) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810925) (lf 119311441764505) (lf 132507057823949))) (node (node (node (lf 46732801122323) (lf 25233924200) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053937981860438178) (lf 117657945423896) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570617411) (lf 1585320401457250336)) (node (node (lf 10404368998033204142098) (lf 3227913) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106114751766697) (lf 126456722931776) (lf 106114751766697) (lf 106114751766697)) (lf 12175328513094859710530) (lf 61029808365639)) (node (node (lf 10625612834976808796184) (lf 3178809) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 136902151184537) (lf 132506252353743) (lf 61030076801067)) (node (node (lf 1324083581899038754) (lf 3514795) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 139101174472885) (lf 1558297154224275482) (lf 7584211047)))) (node (node (node (node (lf 13020446866) (lf 1080995317913600174) (lf 13020446866) (lf 13020446866)) (node (lf 89464347826477860678582308) (lf 3178861) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105565935583406) (lf 15101239453)) (node (node (lf 954862087519248530) (lf 208915598770236) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12684992677) (lf 131952670539816) (lf 12684992677) (lf 12684992677)) (lf 55531042086981) (lf 7181475939)) (node (node (lf 2214830101) (lf 3227927) (lf 2214830101) (lf 2214830101)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (lf 7315529805) (lf 9076870068535266164902)) (node (node (lf 2886000675) (lf 3342661) (lf 2886000675) (lf 2886000675)) (lf 105016045559963) (lf 1531270608053633044) (lf 68727060930667))) (node (node (node (lf 647215) (lf 132507192074449) (lf 647215) (lf 647215)) (node (lf 128104984289445) (lf 3424627) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421873) (lf 6510338135)) (node (node (lf 18143619768341) (lf 141304224751841) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702695) (lf 1523770) (lf 11879702695) (lf 11879702695)) (lf 56630687883331) (lf 15772442819)) (node (node (lf 2214846487) (lf 3293473) (lf 2214846487) (lf 2214846487)) (node (lf 103916265447573) (lf 128658162139236) (lf 103916265447573) (lf 103916265447573)) (lf 5302214727) (lf 8121032805)) (node (node (lf 55528088969251) (lf 3342673) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026781) (lf 135804250415303) (lf 110016824881924623630434348))) (node (node (node (lf 10134659219) (lf 811059) (lf 10134659219) (lf 10134659219)) (node (lf 10994736874783114616866) (lf 3416479) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 123710025162911)) (node (node (lf 119309428007061) (lf 3219847) (lf 119309428007061) (lf 119309428007061)) (node (lf 62126769446957) (lf 123157785346106) (lf 62126769446957) (lf 62126769446957)) (lf 7047094281) (lf 125909316706469)) (node (node (lf 12819095703) (lf 3195179) (lf 12819095703) (lf 12819095703)) (lf 66524816023593) (lf 8781650092566125297862) (lf 136905372803241)) (node (node (lf 125905692598437) (lf 3391835) (lf 125905692598437) (lf 125905692598437)) (lf 95509714816837451367415836) (lf 136904298930389) (lf 139104127590605))) (node (node (node (lf 46732801187861) (lf 206716307046456) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703019) (lf 126454038577176) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 15101321377)) (node (node (lf 120407194837147) (lf 3260685) (lf 120407194837147) (lf 120407194837147)) (node (lf 864788446912544936) (lf 138551351017536) (lf 864788446912544936) (lf 864788446912544936)) (lf 129206509478091) (lf 13208364209916567142438)) (node (node (lf 123705863954589) (lf 3440955) (lf 123705863954589) (lf 123705863954589)) (lf 1116998273120764056) (lf 131956429430988) (lf 13355938164155175485482)) (node (node (lf 127005338443943) (lf 3375461) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971869) (lf 14967070923) (lf 7449960551)))) (node (node (node (node (lf 1245321) (lf 62129856946281) (lf 1245321) (lf 1245321)) (node (lf 89464347826477860678565896) (lf 3342701) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1581121) (lf 16980287645)) (node (node (lf 47830836387863) (lf 141304224653501) (lf 47830836387863) (lf 47830836387863)) (node (lf 1433647) (lf 102266661453876) (lf 1433647) (lf 1433647)) (lf 125908377182403) (lf 6913024067)) (node (node (lf 10805813403) (lf 3473689) (lf 10805813403) (lf 10805813403)) (node (lf 33538930286629) (lf 126458467762266) (lf 33538930286629) (lf 33538930286629)) (lf 1679563) (lf 66527500755045)) (node (node (lf 11208532131) (lf 3408201) (lf 11208532131) (lf 11208532131)) (lf 105015911276715) (lf 119311307415701) (lf 59930565189709))) (node (node (node (lf 1695919) (lf 132507057856689) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 3252619) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389089) (lf 52232909938767)) (node (node (lf 10330428900450345598984) (lf 141304224555201) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819226795) (lf 1785946) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 57731139264549)) (node (node (lf 4228112411) (lf 3227941) (lf 4228112411) (lf 4228112411)) (node (lf 846777897163571348) (lf 128658296356966) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449731143) (lf 66528037642281)) (node (node (lf 55528894308389) (lf 3391829) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860085) (lf 135804116066455) (lf 132507057873101))) (node (node (node (lf 12013723795) (lf 2023603) (lf 12013723795) (lf 12013723795)) (node (lf 102815948431523) (lf 3539325) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 1008928926708973726)) (node (node (lf 7969822186296669536392) (lf 3416479) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11216124835161333678124) (lf 131953878499386) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1477237857751433224) (lf 130307497435301)) (node (node (lf 1318945) (lf 3211569) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 7583965263) (lf 1117024664621465768)) (node (node (lf 1026915284316102818) (lf 3277151) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139101174472891) (lf 1117015867454570708) (lf 8855504637150434525356))) (node (node (node (lf 86321931657363) (lf 136905775456441) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094042157) (lf 138548666662936) (lf 4094042157) (lf 4094042157)) (lf 15235342531) (lf 123710025113761)) (node (node (lf 102815008776339) (lf 3211535) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466419) (lf 125358553464916) (lf 1466419) (lf 1466419)) (lf 120410416439491) (lf 131407277777095)) (node (node (lf 106113677893785) (lf 3162431) (lf 106113677893785) (lf 106113677893785)) (lf 34638710399019) (lf 5704933395) (lf 130307900137643)) (node (node (lf 126455515512999) (lf 3506533) (lf 126455515512999) (lf 126455515512999)) (lf 9298023808194401632412) (lf 122060489179290) (lf 7449927759)))) (node (node (node (node (lf 630829) (lf 13577312605488510992432) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 3375473) (lf 128104447402149) (lf 128104447402149)) (lf 35738356162593) (lf 1135030266031079580)) (node (node (lf 118207768879251) (lf 7449862207) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449485359) (lf 119858847760436) (lf 7449485359) (lf 7449485359)) (lf 1026937276964839618) (lf 106993846205060452603936802)) (node (node (lf 10805813397) (lf 3195163) (lf 10805813397) (lf 10805813397)) (node (lf 11363464596172608782356) (lf 138553095848026) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906513101) (lf 7584161895)) (node (node (lf 11476983971) (lf 3539273) (lf 11476983971) (lf 11476983971)) (lf 855787295844221098) (lf 52232641372183) (lf 68727060930661))) (node (node (node (lf 1812111379) (lf 132506789224625) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034123400) (lf 3449251) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744801) (lf 6376087583)) (node (node (lf 119307280507029) (lf 141303419248833) (lf 119307280507029) (lf 119307280507029)) (node (lf 16040583343) (lf 1917034) (lf 16040583343) (lf 16040583343)) (lf 126457663250626) (lf 13134568226422340206660)) (node (node (lf 6375858207) (lf 3309863) (lf 6375858207) (lf 6375858207)) (node (lf 1515577) (lf 131957099724906) (lf 1515577) (lf 1515577)) (lf 14966989007) (lf 136904835916005)) (node (node (lf 10773348927599370608674) (lf 3539285) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 35738221977629) (lf 1108004270018969750) (lf 130307900350637))) (node (node (node (lf 29138736029715) (lf 16712130775) (lf 29138736029715) (lf 29138736029715)) (node (lf 129204361715875) (lf 1245208) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 1843297)) (node (node (lf 50031738724379) (lf 3547567) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030849709) (lf 117660629778496) (lf 132503030849709) (lf 132503030849709)) (lf 58829979623499) (lf 1062975421309026468)) (node (node (lf 35736342732825) (lf 3424565) (lf 35736342732825) (lf 35736342732825)) (lf 136901614280873) (lf 62128917192781) (lf 61030211084363)) (node (node (lf 1368103) (lf 3408225) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 1117015867454554264) (lf 1957999))) (node (node (node (lf 117108525670547) (lf 136904835801273) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315365933) (lf 105564391079976) (lf 7315365933) (lf 7315365933)) (lf 5704818755) (lf 15101272225)) (node (node (lf 837756402579759250) (lf 3326223) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959840803) (lf 136353669906516) (lf 3959840803) (lf 3959840803)) (lf 981897982156300482) (lf 131407143526567)) (node (node (lf 864779649745649816) (lf 3350935) (lf 864779649745649816) (lf 864779649745649816)) (lf 34638576050203) (lf 6107586627) (lf 129207851638955)) (node (node (lf 31339370061863) (lf 3424615) (lf 31339370061863) (lf 31339370061863)) (lf 4362592315) (lf 15101288605) (lf 132507192090831))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd2c4354d478e5601b4465cc0f0d7d232646588c89a8b0ff41d484549a8712b42d04d4196da26e269ecd3d148534fe52a8d3d9826162a69dca5111b3236451e886a9a73223446bc8d7149934de1e088909a6b01b418f4d33891a34c635f8d2f96da27ca50ec48d0d7e27d42c449a180621fec47e89d91439127e52389a087eb11c428a849e87e70fd401183f29a5b22d46958615183134ae44e8d298c2e31c264ec5691939349e02b80a498330fac60c4d258a3e146c36c4d23900a07c43844d218c22313444e86131831347e28b84fe99cb12ec6724d1d8a4a00a430987da9a37148424d4d198e0e345e386880503e5345659085c9160d341e68387390e562a22689c8051091341e6838b309a233424687c7d1172d343635086dc9a1734243e68b969a1322741f48b969a0f1ccc5474d058e321ccc5454d038bee170402a860901fd34060a1814f08a92e5e3048b9699ff12d423d4cfd8a8e14ec4244a0791c2281c51587690bc6214a67dc3e7066d33e62e385be99ef189467a4bbb900a2eea67ac7df114133ce0918c7099e30bb42284cef974e219a676c2e70481235e46b8ceb9476219a674cc6b10cd339e513899a99cb200c3834ce38f161b62670c7451089337e33c80d8937b301451d48dd937a21a446e8a4299bb0a3c0144cdb86c2221266cc3611105335e6028590938323844e085a099ab0ffc6314cd3947e2712668cb9b0b41333e52c89c0999b15844dc8c830cc5332e168821699932f544f74cc78062102447d8a1b12f533160e8874b0db5330e34a871d198312b43744cbf8d46216a65ec1d10e961a8c3d986da9977242c523892898f314ac63c4c2986ae30a265cc30307a20cd265bc35705da113a47fc9db11ab00c446a88fe996b15843334cb38c5e3222658c9fb14b22652657c8590f0532b607e85f6990b32142c849b7936e293c4ef4cab88de12fa654c0fd074d329e3e380289297237c4a54ca58fee22824a2ca3f1289328e64d88909943303c5e84c9f8c6622a264ec7c7109531c63e58c7099372dac4af4c9996d626e264bc7e7192b1a343744c938d1a1bb2648c68d0fce1c54375494393e2250a647c7f9114532362a58848991718ac644c7e71141321e15d8038990b26e43348c8391b22782640c9bd1122237452a4c7f8e86220263ec95d130131ee319866718f314b44504c7786b622124aeca4f12b931d632385bc98e7265c4f8ca4f13e131c63e6802898df290c48cc9e7123131b642f8bc68de31fbc3784c6b91b228f248eca47123931a60a9841298cf229429c88a298cb00c407388f7123f292448f4c638c5e2292630c3fd1149317e3f588a098bb0bb422b4c5b87ba0e8262cc6391149315e3f688a298ab12640144c538ae216324a3c3b11121236e46d894698a3214c4ad8a591455313e32884fb0bed31363e8802898971d1c624c3651105311e3fb8c458c662282621c625114131064488c3f947630f65278a4c9877235c52688909873217c2e48c37917a220261ac5c5110d30ce2e2888498630d6c4414817902e2232617c62b11492f7e5ef8212985b194c2e04c2b8c4a2292614c2ed08b1309e3ef8708984b307418e4c2387560e02610c4fd0bed259646f8964983f17245ed4c1b983626da60ec95d1837235c51d886a98330fa40144c1790da28ec527895d064130562c68c1391ba26f2608c8b11109303e2c689f593ea289c4dd4c0d8b1a302e1908c09937a279c4b14c07932e301652789b698070d7c4434c01974225825ffc69517fb1fbc3744bfb8fce228a5fcc86f17ef1ba45facbd514712fce51e8a3f14452fc642c833497df12ac3744bed947221aa49eca37127925ae470896a97d7168429b88a097bf2f7c4a34949933a25225f4c73f1101267646e899c97cf1eec44e4be58fbe228a5f1c35b1176220a4c9ca3713252f8634a88528c6f15e431b84b10b412f7e46d8a4110d92f764368ba5974a25725edc8b911012f664918951943625425ebc2f9076e0c725eaca5913f52f4e290802897a312343614bcf8d1a1b025e6c33b17970f941f18028979315cc4294bc78b8a16f25e2c6dd0db6148c3e4802897871b7436d852309352ebe2a58bae9783098c3c44bbf8d1e1e343b54bbd83da1d1c3864bbb900600e25dcc7fd0f112ede42e885a976b1a3c3ca876897671a3c3ca8b750ed2292c5d8ca59140d2ebe15f8038975b1a3c3b74bab8a320a1c0144ba984a60e8a5d3c9f1174b293c51d4a01944e28025b8cb71000d2e8e02e858a9743236c4fa4b9b973627025cfc6a910b52e764668006973723844da4b998dbe1b643a681d4972f181c0144b9586122e4e185800e97231e0c3c48293171f14640144b8d91ee2e2e0108b89919e23aa5c3c7e10dd523264648006970b1abc27e878697071abc358800e970301bc5bfc0070042232452388e896fb1ca43604b7b8f861f040144b7986060f441d04b778f3e2dd61e0888e96e713dc23d4b718062233452488f696df23dc0184b6d911a2dae46c8a5096d328ac52c8a3896cf11cc238878096cb07b43864b638e3a21a25b0c72910d12d7e24b859a96bb021c2cd4b5b8e3a219a5abcb57169d2d661a28ab096af2d440e88b5595622d4e1a78a7a96a30cfc19a8b4f95620d1454a4b4d969a2ccc59d871516892d365a68b2d0e3a2cc25a6c7170e522ce25a5c1190051) (ReplayFast.packedGroup 6 0xc447b8a4911d622343ce879b00413c9e12982c09e4b1ef43c085150db13c8e0a683a09e4315e45784cf399e6227278fc7b70f7200a278ecb7b11393c6e12d839e91eb23d40184f1989de1e0278bc28704cd3c5629086de9bc712b46f1449189aa135c22e84909e270f244484f118c6a2292787c06907920c7a786c199073d23c601089d911e13c2e31c85790b413c2642686be9e0f33a45114f058f1e223a781c6871095147e421851f10913c061618240944b289451389e29dff051c22b4efd912230f44e14efb894616e277cc45108a60a342928ef7824600a277ac85f0b9a2212779c17b08a93bc63468af6919b23340034eef85a62e260108b8912ad32be657839e9ddb0f5c44e49c5947e27142d14eeb8f1a2bea774c0510232023a773c19903b53b960d0819f073d3b8e42c86a30d4e099c1cf4ee199ea1c2276fc283073d3b761d1830904cd3b6e3158e089db3098c1cf4ed790be221a76ac78f15f53b4e0e88cb89c970c2c7254ed18282045c0c04ecf82ea03ec0aa4ecd8e9e220a765c74d11053b263cf888e9d8f1e7c75f4ec599122bf2761c4f908f53b062bc8af29d7f207c4478c3d1441329e1d3839f02362e423eac7c9194d1f4e3e980270fa93af6169803111ea255275dc72d1b493ae64518eb787fe2ac275ac02500461f5a5e3c517005110460a78153178d103e2088033081d3ace39184ad10ce36a42d34e5994a2278472c88909d63190c4524eaf897a14f42a588449d5b185c30a80289d57184430980289d5314a42d04ea7804a009c1f84ea58ac21f8438f878f10393a8e38b886917ea1bb2750c339066a04940464e9f95aa0ec45744e9d8a3e15aa50ec68d14393a6e3a78d989d3328b44294e97838a1b6a74acc7309a53a4e5648acd1d2315cc6d14e8f8e921b82746c2f9155d2f262468bc90d7e2e845184e8b8a3a211a744c14f0b813a1e005800d1c813a16346868f166d250e4a1821291eb291c47a4e8388e21402740c6e919921afa6dac8531b6a168250cca47143139fe018809911f6286c4884e7d85f20c7273dc58913ea1b0a603c715091a134460385889cf31fbc6c04e778f2a223273ac2d1104939ce38a86be9ce31e7c7354e6f993216224dcca3f137139b61ce885a9cd712346a0cd410b1139a640e8e67949a28822cfc59f09a927ce51f89f2922b28fc48a4e65917631fa731c8bb18ed39863bf85f69cbf21442c54c978f3e325c72ecdf31119266651f89989cb734ec4464e59822219925fbc68d17ed362600580551b1135166a288a29caf016407f4e5590c2002c25c80a50b81394e3cf888c9ca312342c84e4f86c6113a526ca4f149939366ab844e9c9701541d04e4982ca19a2723c4ad1c8b16843748e439402271a720c30d10b531fe42e8c7e947b1e7c4468a51147e28f471fc72910cd38f60f687089c7730fc4344e39875231024cdca271336134a71bc303197d38d639f8708949b29344464e338af2350a718c62b1b9538be5138a249c5b18ac6c54e2b8c72362a714c4ad1c4f15842684e2590ce388e4de85889c430c1c42d4e1f8c56228270ec6a103a21d0436e4e1b8f1a386634786c09c2f1d0436c48f991f200c270ac4ad0b49384e5fb88669c231cf436c4e058e6a38146e24e0f8992198a706c7df108d382e1fe844e9c131fbc4504e0793c219a2702cc8310dd27964f389e49c071e3c4464e01801603f46c44dff987e224a6fec4fd170a0e742fb4dfb876e22426fccccf13b930ce42f8c329bef22343ef878b108d37d65b0879f16d937ce5ea8a4a9be3295c4b2831c9bdf0c0c1d04ded810e036a6f5cb6d10d137a633288911bcf30f44ef4de58fc2378e34a86e89b3b128c6ce4dd980ba37626f0c0810675377e0e887569bbb106c3324ddb86da021c1b94dd988fa166a6ebc1b7179d375667a88468ef71dec1d34dd38b9a336a6e8ccf50f01373e3c586be9b9b2f544da4dcb8e6a371464188669b9305943324dc780da0c826e2c5610cc527fe51f89fe9b8706dc18e8c0117a137060368c1b9836162a6dfc06d1a7a21b26dec6a90f0136ee1ff88a49b73033c063805a9b6f002400586b29b6b270c5278a2c9b6715c42568b9b891a16845cd85889b6321ac3328c83990628f26d7c3a9112133466688d949b5b0b4410a4dab86c2036a6d4cccf1471369e39d886c9b4b0b4440f4da3891a16226d0c7df1089367e2b885889b3b1f7c3744d9b8e5e33bc5e84d9986be220a6cbc62f0cc536562b8858a9b2733bc3604d918e52363e4378ba70d812da64298b6910d936361ff88a29b171f8c4504d898a0217da6c3c3ff185d262660e832491bf237c4c44d858fc636026c1c7df1b0318bc4504d7f8d7e35f66b38b6b96d627ca6bdc561103935e62b088249aef1c5c4334d758e26219a6b9c48b0d7d35c624084a509a535be2bd88c89adb15d42bb8b7e9ad71a3c3cb848f0d7d35a63a188ad1105359e3ca888e9acb0ea419a4d6391421f7c3834d618d1e1e3439486be919b29244664b9d8ac21f8c40e48cf919e121c5ce4d5f82c62e365c68030996332c42684d5d8ede1dac28584e498a701a418f49fb80da314a470c9fb11c228e44334d5b8fde1baa6acc34505f20eac18e48e991d200826abc3fd114535561e083451aa734ec4484b6d96da28f26a8c5711a9f01b42c54d4d8e5e352e24686be9a93)) (q (ReplayFast.packedGroup 6 0x3f3624b847a8bdb3f8c4d9895d0d6a2b0c55b88a507fe101420388a1109a23f45718fc7164a1a6c34e87650fe617b447c80e311a123f61a488a507fe101420388a1109a21ac51c8a43199e27942d085a308d21b9c29b8fd111f206b47e688fc9fcf0be47f38a91150a15e44e48a3b1f3a21aa7f3c2f91fc627247f2c579156d3f8e51d8fd915853f8635086d89fbf14f42b54cbb99762aea7e7c2c710453f3646887651f9d32ee1ba8fcd19753f761da8fdb880e10145c64fd9869221aa7e6cf99156a3f3455b4fd78e86220a7e6cab91f9a2a527eaccd515313f3653d8fcd18c52436466890d01313a4e2e98e929f9b06dc17c85791f9a24944988db513ba256c4c689b114223f442d14fd3920e23b27e8c13b080a228429b88ef125a179c33280df1fa13f367e68ac49f933f2475b4fd186f2059c1a38e7c9f9f01142f64fcd8d1e3f2e1ba8f6b1f932afc7e3c6170c2a3f165bd8c1911393f0e1fe8fba9f832a1458e81b7069221ac7d88a3a9f7f13142c44fbd85f227227ddcf9911493a4e1b3888499773e6465d8ad115963eec6028e929f4b3e940724fbb95922b3c56685731386277c2d085a30cc6199445288a10a5204bc15588ef12463eec2f389d113723a4a7ddc12f008a04240724cbb952a2acc65d8aba9f7310141ff8fa68a5f16842d1852f114a3ede2028e7e99772adc53d8f99156a32ec55c4fab8a2e148423d4cbb8ae63ecc4e189df0b46198c332812f1f560d041a38cbb0bce27446d1c9b91b4532ee09780df01c6059c65d80989f5706dc2b98fb70d221a4c6d189b5137e262c4b285e70bca39f406f80e30a0e3eaa7dbc1b70ae60be4493893110a6274460989650bce17946ca8a111cfa037c283806d07663ed60b388d312593ece2b98c051b4526960b384e7134a24b27d8c2f9180a25744e483211cfa1a44349806f00ce0ecc46488e91f5f123c2c44fa38d223e8a7d6ca6b1f4e29a27d5c3b316fd3ea649481669f4f15cc331866518f223bc49681670212043c2f3858b137227427d2c91f16dd3e8e3498b709f432dbc48280709f3f3e7c1a7834514f13e7e53f834915313e7653d8349152928461d58a109f333e645898f9b8c722c127ccc62b0c5e2c0a7cbc2550f093e562cd846f0b7d3e4e00784770b7d3e461d884229f1f098c6534f8d96522d1453a86650cc605840ad8f8b8abe15645c64f89987e359a7c3c08907ca0cda7c2ca7b06a6297a7c1cabf0f2a2aea7c0c14d02013dfe1a98013042d3df60a381809ef71f5401484990dbd3de615c82bd03513dde0f887109eeb098c78f87829ee73c7c3c04f71806e15147b7c78913d609927b6c1510151356e34a8d5a9ed72abc7b4ceb711493d9e5608f659b162afa7b1c7e10ed13d867428f5f8f2a1afa7aec68f0d7d34866908b3f0f2a2cc27adc561002613527acc6550a9a1964019815110221bdc2df4f578a9a20447aac0330cb53d4e3588657860a216a32ac657006a19527a8c82d10661e027a7c6af10b53d360a880aa9e971aac3834f49860a216c0ce83349e870cdc19e830503ad3a6653d834d14bd34863c7879f165d2ef655d8a2f15292966093859a949f0bc41468a4985021e0a523c471092628d2515c009060e28aa51fc3b70f3e28bc51bcc9b111d28d63c089eb0fb928ce36f89e78332279a518c73710d128be0db8bd69457020450dc339066e0a3c0eb4a1185f20d040db831c93db13f423d49eb8f020a1c3c449e7850607524eccb670d46126427f8780836b06d45e749d3916e34824e7c85d177925fe1568f42804325fc010403193b200c24d3c9d9134d24be4ec892e91df286c47748d39436234a003ca1b000d269650d89a491fb28dc47e48d1946e234249bca37126d243e51b890e920f28dc48348e7946e239a34fca490d3d27365248a10934729244d1494f9492253a49aca4912692416524890491f7291c47d4977948e25da4a6ca471299242e523890a924f28fc49349c9949e3a62236ca4f08d926ce52789ce92db293c4b6492594b224920caca590329262e52c89cc92e3262c4b8491b9316246a08ac9e7022901364f3804c9363279c4e9498d93ce2722429ca3510a524c65198852924f28bc42949259456214a480ca3110a51a7e4f5869e91fb27b434f45839366160a47dc9b10b0511b64c6846c832b24c40ca4115924e0452479c92502290136480804c806323f401848ef91f600c2010c8f3004123b6476802091a723bc010400791a6001a468c8d1000d2f063588bc0992f1c5464b4bc98d1e2f226e1c7331b853a063468e80943b1c6450e4dbf869636fa685c8b51a153a8e3468ea29e4b1a8c7924cc38fc2330a378c6950de131263a68c4898b70c0c62d4dd78e36375a691c6ad1a452ee63548bb8977b1ab45de4ee785063b9a208c85f08213bb64588eec9e8f0d6c65c4ed386ae3b4a741c5151d053d163a688869e870a041794f4182ca0d0c2124f3f8252188c01383fa9e7b2bec79dc7e311453ce600b823f0482065c0fc4be189761c42516ca4f145a2f8279bc7b511393cd60bb84589e67153429f88488a83210c2a0884a9e631cbc6744f2f89f61aa44038780944f12e45ca4a0d944e28326ffcdff10d53cb60ef84a30e1933964308ce492bf28fc4af4f2b90c2216a794c1cf0db528265278a089897086438448f790ba312a475cf130fe6) (ReplayFast.packedGroup 6 0x21ac52189e5114240647e08b15163e1f7c3728b191b161fbc58d8dd9162d3f061a4886b147625744f8886505f206dc3988fc120670c84818c84d0b0e1b0a80cc8a507fe10142038ffb1f4d368e56290191b4540be42f85cd1102221439f874906ce2c5c58d902d8fce3ae27d6c40511461f7c3fa86e51631368e55b88a10fbe22941ff8405080e0be46d18aff0ae63fec7d389e113be26e449389b30b121794246876516661b945a04da391421f7c45283ff080a101c17c837510be2acc2b98da31ff6409c2e68a6d1f5a1b944f089df14e2249c4d987650bc93fee2b982f9068e01b46a789b5137e262c4b285e706f20c7a6d1c85f036e3fec2e68c0b1f5a368c4f04c0b868e302a7fdc885067e302c7fd8a5e981701b46058d4ea05715d42bb88c8a0531ccc5e85027953e2212812c36714bd408e6e28a72a03f2b9439f8ae6a027371457e4dd98d421cf46729011202517b655c85ed152916062c088d08bdb17b46ec501d9b762b927e5c89d0c2e2dea6ecd0191f962b122f6c5ed14f52ff620388a48bdb17b42978ac505f2407480f86250c562c5458e868f036e171442f90210b72221438984a3067e37644fe8a2117fa2c5c63f8b1b0f1a2e7280fd01d203e1c4c8108733166540862e2885f1101407e80e8abb1b7622843f787f3114a101420381b70d1e1d6c80f896112b62e844c586c10f2e1e643af8ab70bd2037c5c6501fa03e22843ef82f90642017456185c510be166c30b86151d5a12742378f950b72054432c853f1ece31fc638884705d62b9a80fc33f18662b0a80ec2f90b0a16741a4901d0c562c5434781b70e6221a451d89f112ba272436086c3063a0c8402187970f3211841da88fb11d1407639d834905f216142ce8869147628e44f8895d114a228420384050fe6407458a868f036e23bc49286c30642010c2408582a03b0d244348a3b12ba26cc4f88abb06920be434781b70d820c743af83790bd1406e0098165016d37664f8895d0d86376419045ed957217b480cc62b156d403e34d857f139140260b386689f93078c0f08b709b4f31ac6d345ed8a5e2b142f68fc89fcf156c33145ed8dc6229445085ed07fe1fbc69688fd15d13f266dd9009114a22843ef900f10c21a8438384bb2022404c7f38fc8a02f1b7436c901585220752809c7c510814046692856aa01f2b9c69685eca01b2a447f78b44a0170b4421150099f962af439e8fe6a00f0ecc802c1b306393fa610b8215031207a27f1cb1f16562d1c6458b3c9f732adc65dc62b157123f647e8eac81c316042bf80e116e12a7e52f83671561271e2b08b3e91fb1f44351889d051e0a1436f87830f0e125c2a38d1e8bdb229445083ff1fd2362c3f78b388a5f32ec2f68ac50a5e3e6447e8af1161e2a0c5818a9d160a15cc1a4886b1476290c60289b313ca162c2f388a500da03847dc48fd952a3e642978a9f138e2adc55c8579114a3f8c203840507fe1b8c7049001151a2d04802872511f940165468fd916813f8e2bc88a10fbe2afc6c58fe30d422acc7b387c510821b642a8847d0cc6400e4db85889383270451c4fe396762a2c59c83490f8a21044358551148627943314a9fa0062a8454f8fe31c3e2a9c3ef86e4a0071c4c17c90050af2400c5948867147628e44e48ccf0b4222843ef86e70dca2c8c592873d1b162c9a802c71315e62c742b88867147628e44e48ccf0b4222843ef86e70dca2c5c58c873d1b162c6a801c7130af222944509005080e10141ff87df0dc63824372900120062d02802c5790e2622944508407080a0ffc3ef86e5200a1cf4803900b0fc64022805d003168940265a08dcb167d401e57d8d8b15f940162bc8b3b2002400e43388fd948636fc4f28fa68dcb1a8c3dd8781113a145c47e452f956a3e6429786e51529400657c8e0915f51b9655b86e515713ff623e81ab1a191b967cc86e51ff9271e35187bb113a1b6429088fd8252186a372c57905f212b42d08db5138e23f43458ce70f8a228436c87df0dca11f47ffc8410aa213427fecf9906ea2af442e8881110617647fdc3671ed53fd60068197178514be3a4852f15362a847fa8aa90ae216846fccdf91b8914be39f87490a5e2c6c7fccc89162d14be39f87490a5e2c9c6448b228a5f15e43a4852f1a8623f64e18c05114a22841ff87e711fa353c57e48fd999e277445288a1080e10143f38fa715f914be2bc873f0e922be459c8dc513c2277c4dc8cd31366162c2f385e500da019c070852e8bdb32ec2f688fd15893fde5a38c89167923f647e8a949feb1cfc2568aa49fe71f8c34a8e4691fb23f455c4ff18e921b6a7f7c2d10682108a7f6c367111123f67cc8ab511fa2ada7e8c0e700e6241c49048fd94f6335447e868b1f963f4439f885d11023f9c3e285930db13fae2a584bc9fcf1d6c7b34fd191fa1a545738d8b1a5a2ce247ec57905f236d44e489251262128c4e189df12b626c42d188a511423f443ef81ab1faa3f9c47e8fe99fd21f9c59f8fc715d53fa65738fc7166d23f625688fc9fcf362c3f788fd16713f56350873f10ba1c1a47ec7c50e921b6c3508d2d15cd17b665d86b51f3217b458f8b2b155a2d245888a930af20be41a4886b147625744d988fd139117b62f68aa1153e2a747ea8fc7154e34b47168aa89fc7387c3f187ef15521cf455245ed956a29ec7cc85ed1fcd))) (q (q (ReplayFast.packedGroup 6 0x9927dbc4071f6d3ec60038d5888d321ac51d895d200e415452189e5035a001c83c8407080a227c83d418da06e11a40c6458787564182234c4690b0e3ec47ce8a909f63161c19f846906920d045768fb120be228a7d8c3fd1f61417e3048d0b1a122d145bd87e316813ec68388d088b0f11a417c905f082e161c7d88ac310d628ec521895d13ca4154803832100da0aa4203840520f618cc6ec507ba0f6059c33242a985f221ac51d895d064201b480390551486279452088db1146229431a86330552376647a89291bb223a2154c29f05521cec107507d891a1ccc2c4884d17a1419614f82a9041d3ec62f081b7035a06cc7d8886b1476290c4ae89e520aa41e4003889f080e1014836905990d628ec6029064800f21ac45286330c6a228c51d895d20aa25b460281ad05f2421400385750b12415e23189c8800f001c468892311f2039c83e4fb19a222cca2c3c2f915223444544886b147627c44ae905706423ec442685870d8a1e2c684505790d628ec4b68d11151241640d8905720f141f61528388a0f321ac51d895d20aa301445088a30c6a18cc202906591ea23e44748483210a234282fc4690bc2417c83286350c6641f4576886b1476422444f909120f2423a848c95d13e20be40db873120663ec2847c86b1476257482a896d05f222741d48383070242147e8508990d628ec4ae900720aa290c4f28c0505f2228c20288f511f224a44748483210a23440d6832100da37660b38dd8a10b15dc0338c1a890715d42418588a0fb11a482f90650c6a18cc1ff88a320fa2594522908190d62b0a83ec2f907fe0eac2f09055063e019c561886b147625b41c18fd1070141ae2c4868b08fa1b7a832c2f9114a101c20283ff15da21ac51d8a4313e225744f29055200e199483d816720ca41aa83dc92911ea41b663c8662a0d701b419081ad20f9417e17c85e1152229fc1ff83ab10d6228c4528a3b0c6a18cc4ae896d20aa0c7c1c1838100ce3f42234c37514f641b41a083471562182484284690c4a18bc685905f1a1111a617c8a7b210a0d1c8448d0920f641ac4f789f7199e304c4528407080a42042b885a1124a14dc234869316de233424680670b1942063048d0b16f642043f18ab51dea29ca846c9df1b8942260db9068a10b0cfc68488a307fa41c644d9070a1071314333506b8f1641ac363508196163bd4538506d94f641b48409083211218943178d0905f20dd4842508b8a2e3062842d07b0d6a1e2c3048d0b20be01b46058321109a25845d08d070d81417e5bd8b970c0e1f7c84287e31616181c5cb8b7b20be29c2844cd091a1618245bd8f66a10729ec83690811ed21894317889f2116420c4c187df06ea181c3049089075631c48468b96a1170dd43ef82f9113a0ea475386091cfa0fc44ad895d05160a144b589810706037484587df211a2bac3f187e715d22b9c3548782a11b3d0421182d12109422e423856b0a7617da363c48d0d8d42266388b7b20e5420e4f9895f1cfa0eac8325081836e420483d8d08a10306dc7b48635210241e6687860918e241e2840c1b703561f7c1ba889d1d4e18241f8828b21022b9483f90830db62bac35090878fce2b9a840c89d051618241d4889f0c5e18940db87df06ea421c4ae89811e82108c84082d121064212843c89d051618241d481b3035a06dc3ef82f90bc20dd482a831f00ce01b48409083210a0b443f187ed084626044b6838307022f660738bd9049d4216539905f1619420e3a48842a1032c1c82f8a6ca0fb22741d4907ca0ff2b9480f87490fce2baa83ec06d063e258c60989e51a9e164433286632056058428688e8a0f718246888d0b20f32dec83acb310fc62cba839cae90fc62baa836ca7b114218d4319862f20da228c1fe84051d720be4684907312c6246483a8d08a0ef1a3c585507591362e5c146845108aa40940ab806d181602cc47785771222026a839c2f91cfa0c841d4806d204a41c6228828d172d41be0368e50a0db29ec0db90691d713bd61b38ef4840b20741028820a0d71ad46858d06a0d3344455d5067903e20741638f8aa0cb1e2c3048b9716f631c43e88ae915d62b9434781b70e5a1b02831c5750d36249a830c06d1e8231f418f505f90be17342de85b90142027c07f85f70a8611d4280800f16f6417635882590f05415e6858a8f0fc6415a82dc5710b4541661d982f9037209c454483811a220ffc53f50579f5a2a3282ac2f9076a414e037831ea0a3051c22a504f863e042c1c1504d80260852825c76b0a161dba80ac6dd0db2065c80a5049923e253c1278387007e039a823c94f16dd40fe35087b3207d411635187bf0dbd410e00984d6a0831a8481fc73d0db540f63d0855f10392f760db873117ba39f281dcd8b168940e60db86c6a06f06345628603156540660858fd1854a31927e2cdbb15b93f0601f8fd09f5b181c3048fc4831b063454a4da38ffa1c1a0c6c18d15711b963fa88a28bdb1cfc3a4852f96461f9c593418d85f217b42978a7b1b460d24372862b0c6a18cc5798b1f1f822c544358a3b148630144ae89e51f5a2dbc47c88f5125240644e490351a9e16242c5846300de019c5c588d10a1a06343348d5902cd40d61a4900785f2401a80ccaf306920be42ba857711a206b46ac83211cfa01bc03683b302ce2e2c6ecc55b0cd11b9653d83491566) (ReplayFast.packedGroup 6 0x18cc5428b1f15e62c7400390dd1fb244341548a43080a0ffc4f288ef15c224b445a816716363e2c33450db82ce3e2c333509196de40264a7824e9f6317840c68fb1158629ec559909108d13ec653d8fb11566178456180078c6618d48878405000d3ec655985e11586443480482a986923f6451d895d1f620aa2804c3491fb2290c4f28c6b0c6618d420283ff1d6e2b1445a88f521b62b04494855f2011424645283ff080a101c1a38c0b1f1b2c0457f8add1a92437445a8a3b14862bf44ae89e518a642c2605c347114a0ffc202840711420be488b8b4915da22d45a287eb220e247c7c683b30366401c605895b0aee423c4b58245070e006c0734f8d868e01b40568f8d13c226e44af9091035a0c8288bcd49221e290c4f2906ca22b1eec36f4c5385f20ed4629458785f2161a003c06d068e0be46a48a3b12ba001c1905113922a2782888c5df0b79443e036834705f2352486e8a3b180a257419081ad214111a645283ff080a101c8868fd91486279483d42a9869211a4154510d869221ac5d29054a1bb0d2486e510b9f164022884c8f51f1624a48044fcf8fda3f3a883c407080a2dba882cc790a6e1352881c7ab036943fe1ff869a831b063454a50fb914a10142038891111a198c83683b90a1e2e3287bc381070a0c040734f7f8e763dfa85ac50f205f14448214fa394a2292c4c585e70bca038c1be85331f46249a34dc3b102ca109226dc4db0bc9063653d869b031a269655c846b985e2ada0c6cab9205e0d1c1a08349067e1a6c0c6846b21f637ec52a89e5080a101c1fe888b06ea42d475b446b880a101c1fe8375111637ec5288a4b14aa262c4f28ab70c56228423590b515b911ae31589b9080e0be42b989270bca179c299876508d6037c2c486650cc614344d2502f94f62ae434d818d21fe30bc85e886b163a4404617904f145e2c5481790f714d140be6178c63205e2c0a87fd0ff2203259452b8dfaa1ff0ffc202840705f20edc73e9007063e06b455b862b1bf6292c52a898b13ca43fc6fd8a5513ca3ea6836866511ea043c7d450ffa1ea017c283c62b20da198c5b78b8b119a141c2bf85e4826b2be43f38afc808b04d402280e6a1fb04ec09880b6a1c71a3438d86c2a16704dc871469b8d362ae26d3c91f01cd30ce4af896e924337ec6d38a508d3742cc2f0818d0d36248454090fd114a0cfc3178a831f3a30cc54850fd914a413c17c83b70c6a18cc6fd8a511496257c4b5831f07060e04451803f1fa124865598921067e0d241a388a521f718bc56190f121f3221442f8ab492432484827c2f9076e413a490c5e105f20edc6fd8a511496257c4b5831f0706229401f863501ce248448390f300e5413e7898a511496257c4b5904ea1ef43cc45250f59e26326c78750f38c6618d417c83b71bf62944525895f12d60c7c1c183811146017c7e84fd39fa601ca34dc69b14f543a652a89e50cc902662d385a1008e026234dc18d0d3643a41ff8347067e101420383fd11160dd475b8a5f218218bc6fd8a5513ca42d2876cb8b20da2dba873c8ef21ce24240008072a1d71fbc59d50e9831a42dc34d50c383660c8a6ecc25900511a6e87585e121da37641db82f912be0c7c02f8f0f1cfa06b48038405080e37ec5298a4b14aa28344b589e509ba22847f390e311d20e1c4a690e911e91376202840705f20edc319889f11f22dbc4688b8b209213743cd869b0ed137664af83b705f20c7c6fd8a5513ca376408786650c5e430a878c5c50ba6299a6eccdfb14aa27941ff8405080e41b44af90071bb143be289856aa1db29446fd50eb9bf642065288c6b210143a63f9824ea1cf23bc5b78909209201cc021803f124e1d9c1c350db87fe101420390daa1cb06b45bf50db90d628ec4ae900717162dbc31990daa1c70be4803831f11a600fc870c92301cd437e00080050b05436e4f0892b21b62dba86ecc1d2069436e63c81670ccd43560988664a167063485990d51571436617c8a511496257c493896b07060e040c98767049e006c0d980e721af019c19150d59bf6292c45286330c6a228c1db82f912d60e04152838314a2257c4dc85e1217223bc5b7892301ce01bc191858b0316423a869c06f0645434603790cf8646162c0d6908ea17315dc033858aa167063485c90b315714336500890097d719045f550cb8a6e1682864c641194942ce53d8eb721660d1c6fd8a5f14aa27945288cd31372430431790c78ae2198c862cfbf0b41430e52f8eb721833bd455a50b994f642e45948349217f21ac85eca3b217730f46fd50b9a16642de1a48ac2a16b1994450866302ae14b4229845711ea0a2c49483f9020e059a859cdfb14aa2794528895f1372101420382f9076e39f482a9007063e06b4033848320db18cc836448391ea120c5b7418d831a2a52858cf8b0cc542be42e8710a15b1a3c55350ab95521f9c55250a9954e1f8c55450a780d602e2852c5410ad5428e687889ca14323d45b790a1211e306a850c06b00c2120e47484831199427e272909d93462dba467d09b124a1b0c17f88cea1371a4c34888cca13318bc82d418d831a2ae284bc6a10d46425659187ef1649424e59387e3164906360c68ac4a123353c847c5750aee2332844c963182625845d0907ca0f311f436e50718d461b6a830c6a11faa12e45e1505f968e2fec59e5037833e)) (q (ReplayFast.packedGroup 6 0x1cec4348a3b12ba25b48038d59063e0e0c1c08c67114606b409c803f02160a9401888ef16de23344a98923049e403c073502f916e2b122cfcc530026401c3218641205e228c3f688ef16de24b489f816b0aba167c05b502f913e3f6c2ae902f103945de1a4834115d9403680683ab048b260c4c0895f12da401c73e8383048a0e028bac3ab201545ce56e8a1115ed45c65708a11162911a631c864112ba4154234500d95da0eac806516f8dd221342d0516d90ba1d0c443516ba2c245a68b288e922cf1e944465165877622428b1c9e11cb23f9c47451618772457e3d3888ea2bb198c6f3cde71119456e47a88f912aa24f47f482d704f20ee44474215842a084c13a82d6a2b31e744475157869a059421451538f46207a8a8c69903c21baa8a6c4710a2a12728a4c0071529442e6f38668a20b12b426850f591ce23b2879c8df13d143768a684d09e2b1a8c78a86a30dbe1b6c41690d996ce126a86bc47d219f15cc2c444a5894a43c2861c29d0429402686e8168800f001c55c4fc1836e435c84d4bd991e2254c1db82f91f8125463d2881c848b319c45181ad02720a940c6cb6f0fc64022003ca7b17b2001c0c68951048a30bc1db88a50c6a18cc55990b39bf6228c7d4c2f9149625ac1c082a5070629444af803111de2dbc4a9892321b215dc84780e7035a434a283c49b0dbd09161228eb689bb0d1c69a42459176141c26e8ab30c562b0417c83b71bf629444af8a4b12d626e43198405080e441c47c891f219e019c03780e7070e3ea4122908f11a2249c827c4630b113ea66fd840700de18cc20288ef125a29544f283ff2215326e64d831e8a0f141c8278dfb14aa2794528895f07fe101420390b31f52430a859cdfb14aa279445082f9076e29444af89991372404c859806f0646082410381ad220a162c8479106a16710142038fe721d9413e6fd8a5513ca29441db82f912be0c7c1ff8405080e3ea2283c405080e0edc17c834721ea37ec5288a4b14aa257c4b5898b13ca2f5c18f9007114206b4036805f15fa362c3f591070a0e41227e0cbd7216645224a8cbd9076e0be42c289511ed218ac31a8eb721e645448278dfb14a2292c4af896b063e3f041c1515186822ac2879c2f9068e43d431590f2a1e315ec2d04951800e2f640c691510c562adc45d895121e22b0431986350c560edc17c8dfb14a2292c4af896b07060e0445187ed0fc600c447789531246454c073801b0216093c0d68322a2a7000401f90c3049d44261008822a1e318bc87886330c6a189420b8375113e40945608dfb14a6295471789e522a64554884810722ae1e3c3cf8ab510be16e4636888714be2afc55d80a1013e1cfc07f8c4f0bee13f425f51578c5e43c48a98d7aa2ab0b343d3881ea2a71c4c3909147110d4426202910892a318d431588bb076e0be41a390f5158213746fd8a511496257c4b5831f17ae401c1c1838100be06b4073892312a2228c3f687e3049d13761a382f921ea0edc6fd8a5114a6292c4af8a0d12d60c7c5eb900700be06b431584dca2a345445ec91451bf545460c6800711762b028a7cdfb1bce198a8a6cccf1329452e00d82f9021e04241919149870e06b4127514790ba2af28a2ca5513ca37128a1d1190ccd3e362e2873f1dad2f665ec8a7a8b0f0d0c2c34bd9800e06347c68bd9158945062e68ed6a26f15c42d04fa7802645025ecc2f9116222b45ec91371f4e0ffc1d5834105a2108c4c1898112be25b418f8e7d200e0e0c45288a318ce042c0d681390c561fb47fdc7e320922dba7d3cadd15c218ac17c88a51142362c20384051ff61fac7d38b6e97b3178417c8ac11ed218d455883ff07560d0416888a308461fb43f189831302257c4b69007063e39f41c18381007e042c0d68bd8a0c31cfc8305141a086135423f84b2a27736ec5774f8d9f1a44ec562513f868e314c8038b8aa27b0ffc7f7c3ab1fdd44ee89d846b87fe11aa89dc18d000e22c41ba8ae1227318ac7b551379636361c57550c385f20ecc8614007800e2b0a89ac7b30db1001e7ce90bf000d44ce2b88d42a2631b7c897c9e70f0d44b60378d94a2571cf435087c50db544a65a0868f1665449e1ff912587563d02891cc6b1fb1001e0038ab8a24315743c8881ca23f1ac442d511d816e017c04d511b81be179a003cac3000e2b1286dc01309a542c60a6805a800f001c53d4fd18e6a219a003c007031a0d2485890db031a001c7e8511982ce4376477892ca1633f441a48d491476290c4f290dd114a25746298405080e42c286dc73710d228ec521895d13ca40d486d511789b21e02887c11900a2022a7e8cfd111493ec655888b51581001e7d880069fa32b0445a8eb69f6318ac55b8f8d8c062b12003c0071571302e17c831f07060e0403381391fa111a62028407180a441c4778b8b13ae19142b882a989121622003c2f9031a3ec400388a51142101c20283ff08d22a4c5428a91150229fc2b988b5151e362c3f5910713460aa41a58dc088d322941ff8405080e11a41a38f8d114a3fec6054469914a0ffc2348b0115ba22d457e8dcb15fd436e4528405080e22843f588ef125a0ffc17c90db1f520ed418f4469914a0ffc202840711420be42348b49163a2bb445a8b451b161fac8838fa793460aa62b98fa713c2277c4dc8927136616242f284630a12139a003c62b0c6a) (ReplayFast.packedGroup 6 0xedc6fd8a5112be292c4b58a531c5e295410284050cbe08043d287a70f1e082431e91071fb6253c037914b01be0452104c65f040a37ec5288a531c5e292c4b582010f4e1e944af8347113e08343208483041108362638eb684030edc4af89b9113e083463c9107090615cc26687391d7e455410090d31715133628685888907101c20288d513b623e417c83b712be227c88389b90c8a15c449384cd0a1a120c2c790630d3a019c46844cd876e1ce48aa8fb68907007c70d4205913e10141db82f91bf629445298a4b12be38bc4b5905517ae0c7c80381ad00ce120c10287a50f1e3f6c31e8bd8890726e4202840718f2120a101c06304060d1c44f8ab3099a18e4105c5f9156d080e031889f07fe10142038ac1076e0be432f8ab31bf629444af8bd7063e17e455b863d0c72441c47a88ef12522444266913f1e1e1e940b582030415133675c84c794be22f4860420b922a4472101c20b04063afa231c497001d084645e8e9281c325bc4e2406380c617542e785c901c2229417c83b71bf629444af8ab309ba118c53340e1876e0be45398afd161a0d1c26e806d0ae2464c009896112b6258c4928a5111b6333c60988a5114216842c68407080a0ffc3738537098e456a031c8a51582409c03188a10fd60be41db8a5112be27cc202840716de407c0db872d0f3e3f04360406391421fac3f380e1068e10142038dbb076e136c3cf8a5113e61cb40db86c1109a292c4b58a531c5e3e8c4f9872d036e1b04349903912be0be4191894516de23e484d893d00c607a487382cd104a13341085027876e223c3cf901f81c236ec64484dba28e0d1c19f9027110e22f480f40e1880a101c1db82f91bf62944525895f12d6262c5eb831f200e22846c581ad0fd62dbc4a7824f070e042c01f8b8b2092233407084da9ff701bc7ed42099fb6434c10491089f6f441c17c90d11fb5386e48f82f9003a14342c780672092039c0c98386841b20741068820938b0e043b088a288c744042b888a11b161f9c3f584631bf6019c5288fb7138934d60718ac1216e2b0c85e8a3088c7441c1db82f9064606b40db8dfb14a226e4493858f08c61a7a503ca4b131617924b8c97114ad038e0718a7a88d3304c4984245868634d2071c46905f245248c38a0701c62d1c57783ff07560d0412240e385f22b0407185d50b9e17242fe8ffb15be2bc453383ab068245cc63e84dc81c72b0445785fd1ff643e4848896112b625745d0898b130244348b98ae122e218f431f8ae516de06dc3968e1b1346183456e857322f6233c00180e309ce17aa8b9c3ff22e945c645791a8a1f30cfc87c5091915e45c431e863f212218348b985732316284455d518b95ca1cb48c550918c7e18f480388af05f22fa430691a70ae646a41ff83ab22ea39f44c18981035a249c4b68381221a228c3b39090a3532fa48168ae6a34f2b7457c91a587fe2fea8b8cae122e20ffc5f48bfb162d3fee17c86430c8218e457083ff07560d048ba89831302257c4b68e7d063e401c1c1910d114606b40858ffa940f281c56251a38b364686305919f88de1272503cac1117a0be44e98a06a33b1cb470d519b91fe1912503cabb232e403c3968abf0fc61a3c3c68e1b140e27ba8ccd00f165d465e2fe8ab697d321745f449d38c26274a8cac7ef1145461e8c38f68a327004c2b8806d068e0be44dc891512be249c2c680b50642314c803848908c60254872519188ea150c25e518788d245248c38ac4981b12346065187a30e3d9a70dc1b71c35461e45e900ea30330242c651779142362c3f38b3688d311a453d500f8c264602806c64f0c9a00e2234c46922ee0be48064245848a45d2234d00f15822b148a4918708d22b0a8c7c3771145462e8c58b6f220e315a8c5c1b705f2401c82a83211716019c8bd909b20d32e8448050359c5e2072234c46906921cdc5188a4120d244346738a3b12ba3014306918b1146101c55990350692197c82a89d718f214d4268918d891a2aea8c5c349146228ec4ae860d221a40d460289f10cbe14e48c5863f231a0d2439b8a311476257481a89f115ee2f745b783b517161e842459038a31718348c585fd23262c528c5c5fd15e541a61a48a31221a28ec4ae9035180a1ad48c587e31146101c306918f20d22ada8c7c63d069228c48868a3b12ba40d4602865f231a2aca8c5c60d0cbe45e48c58afb0c7a18fc8c6d05513ad44362028c569fbb184c626c7cf189911a61a48a311476257481a8a411c5e1cdc32f86410c7244348c687e3114644847ee860308d22aca7eec349162a3f745ee518da21a18e48c6918f0bfa2c628c7c639069228c451d8c0513e2463c8c89193836e41f28c8cfad1629463e7d68af2a31b180c7e38b18a21b34441a48a310c72462c3f188a30c8228ec4ae9035148238bc39b91211fb644343068af2a31745e46888b18a31326744b15187a2922b0c1a48a31147627c44ae88a511421fac7b391791f8e40d41a487371566415455d917b1fb5461624484d0a307288440e51819e3a45fe1f48eaaa2fb085c109829b05ad434e17c83b521a545ee24787a1207145e65f383eb13a540be3c686bea01f0be48a4902f22ee40367b4900f22f22bb41ff900ca2f328c452288df1d6e45d455849d791de2dbc4eb86450ae60aa45c5418d82720632807d17705f22d1457583ff0756)))) (q (q (q (ReplayFast.packedGroup 6 0xf0475f522b987a2602914c7e3103d48961539224a44f06440c4831ca44b0a6c21151158d464452911c5290ac547668ec833aa44311fc5bf5193891a464c6a6521f87ba0cea90ec8ad18fd486e45c8c7ea4330b4490bc561104540161de9004a42b0ef418e921384ea108a908c5c70b3543d687a8014a41f30f469b520d84c21e22905c2bf082543961e08422836706cc8725053877e414a904c1430155481e3a38886a40b121c4685203914a319c8cd5201878247fe03691f8a3fb1d3c1b551fb910a22043a6836aa3f30c7c8fbc95f23eb294469b508980da42228f9c5430b8146060db8733230147c68478b6ea3df07cc38851ed8fe623d28f5c7a9111947a601f80e4a2bf0f1c8af51e78d461b7a8f2c62b114a179c1fe80dd07410f361e691e391a625d2678c8b519e11a7e2ea869e885b0ce4216833aa3c3117c2724c098ae630228efc63121a947764698975079530260368c08a3b7249451c51d9875237fa8ebc3d1073d475615982f09e23101c7884115869604528e9c5730b15327e3f58c9ea3a310a40888422a39f14346cf51cda39610940878d94a397044c6ca4c5f948627945208e2f1046107c3344c458fd63112320c64118bd47263138dc4a38f0edc6ff51c591ae223a8e1c2610f0547063128f6aa37f05f422b4d8f8e6206dc6c751bd82a605341d151bb829e03428dcc5c918ef22f463b4933a05624cc0dd51b78142060a8dac6910d262322844c1b721120c828d9c23d04820abc17951b19c5e207a8c0c48d17a20c844269180a35f17348d6c369110946ae01a84bea3530f0416891998fce3afa8c9c84d0b19462e7178d78946f28dc18f5189895a37928c3c5711bf2350a8bdc7b50f0145d60b28d5122e726dc33251718dda456e04b8fc8a297052c2fb513f891e121c5bf5123924a292a88ec3031ed544260ab86649c8b1a5472250f9900e233a873c1470305434e3178f6a91271eac1e188929c3306e470c50d18f7e1ef401450c1810e0cda85bc02500461f6a721ce430dd942ce25784b116e142461f683ef00512f4e44e83ed07de2f4a834c89d0db604a466e50638ae6353a827ca51111d41263ef8842a063215c1d083a7050a0fea813c3a1050a0e9a150c2a1031e093280fcdef074a0adc78b500783a21b6a7e0c3c1068206dc7d44ebb9d763ede4f88a209f5327cc4af86c11f47213c18e4f6fa0d21afa787c1d11ccf1efc3de8335067204940144e1b8d26375617d89269b471aa46d14d35878e347e3d5888e992f1a4c17d89c8898b325c262879f1ccd31e65c58b86898b1f9c38a868d0f3e20742628d3098130edc18f8c090b1530361ac8cb897bb05240524bd98d562e96356800e970f14d44edc13f16dd271602f82fd063d25be1e0834312be27cc192831d00d2017c42782fb0d821b0c3d487ab09022dfa4adc59b02523152490c695170d233e42c8f6e83272b0c1a4892103251a7e0be80da890718f4652437f8ffa1c22102c5bf0a9232aa0c9c18d2292064c56283ff05f208141d4848306fe17542e4917f14c62b7c03684dd0ae2256c4b1892518261a2c2c6847d091a2b943e287490db1120e5598d2d1d6d08161ff82f90d3e0dfc2ea85c9040a298c56f834700da15c42418ae5036e3032241c8b9090508161fe88b904090dfe75b88b918fe0be455e8d0b201e2adc55f85730d2a1fbc7048925124e18f431c895b13a2282c88390f9200e41545c584df20960dfc2f5469f8c1a2aca2cfc4991c21136e31e88a0840b19fc22a82eb1d55080e31c8b06832706348a482031586064c562834907522f741ff820522fe2b92102c2f906920ea41ff83750f8a18442fe812918322b841f88573050a0a3c8208ae70e4a21a451d820513922ba43459045099b1e1c263c7830a8e0ed62388d1e83270d240c98bdd158a131c55d420592ba272418e8695035641045734193958a205420283ff076608141a482f9036e1cc44348a3b148228e44f8895d11b60c840339031119e272449d89570d261a340c9420591660de41d983b507fe08142638ae52332342c58a85730c7a3f6c26f85eb22462742263c8b309071f1444e424f85d61152102cfd906f20ffc1fe8a3b136617f41068b150f8a0812106c5730bcd08161028ae08413013c045420384062aca102c8b31d560bac22a86831ba9080e8a4860d158908061758846832707a416b820e831b018c53d40e381c60e0208ac06d1a922e9418f40e3831609c412740df8ae2168c6d4886a80c7038c8a4865f1a6a018c56080df031a17542e785c905f20edc08a834714ca299c10086430c7242ca08ac2f9076e04541008dfb14a2292c4af896b09ba0e0c4518a67027218e47d44115822a42ec101418d831a0cfc1a08347040a0edc0c981b70e5a1e7c4478a5113e61b1a0c9c18d067e0d041a38205076e0be46fd8a51149626e44b58381070644344518c6702721f8c3f38fa916de15cc4938193209e1a7a102c3b705f244344518c67040a06dc396879f111e294452589f312be25ac360832307020e0c0c98691027200fc5b8420594be2acc3f39147042241fc4434203930245ca0c6c3b705f2319c6fd8a511496257c4b58bd7200e0e041c1910d114606b40c642018c8214d42958a670e72004c26e918909a904565328af10e7237ec5288a53122a257c4cc8e2f0b3d037e0318ac10406) (ReplayFast.packedGroup 6 0x64e187819280c707ec0314d338e3234ca7b0c3472111386620b90d2800f0c3c00344eb8d5e13aa406c75b1ec1202e3cc8e188e1f21547c9470b8e1e1c2a30ec80b006e203230cc619004a187294cc3c92531064e0fd8192a5df1cac97753618e564d820c6c30f03193c563d98f14a5b71c8c72344eb89d64b6a470c72311c1302617c8c089b1f0d246c74a4788e6291a967c68f259d48061a19200a00b0d04802459f8f8e167a0dac71b03693dc62a68f70a2071c6c881533d8e3e4622959c68f25654a7e402929e9eef1ab47bb52c98d624b227e6c6a51f9940de15a9036a5d7150c99e46cd8d9a4baa93bc19924ed2f7602a8bdca74301ec02d539f988221ba9cec1d50dbd4e6e02e8336a73300240e58ea0a72f01742c853958c5e12b4268916f1329357e184885a998705746af4cb18e6a330c2568cb0a72745947ed53919122199413f938fa45e4a5a9c6c62b0cc54e2e6028d9ea6774ae499d5389897a1c329c3c00901154e163a48be2973b1ce45ce5383876e28da9c0c1f9047d4dfe3128c60a6fb021c9bdc35d06712d9625e8b64a6f30edc447537783a24dd61ab8334834306840f95373801a07ca9b8c73f10ba221a9b7c8bb1fd934ce3468d32a6db06840fc51e38332075a1e7d1e3079d4dae02e833ca6d3098c3c15367810e0cea7e0c3c11f82413a784cc0513e23c229b2c42508560a7416a4f099e1216229b1c9b30bc94d862468d30a6bf1a4c0c486c0a6231ca43479310a6bb1fe49adc8a3054e4d1268fc3b91a3d38e671c8866a6b3002c04553578e66004c1a6816505a2158433389e113c625144cc8e2f042e410c35e8d78a6ab379c33253538ba645b2999c62f0ae24ccc2d0535184f209fc215534f8a1e19a213bc27705a94d3631a934b880622929a4c68f1b254d1e0d5907ca68b1a343755239868648e29a1c7950d1e359c36083a903560cd29a0c19703ad4cfe3d188e8a67b11d425f533b8fda208a99cc5d11bd9291e24b8a46a66f229499ac13b0b454cce52689c2902f30144dc8a3b14a2228440b8866a66315c4712532f878a2242941c2c925054cb63d382cf103d4cae36c86df04621d5a994c5e5111a13643c58780a64f1cfc441532587fa2f92991c3c30f4e37fa990c7a7111e09dc40f50cb8a72432a98fcccf17d54c760e5833a991f10046474ccb8e72004c1a68ccaa63734dc98ccc9923a54c5e1d8888ea62b023419d53138786108a295c52b0a722072988c78d1b25056e0ad8664a61f11dc25f530d84f2108a5d3c867174e1b0a470c8e119854c2e07e83a4a6131e543605307819e0242982cc3d1e254c0e0fc8236a60317943af88a09a631e7c6984d418f1e350297fc5711c8d4bf69158424a5f719642de52f999ea2112959c72b25654bde38f8d7aa5eb3a94979ca2125e330f470152ef8ac2123440e8fb70d7d4bb6239849ca5d711cc93f52e99dca07ca973c47d19c7338c44652e58f162112387c8550e1d4b8e4c68a4310cd4b8606c80db009e02aa96fc6c3109e0c8296ec031127e079a96dc7bd092a1e042a5847aa5b30c0c96bcab125ab0ec455752d385da210a944c74125114b461ee8303073d4b3e3c68768a59b049c68d92cb80160232964c2630f0d4b0619c8335024a4b02963c303066a4b161ec83db00514b0e18286a706720cd436d86dd024a148c960c29300514afe39a8b38a57b09841cf82bf0f054aee07d8038a5730a7462b52b78e8e300a8b8c85707420e9c0948285005115ee5ea8ccf22de16842d387f7109a15ec2be9170a2df2f54667916ea56b0afc20a8035101d4ace3c68d4aa5631a9c36f52af8d461aa455d84c515794ab62928129005116062bf8580a5570c0c86052a99366179410688a50a6604dc01f810b055623bc47c8b6f1246234484d80e505fe2722953c6131d5631c4952c3df11394a8e2b98b68a54327cc4af8fa30d854a7e3a2929d83de1c226b9c7a91ae54a6e55e91471fad4a661db83c7081225dc47452979fce198c332855502222e328dcc85f23714a5635286a7001d4a4e45a82ed10954a46182928f860e003a946c8a318ce48bc14f8b6ea5170c1c3548857060a003c18188cf0a3211c423a87070e2207cc70e92898e8a1f72943c021142e1eb2942c1630cc94a0e1678b8ca1e311748785281825204741d15035a06a290293fc52309393fce38f8ff2a3b7476c433527d91623f1a93dc11b01fd49e61358294a4ef0a0c13252758e3a33a2939c48d1c4949c631c88a0a4df048c0c0526d823a04024edc52b13b549ae19b833b06be075a8c5d18b130949a64308710a4cf190c20188a8a4cb1aa43fe870aa4bb2f3c0da925ca4c7025c32185a2a4c3078c83286eaa4bf1fe4375500f916e403a92ec1af16fd496e0d882fb064126f64de858ca4b315c48c0c06d2301495e3a78888a2031d3c5ed4bd7a2022f5a92ac6a91012470a929c0132086488c26951818e6612346079180a4a30ef40dc8324a49f12b42bc86270b41493632985bca49715e431c8d42a493025c31d905aa48f1c6c256848d21b548ee009923aa48b18fc4524069879201a4192524388a6113c41e88c0a30306dc8c0884f17a1490624086910d8548fe2b38840a47b0594059523b894e134a91cd20110a2353a91bc403171948d62bc86270b4548ce4588882a46315343c0522f826204cc452522d85a2)) (q (ReplayFast.packedGroup 6 0x2d1c5888b431b0a2caaa98cb0d18c62c9aa97cb0f0c5e2ca2a96cba11482219c79d8b40aa57131459155298c5e2c82a93c33506760d7404655258d1e2e9aa91cb471b162d0aa90cb0f160e2c346b08b0aaa3f2a9454e8aab15522384553551d95822afc55e8ea51571546e28d849aaa3321842df55178ca600e2a8ac5250f01544e01484f51ee5544618187830f6e3c7ca87d2c527e954360a78149074d542e15d8412aa13052402a80aaaa0f1ca4a82c78d2a071a3c7b75501895a15c4268899d126153fe012802707f153f606d8f4500314fbe45f93eea9d71c5ca759344a9f70c2c1d354f983a20d5c19e54f78d4216fc2de8549261d1fc60f187f10dd553d61768745047d53ce5e893a9a17216449d48588a9e30fb43e6889ca43f0c0c90f54ef908e210415682810e960bbaa76cd9f0b1215cc5814ddd80522f2c6ee53d383864f4aa75cbf510d953a63a59440a9cf0c0449254e58b722ad2a71d29110b5538642c8338a9731a840f694b8a9bf1a8438387110e8207caa6ec06d1529536e05185c0a9b31a843a094d7838a2f0aa6ac307060a52f2a69d4cb010e1484756909129a3073419e50f582c6059487a54cf813e1702a66c6a10e821c22805c34f2015532e0439210a9930aec0f954c7a97a1c1aa62c09f00b539be2468e6ea9871e3c9164ebba33a1e3475d4fefa4563fbaa60c3b726f225c41c1408b8b36296404554bf8b0e29baa5ec4b9001d52ee1e08424a9731d0438654b789721c42a5ac2eb1efa1152a59c2b1108d45ce8b9858aa14f057c85354b19012201c01c54af9092210414682ee926f24dc47654ad89fa5072a55c2d11d7d52a625d8038a94f1cdc54554a5824e0232911c4d32446135a637c23f047a0a2417940b586a6004c4378c6f01692f7e1a9801317bd528e14482f0a94314f425e549f83960ce2a4ecc3f128d526e00c80d8a933074c96086dea92f15c46da54958a4a22c4a4a845508a2048c1b38029050e0e8c1cf8ed102820c2c2fe8100a92b14941468029023a4a041d082ad06120bc43da82669def0d94228845305ce3bda8f6c7850f02069c13251cf8fea47b28c2d1cf23094b6e3f7869525b537760418336883318bca4a8891083221ac52189e51bba318a20cc41918c552563178a5114aa31ac4f2886b18c610743325493907a20cc14a54918ea6336263ec42318fa0c72a47c85f0b8a16e2a46c3df1e35522e52f948986a22ac2a3bcd2b28ee521e44e90038c2a4242313c48d2006189a134c28504d152161c4838505fe0c041dd83b916fd520e1f38857066a2274a40c29128ff14943eb547d9c122c2a8abc2d122ad51ee0e18334a8ef1f2c8484c5194221a346285475947630f4886947528ee51e63f584daa8ef101c8b4d16122d151d68868a3b187a45844528c670c7e45a647a916884bf097c01c54738fea2e32a38c3a502960402a37c7ef161151b61ea83d3005151ae4968168a8d30f841ef8028a8cf0f7c7565465866a376c19d52a791664a9a7f5c7091fd61c32a31c8a318ce2682986c27f2619484e13d9212a8c30404014814b07be095c1cf545f8ffe200401c545da8ba2a243928b2ca8bb1c5c3988a8aa8b709fc8ee526d874a0e7c0a5926ca8b31c5c0dc8bcf04fe0c72a2bcc59163d515634687170d7d514e3da8784a8a318143008028a6131a3c984544f851e076aa26c017046d512e1a189c4a893424444e944785220ceaa22c7951a65510e75687d8a883074480386dd0a464b02a1fc5b31ed950f6344851d0ad950ee147943982520fdaa1bc29305220cf2a1ad0ff24564c5aa19c08306b23d0aa18c8671486279451d8c3d0c5e15c46c08f130cca36fc83688a5245e0aac88c542f8d4a003aa16cb7b0f0550ae08e93aca85316f4a13c04f01493c8e0a98f229287250c87145558956155426a542590ae21643868f4b28470af40f954218c16507e3078028a83b1e1c3c082b904c9506e0538154a2a70b3c8a95419856e0992a0bc6070c1250568488f1ca827049c19b541191623eb2903c85d240d503e6c08aa0a4af0d9445d9256a16321640a890b0a81b150c23a84fea817003427c8266a81313d4a03c5ff0051501642e87470e11500e184800ea8031c5c9ffc57324e54eb60a493aca7fb06ac14a53fb8d1a35329fcc73d0e114fde397848d09a14fd607a83a4a7e7096c3c153f1917e4b4a9f7c17d0d1147a62f585e5027247a29f6c24305292da63478b68a7d7028c00753e9829e016a9f3c78b0aa221029f2c53b21dd4f8e2b88e70a7c3027400753df82ea00e29eed149152d4f6e42193d985020bba9ebc67702f63c7c42353d59b1a2a5a9e9c1ed04794f462e485b8a77f12349df53cf8fde2a9a9e6c28f073d16a632188a5027616a29e5c4ad27931fbc74053c79316229445085e5055614cc4d04f5f8d1e3d7a9e2c4fb09fa12f29e1cf09132d4f0624684ad277f1c6474053bd8a2e1402313c6270cc54eee2b893b9a24622329dbcad1036e29f25decbbd14f54ed61a08a7aa76717dc08e80fea763008c31153af95ae1e7c56853ad80aa03fa713c72b091a389a739c68d1ce54eae4cc84d0a75315d40d88b8087eb0fd42fb811d0a42188a9d3c16522e6353a91ec06d068648f29d2c12507f543762b88715095a12342b090dd1a854e8e9b08b38a5330af401c5089909a3efa7c9c3c12531) (ReplayFast.packedGroup 6 0x2294aa588a30fc65976585862f16495966328803885eb57d468d94510bf210b429095ff0d921b543ab96572cb2096c92a878305ea1bd41cb8cbeacb35964b2dc4132bef054cafb5659806e00ccacd865b1c02003ab2bc8612ca32e5442d5077a0ee2c1aafacd1b0c0617e4a28826d0b3210b429083fd0e2657fc36a873d2bca57d41e982eb052a096cab09473aad628ec61e8ac511462294633888d11224f3c1e48abf232a51cc31a8b22a8e71e6ca3955f59a36180c21695ff0daa1cf436485f928a2590446196552356104c431803501f6054cb2895f4ac9f4654aa651abac9e46ac2095655806e146ca59565386120762b28c25b10b61e0c4188396ac9f104c0a781530b7559365a08b3b168a2c3c5a48e031be64cf2af2c3032bc9592eac9825b0f061e1cb24c4fb1021591e0a78038ac8b0dc422c5605957e1e3c56055e1972e0f7c85155898fc248b21cbc39707160a52216d6050d925624ac9842d001a5784afc442dab12581436495931a3617e421681530829590e2f787810a9a2042b20c5931a3510b6ac496050d92564c36a83fd1a3616642c9840f2b1a10540a7842d2c7a1d043a584bf0b765652b1fcdfb158958f68a48aae885b58cc42b842cac772b3c6c08acaac732b646fd8aaaac6f251c56e5635866a0cf4183808cac67216c7a9928eabf3002c27e95f89a2322c46885013a0262bd2b18c6490cda19aca598038ac5f054c4308651190e00e415f8710ab134dfcac455c7ac56571c446562d960215c45885589ab12002c23895f89a8315c46a0546f914651bc5855623ac462beab15cdfb2c532aa47018aa6ac4f321c38856258fc62bf2b11d19515f157f6093812906755626b028d1b2b1217e42c9860507fa588cac684bf2bfa5652ac6c0352b19588e2fc85990daa14841fe8741081e577caee842d2bcf0c1400755899a361664b0285f90daa14841fe874b0e7a562420795dd085a579c1829614ab0f561c554562196862c4459e933d168d587e5e594f8ac3b395c2fb561b80c64524b0ccac92af2389221bc43708721a22b0bcac9031a2a6ab0ad5bd0bed584e1db83b11531584602d800eac1f2b444a38ae4ac1b31ac4348ac2ac172f2c19b560997960cf2b02d37f2c09581e8cf8bbb25da49a2a59c2bf29655816290914d2c0a12729a4d14915aa2b4456d8ad9276e1e549a45605801657e2b01d5e92a85580645d8200abff148424e55fdabf616ec741814f2b1957ee2dd93ad0bed40be6778f5c99d757cc6759599205d57e6af385f6abef00d40a595f59d0617daaf9cb33169234c45a255f18a421282af7c8b11de957b68488e40abd33a14af455eb96022c449988b48abd3223452889f30d7e557a817c9f1187a223481755e7823a052c07f55e5a58a0ceaaf1c54d007157860a98f71007156a659995a91691577e8a48ad51e762b5aaeecbcb1bc30c1c6f055c9951a2cdc58595c914e103868ca8ad305f20edc0709378ab9f55fc2b895ceabb72a54aecc18d155d530617c94c0abaf17042dc85cd17b9572e5a095cb1691145628a84710935575656d818d1559574e565818d153957467e28ac8ab9f1e3c58555cd8b0e29daae5cb2916764bd45a255c9895a436aae3cad50f1e2b5aae2cadf15ce4cf457555c385f20eac1c155c195522a9455092f5154d56fe574919515cd5546312847d0e26196c007854d0a9214fc2498473005247bcad982012aa156f6238800ea76f4edc54b4b9d965e2a245908b9d166131ce6399042a79f4f3c55253cb96662d045a48b0f16761e549e54e81895a3a0280ed01d15a156ee23784bcab732d0cadbc7ef167956d61ae83368a37146c2b551ef8e8e21748f74b5996b22b0aad9c87110b556c617c95af895a525aad6c8b5108d563e028958eab5754ccaa584c52a9940be59a8b43205e2d1a690cd21111d56a659d84c51689569e28d84a0ab4b009401383f6ab371a9c36a959aab472b941e08aa2ab43071c14a559f85a22b92acec8c51109566669095991669566e18482bb04bb09740d4559996861e345a35597a91621a2acac8a51146552c3f3954cab270afc15b878280c72a4456c80631555564645f8846ab1f046407f558d806e1052ac5d14915b556268a48ad3232a2b52658c5611961561e5528a9d267a2a9a4dec9bd10cd561606b80d9023e023aac1c6950dd556062b88ab4aaff2bf42b88b0caafb2bec34a8af8aaf72bf455489fb14e555e65658571159155de4338b40aaeb27cc4ff95712ae73a14ab65571965e2c1c596956f895a2ffaab6c6c3101a2a9c0db8a8caad73e744345569887210d4423556786b24302ab2cb0f18c62ca2ab1cb43232a2cf2ab0cb41232a2ceaaafd55d114543ae74288a32aba2e9c8758b40aabb2cbc3f78b2c90df3e7c437555b90ce2ceaaaccb411c122ceaa18cb3d16462cec57c8aa516121064a185557806e00d419d808d181a104aaa8d5512a8555561af947aaa87550c5a35551a2ee5542aa9c35f066955466908b39167e2cc4586953d2791553e588862f165554a6a948b06aa9b2c8c3178b08aa972c343178b26aa931ab45db5547895a2c2aaa2cb231612361459b554396222cac6598b3caa832c34722cb39167e54f43f78e44aa7f2ce47048b3eaa7b12b459c553b965e38245964e859d0a2cbc34a8b2caa732d0ca9bce09167954d61738756aa67))) (q (q (ReplayFast.packedGroup 6 0x2ffc55f557b96462b3cabd8ae2a5b718bc96d5713acc658ec3f7966897f30d242568bf8ae2320fc22b4bf58fde2fd4660570f95fe2c3cb86c7ef0d2a4bfab85cad9152255840c98aaaae13228445295570fde5b82b83c549097d5c163c7881eae072904717951d15895c0602e833aadff548445056fd94e61e3c53856fb95ae063455456f995aa063455356f780aa003ab7ad149159d5bce3f796f195725bbeb6d88a0addb3adc55756eb9cf22b2ab74c6252dcf2284b72cabd2dc71fbc55f56e195a60ffc57356df9ece5b7655c96db8c5e2ad2b6cc1490b815b5eb568ac2adab18947b356d39ed6552cb3187e32c755b4646194ef0f0559c63ef963bace23634b1d56cf901200e2b66d5dd001d5b2e0c68a94ad934a44a3256c79b1a2abab62c1171cad5b0e921823508a95af6b5e8f6aad830954b5fc2dd052948c627d9230ad7b5534aa595950fce59c41ff96bb959e18bc5655087a10e2baab5cc6252d355ade08d8e56aa8f3ae456c49c7966e271caa384d0ad6b2b3c7148ad2ad672a847148aa486df005c1b78236ad63208c13c881cad5f0f0456356ad95822af455f88e11569441655c8ab50ac24412b55c36d01a15aa66a18abca20b441455e56a7964a248459156a581e6003ab51c06d137924de228845506c63b420ddc9370375567eacf8a889eef00e47bb800ead430dcc50d567b95ee59ec580569f8f020ae43c3569d8696297ab4dc8a12d332af4b4bc7e7158107ae12a81eb001d5a563c2803704c907ae0f581a8ad272c445808aad13f629dab48c1c103515a3e75c8adaad1b00cc408568b95ae37ec554568981f2003ab43c42d14a15a160e68334ad072aecb40c4c5158159fe2628aeaacfb0cdc118833aacf72bf42628af8aa572c84a958b26acf3013c007567784aa00e2b3ac6b104be1e0ab39c6b104b21e1ab38cadf1b022b8a03fc07f001d59be8a687550ffa36f2b36d58f067559ae7468a94acd32b4caa696679b762b9ab31cb0b164a555c6315653aca621a25accb591529482606d8a2b2412035ab30c8671585580eb018abaacb311f438996559586219cb29ca3b13e22aec5629603957e3e0c7ae55e995b62cf45a187ef1d71561e56883ff15c938665958aef1c322c42ac2cadb07fe2bbaabdc7ef1b1955de56c8aed07fe5582aabcad507fe2ba2a98c1b7155910b64f98c6b101a55da1c7d60f112239dc74f40c187fa10b406095312bc60e3c3a4873f2aa3228ca90d5210fce1f8c59b552196721fbc59f4397ab0e37ccb14438f885a54c4af195f708e611bc238800d01820ff423e87132be217e42c9860328a20e5cacc838f007254b4b01885d23de216c2a69520871f56641fe8713057e0aec20590af118a1d4c1c78231110a57a442f9542871f0ff41c79664872f10b4060953108e657c4a2885990bf2578cafb800d0e9e555c20983d3072e43ac0ec85b586b60cda1cbd5f128a210b4060953108e6578cafb847108de17e4aab841305d654b43018605001a002c1cb95510b69555e3a782b12caa56cc8758396aa6b19242a755318a4203041c5842d07fa57fc36486d50e7e141c2fc8b9510b6217caca552dacb2523aa90c3990bed43ae181965287171d2424e40c1885a0ff4060847121d61b541c58b970bfa0f7c851952d118e10f414a839b2a4154b6060842d2bc657dc87586d507162e5c1ef96651a16104a1c5c0c121d6125c36a842d2bc657dc239846f08e2148423e95312a5a17fc01495351a82555c431885b07320e2c2fb96650c9200e2aabc00b015617fc01483fd0e261d0400c96612cca00e420986492cc617dc2a8867b07360e6414a9557086a5614abd56638c9217dc2a783992cc5599615b82b1052959861fe838f871e54826a0caff16822d145878d41169155eeab58a3b1482301467388a32cc21f8cabd8b0caa6b191c2fb839b071e0e6414a885b05622184a9a8412ac631e3c5755531a1d61b5421680c12bc657dc23784710a4254c42ff80292c6216d62fb839b071e0a5441f85b4aa6343ac290842d018211c424b952d87fa188c07a9521985617da875c42d0182578c239846f07fa11f438990eb2be217e42c986032b321d44b3288a52a6257cca9688672a4228ec3178c3d111a2caaaf1c47308e21e1cac98b67073617dc0a995e2accb58bcb0356638dea216aaf9cb3316821a3caf9560790c216e29fec6bf174227c45298a21103e2d1c73b8b3ea1d703042398471085a57c4a2891ab21d54e861cc885aa1d757c4a2880c127421d54174847d085a11c41fe871326fe17dc875839b071e4ff29d0d5f10c0611f421680c108e211bc2fc94512bee11cc006852107fa1c4c3a293a108160f4c175803903e6200cb0387111856229442b85f70a9e0e6c2a8829503560764ab2956710ce290467396612a4a54a2b30ca8d208629c29d0c8c32caa104a8d5c25b0f0d16d6a498295296620c417ac54f00710306216852107fa1c4cb208d1b0bf21664301945105ea57d446095ff0d921b543a0964b2b2a16d48d5840d07a60b9c14a83970736095c0fc80c120be5984ab040c188b208dc93780c12742003ab30c33f10d2597e520959b9c5e54722dac6d50d9210b429080370562566c007839701fa016c70085b510b557d63a5849c85eb346c2fc842d07fa57d417a840b081a57fc36487572cae597c7978038acbf) (ReplayFast.packedGroup 6 0x5144976838b0bde03045b38b8524623d443ef883104b60a1432d81472f8f1154b1d526985720ad493456538192113a658ccb116522bfc5878b3b230e2d12658ccb126622c346e58b0499632bf457d8af515e232c457c4ba987be2ea2a91d7c70c4a3d9c290952309425f1cb2957c582624a5ab2ccb0b1b162c32720c8631c81548e30197c5092e5f1cb2c503bab32548c69c903aabcf2fd49e595e72d1d5f1ebe28cf716cd5f1606096090a42126c2f897c3a8a25f06bdf8b93204d5efe1848257074d5ef65ca9774ab575bfcad59528af77203c8f757adaf5a2ab2bdcc08d14355e36acc978d168d5ede1ad8334aa2f1944a8b57b58ca654b2bd9c54d101d5ec63249758af5f0c0c42d57ad96022a4c59a8f6114ed5716ae28ae8af1b2d0c5808b352f1a2caabd5c47308de00348f796feaf530c0c1e8835b2f455e96bd28f5d154d5e9e129875310ba216c1c990eb052a0acc15790aeaf4b3d7481c8a8caf470e7c1568450a4b32a345858aa715f6496453857a18daa1254bcfd46d2d7e00a2bcec2e508a95e6e56a8d7d15a15e661c990eb052956de55d88a1157e5decadb579795ee2c1cad78b2caf2b215c1cf527b979649ec19d833501de0d640464e199c323d7e56c952f2e3d38664338e19147627c4b319795114a3d7ca94566d96862ba45928a71154e3a7caab8f40a4f749ecb364d7f8d1e35fabcad5871ebe5612b87cb412e1e2ceab29c6250e7a5b9a921d2430e26594abc9c4552f230b9401c5653867e594c561578f8f1a5e3634787e325dd5e2e54d81b715015e2645097878fde2af2bc2d2c5073d5e0e875839eaf03230449b503ba0762d02bbfc3d32d7f094cb5f577d807207d4160577ba79e1fbc59e83c115cd4b8e9719778ab6f35f4adb577995f62cdc8998b0aaeef2c1c5988cb316415d3659b974d16155dd6364885aaee71cfcb7f57719c122a32736ce6d0f0d5dbe67a95129db30c2476c576d972a0e82bb5c12500b55d1e1849746aed32a2c3f78a8cabcf3a144338a3b1482290c4f88a0113ca55c445086bf101a0aac3d58b0b2bce2c92ab6c86f147627c4742953b2ada5d9ea9886c2aecb2aec56297639afa2afabb0cb41169235f459957398a365ce2b49c3090e26095cb49839f03be0f4cbafcac316b221a45208a012a422af4ac18abeaebb03ec1d3566f8e8a59babadc30b10b55d663258038aeaf2e4c65f5755aa4a3d743ca9530aea715242a68710aea30c24356825d03e200e2ba7c6fb001e5a4e12b81a8ac43467453d5545aa8a2ce26e6d6211b9a5a4aba6cb3f19662c92a98d53115255d2e504876aae930f04782574784c60e9a76fd60901820c0c68d85210b3251449628edf2bc95d1618183d12acd5d0e0e1800eae831264af2573f84ae003ab9ec6251ba15cee19d80cf06692fd65a48b3d16222d0c433869517e935f66be880cae7300e412e8f79055e211ab9bd35d17195cd6a9097039b022ae2490c9ff12415be63f18ac084bb097401c531586060f446069314add74b2400756c98c4a1924b7f96c38f025a7c408555fab0e557ab5ed1492df25bec5688a7d152e2b1c3f18ebaac835bac56a4f55806e3d52b04ce292bfd577642b88772c820a3c19b5105831a2a8a4e3c99913fe2ae44e38bff220a54f4586510593324412714ce290e7e1d2436a86c91a3612642cc95dd2c825af41ad9608ad7b58ccb59caaf2d17548475c564190ae21dc19c5639aa4258eaaa0c5d518ed45de8bb9540abbb1d243a695daaacb15c473d4fef9442207a7ecc33b066a0d840464e299c52180c68d4efb8c4a5bfa714c5212bfe1b543648e290e7a1d0468d85990bf23bec56c8fd92bba45227eccb4515b22a445a48aed07fe559443094e32c723fbc5554efbabfe38a439e8d1b0bf216643a096410a421b54364847d0e265a2caee914914fa2b3c56b8a971fb215846e58a410c4a18bc6738acb09a2218477d568b8e7a1d0438997350bf21d04389968b10c2538ab45ce1910ce28ec61e8daf2d9138a629095ff0daa1c4c714874b1a36166456185f92d1658f49488bccad175a2c8a4886715b628ec61e96b4ad174a4419d833907520cfc4348a3b187a58fe4488ac4abcf477c94b55ddabba579c5e64e299586590429095ff0daa1b24060847d0e26346c3ab86050b3251442fc81fb04da2304714963f082e0b9cb4583a92d662b6c59e8b4716561f9c6e585610c6618d44338a411c5e208c8868ebcad671c4cb47c8d711215a2eb61845106c606047be80351a0212fc2dd563fac7e219c51d8c3d2d6a2b6c59e8b47234a2bbab1fd29106764dec142959718d65c0c52887831b5e1f7cb474e2990ce5af451d8a412c3e30f46738e2911225a2cb598acb2c7e2a72b9acf9f10d228ec61e96b52ba95276a4e8866ae672b749988ade97f32c145918b25150e2a8434a8bf8ad6b2244b098a971a6e2b1ab59d6b3076e5ad2714cb3d16222d1c7148b2aae63584cb578a96ae5f22444468e9f0f1e2b5c4a38aeaae5b1f8cb92564f8e9658f296dc8671472333cb3192db2af2593c56f857115b94b6eabd92db2c9e2b4c565972b8c5e350a96dcadf25b62b9ab27c3ff2c9e36eab94c7df1d715c9e3ef97259d722abab91cad916762d148d28aecae4336ec84388a0ae3f36ec576571d9f921bb2b8dcd8d15315c6655e96f3157d5c5e7048abeae2b)) (q (ReplayFast.packedGroup 6 0xf0456095212c2a3afab14c0190aa219ec34180d315823734adb8a531c5e548440e96158f1e2afaa8fc85f27a1033e17a86d50d920e2c5c98521019e2e5c30485fd07be428c463979f0a2a126c2b791ab08de18742fb854f2575033e5c985210182033c01480f502520e84184830b2c2923fe27e800e819f0e2c29080230c460bd43648b93018211f4389851509361d5c8d5800b08de1874bdf80cf01f658a447f8d412bd6547cb9995b72c630d1471d48ff81822e4c1c585210046188c28a849b05ea1d5c36491ab0c3a5efc07d9629001611bc067865f0bc2167447f562988de008c290946d2f420b9c01c854f0d0257d6341845491ff1d5c56295210c3a1c4cadb8a531c5e3d9c56088ff0072094c16d82c103be5d7a47fc8a3027e149c2a785511046191495c88feab6f224444696291e4e0f04b1842f58e921b541c58b930a42145424d800b08de17dc08e80fb0052033c17a83df214620ec41695f52925033e36a95e506064b1c04680cf2eea02f42dd886285eb0e2c29085151726126c2fb811d0c461b2401491ab01f611bc006874b0daa030423e87130bc207d449082f50fbe20c4562967111220ea414a95b715ce34dc552567194a231ac4378ac2ab6f09b422d824304a656dc2938038abcf27f45008c3d148221bc5558d3715d956de561956b1476301461e8a0911223c9c34a904b0ede139424f8ab30b22044c4744f27954e34dc57442f58bee03ec17a8ed11e4e00e2a9acb0f1f3e483e5878a9d15be21a49078a3a9dbf2d049988afa9da3159ca9a42f5907e0b7c17a4921917e0baca36845508a205f41b8451b839a0ce21c5cedf1726148428d919f291e17e41c586030c0a2484b04800b08e211cc2fb80ff006a5b0cad549219dbe2e4c290851b233e523c2fc838b0c060304ad594512e7e096c5c2451b9dbe17e41c5860328a22e4c29080c10e261b2436a84970ade5824ab6861d2f7e03f42f980fb1da21304aa1851b0a9e003c129830904ba0e7c0ef83a92a8a5bfc448954b14a2248455f4ed190be003c18497748a37187426082f487173b7c5c985210e92467ca47838b00161d3c8a685f90c0651442cc8605018211f438985f72bce3b4407f80350066146c40996012e253b4676895b72cab579418182832f0956de55d8ab5158a55d4adb8a510c5e39dc5924ed191760baca36845508a20d9c76855e79dbe1d248a68b930bee14848cf948f25da0e2c2fc945101822d9c5c2969f23561f7c3ff8831050a00e40a097caa7971a346604edfa7961d449e594511726030436486d5092e582476f956d2d265ed4bdf556daf8246aa9e5c60328a218142c98b930a4211f438993cb2ada467c2dc88552bce11c4afd91ab2ca957d612982f4abcf4f2c5c985930a4255b48cf85b910ae21543019451018211f4389960922e203f42f9800f2356095c1cf83a92ec955b69e585f90c0651442c98b930a42030436486d50e96125cb04956d0bee03f407d97bd10ae003c12b81a92f9e07dc46180372e7155b62f992eb22e216e29e5c6032f9a17e4a2885990a4211f438995e72ada57d47428bf52796219c51d8a41187a28041c7888d2ae21e545d38b2516162ba40d58d811a6e57949e755f588e611c45b391ab2ce155b6af386032f9a17e4a288b930a42030423e87132c123b7cafa973f1d0a5efc07e800f0612095c1cf83a92ec255b44379529147627c4ab99766af7f17dcbdf9027061656f2b9fd45104b65f4442c86b12f6a409aaf3c6032f9a17e4a288b93018211f4389973f08e211cc2fb87552fa62fd49e588671476290461e8a01111a55c43ca8b25161618bcaf38c62afa70bac5c28f51050a24dab9fd4510a420304b04946d172a0e841cf80fd2e7d5f3630194510a42030438986c90daa1d2c24b96091dbe5f34be797d117ea5ef442b839f0752224452889ff18d621bc59d8b0f2ade2d02be8d4510f0e5f062f997c0af9f0baca368294af9b125ca28852104ae5ef48b897b581fa003abb9c73f094152d63a484a09b570a143c34b93972652d432895231b5617bc312852109421b2439f96c32ee52e4ea9194b51b5617bc31285211726467c97697b52d3e3d9abcdd46d07452e4ea28952310be17c40609775092e5824bdf8b92aec72a0457d8af715ba3aec54d56c9959e2b248c38ad29a1322c468454b58a4252d425097631eaa1484a5a919f1b56548ca2896c9001a11ccbcd97cd2f6647babe6d76328a25b24a91847301822d9c5c292310fbe096c14282810cb6051cbe5d63b2f93115443d844eaf375d8ca288dab0c4a3d5cbcd96feaf575ddc59656c98be20304b64579b8bde2d9c3c2825b2c115d8ea5a85210bf21282a5acdab2a4617bc31285210d921cfca5a8f571eaa1e04bb197ab09355d8e2f880c1092e5144b64d7c12c1152d6a91873f0d9236ac2f796c89b57548c2f885ef0a42030423e87130e921d3c3a1838b233e4bb42508019001600342c986050b32514430185f9296a217c329952d1f2a216cb4f9763061a398c05290e71b555d8e1298ac507460ea4bb18abaa96b548c3a48521094217e430194510b3218142c9838b001a1d3c3a185f10c4a030423e87131eaa5f24a5a826b2f3657747319708af375c240ec914905d60a54ac583a92f3552d63129171204e0c0cadb88bb28da3a4ca5a57c9aa461d2429084a10bf2) (q (ReplayFast.packedGroup 6 0xcfc02e86a50d4e4b6c1fe956110d228ec60296231b2a51ba96dd7b51bdd2e4ea9a8b9314a23c9c44895e72ef6378c55e4b9398d62e4c43784ad167538a638980c10e9617ec2ff80291c3238a4962830303a6216c19d86a50d4e59e42e092eb24f732b40074e298e2603043a585fb0bfe00a470c8e2909462e4c5288f272bce490e5ff8abca07717dc07e825704a6003c76ac4b519d52e4e4ff8c6b10de2e4a714c5fb0bfe00a43a580c10b72170433e867b0b9638a40a794b3082538a671488590dbe2f744f38e41851e0e8a714cbdd204d386642a88570dbe074c4f3828f1b9b0e7c1fe956307fa558446b88911e4e5dec4514b9396762ffc5a042f586b6286a060c0cf05ea1484bb986050e7e45345c985f71b9a127400580ff028200cc01a92ed001a467ca4785f928a2030470c8b67170a1f7c14282812f9538663a197ba9b9b033c17a885d0a425dcc39f92ed10b645345c985f7093a00342fc860328a216648cf87470e86030423e87131cda5e9cb2a90eb07260e74acc91ef052a1f7c1618b9d111a2d0c59a868f27f92e765288a5313e638bcbd28b9c99d700e407d85f685eb0bd4301852109420bd430185fd019e33acb04846f0c122e4c23885f7275a002c07f8d4100660034290847d0e261b5439e87412c362f4c463927b10ae537c3ef88a11b9a54ba675c2f50c06148425082f5172e0f7c30185fd0c12033c5c985210e261b5439e8741214615bc28a849b118e17dc005846f2f424c5407d80390a9e1f7c37a9775073a0a541618ac32ad629047178ac11046158455c42f5819e2e4c29080c105ea467c7149609001611c42fb811d275a03fc01481411a8233ac5b38b852cde1f7c1428281094217e446097c699d714848cf84710bee04749d6800b01fe35040a0847d0e2612842fc8ceb0e8a4d2470c8bcb248538a617a914d1c52033c5c9852105ea467c2c996070bf2514423e85f701fa390476a847317493b5638991ab19d733ac427884d2be640ecaa595292a0e28f45a14e419c522e4c2fb80fb019e148417a919f0bf20304a2885992caa11f4389966f0e8a57fc00681d91c8251b417596bf0072200c2a78551107611540ab8ed515222ccc5a48b2916822aac0db8669261227cc4f04ed590ce28ec52189f113ca19a45909755164939065618867147627c461e8abb2eaa3c9c5a14e29abe20bd65c980c105ea514424b96091c5217ccbdf4e2985ea033c24b96090d92514436a8b930bee03f4a01974f2ee90bd6067873d0e821b543648b930a42030423e87130a2a126c005846f0bee047431182f5275a03fc6a08ac31b9b2ad49988ab29a83218461642f5805217dc00591ab01f632c4af58d411c524c54ab58a3b187a0bd47018dcc9c53219c51d8c05187a56dc446965500ba37342c88ed49963581c2e58e5487172be49988b08819f0e2c29084a11c820e2c0678e29172632c430484710bee1484a5a8d09001603fc01a86c92d865aca93cc62f15e13c5642f85c09c8314845c9838b019e38a4238846f196252d4720800b0d9203042fb811d01fe00a4311803502825b0c78a88bd287a21fc229828b08ad3c56562972f2a4229444ff96c72b893afe43a88712879390642f93d10c4604742fb4cb1819e38a40058ebf0c1211c45c985f701fe00cc01a85fd172e003436a86c90716148423e871324f2551c72096c319624b6ca974e4187163afc0678e292a8e1b540068471172e002c3048b930bee03fc01988631c823c545c282851139390636a86c904d6148472095ed29262f4aaa3c5210d921b540678e29001a11c475f8b97001618245c985f701fe00d4019927902824eb406e85fd08de0e2c2e095fb10ae177ca4e808f2a8d49e66858c190eae5b0c1739278aa8f59ac38995450e96231c44e83a92e46219c51d896d155e3adc1c1554580325aaaa4ed0912e753b7e2ff867f0cfa093c0144ebf819e38a42388b930bee002c08e80ff006600d42908029071611bc00686d50d92030423e87131d7e1d5cb61826b1dbe5934af595212c323634b9982e71c720a5276fc521023a188c07f814100524eb42dd85cb0cfa3b7c173845708aa0cfc1d48ac515862b0455f878f1bfd3b7ea908edf2e5e2b1276fca51114631ac75b959715b13afe0678e2908e22e4c2fb800b023a03fc0a0838b0a42188c014846f001a1b5436480c108fa1c4c3a58edf1e2a2d9c5c287df105e20c4142868908aa3afcaf5949d2a8d3afe290811d0c464eb42e085cb10ae4b3475f8ac49dbf17dc08e80ff006600d4290802908fa09ac4098edf2a8a0bac14a8bcb1c815516af59577293b5864a4e97329dbf148408e862300524eb42dd85c10cfa19ec2e588570402211c9668ac505163afe19d96712d6937365a28afd2afe38924e3c56115e90bd676f8b0a819f0bd436a86c907162e4c29080c108fa1c4c067874d0a0e006428a800b08de17dc08e80fb005246acb0a8dcd0bfa34241ef8183214621c443c887b2bae4b8456089c71c0f2ae43178f66938f55145828adf14ce271c2b081651c0d373608e800b011e187401480190e26188ca8f95091d7e51b4bcf80390a9e154433d868301a65f2456082c31b9a5724a908822ab93288c5108999187a380cae45615a58a0c0c7ec4ebf8c3a00340fa800b011e58a42a7803904a60b041618ac5072e56dc52889ff2b8a) (ReplayFast.packedGroup 6 0x28ec5048ac1157e2af434a878f0ed54ec607e9027074217dca2890a70252145c3114e4180ca1d5a67bc0c10dbd2fd64f38e4103a901965fa80650d461d2c0608cf70dbe074c31286a318560ff4bb780f507b637ba86ac3591bb933de3518a3319ee1e0a5facbf51585427e0a7909e97eb019435180c10e262fd436f81d310ce28ec61e90d51589427e093805a97eb019435191c317f21d2c06086a30dbe279c3c187870fbe228c1fe84f513ce00e407d8bf5213e4e469408622a38720048e150d5a14e0c0c3518bf911220ea495e803901f617dc6f783a509ea10343be856b2da1429e2fd94069f3f172c9f74e29a79a07525fcc4fb0ffe1e025fac0fb1c8250224bdd4511122199413697c480cb0194312874b0e262fe45fa897b2ab13736205979c92f718944bd90d5167a3734433497b861e18941ba8e290c92192c86a8b3d15162cdc57c8b092ab600e42b88a3b148228e45218297263e301461e88db199e246415488a1114a416c09d91cf120625ec0568d951122044c01e807092f72c2482d813b11de25ec47c893d14de0d4c00984091fd2429c1658b8c97eb2fe403286250e96556438986251f3e2fd443390d51b9b28ec5218c3d13ca17e46e650d590ce290451c8a01199e22844528ca50fde2c2c54684a5095a3acc9d88d429f3f5c3c4338a3b1472301461e8ccf1f3e22844529779167a2be45528b0905561fcc2b8905b055204ec86a538f878e456286acd95112201bc1e38b8c9f3f333c45087ef2ef137366e68b2297f31c4c03286250c8e2fe418783752ab238a64338a3b148631ac61e89e5114222944eb82ab0fe61fbc59e8b231cb222347f388910cca1e745c6815d28b5373645288a105565144448866504da4e3a5fcd55910ce28ec5218c3d13ca228445282ab279e275c3f78b3d1646435447549d7914a22841558b43164a4e4444640659c5201943a580c113ae37345fc8f9f16752fe63898bf510ce28ec5218c3d13ca2fe459b8aa52a9a2c2459188a511421fd48ef88eaa76304ec426857d2e392fe64338a4313ca28ec61e8c6b28a2223413693b116162c94631862f17f2477c864916328631fe447a53b190ce29045008a3b187a1fbc5ff8d5b232a1e6c5fc88a1054e2a747898c7893af019406089d71b9b3734181800901fa02049fe8601262b074caf24dcda8a2074c6e652e38c0257924ebcac300ca38a43a580c10e262af44338abf232a275c1fe92db861603f4907d02728a1411e47a895505ad275e5208a0117fe465425183fd252a1b7c4f3909f208e171c4eb85b8a13f0e8c1479450a08f2f744eb85c09c5317e403245af8ff21ba212ec4a71f9101962d780c10e2601945618abd10ce09741fe91f284bb29045008b7901fa03d42f99315252a072c007847b09465c520cac1ad05f607840ca4065958601943a580c10e26097270cc4f7007109764338a3b187a2b14448888d075209fca3983fd04ba248642c929501fa0e8212ec76f04ba0c249ce476f804e4ec212ec867147630f4562888d112209fca3983fd07520e8408e86230a0a0ff4ab58a3b187a22441d4839f13ce0e8407d85f301fa3864772825d0a4e2af4ab58a3b1482280455c8abf07fa30f444883a9073e090c50487ef0d2a2ffc6ad88a10ede0a9c31a846512413866007847b09462af4ab58a4114025c524ebc85510ae1b7cab589e7147630f45628891111a0ea413f839f07fa51ca2d7c0650b5e1c4c4eb8b3b15fe2d04587952f2e19275e389874b00ca16bc4338a3b187a38641818bf5018222441d4886313ae0c0c00480fd0bee4fd428b92da9c3338a45fa94311c323e7e5a0952f1c113866a188f9f241e2fe444f87ef25c52fe66c08bf89b9b4a5436f4cada08e09322d7c0650e96030438985af195a0c0c42d86a50d4e1b2cafe8623004e5ed49fe4cad8b5e2b0c79f886f147629046358c3d14022b146e696e71e4e22341fe8abd113e04fc34a92430f36356c25184ab094e0a9c2e08e4b252a24841848b950dbe075423d84f12761248650485e1073e090c84f876e8b5f006442a88571c321b7c49081cb27fa16bc6568ac2a7fb17dc28b92c527eb37bc1d285b7856e099a2d7c85501fa04742f980fb030616dc2d7934988f6003a2dbc855001e11ec2db80d306620362656c3732b2e28ec61e8ac511220ea419b81270052023428b8cac9243215436f88571e7e24844f393f4a3e7465455f4ed5a63e2e32714d5611f3e21a46358dcdab7e228c9e78dcd232a47d459e4dcda3ea2d0a4ebd29510b5248642a88570dbe279c6e685db851e0fea032c5fb0bfe00a43a5806513ae248418181d3258e303498a85db01fa380481384378ace10da490c8bf12420ff4205840d11461f7c1008b938ace00e24ebc5fb0bfe00a43a580c113ae2e4c18181d3179a4c5407e8e01009e47cc2fb4b938bf617fc014874b172616e497585f701fa4a5442d839912412e4e2fd85ff00520bac45f946d0cfe172cb2249d78bf651b42ff802910aa215c36f81c903a6279c49083a5081603f42f9800f1daa11ea032c5fb0bfe00a4136865f0e961c4c5c98b01167a2d0c5498b4915de1a543f79537069e21a451d8a4117ea3014500859d17fe1fc48a89195094e12ac5c38403119a423c4eb806518352e4e38980c10e9617ec2ff80291c522e4c96dd2c50606074c963833b0dbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1004b0d44b18fee12c43745739a2061eac6975733a5925ed2b91c7a91a5e5822b8ed10316d6224ab8dc0650ea9568612c95a0ae2b5144448825b075232bab89c303258a5ab2b87d2c506060ff4b56570da2922b42b85c06d02d15bae1dd8fdaadaf014419d56d1a7262b3ab5fc2ad0f095ab61d0839f01ea5972b55cc3d2c9a586ab52c8a30ff22dbc47a8b8b12aa0b548e856939486279451d89f102ca4d3c334850d28a9419683288a3053a0a9c10749ed8d5e27b2b38c6330c6a2dbc9978b8aacdf078c3fc9344acbb096c014564f947630f4997564d987a47aab22c68d147627c4b048a4114024d7461e8c05113e04fc37485352c3358648cd53138f6a2e5c12d83df170a21bc00786b106123b645fc91c3074a052c01c42cb85964c4a6e7c5111119033e389847d1b9e033a8f1c28323c558a64468e5921f6516c448561ba65e48dab0cc64316de2e2cb06d1cb1121582624787a90d7d25d6469897511d2228445287f3239e3f6c20183caabf7058c33455eb8a624782ae5d3cd14754d0e4f88c3d268552660db9308a79b30f473b500b804e52620c9c34f06a2296a05acad30fde2b52032d55b016a01943dd86a30dbe4f340c94d0f9592363456e444bae362a5a0c9d5cb0ead019656181932b96019405a955b1a1e112a77dc33f2b6e3e12681cac114f6402c558444b8c0e2e5c2fe909103a6428c36f88c710b21a943538bcd066a003c2258051052a09ac01b85011df617da0c9c0b51a1e02d4ae580650326556c3038b972dfe073c31286df2d5a215435286a72aa25bb460c82e7052a09ac01b8033261e14046814193aa42064c5574065816a343c03255cb816a556c3e295cb2bd61a8c41d86deabe718bc56f55eb816a1f140328d0b2bcf2abc55e95e19d6e47caae5c0b50bfa1f14032964eab931a8c27e8ddf2b8b17dc08e90d0a9570ec4a5540b5816a2b0a787c1d10d463c3c36f4e678da6399aadbc0830679502634b86e8946714ac29a8a2313fe2ffa05aca33016a556c389875728122b140e886a30dbe219c5b6c78b16d955de8438eb8aadb58145625409958a219c51d8c3d21432afc7018ac094671c4c5198867147630f45628dfb152928cea048aae8b6312ac5ff40b59586556c51980b50f661a8c36f81d32812072c3a5941d09fa1c4c2d8886317bf388400745b194f6507427e84f50b620cfc7c2834f001e2ac41838ddc8b632af4a0e84f509fa06ac55785b1283a13d401484fd03562b14434960d1476294460288a318ce1fe4b52800f28a20c1c03e90a700b6224404f83b914be2acc55c8bdf1e22078485045b180522b1475b8405080e21a45e5800f1476290c18380f300fa301461e89e510b60cdc02d83590b62297c52c8ab3214e2f7c4488ab903c20ee483690a082bf23544d7815e9467502405a87b30e96556c5195563876e0be41c050c383c6430a519caaf0d4628cc0c9c8a314f6064c54a4a338fbe28cc3c1415f89a61354286856281c3057c5c640b581c250243a5955b0e2602d2ab0c9a3220d02d65618867147629045008aaf14f62af455f87ef17fe356c8ca8de30956129c2038ab51f920c0451685770086011c55980b52996297aaadc6d1019d038638994090e962b14b85956b147631ac61e8aaf152a2afc070819314f5551e1d491c4aa6f0ff4aca5535881600e2a83c7e71579524e1e99473850e0e7aa37c5250fb15026a048ac29d4b38bc7525409958a01943c587131a71501e1fe9550a7fb223456253ef9a864cae2b88ab2905b00e410fc39909ee17da032c0c100ca087c35186df107657844168ddf172e1a8cb25956c905b1a8c3a5882d13ce1e0a490c3df172d087e995821f2a4201945cb83df1aae2482995c06501821b7c99593cd839e2e5a995c21f0ead479e3128e08843f087c0328d0b2dd2479a985c3fd1c81479e35386a510b2479c3038e012529479e01a8037001e03f45cb8413204d087e56180c100ca1b7c10f81c9172d3906452954d232a597210fc74b00ca030436f883b13ce0754147886f2dd2087a437c30b261520ee0e98b96843f030403286df254e342c3a5871303aa0a3c851883b105a003c4378a411402087c72083fd213f5b944514e4183aa0a244f38bf501f65df210fc4f70a9e128c25a9715166e5534bc44065843e1a8c0328e41246217bcb614e418182019410f91e70d46377c84f96eb1c8213d427d826303921e0c01488112b264a0284fc30b01fa4ec42fb964b2b2613d427d8029213e00e2720c0c1001e377e27e847b0f0233fe2a596c2872b4b2413181a909f61e0c15e8810843f019410f8cff1df60c0c1ca4cff843e030436f80651bbd238618180fd27f9087e032821f1df621641cad521252a355c9d8421f80ca548477d8d571c8201940608713072a4cac36f81cf045e087c4708cff0bee429c28b88c100524a04094824308a24f345624cff86160c2430e80f501f60e7401482c1001e13c401c847b096a5b5a1cac065072a33fc470d0a72b950e5672080650c3a03043898cff19ee0714117821f072a0e9c1cf82c101fa03ec1d4968f11c10e5642d93b1072a17dc28b9170872b03d40148267072a003c15684f108f6429c251978110ce28ec5208c3d140256dc59e8b431bca2d1a67fce410182073c36f48e1967a2d0c5a38039001e238427b8cff16214f36a908b5910d2) (ReplayFast.packedGroup 6 0x14e4a42813921c14d6e246868d0c6618d4b918d3326b61eac52894f393e626e4a79535b8d1a34d478988e911ea1fe4a9389fd26b5549e24689f1180a53ca6b6c5910b1201bc6b654318f725d82911c6330c6a45949c988e92862228a6bac25b10de5b5a49bd7330bed08c6032971b03f61c4c2f082311d0a24dc596955d1aea2cba49bc23100ca3a14b8d81fb0e26178449b8b3d168656e46bac86719df28ec5208a091402356c5ff9195054e14d45c384a7027e23e44d1893d1aba063c0f34937846224dc6ba4bf787b207341818334926f28ec9e68abe86df33bc1b748e5971623944d68015244508d64f88c05187a39dc4488afb154e2f44246831b0b2108c6032871304621e2c11a8d39166908d611887b90f161c4ca288867147627c461e888d06dd08c649b9451046a01945fb8ad1166a1c4c4338a3b187a5cdc5fb8235126e1894b8d80650e26219c51d8c3d166a583c1ab88910752549c1838230aa4f52b400781c3067a049ca934bf7926e08d43ad971b03f62054389945117ee2cf4580868d1b36219c51d89f106de09f4b18830f142558c65808b3d0d1a366c4338a3b13e20dbc13e8a41140225b42468adb0bc258c459586330c6a3894870c8510aee24cc0c4818b268a227c3fc8389070223bc08690e0ac632c0459e868d1b3609f42f0865f2c612fde3898867046a24dc3898a3b148230f4500967d214e2244446827f17ed5dbe3468abcacfb5c6c11a8937147630f4a5686252ede224418383a9046359f427a8029024e08c4afe567d860e17dc028967c846308c419b536b83564daaa56c00d0d5e52b2bb7ca3b187a2244b8d83a9001e070c18295fd2a4f0c140e195269b3b22fc6144937818208d4032971b0e260ba449b8b3515a23674a948867147630f43b797372996005c0e68daf2c1e4ec4b60835726053676568871310ce28ec61e8d9d2e6f37ec5514d9d85d236bcb0788bf2c8a30a249bc9371589340635784fd08f636747b949378c4a08d468085f904da5c6c389893710ce28ec5208c3d14022fde448888d0f525dbc319863517ee37ec1dd973715495dbe5678dfb15412fde54b977b15a524de38981cd10ce28ec61e8daf1bc217e4174802301821c4c6d7976f0d5e13f4afc847b17f23d442fb8f730946130c49b87df299658dc5fb95969a0334043b75581ab022acabb7cdaf2daf003c9d8c1c104b20a52680c26d046a1d6cb8d81fb102a1c4c9d88a1311ae3402509cb3d16022ab4346848d1b36219c71281b1147629042bb857511a240ac6028f0919ce284c47185910f5e01b4bb74d0185d2189438985e12d6a224445f83a910ce28ec5208a011a021abc27e95f917f25a7c9ef84549a035ad41749645180a0ba4b5a88bf11220ea49fd865f0c4a1c4c22a845907fa08c44518c672d8259ac20a958d0fbe04ac68084bf2b2219ec2dd96d716122be45528d5114dd5b5e346935d139255e48cd8dfb0ae22a6ab22c1750d06517cac853fb86c605f422c53b18e26235c2f087132e3607ec11a826d0cbe0c3cb1881cd05d236bc9d882950d5e09545fc93faac632cf45808adb0d1a12346cd88672662389451d8a4110a225b450089330312062c9a2889f0a721fe41c4813923354ec60e6865f05d209b431285e11b5e0a5412c8255001e4ec42fb84fb27f700e409596312c6e4fec433563795a6251c5735631917e05d461453fba7f65866b1b8ac8a7f72904500935d1476301444687a92c32591463353b1860e5b5a11ac0650e2608d43c587b928a2219c51d89f1187a49ec1b78b34a4f71e2c446436f967a4fec58042358c4a0194b8d87132f120dbc59a823528a25d845518867147630f49d8423580ca0dbc59a971b0c4a5e243898867147630f411a8aa32c6222441d4927b2f3e21bc311800f2ef313d496453b1804e4ec2b18ca3b187a2cd42fd90a72f124ec612d8d3711224ec45724235966a1894bc49761046a54a444883a92f02098c130800f01fa17dc62793e909ea049c014436f8c4a5e24b8d87132c6217e4a28825b2ec20dbc59e8aa510ce28ec61e80271a6e224457393b187525f3c43781c1001d0dbea28976104b6009c1b786b103820c2482e96912f9e5de21b7c62528a25d84174825b004e5e2400780fd06164ec443785f707a60a3c27d88c30ad652cc9f4807b03f20dbabbdcf132e6d58c6b18977aaf430ff41d3577b8c4a5e24bbd927b84c60984bd0862309ea49eabd0c12701ea17dc27d800f27d30c2c9d893e900715dee31297892f3e5dec311579f81ea04a41d2940390de500abced50f09ea1e1abc4c6af09fa2fe48e18ceaa827504c01457818606543c1cf84f507fa2f943c2577d81ea17dabbdc4f50f0a1ffc4008ceaaa1f0c0ca878028ac632af4b8d8713046a58c48535765a64a1e0ab18c68d0bf6096c17497652c615de63ef81df16b253aab18c25b2c615d96a369765156558c6b18826d03f62c045778aad1b361234bb2834510ce06c471283a914762904428902b12ba3c246739053022a238c474976f802a143c26b5631aede2b7454d96311a6d5dbe71c9765852a06ac6cd42358bf65d941178235258d5d861ec82e92ec15d9e131800eaecb4b14853976184b6073414a575f9a162bb2baac0fd06164ec462783a72e9f194c13080389f1f1ac41848f8eae7f4b2476c84f528d95cee18593b0ac37)) (q (ReplayFast.packedGroup 6 0x8d40588231122214d2118d71b016208d406782310a6b2b646dd975e816308d406780650ab602c429a89118f6a24165cb85ef0be21eba058c7130f6a2e5c30185ef0be2219c52189e50f5e229468580b12dc11ebe1ef825b235621641d2455b846a033cb8d80650ab64c4c29acad11b7614d22adc7130c06156a2c1c3151379156e55e88671486279411880b18bfa2e5c136875b1116205445088a5194a1fe4685855b1b76441c5718add120a2734058455b959e2b1c7f39285246d08d65618065019e5c6c11a8aba8a6b342c572438987560d1421142358c061c4c3da80c1071208d42fe954c89cb2b2c17c8a9c885b2b3c17c8aa0846b17f43da80c10e2608d43178af5091a4cc21c4c603157a16742fe823590ce18943468231148228043048d01046a228c3749345027e0a9c29a8ab3091a366c712818923e108d65cb82e90d1a1ed43ad85e10fbe227c29c87f920ba08d431a8b9704da1a344338a41147627c46738a39111620542f088ef11aa2dbc4848a1701622b24007803b07122a6c17c89250b06120425386bf09a2156c3d74389972e09b43038a4511be07ec40a9091039a0c1c685833515ba0cfc1ae96a52d262992058c68d10ce290451d89f1148627946738c05091a366c6a68e250b221ebc2bb908f003a156c9a781b109ae02c4038423590ce28ec4b68acf15ea466c2468d9b027238940d5885107060e241d493ec84631ed4bc48b9707be0ba46ba40cf8462033caac80cf04620194a9d8231019e54e438980650462033c11a8e8509ca2cdc569879510ce28ec4f88c3d1ae610b46b39379077625d2272c231019e5c5a11ac0cf04625c6c0328713046a54ec38980650bf254e41ba8e850bc25c5c59b8b230f2a364c4338a3b18d627c461e8a091cb235cc406842d1ace22844ba848122c61fd43f981b1129a127c12684e50ed910b63d58d9304f6223a11ad53b2a7208d459b8af91cee1234b4342359d0a22844528ca50fde1fe41fe8afb091a34cc433842d0f5628ec4f08a512d5608d44eb95d115d10dbea28826d095a1a3465288a1114a3c443fc836f11de270c4ef89111fce199404c81611fb50dbe4f88c3d1ae659f2067cac300ca2aec50980cf04620dbc38988671476290c4f28c3d1142229415593df167a25ec59153df914222941558ca5158a51441368c3d2c9a25ecb6852db952a42f685e8aae819f0dbc118871327be2cf43468867147629044f88a01019e4fdc45088a50fbe0ff47c792db001d4fde3028d00a7bf0dbc1188713114222943ef83fd10ce28ec61e94510f725c529c9cf4f001d284e2fc836e89d351b4b56436f86de2b0a236c48d0d1a27c461e8bd12c1234d478981b111d223b424f902b09d2272417e88d1094e11b21b7c75b04620194b8d81fb102a1c4c1b793f727be2aec3ad93f70d1a284c9c98ac9153642f443353938d1a32942468d9b10ce28ec51c89f1180a30f4b268d4d114a1eaca629393152d4fde5968af9167a2a944338a3b148227c46028c3d19ce34d478988a1114a0aacb1488e914321fec29b852d27ed58a66b9884d05514f7e38993df166a2bdc4338a3b147230f466788a1114a1f7c1fe8f8f22662c1cbaa800f0d5e13f493d8780a7bf1d6c0fd88150e261a349ef8a1396022ab46cd81b914254f7e38993df10ce28ec5208a39148631ac50089e526ba2acc4528ca52c9a30f460289f10d1a12346cd8d4d04fa5aaca62962915414f7e38985fb10ce28ec5208a3914024d7465288a1114a1f7c55983fd13e2593461e8c050d1a12346cd8d4d04fa1e2cb5594c515320bb4a3688bf2b2232bc22a856704c24f7aa62cf13036223a4815892507170c542c6436f8eb608c4032971b102a1c4c1c594c5167a2cd4580836f15b61a346528d9b10ce09f452189e5114a0ff4ac291072ba227345958fe70f5d53161c5823100ca5c6c389970f298a2b4c4338a3b148630f44f28d1f114222941fe82ab2dc2101cae88b23252e2242b87c30f0e262b444338a3b148631ac61e89e5114a36ec1fe95872ba22c84b6bcfe72c5157462fd9630a98b0e2c18782310e263294a628867147629045218c6b187a593450089e526ba2294ae88ac92cfb347c9c955d1914a593461e89f10d1a35343d596ab2c525b42a62c38b04625c6c38985fb298a00a40838ca5114222943fc83fd2c6257443468867147627c4b268d4d0f563f6cb3e54c584da329445088a50ff20ff4a62967d10ce28ec61e964d272559f656388672d5628eaa62c2e9298958c61768357117e2f2c22854c586ae0f8c45f845087171c4c032838b1602219c52189e5166a0dbc59e868d1b3609f43ad8231102a329445094c50ff22cac7f387af141e23d4a42d22f0cc90e2eb8d9431046201943899631290a2be424688a1114a1f7c1fe8f8f2e260094a8986af001e5d541c55631861e1c4c4338a3b148631ac61e89e5114222943ef83fd1f1e5c4c01285052a261abc2fd800f16425d54b148419160d5216118971b290a2acaa62c8a50bf65c3aa42c7130d1a3294181830f1b36219c0d58a3b1482290c63589f1187a593450089e51a9a4d7445287ab07fa5aacb8996290bf62b8c1e8937496d7202c5b58d34a1c301eca624933891a1a34b918d330f56488c5288a4b13e626e44ff896b17a224cc2c4423184622b0a499c9330aea06240c59345113e) (ReplayFast.packedGroup 6 0x59e450d53459a664d129b5c28905160cea995c48d27964e2c4fe524795760dbcb40520986de1d4a603cb2b162215c45a384ad0ac2301a8e6d1cd16622bdc5909529230e2c1a8e6c073268a1314aa58db29cbb2cc45978b211b0a2c1a1b7cabd06de2b125f8caaf156a2ac466a8ab888db021c1b085d324110dbe032874915760194236836f1423217c2e2972286df2abc23685f9156a1c4c1b78ab888db0194c0980651cba2fc4c0087490e9e1c4c346846d239a28445649579276e47de2468e7a94231d3c50896130d1a47dc2b8966b124e2944b5a51f795062b7c54e834105f2370a508ca8115362b748fb8a10a39b2abc032874f1cba2fc4c00846d0e262ad475b88b915664cac45187df26d629ec2d4c4ad1d6e1a3452f9247132e26544cf8ab113e230145ea8ccf11be3a64b8e8d73239a16a4a93536b86c217549b58cdb10aa17fc5c8446d8d1a0194c0085fb0eb61d3c00c87130bc260645658a7d159255e425690c930362a5c23689971386491c2d28a61012640940be85d501b1606e1ad8bcb1941606603298010bf61c4cc0b966b2e222ad4346874f0e262acc246857130322494c0d89b513f629e2b88c8b90e9e00641b3817d0baa036434492e1029e5c42c0dc48d248e4e2c4cb581994ba296c17c81b7124a27bc5e8581786b62f2c9b58ab4b02b05f42ea80d925c2053c229536ba6561a345598ca1891a328417b892513de26d45e8936b0b1932862468337066a01740d58ca0afff065c007573995ca54a46dd5223a4460ec41ff8c63246e2bc2911cadd301a2b7a5f8c065302a2fc491193ef95962b24c068acea4472ae491193ef0e9e2ae43899738a4471a3455c871313fa280c4f88c3d13ca35cc91153ef94a2334c55a862f27dd5ce68b28d1f111a1ea47888a7b2a4f1a34b37981709562e325f8c0650e9239743a7871310be549cb91887f0b9a0fdc8a48ac7152e4edc53096b512de29421fbc85f1ea6606497585f7023a1dbc78f83f703ae2fc4a0e5723affe16f2a93c0650e9239743a78713082e606c8a48a7d15922b3c54b93b702635ce43469723091a4d6ca938bd11cf632944ef89fd13e62144332966f114a39647b081312231606e42f835b1ea6606497585f7023a1dbc78f81d7295a5074007805129c1606642f8f5307ea3c544f6942b2cf213d43b7862302523d0ac0bc6e90fee2e32911d1651a3e488c87d581580ca604e3a48abab023059405c580facc61fbcb1d4e5d957a3974562580399824f344fe4e5d8e2601943a49803301e2aec72e981115aa2c2c592836f8c5e0dbac08c71300ca1d24c078abb1cba1fbc9e689fd27962ad272ed48f09462afc3ca8e5d17fd603e56280650e922aec3898ab3157e1234406c7951a5e2032c06c62f1b65602ebfd8d80b0132b745649807aff636329e4d55f157e12343ca93c8adc75b8c55a5573891a55cac02c00b0149600e03287490e2660042fc8ab5157a5b8e74296e3158a33044fe89f12c064634559580190be172463a97ff8b724baca1557fd8fde2c2abfdc7ef15f55fe64ff8cc0afef0a24147845491bb23746ca542ba85617dabfac1cf05295fce3e881c90dbd5fc60e986deafdf2b4c56b8ad50fc22b5c53e8da5158d5fb656e8a991b8e298a91ecacf15922a5c563923d14c15fae2a38500afd32c940b28a7089ef00d400584f701fe17dabf3cab3152a353c52f57e595461a3455257e38a96151c9a44d8980aa5f2c6c457e18ede571627e95c529595f7e0e790448d9721643658334af8f1a8cbe387829e1f0d5c7874f638d2a3d8abeec60528a2434482282830f055f6e27d89eaafb313ec51a4b9197220a141fb57d7828a053c06c57d5ac1e223444893af0f3e0ec457557d386ae070c19e560b86ae582a729cb391ca62cb2a8ac4f52a295f46173844eaf9b1a8c5fc57cb8a2e17dabe3d2770dbd5f1678f8bf8a46f1a344488a5113e65824525896b137212345e88d330b1216443d588510aea0e0c1c0810b031648dabe0ce771621483e2f8920eaf7b1dbc47057a794360ce40e39450af3f2cb457b9133160d5e065698acb2af2350abbdcaf927962bc2bbcd613111d398607e8e6110dd5d863c18859074d5d7e0119450ae6f215c19b573390ae020cada571b8cca5b42b8acb1115be251c565570f813e003ab68cae3128e2b3ab55c7a11ad95a964289052ad2718245bd568784b621bab1acb97112a0b9c22855d1856a067c0fc5559851e0a2c11b4c0b98ce302a16dc7c312fe0b6ca1687870a8e2042a9dc35707ce2e5c0e682e704620cd418281f905760ad42288895052954e61ab83e70c062e5c30494e7839a58d2870c0fd06164382a62d43728a102c613181a880cb02c40328750a7ef2d1c57791a515b54fb608f8121066d4f7e5308a63234a29ca9ebca6114c6251c53b534595fa13145804073961a13145884043808601ca877c84721de1e12989c57700e148de4749051a056539c46450338f6e5de26dbc1d7033a0664bce4d7586120e926b3c2ad108d34061fe88aa99df054c8284cd7856e0e82509c2f912492736172880127ad25ee129839e92eb3c7c4008f96922351b420584548ab727c44ae9033139114d6004808c846b335c51d423186ae073411b40cf9b6e5d6a058cac3157a02c438980652e363a140fd80cf0bc2219c3f78cef1c11033e55f80b1819e))) (q (q (ReplayFast.packedGroup 6 0xfde55d8ac505ea22ecae6966907ee07ec7b44ba385ee21445d183369ed30c3c2f0871912663da21fbc2f511761dbca1c887d0b9a0fdc38c8f432792049c04684a3009e3c52b34d5cd0b9a0bd443e88bb102a2c0457b8add301229941d889471b760ffc6c683f702ca1c645288a570a7218d43fc81fb13e6237c47a842712aa0b5413c8275179d386e4508c6314a21fe420189b919a6386c85c90b30b41573655782f5117659a2900c2f92401488eb9c8719244548de91b8ac915b62b1c53096b526b7326491c5237b04a48dc57795852b9948deb5a8a51137248dc38c935b1b7548de8378a6285eb03cc17a9813067e603442f88810b9a48dcc13cad3167a2c8c57396e114de58dc915869aa46f48dc55758259602299456e8a9b2d6a48ac893523795662b1455d8eb70e322ac41d892369cf739ecc0f58139106217cc06caaf157259a6b3497c715e2335456e57c7956a5e5ec068aba85eb0bd41ad836506ce5b8ebe3981e85eb03cc17a82ed2b1f3774c1286229bbb1494c0942f581e6220c42f8ddd1d0a0bd4b35981f2dc63414a94979685eb03cc44188571bba556431185250a2e14742fb884110960acc40980352b1e03fc00482f49bbb03cc6ee82ed06ca608cc12c12902461162c11cf1f0c46604e28e884a9b870edc6e157c7a2922b4473dc7191cf537766ee963cac733ba40684ddd81e60d6c6ee8888aab30f9409397369bbb03cc5f1885f10ae21541ad876f0bb23774a8a87df2de1287e3938a8881e703cc3018a1eaa772c1c54e8adf15063aec58554e795461e345534fad8c0e2e5c84882911139287e07985fd01e601947d6874d143e217cb91887927be58f250fcd110e921d3438994e72df6607c3f39149159629f45678ac7095a18bc2b082d122de287c41154e79a221d24aad93df10e258e43dd97c6a7bf428c30390909f5b03cc2fe94e701e601949ef885f2a761d3cb918b9710fe21e42e680172ab23eb456054bf95f22a9459194bf15cd55665cb86071a12306417382912c6a08dca9ec4592b1a0514643553b80ca4f7c42f94e70e265c8c2e6953b303d4f7ea7380f300ca1c4c9ef874f157a59ac9f78e8115754fbe59c8afd16621a34a9e53df81e61d4c9f78d0b2cd13eb67d6939595ca2b445518af7164229b41ff85869f5b3eb45698af9154a2c8c5378ae72dc2161a7d6c7e71a1e3eb45678d8d15c53eb600b87e70d1a205424692ef0f162274aac81df192227f46028591089601b49ef4e819d021f9cc099821265612342b093951b1a2b2a740c8151a1222c47d6878b2a423a04c10532ba6562c12740c68d091a4bbc7408b04b0432bc46598af4b03f452456957f9902a4414568553d961a552ca9e9496aa7739ecb8653b788d2162273dc68d22924f745648a7d276e29842468f6110a239ea9f7c0f30bfa539cb86914927dd539e07980650bfa54ecbfc94e7157a608ca419820aa770194c0f80f2a9070d7cbbb8d09116254e4a9d9483172e336c0669436b047607ca0b9411115e60868168acb19662b3aa73c06506be03cc42f97230c0e18245cb85cd2122539ac0fd7771581606631790dcb0272b7c6598ae2b0075ddc68488b106b618241f39483172e5244ba6c291286e5d3419a57f980ca03ccbbb8752afdf3cec5925777915a53c45cb574d80a60232b4ac9f3256503ce0798abca48f0d1c52f436f95062b7ca618b0a81e703cc03292470e9a0dbcaed568d917a17540be8367287a00d497053458e9a06328c2d0cd19813fee8538dfb04da29444dc89991b2a46147fd88a29d4b5664bc6888d268a294c5988b211d4a2cbab40c2bb03f159263f38b46aa871f9c598553f8baa03543428884a41317dc4f5805901fe402e01a968c9f9b22f42284e4595b62c04508cb2b14ee2bbc55695850b0d21d6358942b1e2a4c3c2a596948d974bac78a451b8a4a1f720f5d7f9156903ce032887503d617e4baf836f142203cc28d835b2c71146e0f5955b10ea146c42a88572016514228dc06510ea07ac32b836f2ab65d7c50880f30bf23914a908ac50c0251440e9851b0102165444288c51796003c36584f70dbe130c3c58fcd09b248247b18a0914425472904cb0b1b022c9232bc6a70cad146e0e994e1286e1b7a079d55b21a203ccbe341a3860a3d2442d81a32ab107ae032920910ea0dbc38981eb0bf2284474297772e9a550ca90980300e507ae032835f06de07acaff80c109261f742cc943683d70194508835f06de5d7ca9f851b001e1ac418281c32aaa1804a288bcb258207acb3996491721146e18380810a365142a9fc9ed09ee130a722d54b2a7d21d65628e4510ea0194923874d06de1c4c9e8c85f2a425a048dc93d109462b0455f878f1bca27fc5118eb92fdd5a065609813157d463e5e593ed08a53916562887506de1c4c2f08e45155e5484560865f2c0a5a048c78abe9c8b3914ba69813a5ea2ae2b40cb0b1142228c8868a332b93101c8cd518f8d2a4cf44fe8c3d14123c148c7876a9c8b2c34abf954b1c8921d603292472ab60dbc43a93998d46217cc094e67860a4e6243ad24706de6064079c0650d461d3400c955b10ae21dc43a95c92016399c36f81cb283a13ec27a9681005200cc00793ed00fa03cc970981d8152016ac0cc6a32ab6604eae49632af8f1a8c36f8ddf03962f7ab40c8112f8d491e9238ac4aa4f) (ReplayFast.packedGroup 6 0x39ecbfc553d96622aa45398f61151d4f465cb8d09051a0a443038c1906ca58d4a9e8238a40b3a145088ac1272a54849028ac9159e2b549ccc78d25dd4816508968aa1ff3adcaca50a5915a17f48524a1181fe17f450842f5915a428c3e282f50d4a2e5c147828b1d1e546c42550a58c0e18245cb8c71113a0a2c7f6d0a51095284607f8d0b01e62abc75b9777115a28448a44ed78bb22202508c609172e31c4174885397ca210a17ac6070f8a41a207fc0ff3002214c17a836506b658f2225c947245643fa17acac5089603fc50882f510a60d7c9e88abc85eb03fc9cc82f4942303cc17a844b304a579a225ca11158a231407f82f501e6217c44085cd0bc2112c35197e110b62f0c7f6819b001d284642982f501e646945088adb16022cac5778aad2b1656149024a1190a6178422583692c79112e2258ab290a72b1455e82f501fe03cc5088ed701fe217c17a80f31106284445d885327335f8468d93989daf214c42f888311763b5c2e680172af64f469e8959b8e4e1c7c547557ba5860744120823d05c207e2508c85301fe217c17a80f311062314c1295e901e60bd407f885310be220c462982514224806abd8b2494232abc07982f501fe3b5c2e6801710a6480457396e114de609cb1b83b102ca0d3452b8a8b11be2842900c0f305ea03fc42f888310a62314c1295e09e032b2457c980715b9284621381d11e01214e56280ff10be03cc44188531176284407f885f05ea03cc35197e110b62f0c0cd830d1fdb016402b8c4f097e3c52508d5c72b36294a429c0ff10be0bd407988831dae17342f08853118a46942258a1115b5112e900844b159e3fb4535444bad6a29445298a4b14aa295c4dc8a0d13ca237c83697092cda18d434a87ef08966034563923914c160364518a13080a15d45b789a3211e092c6ae485381fe217c17a80f311062b2457c8add118a4694c0340ff85ea03cc07f885306b6603445e8c3110ae60c4c19c5fb179560c619a982183a6429ac06d80d15692e8e6d78ba2b01b6034b9c4d6f95f2608457e457d8afa35ba961c1cb2585603607982f501fe214c1ad8be310aa55643ea86232987148436c4c999bf632646a84ffb95f22bd46598afc90a703fc17a94c3158a2ad44298aaf152a2acc45e8ac12d9631248a387e70e3e19042568ffa90a703cc8d28ab5155e2af4559966b152a15c407985a9117a0edc52f8abf00da1a54429892512ca26d426e832313f629ec0d5847d1892215436e54c3a9862ad2c05d6991645530ea61973995725a66b4c8d80ac83602c57a54c385ea03cc8d28abd2986590456754c381e6530c07f5577857e204aa61d14911760bb41b2958e81ff03fc56251a5b01a60aa0f5c5d523fd03fe55782f517e203fc0f5957705ea2fc407f91a503d703cc45c9825305e2abc558801720922ad4a61857103d62af2824c1d106be4b0c120823d05c607e20f5ce9920925ce455f884f14f61fbc39381eaa0930ffc1d8898314a2108c98b88a305861e2c824582f8baa0d844444f6980da26e44af89fb1ed20c9207fc0ff305b2abcabb91a5957a469456054c3b00e2be252dca5d14e629c4a618a5a81ff2fc407f82f4b0571a8c3d996138db21b6c28a912e81ff03cc07f51ff86d2222207fd61310aa60a4774950923fe22e42ea888906d20064069817902e61f5407f86d90016346ac14c8550bee429c28a87c90db1584e45c88810baa47fe558966b155e584c5598a9523fe297ac12c6a30f661b6436d851503a6072ca0e581780f20cdac09cacf15965ad43178a5119a65e02c07caaf2292603cc06c6a30f661b64c04c6db0a2a073c0e2941c921b12b42b8895f19a6249c19191330b4a1a5c34c8067027a2432b9cc9270d2a2afab34c1cb1785433628a9079ad3e49dc3c34fed885a584c57191ff15413da60d590789b871a9436c42f585ea2b126bec48d1af90bd617a8abc8b5322f42ea8fec85eb5a0c17a80f311723da419f8ab30b520d6c1b2836718722aecb3595cd2cd21a348668a9d1b862a0a2d4c2f5117203cc2d4885f0b922202b34d579152e29f48c08a60ab9b2c245528a8b14de24ce2b891808b532abc55e8abb05ea3da455a868d156622e407985710b520d84b3589328b5315c445c80f30b51540642588490f72204a2d4d0cd2cd60d7c53d87190b513da67b48aaea3030d1c8c04f69aa023da2a95c2ed047e09040cb944f03b611641488f02aa032af455d80f305ea22e444485c90e322acc55a90cd2cd617ecc0b53e785da08fc120819703f20af415d88490d0e115a866c68d0ae224ce86689329ed32aec17a80f315662af445c88890b922ad47b48ab0980f2cf42e68c06a4032b4c57c8ae7154a480453753c9aa562caa17ad3c905ea2cf457c8b2d16724d869b0884d1ce14f2656282f52d0548deaa79649114148162c3836914ed47fe1a191fe9ed315c434689471b1a36ec52887f70ff2190c4dc892711f2162417f8301240924ce2b8868d12022e8424687192796540435f87df27cd21d6028811901190bd655e82f515710fde1c18927027215c48cd42f5ab9a217cb9195cd0ede0bd445d943910fa17341fb8ac915b62b44a228d3315aa1e2c43a9237152d21d6a56885f1ea6003c183833710b659e4365887487ef57342e682f5117617841fb9395246e60948a48aad153207ec38c89331b75)) (q (ReplayFast.packedGroup 6 0x1d3c77f4dfb8e9260925d1d1c101e524a66028c3d17462722486c16521d118c6494862509ba2bfc59d8ad90c62192c324803900ca24346fd868d0d2a2ccc5a08efd19122d1277ec8bf05ca1ecc40088429bf72c3cad88b3a921b13744948ad90c4a5c7a318c4dd15b22cec5878aff12523bf4345868d0d2a2ccc5a08dfb082e3d5403286310f76342cb2146318d2a2d043468b33169218c43d9890c9dfb137456c8aff167657b46fdcf5f09bb24a4312830f1bf640b426e8ad30d1a1a54b3644dd8c96189480e8abd1f7a213c3468695156613746448ac089bb0c3c7e284dd0e92469455f44dd802e0c3c59a8b0714da0edc89989c312ba137477e8a88a03b1894b338625061e1a3434a9721203a1d248d29557114940b64948625218a2be45848ad30ae20be449289ef2cce40b459e8d112822342c5968b3725662ce2816caf9161215c48168ad2a3ff1d3c8ff50c5925218948628ac915960c3c256966b292d453e1b58888a18b24a43128ab305f256bc55a4fc58b5205f41b385d50e9e00649704efd8e9e3b161b2946124ad32661718c989bf724a43128ec51dfa2b4c6fd8fbd2ccd37ee77e8b0915f22c8c569884d0c4a2cf48a78dfb14a226e466990c49dfb1894187868d0d2a59b43468fc51dfa1894b5b8fc50d1a3bf4b9c566fad32488a77ecd0b0c4a0c3c77e87491dfe452277ecb352f3e0edc77e4eff91760d941768f330cb6054c77f4fc58d2a1a34312830f1f8a59b65688ad52dc21d248d24fc58c4a59b47e286251d6e318c911cc89164d3f16346830f1f8a0bd4b86874f21493f1618791490e9e603c59a922316413ef668894111d093a764248e9d10853b1649486251d8a2c8c57c8b0915a615c417c8fc51f7a249c49889df14a2304cb2a966f21f62cf2b37d4111a162cdc6c28b389f8b2b4c31296669d8b24a43128fc52cde3b14b5bcc8916193b16b3786252d6e3b14ad8c6252b613b16b3786251d8959be312966f2af25e044e18e8d139159be6858ab3156a59bc5624fc5925218947e296bd2dc3322456b56bd92523f14b5e56c98fc24e62b62c34314bd5af63129720a2770da47654fc592523f14312913b15962b6c56482f51b662b4289dc9291f8a189418791490e9e429489d42f58e920bd2b5bd6c915ad5a2e005800d06193f1618798130c4a3f14b36966f8ae240b2b36cdbb15bd3f163128fc499331d3c421492981e62b0a318cb450d2a2d043468b330d321a5c5948b49076e22444868a5114aa43444dc89e5020e42e446489290ac218c2486c3b705f2224464c8a511372367c23e86e103562432af6d5ed2a5e3222b2ac06f0b1558d63d181b9179d57b65878571205a2d246858b44a55315cc954525d8e364972475c7f511d5041600481049137226c776543387ca50ca3d7c7c30f5d4f2e38c93caa9ef12e4a7b54d386ba534a2f5c5730bd523f630188fca9e322cca788eaa973b341c5ce552ba8d257b2a30c8bf2a554fa607e93e88c4f15c43134105a8c204124a1c71b128558beb8885a8abd741c4b1a4cb1897232c2a4ac40b2f454fd618193f49dbf17ec76f489b91365252a24c027289150ce0119432a4771c5c9ae501f8e4e48ea4e6c303203d079634c81e48cf319e44e655e98d465f72aebc40b2f51573e38d966e9df73bec7ce555f804e5f3aaaac0272ca953de355962ea9b31614ae754bf90be575aa4fc00d29b11fc634a87f0a84b0034a12538385f24e0a4bac02312e908c61738230832b1a640ca5443860a5552a05c85529ed4e6e29294429eeb1ac47ba52cd8d4e5fca956c5092bd54896182949ea41300dca0551e18a1247828d3c5992599167e350859ea2f322dc8bc512387265ada87fc1412d8941c614992aca05b0be48918dfa8c6315c46a786630cd218c40b34e7b8f7641c23f4c63102ba19920f2c7e903ca1baa508c7e9244a1baa07fc7b32f9903ce07980ff142239eca0885fd21fe217ca5f94172b163d4cb9185cd10fa226444a92092abe2ae48168ac9158e2984568800f02ca12342b08307273540b607f8e7b282203cc50885fd297e562c87f885f1ea6505c44c88952412557c55c91a710be5c8c43e85cd205a2b9c5968bdf14de12342b0885902ca4e6e9cd8c84aabf284456054bf81e603fc5088e7b0bfa43fc42f94112e4657842e69395158252fc5648acf158e298454b856102ca01b4a56c48d1909482635784fd295a216c3049208a97f284407f8e7b282217f487f885f2e4617345608eb7205a52fa87fc0ff1cf6504450895e9142203fc73d94112abe03ccaf0966d142203fc73d941121fd59b65648acf1596606456855e9adc25652af0c6a30f761b64ae3d0cd0db5562e35187bb10761b6aabdcb2316724e6459b555f964e2b5c5868cd515d552762ec8886a7df2bd45788d8515f54f46571939915d148165718ae915be18bc7048ae69cf703fc73d88b114225aca73dc0ff0bfa39ea7d6c3670bb139ee07f80f30c0e18245cb8e7b2146313414790691d031b843528d1a9cf703fc3038a1101e639ec740836119b23eb4444885729393a0674093d12bb53a06b5e83691106217ca908eb92cd64fbc5698ad10e323a0273dc0ff0c0e28440798e7b1f5a42449029803212222743c58e851566557c56095211d724bbc567520586be554c42b88829cf7284407f80f32cd648149e896172a7a) (ReplayFast.packedGroup 6 0x21bc791838c9edb03f402d8f6d27d1027603c809d00b5301e43286310bda0e54a488c07001d524640082612a21301e27e85ed072a21943188303180e00d46758f23258a148426189ec980f00e420997c5004a5c4a1cac8e110ca18c42f68303072a1a2c42a86af0d624bfc462800f01fa301ca4891cd2cb65adc7308def1eaa3c8c20956b781fa0c0c962832f09ea016c7b685f6acb74b1c27a93a3ad7217da8e6d1e303ae0a3c4374c07acf60d7c44285d9180e47349d18b2ca5ff0f745cb8db7ad0e003a1cac8e110ca18c42f6830325fe098c6db83950352596c0fb82bb057a329ab2dc8650c620c0c8389552980f301c59a4db790ca18c42f688e125fe596c9e482630386071c6db950f0a32360c5e0565b84c6002418183dd25a2510c1d280f516f63f64b258db6a5ff219431885ed06064bfcb5b96bd066a0cec1b08875074a37bc12d82610826596c01a800f102201f4a8a8028ad7b4b141ec84f52cb6003c07e851b0bee48c4b6156b790ca18c418196b703ae478c148828f2c960e7ab5bc8650c620c0c1af81cd2cb6003c28d979d071a48c432d96c31e46504e27a92c4871b03f4181973b0bee0e3427a9412818b01e4062805aacb7146cb21c4fd1bbe5a7cb2183f4a5ff0c0c1ee941725fe0cd4a4ec87310b54bfe18192ff03ae0a44b25948ca5ff07345cb4e07804a008c3ec40b18d460c0c0e580b091c3219431885ed1076596c703874925fe5274b5b86a7252a1dbc18188e101fa3db49fa832f00b55ade18196b7039657f45e256b7ad32530cb3f56998046074c5e2567fa58a00a407a93f4a93b4bfc2f6965b1c0e1d244328631258659bca618855293959be18192c5258e0cdc0e9887527e9530e3e394c2a5ff2acc70388650c6217b49ef87c70e920d84b2d830329861a2c42a88872cde2ae43178abf157a29ec3f7872725fd59be3a481d1209203349bd4e079c0e596e43286310bda20ec18186a32cb61d2407f910b0f66470c36d81cb03a61484b8992c50052578c2098f23001e01f49f4565b8bda219431889372a6e5c4a9efc36121b124de35187bd09ea5a7cb61964309d624da90bc74d06be510286cc303258a4b1c19b81d3010600a2859c6a30606072c13183950f7e425e3de950e90770c0c9ef83dd212e22543038609172e20ec7ec92c701fa21bc43d8c5b04a6596c37050978d461eec41d907f8dbe030436d45ed8bda2ad27decb9704b646acb258d6f8be60e8a3f4c71f242d17b66b78ab30bda2a945918ae70ae221943188fbd20fe2cf469b8a4b263e318c15587e8a0ff1f7c17a95210d461eec3c1825b172d3ef66c08b228bdb35bc43286312e0659bc83f87df0fce17b43f79097164e2c943d980ff0db6470c3c0878300720a0c07d8fbd2a260c2ca3e8f2302a25daa83fc8650c6235bcb81966f156643645778a990fbe15c435a862f0ff21fbc843907f15d21a8c3d980ff2216470c3c08783205a00e423e89c302563ef46cf85a1007626d437390b305f6249286ccab32e0643643fb87f9152a1fa63178d3722ea294452a89b919a6279485c90990fd239fa86cc8650c6235bcb81966f0fbe59243a495b91e4a442c3d990d8acdf1f7c17a95210d461eec3c087830a2a096c1318b98acdb409c13354f38ac24a0c4115409895e50227adc4ad1eb5442e3a48d3e9c37442c5ba4d6f952a386cbd58d6f15be386c57190871b014cae0b086649adf35bc70d932b16122c14586868d0e2a1f9c2b092ef0f421e8ca7995fb93c2288c411841f0c6a18ccafd9282883f288c4f0841f0ccd53ce24687150d1a53ca995ce1b2656602a20fc8a9083e208a995d66d1ade59bc38a87e7265559be6b798192cdb386c5604d6f9c3635ba490c9211139580e27e8ceaabdb13f43c4515391ea454c47455b18ede146a70dc8650c62386cad7c8ad0c0e1824a348c7111394ea61858f23204e4e9402d4e1b952a2b145598e1b16122b7c5838d370d1a29444f989b9091a1c646998d730d861eac9d44e1b9566386c57295291a6e2944669979e9c37386c5738d3714a226e42468d9e9c37386c55c5497914a22841fe87df1f1d386e558862f0ae2386c69b548389f65df4be2547d806603ec2fb85171e7e1dbc31183a5024e4fa47de8501001a099a7dec4fd2ecd3bfe079864b0c920d6c45e87491112609433986711dfe0b9422b82bf10913bfe40984151f7919e633c8abd1dfe4692039c073160d4696b418ac48cf32af455980f30c920d6c45e864b0c4a469401c947d05ca19e4c198458a34b03cc3248eff0c9618948d25461979611628d2d1a525cf1a3455d51a58ae22b1455d803905ca44cc24687191386606c97f89f1004a15a43ef96031e3e56428c7c5d525c144d63a69006a18b59fc57246318c622b0a816cc05187a4b9c6cf501d83a24b0c77ec241047a0abc0fc4d3f8d4644d2318c63117462af477e8ab501e634fc312966e9f7b1d2445d835b17c6210442b87c7231e1f5269fcd3f01e6196c2a6853f11760d6c7de8749270a2224799884110ae0bac3e390d50bb13ef65598f5faf8e2ae269fcab311763bfc1ad80f302a605440a3845308ae0ea455a8ac505da03cc31285711ebe0064068889100ba34fa7afcab91122294452a89b919a627946ca905b0cca02bc52f4eff9a225044a4198029dfb03cc3128a971dfa32245544efda292)))) (q (q (q (ReplayFast.packedGroup 6 0x217c852830318060d7c752885b0666033c75081c30d6611e423b96e927a352fc2fb4333802e0c0c7a98f4f1dfa4ef432886530b5a0c0c007803901fa016c1308332a77b0c0c7a78f5310b6031400753a385c608fa852d0a507294d6e55d8f831a654296559809d0e9e3a948528ac520934124558511f8612447a91cc1db1df9412652f8a951dbb4d6c69b4cc99992356a736c88d1a6e3c9c3ca8aa285eb2af404e83950e9e3a9400b9049072a02744eb82f4993716e42de92eb1935275e42f86a322161ecc28a91c31cda545c2fb42f5872a0bd44eb89b915622b145598a5f24722a524ebc39505ea29444eb8625072a0bd404e885f0ede3cfc9d183fd2e764a5476e885b0b821b2c184800f0bee11bc07a93bb8faa1b629d1c8a3232a3c9cadc5393958a34dc54a49d794a2278470489d6a5eb0d848a0501d959e2bd45718a6b15420eac1224ea586d24502729ce531679296e3a6835f20390e561ca8ba2920b2c8459392b3164916de90c8a7c872b027442f8905072a231475285cd180e16dc52d83030cae216c94a96b92f7946beacd8b390e722a2a52dc36b11061c4c55c8ab314b62b9c5758aef25ea2ba252dd521158a57048d7935b14b516deb5c8395118a027442f89051d4a301c765835f0b9a1dbc79f939300125cec2db886ea7271d3442f8edd0d9617dc07a80290a4a148437086d9038a50ba76ecbdd252a029442d8033029e3b72752c395120a3a9460352ffa77a17da752c905072a2314b6a8ea4a35f34dcae04ea5813a217c440955b0b7216f4975876f0bee03d407e8bdd00524a5466d852510b60c245cc4c07acf63a146038ea52a4255ea1cac905072a46bc55952378a9e181c2b75223aec62bf28d7ce85157e2aec55e8ab92d922b02851caeb27a22b92819d4e7155120ee55d8abf0f1a2b021cac83b072a1a9c352800f0c0e18245cb8d1b28d23134851886f10f20a0c3704e61839e1b8241dc09d10be24141ca86a50d4e003c07e96d50b7216f46c485430bed0e5604e885f10b60c2c184883b120a40cc73091af2a2e18941ca51af90be181ca9590a310f2405cade849b0bee11bca5f4395972e17c41ca8ba89cc3027448290331076217c42d830906165b5442f800f0b7216f4730846f08ea028480b85f70c0e1824a958ee90306428c43d94fca0671d347dec609172e31347944e618b7216f423a8c9b97ba17da482c09d10be24141818f53197e216c7a792ff001e5d5407e80c5189e194c01c920b04c221bc96283d909ea146c3c24905920a222c64d86af0d62003cb5c8f3f1cc1326e4828c9b013a217c7de8d5f206542c6159823ea067217c7fdd75b001d3ef644595b12c850fee14983fa9edb0a4c28d4d6f90be46ba5c1c5230941241604e8ac5120a248442c8b8301fa226462783a52e9e3982482c90512435a4c490490590be216c184830b001e22544828dfc9937326c04e885f197e0c2c1848937001e13f431180f52745326e49b86a30f7651a47de4c819ade46aa373c459081a49ba04ec09d156918c664d889088d311a46a7438da3c60e7a04ecabd15662ae404e979681ff5a0c55e409d813a21943188d1119023d1c1e8835b0396074c3738749270a22ec42a95d701fe4fd4b3f80fd0f8e1b6424a800e81ff074c0e580ff22161ecc7b6800f071a00e2640c09d0dce34447fd8c8115722af456288bb0e9240cc42a88831f5a2202819c571205a270cb954ffb8e921a8c07f87b3305622ec3a482ed1eaf404442546e78dce5cd26f3c9b91aa11b9e7fd809d10ca18c449b946d1a221a8c3738b2316722cf4aa694972b2a0ff4b56830b001e3d5c6e2878b1bcd1b9e4328631013a24dca3695372d5a0c2c76c86a32446027443286312b2a0ff4373973f21625d1a373c09d0d4640ccaca83fd10ca18c449b946d2d5a0bdc18586e70f163d5c00746e78c5e4eec99986e71141488e911800f0c4a13f47ab85f7216303d48685033813a344491b4f5789fa37f47ab8780813b027455a4f6d892a578cb89409d813a2af455c8f3d9cf22afa640d64115f1301e5988b2d16422cd497a8b2e86670ccc1d249299e7a2bf22f6d7ef164d0e56a908d00813b219431885ed072a0274470c3030d62098ca4895110ffe00e407d83a520664b1204ec5ed10ca18c41818c0710aa4e4c0628f55072a219431885ed06062384bbb8c0710aa02749c9892928be031431280fd082600e481383a10a7e41c417783a9108e2114559887b1eda286c02e8c811b2924a60628625216201745598cd1095a2af2062c0fd1cc2504c2fb409d980e21542f6839510ca18c41819431272603f404e8f5504c217dc27a950e813b219431885ed060623841ca9777180e21549c980fd06be1d3c443809d08265cec1d08625156624a477e80c5002d24a6345833300b6024c2b8905b138624a47b6cb3d1b662cd204ec8650c6217b41818395180e21549c980fd06be1d3c443809d0bb1301e2f683952eee2384432863106065244b5e8c0701fa596c8e6885b006a02747b6807d2c7e21ccb5b88772d0e0bbcc11563f86065244b2d803501fa02747b6805d2c7e0cd2668c57119a15af643286310bda0e54a4883032eee0d7ca188c0701fa596c01a809d071a3db4aa9805d2c7f0ea45598d9513722944b1f565b81fa104c01c83a120e22fe21c6c0fd060600d404e8f6d0666) (ReplayFast.packedGroup 6 0x216c17b830306de1d340e786db0f16548455e8ac1157e1a541cb888d21df29444ff933d15690e5e5888b010ae21c7c8c2436fa35e54845628397157a2b0485984ad06dd42ce55e8ac1157e069e0d38e02a00302742fe86a30bfe429c86891ab2c9630ec27e973b001d3da6917842485eb02742fe803501f60bd442a85f70bf6429c8b88515028a3afc6f98e8b8dba0a4436c42f5813a17f417a8df3a34a2af217ac09d0bfa37cc17a8e8b280e03ecb9d80a70cfe0552745c09d0bfa37cc01a8033102203ec095865f126e37ec24d8e8b03ee3df41fe975715623a6435185e10612098c8598783074a06a43c583a90da62b144478a5114ae237cb4d88a318ce108c855829f23362acc7b48a5e9efb37ec07d973b2e8e003a745d7df214d37ee01980352c050bd604e8df305ea54846ab85fd01f65cec94a80a702aa216c342830323f537ce01a809d0baa05cc17a8d7d003237ccbeb814f06c2034c093808f0bf638026f9c09d0baa00d40b9943d01f617f4b9d92950baa35f400c85f710b630ec2ff85150606023c80b887b01b535f61b48f4485eb00d4019881101f61a8c2ff90a721a2096cb259760826300d4a3e409d9be604c4079862505ea35f4685809d158a40049ad8abc813b027417a8d7d10be3b3409893852c7937ce17a809d026203cc329865110be37cc6be88bb1d9a3bd4b71835b1ea62f8c73185ab007237ec42c8307001e13f44f6969f0a4652d26fdcf4f14362004172800f00fa3c7c7be90ef056e115a6f9c13105ea027442f8d7d1d9a37ec3a4982a9afb04c4b5c80f299fb01b41914c07857a1e221cad7fb15f104c604e82f5072a04c431296ff11763bd4329951705ca33d493789110a4a3a2a4ebc30b01fa00e402d880d024a4c1a416c5cd0b711b9e4fe8bfe834f37cc5ff413185ea275c45d920d013a1dbc1ca86e7082e217c77a8c07019e20b4006830910b606740d38f47158a33f41fe840d0816029401c86cb0b8214f42fb8baf01ea188c29288410e26588c55e8ab9232a2cbc5538131151933f656288bb073e0e9c1d4946d20e252fc28e84bf0a9621043898ab326b62cb46be8b36905b22ec77a885f001e50bc42d8cfd081a102c4164cfd90be003c45d923924de029436585c10bee12d48919792980f027445d8ef510be1d244419413086a10342058ddd0072188c67e977c93af483404e876f072a1b9c17a885f180e30eca3789d70d4a003c07e973b0bee102c28b826728da21ba4ebc85f1876216c18181d50db6556c5cc4395a41a0bd404e89d727ae0e54a1f885f2a27447c007543f8ca61944a9a9754a7af027442f9513223e4f5c3db9789001d275e90682f5013a217c4eb86250ca2194ca9549d793ae483404e885f223e50fa4ebc09d241a217c61d89d7126e32fc18593d70ca6194417a9535013a483442f8c3b13ae24dc65f830b27ae194c32882f528da00e413085f10745483617a8d0b0dce226c1fe94112aa11b9e17a809d10be1b9c90683d11da6510c7668c072a6e50fa906c09d05ea217c90686251d9a5bfca9bc09d10be0bd432986510c4a1b9ca95d11f2a553b361b288bb1d9954ae01c840b04c25d5400786af09fa33d43c453818d1a4bba906c09d05ea0d94373920d2702301c45d82ed0e9e563a9c0c09d06ca1b9c42f8c491e8a1d3461d85cd002e504c205843d2701504e04e885f18761dbcb9d9239014a1b2c2e085f7001e03d4a17846f0c46149436c5239806a00cc07d8ceb04ce145cbcd520d813a0bd437383650ede217c88f920d2826005ca1f874f247150fe04e83f505ea56c4a1f800f2a275d5407e840d0816313c01c543fa85e377aa09c09d10be447c17a86e7189232fc45d830b126e4f5e31193bd81ea23fc2fb520d813a217c88f82f50dce0d942e68cd71e8a16f41fa809f001e50bcad88dde8dcf0d944588d0907ae3bd45cb95eb05ce1b9a6afd3d702ca5c6a17ac2f51745335e3a78ea4818b0c0c42d911f001e03f40628653287e00e402d832f101930ee3538d5e901b335c1d243958d5e13f4a8b880124190cce1d48c3a85eb0e54ad793bd101a027417a833310be0c0c42d94132dd2027442f80cf0606216cad78c9b0ede50bc359819d034e3a84a87887d10fe149428e94e79096210415982eea85f11e423b93d0a8275ba435397bd25294ef604e833310be0c0c1ca95af13ae447c7a793bd0ca2194c5628ab3157a2aec00780391a66517c130878b10de504c3c2480d813a0bd4199885f072a56bc2e68361110e1c4c3a4942f158a2acc55d848d26b6203459b542f8606447c7a78a1b209301e40074333872a56bc1998ac520922aca852d3cf11450cce5588ab306665ba417a83952b5e027456285cd0032217c2dc85bd0ede4bac04f80a10bee03d477481830052036c2928521067e50bc3a492950db10cce17a8395214a2acc04e89d706662ae4a898ab11d32539aa89cb0114ee5eb45568b35152654464289180a14b0e54199809d13ae217c88f82f5158a429432886531572544419f94e7156554462e6885f223e221c4428039106609848e18b85261e003c04f85bea9cf50bc5738a7f15ca2a6438c8131836e04c2a17cabb14f62a549c98d05091a06dc1e092a114a1429604e85cd10be16e42de876f25d6027c050945f001e17dc35780f52a250cce456892085eb0e543a782f5013a)) (q (ReplayFast.packedGroup 6 0x5ec445c8ac5082603ec0a291850d122ecc85385d5051a0a2c1408ab1074a3a6442c878315662aec92c94452b99461623982f5013a4a9c8774bb3813a22e434488470baa1e2c5598abb1a6657325c9c09d05ea4a9c239816f2f6232643898b931d422b1401c87ff15662aec246957313ee304c5d5cd9f15692e4e04e82f5254e11cc0b797b119321c4c5628bb317260bbc146828b050232bc1d18ab317562aec24687952aea29447934b93813a2e4c04e88b9108e1e2c8bb8ab3216e0fec26083a3175717cc01c8ed109462af455f87ef277e2aea260cf171756003401c84c11da12ece23982f5013a5ec464c8ab3013a4a9c7be80fb0e26429c81385f705ee13647428abd157e1fbc5d9914f8ae2461264cc16f05ea027445c8c99229e104c01a80fb23f6204c6fd88e1001e17ec85392c52d0d47ee18194af0ad24b141d293db050e429a8a7c09d05ea22e464c982f060605bc23992a72e7640c48a78ea1007215043ff90b7214e0234aaa514f8606147c42192c52e261f6c85b82911fb132660b782f5013a4a9c45c91fb229e0dac44188571932104c01a80fb0bee429c33d94af2a02204c3be828b074924ce5888b01166a2ab4549893314ed47ee0b7801905ea027495388b90baa220464c83fd082600d40b9814f01a617ec2ff90a7011e3804b438f1f0516214a64cc857193240c6177828105160e7a64cc85719323a8401c8541214e41c4a394ea1806a3df44094c99a95e147c2b392bb22e105be17a809d11721d3c0f5801702de1924325803905c632641af8889047e19c415e884899330bd404e92a711721d3c0f5816f0c92192c01c82e3002e11cc9b682e30c9619243a792a71172326444086711092212c94c8ea104760c2414881da99330b8c3a788571d42326428f91fb10ae40c41d38261216d05be04e82f511721d3c0f5801702de0b8c99e835f260e090299ec2f502de0b8c019809d11721d3c23992a7267a4db6905884921df1544877533d85ea05bc1718033006e027445c874f03d6005c953933d11024db49d5929904764f5e14890a6a75719ec424536d85c64db404e4bb396162b7c54e8b0717662c429b6c74f11724d6e33d884aa67b0b8c3a788571d42326428f917123f703d401483fb12f53a86019803705724a641d3839f047603d42ed416f813a0bd445c874f03d64a9c0b7830306be22248fd84132e763a84983c1cd214d47ee01a90a70cf60ba4a80416f813a0bd445c874f03d6005c953816f082600e42ff90a705d21504143829107f608ec9b6839e82df0bd43a7809d117200d40b7881323f619ec906c84110920a3485351fb81f61d3c95388b9110217fc853885705d2210c14383fb074905be04e82f502de45de3dc90a6a1df2ad45628ab315622af455d8a9523ea12b42468719275505be04e82f502de027417a874f21de0ba485350ef813a0ff445c885282df03ec45c874f03d64a9cb9d80a702aa05bc818867f11013ba615888489ccf003480b447385ea0274239864b0c9200e4b7487b30d46470a239c2f50e92027495388b908e6399c01b84132e7643bc77485fb0bfe429c3ea91fb0a820dac140828b2f2a220a877c749117217fc85387d505d21502733c09d05ea11cc73390ef22ee17ec2ff90a71c0247ea8bbcee90e924a9c45c836b0072453c441885510ae60a407a87d5178a176c4f3839f0cf652ca774c0190e924a9c45c85d5305e220442a8857305203d4a848ee9178a034c2ed89e7073e482c20982b10d062122877c09d0e9222e40f5801700720b8c64e85ff05c61d243ea80291932073c94c823a9ccf442c3d997891a3511ce3a4809d117200d401980fb3052220423988130bfe19ec3ea884088e7442c6fd8d1a87c711cc24d42f5813a219417a84dd17462a541f18678949f2b445698ad7098a2b6a1f1c09d10ca13745d18a9506b622f4079864b0c92189487780171cce296c8d78ab307c659642b8917687c71a8c1f18a4f241a0ac4ac9845902f64342906c6a308a611440bd82b3055a43443c14a4f882a2044527845087c71a8c5e583e309ea1ef4a0e518f85ba2442877c5a906ce05f42ea92e10e9a00627f9c36702fa463a7e6c11f08b1281645e836730292486351825b21a21e1a43bc5d5235a1d4c440436f915e248217ad6b9013a0bd42fe8df285eb0dbc04e82f5140a17ec8538fcd00325a347f9940710ed3f361b2874d05ce073c2d48017048121dea36885710aa22f477b9493073e0a044f38fcd10ee1b6a5c7ce8b171e1b62502c36f280e28127f9c35b1cce59ba502c09d214e17fc2fd82f5117a312400c85fd06de5cec8fd968d2b022b1450291af2a422b04b02855d1cd1281656291af156a2af45608abf2c0a2a5452f8a7b267a3fcc9238013232a27f45028643187a252c44790c31f250dbe04e85fd06de37ca039c073161124de5378a73098a29b21b7c09d06de0bd2283c40d2a690dbe49b86a30bfe429c868825b2c9646ac2f9979a85eb02742fe8df3013a17f417a836f10aa215c28390eea3f7074cb0a50ef958a2af45608abf21de380a283c09d0a0e104cac990c58f7e429a283c937013a5cecb569713218a003cba380f521a2176c28350c589fa429c83891aa86df02742fe836f1be5400684388a2872f4314573436f86de0ff4800955086df027485390010bfa5cec61d800f0d4a) (ReplayFast.packedGroup 6 0x3cc5d18da58d522f643038e009a0b1f8c9cc4ba381e61d1c33c885d0c12216c184830b001e24cc5d18cc9972e11d42f987071752203a5d1c0f30e8e217467581ef0e121f7c5d14ca995ba2ece5728ae90d1e428a5d1cac110762e4e5598ab9157e2aec34792ee940b2bdc5839529226d24ce5bd8dfc906b1c3494c8706906312f44e7800e8cf303cc42e86a10e7e19e461d885b0616003ca5e870d0e0e4f44a1281ef0a8e13f4407467981e61cfc350885d0cf223144188037107e03cc39f885d11062fa42ec836122763cfc97448318cf22314b9d882781e61cfc42e888317d21a842ec83612276209c006901710b6125441a48278d4212f44188bc28cf303cc39f86a110ba209c41f80370cf224ca49bc5470a861c1a499c60728d24ba241fc7090a961c32413c82701e61cfc350885d0c0e2e5c42d8e8b106b126cadd942490635ffc386482781e61cfc33cc6a11f7907ae45c874f03d503ce04e816f0c8e03cc33c885f0c8e17242de951f1172220444292eb0e921d3c85385f72076326c06186890ace20d441f930f2f32216a33cc09d02de191c07985fd1be6217c61d86470bfa547c25192eb0bfe429c49085f701fa003c94a846f1d161c4c8598ac489d324dc53b44dda4163ba420944c38d2a1daa260c7211b4911cea01880c87f71c8491643e39c0e0fea1c6c64b1ef90bd61858ca882df027443282f502de13745d18a951dfe19e20b7c09d05ea05bc1f183031e8e0f441ad833708e6130400b8875074a478c3a7838c898316a4502874f003111cec108f4687c705bc17a809d254e0f8c206840b08e6326400c8ac51d8a00e455984c10ffe45dc85244c1943e13a46828abe88e7027445c8749007211cc5c9854087c70bd404e92a702de13040198fc507c632644998ab309861f7c4008a1f09d33a1455d95cd2ae627bc5ea8cc11569130e17a816f09820f8c04e8c99006e00cc7e292a7156624cc26182e51172209c3898bb309d21e2c6648451067e39b468288311dbe077c12182c09a0b55743f795cc99931e2c1d48d04906320c455d95cd199255ca682cecf209d20c659b8b0b27822cba274c2e52b2215a4274482785ca22e428f884909d31a0c48843e385ca027445c874907c6327415c946d12220e7c0bd88570faa3c0c44044c185ea0274953816f117213043ef84e9193200645628ec52f623a8401c87ff1a0a209c41885fb28da5f24228817b067e00a47368ed104862acc76fce851d9e282c7c1876a9da35e0caaf4d0585ea027495384c102de13a445c8c9900323b14bd88ea100721ffc7428ac50fbe11cc2a0878b20e2114419f8e6d1a0a282c3b58243073e215c76f88809a0b27fc55d8d052ef63b3e55d8d05206139b692c8b2e89d3027445c87490b52005c1c6982b102611cc64e854128da3bcc3ea44c185ea0274953816f11720f8c64c80191cda1c4c2748ec52f625cec0538ecf007242943c58837216e13042fd946d073e114417b8309067e003c70c8ed109462acc74290ef160e2cb4aae914ea1df573492c87ef277d42962b39601214d3b16b17864b1fe513a62fd84e910b25ec4a418f7d007139b604e92a7117216a4bd8973b014e3b3c01c88e18ace238264cc8b90e9e3b140f5801687c7027445c87490b52005c1c688e10ad251b45c9884307c60bac4f381d506120e7a5c9c7c9214d0f8e3a48e8f07c61b6a470c84908e70bac853438d91720d949f3925682df02741c68b93060605bc15c82bf073e17ec962416f813a0bd445c847302de2e4c1c68297254e32641fe82b1056e39b438988e1214a15a441a92c52a1e09b4b3281ab158a3a1455d8ab317a227dc5d08c1314a6229455a95bf18ce15c4321932f05522e32852c2f5013a4a9c1c68b9308e605bc45c8c99056e2384a5990b7056e0c0c838886f27ae3f62470d49111c217ec35792c510de003a736c51f10864b14a87886f0046461264cc09d1b6e4b142b48c989b6f0c0c6f7839f01ea03f48f18fd8943f341450f8b2c97270e3417a809d254e11cc5c987df10022b145598abb156a2af47c193c097272e4c9bf8b93013a19ac5c98625071a00dc26182f5013a4a9c23988b91cda5b9c5d9c2610bf636dca5a976101fa2eca736c84910820ab416f8db7216e1f6c1fd85190a460e7c437885906124d226dbc7b71e3e128407a94fb17652e4e1c6816f05ea0274953847311722e4c3898e6d158a43bc1fe94b30f1645dc55990311b6e2ac2736cb930e260e3401b84c302de0bd404e92a708e65cec64c95a717662b14559903114a239b4558503193e627fcab99570993322e4853825305be211c160907119312e4e1c682f5013a4a9c23990ef172536de5288b752149326677281f497673e3c4f6800e972722e442482df214d0e360b7847305ea027495397b119322e4c1818bb31b6e104cb9d85fb0bfe4b141c696149b6f209c06080350986204c47085fb13da4b140079687214d2ece04e82f508e605bc5c997b119322ecc2b4856700724b1418180fb074a17fc85391e304b638047ec4bb386064a9c45c8bb31b6e104cb9d9031108e17ec2ff90a7230b0a44b0a4db7860622e401a8db7028a1a242fd85ff214e175443f8e012c2a071cbdc4db781f60c0c81390a6976723842fd9177258a211cbc48db705dd2e4e5d987df1aae2e4a5d9cb93013a0bd4953847302de))) (q (q (ReplayFast.packedGroup 6 0x3d9a10fc0f31eee087a1c6c4bd0e0d087e079821f0e7e04c42fe85fb214e15b41c6839b2d0e00e4838925487375b3c00784fd14690e36853802301e6428c2fe80331bf60e3400793e9028a0c2c04895b30baa1a2210fc1310bfa03cc42e85fb214e087c6d2973b1de6003c3df84fd0072202451a421f81e621746fd8ffa826303cc09895af043e1ab43548bd901fa07742fb876f006e13b4437421f81e604c43a183f510ba087c004800d0612348c1cd80351006339441f870703da065c0cf94a10032104c0558f471176212421d8435085e22241d296390bb10e6e079885d02621d0c10f83092b5e2e8c1fa421f81e604c43a1885d043e200c49b87070bee12dcbda421f826256bc1fa80f310ba1d0c6d2840d01f60ff41cd85f70616003c23a8be50e0d04c60798131006e087c35586ad0d52003c07e85f70a2e3f143b7886f8c46099c094886e9f8b04c410f80f30d5a1aac00780fd0bee145c3548037006a0fd4a34886f1e2e3bb42094bc189f6201c5e0421f843e0c2478acbb701e53bfe1848607172e51a470cc2570749087e1fa813101e6217410f4e01806e0e6601a8412843f5d6c42d821f001d04c607981310d5240ec0eec0fd2f963802098c3f50a0e0e640798e190e7e1d1c098830901e6428c1cd97510ede077270cc3f502620c241cc80f310ba2e8e6d2840d073524ce9c98ab0873703cc851947c82630fd428380f307ea21749d080f307ea04c41cd84430bee145c280847512665eea1cdc0f30e7e0e641fa8ba301fa0e6c00795b117092e8e079873f07320fd42fb851709fa56c43119593024e4fa4007413187320fd4079885d1b4a2e8c76f80fb01e6428c09885f708ea2e525d1c0fb1745369641a8c87175e1c225d1c0f3214617dc79f851709fa188c0078127061619e640693e8873303cc6d283f501e63ddc1cc4443857e203a1ccc85d2eb6110c42d83990bee182433c800f08ea5eec15f8933857642ba33cc933001d110e42e800f10b60e6430485f7126611d476f43f581e60fd43a195af2e76110c5ec8ce51eee2e8c33c444387ea56bcb9d80f30e8621745ec844310061c1c25b8e19001d110ead7973b01e61d0c42e8eff11762e8c1848d23007203ec1d0888306ce110ca0d4ba3917656bc079874317461dbc91c803905ca201474e4eff81e61d0c42e8679001a0c24691803901f60e9c0cf93888cf356bcb9d80f30e8621745d1800f0cf211d467585f7100a03d43848623055e1494772c51d1089332623a800e97475cec77993bd1e3d19e6ad7876f01e61d0c42e870d0e0e201494c826701f6428c79f83a287eb03cc33c8fbd2e762e8c1fa80350976581c78a85cd01490fd60798f7701e619e47de8ba32e7640ec7728eff07ea332277fc0f32b623bca772cfbd2e76217439f8c3b297a3f1476f4ba381e619e47de973b207621743b78ba3006a00dc8528eff21660c24772883f0e8e0bc472597c924de0d9cad984509dcb3ef477281ed1c9542ce81d80f3001e0fd45b9c4b716e5429601b876f10ba1cfc41f90a528de1b6c36c81970a42099c9c850a5900e3e3c7ea84b7001d40ee5ec80f297472e8c7bec3092a9203ca5d1cf7d01e619e47de973b0ede51bc8189599247200e4851903b0e8e5e3472e8ba3111940eeacc885d1dbe128c5c9978d1cba40ec73b50a386062eda81dca5113e6076c81d8d07173a4c24246978aa0770d940f782e1047140c642e873f0db61b6476f846f0a422e54007946d1e193df607986791f7a3df47e295b11dd13f167de8ef321a203d494087770bed3ef644d8f03916223da725d78d1cba56641d483d111222e8e5ce848d1d892e4e57d8b2516164ccc5a1467981e619e45c98ba32e7656c41fa8bd91e063cbc7254f7786125522781c0f317262e8cb9d8bd90cf20fd4ad88ef31c97332470cc309176d33263b7800f297a11ec28b8623250249a41334ba381e62e4c33c860728d22e8c25d8f151c962f647814ba38c0e33243548ba299932e5c303885d1902216c7008309172a3864a5e97bf19923b7a70cc85d10b60c24a5e94be972703cc5c988590d561ab400780fd2e76409c5cb4b93972619e40798f032e76386425b800f172a552270cc6791e0603cc01b80351bfa38641fa847a9e0703cc01b803510ba181c250885b06120c2c5ca97e3096e386491b4eff9e5e3204ad84929891a24a25c9c679172656c477f978d1cba3d9caa5872b156639c4246884d1a613bfe0798ef39efa3ba692a80389dbf1c3438382bd101d3b4642e874703de1c326fec85d2ca136deb678f8e972703cc6d28b92974738045ec4b93990203cc42e8b9710b62e5418482f70c12181c7008679174651a46db808f003212845c98cc90dfa1bdc23a8ceb0bee00cc129950903060b04146889d10f2034c41d8dfc9d8b4fbc57e4cc9972e320423d85f317525eea5c9cc8101e621745cb885b172a19e45d190eb0c0e51a46db8cc9284a33ac25182531d8a1c243ef82b3052a1e2c5c94ec584a60abc14a878b1726424c7628ecf95fa1f8c57d4ec5a152341c7628b0d151e2cc459f81b70d1e1234ab24ec58fc62cbc24693c31c4d2e4e5c98ac09d431c240f8819f2eba00e2736c85d215e3ddc0cf975c9bfb37f47368ea12c4939b65748e991cd93a863f1953c9bfb488c5c9953c9903181ca348b970c122dec12d8c809747) (ReplayFast.packedGroup 6 0x3eb4441439b81e6217404881d90e86209c1cd84739a4600e21cdc13101e607643a188bb10ba024441388350736196c25c8da511fe2ea4007439b904e5d641c9c80505ca344c28f86771221076604881d902a603ec1c9974701e604c47de864b10ba0e6c39f885b061633aa1cdc091026207640a980fb07265d1c5bc814702a2194c32580f310ba0e6c65f830b001e13f4239846f0dba1b6480b90d120e20d94940844f0ee6312a239cfbd10ba1c34a12847b06ca12547a2946d0c4617642278127044603421cdc09103b2194c098839301e6054c7de864b006a18941cd84bd08ea1dbc28d8dd087370244079862510ba358a1c9c09103b2194c09880f3073600d400684bd07250e6e0798131012207640a98fbd028e194c325803307361d1c39f8e4b237a5f241408266873702440ec865301e600cc0a980fb11c20c2c0988fbd006a192c312885d1dbe128c559876f28de40c4acc978d172639744508e6b0fc655fa15cd1e30749076609881d92822024407982b907361cfc2398671178200e2338c0f3012204c40ec941105720e6c39f84730072504439f84730e8e21742fa439b90ba209c41a8ba30cb50ae6079941110ba192415c873f08e600e215cc6491b4a36dc32486712eb10766098809101e621740ec8fbd081617c401c97b31dfe15248f7882683b303cc7bb80f3214624a439f87d3018256643a381310122189442e81d92f1a0ae45ca800f01fa2eac3288039101a0ea44488b9d11420e6c83a4bab8cb63d542fac1f32ea50ae60058b7300720ae4a5e865a83b303cc49487470e7e428c0ec87d30262024432480392efe429a15cc40b057211ec2fa84f12f3524a60798f7701e6217404888271b4a00e40f582f50ada04c45d588bd125211543398880925304c42fd946c8263024431280f310ba04c43a1882712520c24691803902a633d4750492981e6217404881310e86209cad78625214624a46d184a31902194c7368933987a24ca736c9c3156a56042d04c819b4a19c401c492981e604c485195af012224a4019864b0ede3cfc13391bc925321743a188271b4a24a40078039175307ac17a492990ba1d0c413800b00722eac402856d1172087c42448278a921534383413181e63ddc4138131012224a40a98c8103b924a6079809110ba5d6c00780390bfa196ca7b85f117522e5a437c5232ee5209e0798f7701e6428c0988091104e1cfc43781dd08e600e407d892919d7003c27e95b10f02030437b89ec974712e4b2b486f81e6209c39f813101220774bac8473a4aa202413087890bea13f47b6847285730ad415c90ae904f04c404880f310ba21bc4628ba310b60c2c5d58653104d2eae32d94bd10692e8e4378131012203cc42e81dd1746196c41a8da52eaa52f25d1c1dd10de03cc851809101f624a400784fd2b625cf2494c15102a64ea247fc65b295220d2470d66d074d21be0798131012221743258da52eb219c40ee46758baa35f2338c80904c21e2417a88fe8adb0acc1578708843f19c433a888083d70ad415c870883bb5b540484131812203cc42e80372ea615242a687070e8e068442d409181e604c40f586ab0d5a1aa404887431172087c0ee880311c1087e35486ad0d56087c0eec1dd001d087e2fe821e812304c407981eb0d521a8435686ab10b215b445e88f710de03cc01a839d001e03f48e685ff1e8e0064b468091303915b607981eb0d5215b4437c1dd17b115b609885fd01e607ac35686ab043f00d401b800f08265cea0f5c13101e607ac10f87431172200c2b3920c89431284554421f9efa087a250cafd2afe2cc45399181151d0e7625d951e843f03cc0f58131043e17f442e839d0e7e1f4c0608b732ca10e7609885fd01e607ac01b885d107e24dc2fb85fb214e03f4007839d096e11ec0f9847d158a12840e786db0f16223452889b917562aca276c9f30d8a0c54493442f880600c210fc8072fb6429a0f5c13101e6217410f8743085e07ac0068d23007210ee07d92fe83d704c4079821f085e077400790a7087633ac23a81ea887722e43a1885d05be10ec68941eb81e6217410f8743026210bc0ee839d11721c1c41a870d0fbe201407d885b034222040f5867f014e355c0aa443b8cf62202217c7fd214e0fd612d87b90f050e4e184800d001200cc206880f1cd9087e7be81310bfa087c079842f0e7e1f4c3a390a303b20e4c853977f07a600e407d843a873b52f4a8f4393826217f4079821f085e1d1c39f90a303b21f4cacc871307263c54562843b073a429c14a82c3158222345298e2f14a227cc1fa881e8877077400787470e7e428c0ec85fd0fa617dc23a90a72f76094cb3283a2872704c42fe80f32146087c39f95990e8e1c4c1d48f15072617dc26c8ac51122294452989f31c5e28341fa8ac1103e567c5da8abe885f087c09885fd01e6217476f90a303ba52f4007846f08ea17ec2ff90a719d617dc04780331b4a10ec74587d3085e22f4bbf946d1dee0762217c1310bfa1f4cacc80f310ba1c2415990a704a6428c217839f052a0bdc0d581d92a1213b400b823f067e15b456295a3111a29444f9895f2fda0f045548a9b25662a9a2b6cac5112229444af831d152913b61b4953e885f03cc42e8033085d10ee12980332146217415781ef202e1f4c0ec8295085f448c42d43f5a0ea5e941cdc929113e)) (q (ReplayFast.packedGroup 6 0x22c4a9f8f81224e125c1028bdd1d5a226444a81cf206a1b6c73d800f10b2028cb59880d0ce1557646f8476a24f068caaf8ead112a39827c0c1a31d4a217c2e28c0305b51ebea34976c88ef2ae454a8a5f1562449c55742db8b8a557402741a3aabe54fc3a687470346534c75688af0b8a217c23b85bf0b72027c05086251ece180c0118b7b1f0219642a287af05b511de01388af25d6467c5d48603112a55cc7169673235611dc0074e2d95822afc55b8e2d157138661848e18aae7225497588b110be55d416dc30d2ce6003a0d1c7472abe22c42e29573009e3ab45ce81a3238231b20d1d5731d5a1d1c2e2804f2abe21ec44c968510b2073442f801703462e7452c88b12a7e349c01981f9046e0b6cabad5211ed63ae4a0355738e8e1d34aaed55d04095596b428028840b171442f8204aabf171442f9021110a2e8c3a6874706be013caae8205840a31b2aaed54b2ab700d40a88cab291d552e052800b0c2a1272a9fc74f115a4082027c85f0b36022c027800b18da5c1c2df4ba98ba62ea299fc7a1267d54f63e18eaaaa6f2654667924e979f173c2d64275836e1cb43cf8fa883fb129c2558b7083772f3c40f935f04ea07f40dd55358e5e4a8aa95c8af2a1f22741ef8eaaaa1325744e48c97064a0bf446483bf11d11a7664b82fb0f5a1a744e451f9878247e2a43d071290d108e42e874711050b1649b850081c3108c21282c501c1301e81b8c06aa07216423d55018d1a364aa7dc4c5163553de0e68efca98b149430d54bf846200a2581c5730ae22c0aa5acbcb2fa200a2a55c1ef05c208faa49c2190e1952465e594d10051520e1a582fd00be0c82a3ec35b1f0d51ce04483610ba6048c06d54479eae00dc159901110813d5e2a08f56a1eb26ec6028ce713be135c87a8668a88b0f9c458889ca87f22bc44e8611212150be2de80a1007135a642e8d68a8570c0c19b92c701120a44014541b955e4de454a54138d46434436f81d303962f1ca0e54078c061834566862b159d3cae3508f2a8edb09343b65403a62e52ac5288a8d2d2a2a22524c7b91492210a9fcc1d30db54fbe3a09006a01304b40849008a7d3073c5e253e794fe0d4c53142c7858e23d2754c52b1d5220729edc6a129c54f5e3a38d989fb357f47ec53d188ea12f29e1c98d0b494f063e48844a77f2c0457e8a3d15ed4ef6350873d0e0d4ece23e8590a75b067c0f9512595ea2b7454d912514c94eae347872923b54ea60ee8b34a7431ab450d539983a21b829c9c28304cd4e460e8835d06690b3e1678793103d4e263c982cd103d4dfe02e921ea6db1ab40f6883ea69312344de4f5b9eb62d143978b309eb71cd47ad533d95ea123459053078d424fe2974cb39167a380c59b52bf978a073c0144cf7875a2e2a294c47527650fe63548747105902be51d8a39148631ac6028ccf13ca39646ca913720b6198c3328529015d04be3dd8cf71cf50486228845728da2f2c149812107f102be09780af22314aee1e18b8ca5631c8c59150318e461cbc5964fb79f6e35e2254c561095235e48188666a53b353459849c7938e2bf294ac723257d46265788afd23122be2482c90515e949661758842a47351744345185a30a17da91bc343270548b68389446a4472cf455291c715a54836b4e8a94a3f7014c00751ef839e08e28c2c54308ea4bfa8c1c1cb25613ef67de8ad2a2ef1434331514f96861a3c59a512395521ca455150ef9572297cc088ab0a1670fd4a28504583a64112858c6a31d1542be58293cb1641429617481cd048136862a88da0a077006406850358d4e072436d503182ba4a0a7fdc08706793f161ae94409f7b2a941db8b3c9f5b2cd45568d8f15253df607c92fe9edb522c4354f5b8e562cca5b2cbd916ca003a79fc6d1018133ae675870a9dff1e3481a88669d431aac5b980389b6f1a8424b8c3b1ff52d065a08b3316922a44750868f1cee1ccc6db8a509c9f05c47274ef38ad62112750cb4116661e545a44e6daa620c82725c1ef299936de4f98c6b0d8255ac0db8aaa9ac750ac28092ff004a4eb2691c1630849344e18195e507b20a0c1d24d0588ea3d2a675c6ab09793206355885a98ff174c6be41838246060a625c56113be19a25e0c72d1a610c36005800d061a3d3a5d5c039253242c25d4c07b0b352d760438361298a174c1b08b5d0182221a5c9d66b14a2257c5c98a948d9b45343c2914d0d9a1e225d1c5d323592e761af8bf697270f0418e49d793e215848c149298e423d6a437c307176d20b6404929c8cef2f0c80b81d5004e126a2d6c8af1101137649b847510690e6e079886f01810e4e42e84b9105a395217acac92af22b4456a848d2a05087e404878883bb1a3c9cc41d981e602440ec86ab0d5a1aa40ee80fb02a619da0eec0f303ba1d0c0ec809110ba087c17a88bb17c6220c440836717b2176432885ad13ad0bd610f81dd2b5e03cc3a181d90d521ab442c809110ba2f6407e8671006e20147aa880d1e7e0bd43858c8707350bd62d985ab00b60cbc443421f81e607743a180911172087c1c997b0843f03cc42e809103ba1d0c10f88b90c921374494803905ea0ab4689492981e62f640ec48ff94d6341453841dd81e6076435481dc8ce3104c470439b856a0bd20ecc0f3026207641cd80910c96194c33846778066003c18588e08ce322ec3a1885d18fe) (q (ReplayFast.packedGroup 6 0x26e42c48dbb0ae62b6c0ec8b1e973702446b4838d0e8621741968be30b3a2e6c5958aef16022cd4b1693df1b3e26d44dd8c05199e262c5d089df1b7644dc3318adb094613240ec8da3163e453c5a188a10bca1d7c35f4b9b8e8621745f18091065a0e3499e8b9b14a229544dc8cd313ca431c5594b9b8e8621745f18091071a510c1c78da309462e6cb078dbb15ba44dc246938ba716270a5cdc59d15a22b24abc8b9aa8871d0c42e8091071a22441d4944306060cdc02e808300f22f64664945721a533266d187fd1eea33247b9545790ba557c668533d8b3a2b8c5908af51eaa4cf46dd8d9f159e26d44dc81d913164c7c5288b13114a179444688930a16586aa21c59d14570e348b6832d0bb10e361968ab922da1714b6d8d69158a1d0c42e8be326a60e34515866528ae2ac2515c0910e8621745f189df187a3dac55d83031cee224455f83a91e9e510a1c6d16d0b8a4d4c3a1885d065a02445f18a2b071a52baabdc3fd1bdd52be55c8ab7156a3e642bc8ab1295e334c2d0955f894622843ef8bd90e0d52be4f0866528af059452f438da2da1d0c42e832d01222f8c1c694570fbe52bc3558bb706065c92a57ca2b295d515e5159457295f52bc00754578b8a217400686ab1e961c2425b975f2af6196c5db83032c390e360488a2b22da17143a1885d28ae34145d289370719515e048916d0e8621741968be30fbe515c18185952f4d515e2e2963aa6b7515c58852d99b4612e49a04d198d5611bc68c42b9857214b404897770e864bd4196885d17c62ac455c8a5f15664b5655b857302ca18ac33289e1231b26e48c685888a5b0ae496a92d9158a1d0c42e8be315621d0c97a8a5f065a02440b28ab31f722adc2b9866513be30f44d9888d0bca1e2c2969572a5b31d0c42e8be3065a0ae497a81d925b14d0642e86a91ea6566a96ccab11d32563a96ac32d1571445e52889b91aff2bd499e85888a5b1aa43fe911685730cb455c8ab50e8621745f180911afe07641968f9905722ac45598abb158a2adc6318d81091a189c15584030a5a367c47a89b922c6294444950d395ee39dc57d42b9860622b41ee889d18e257f408e82b89aff56046bf4f55960a15c457a4d7f865a02443a1885d17c635fc1b08d691d82434c55c4ec1960e2bc473797149aff0cb43a1885d17c6176490e955f22da0cfc8698b1114ce2b7c2258aca865b53c442e874311723664196800d0d56346423a8d7f0ffa1c240f981eb0f1135fe048874310ba22e444085cf1b322f8c76081d91afd3b060488ec11ea935fe2948d7e9eab024445c874310ba307c6cc88810b9e2c0c5628f5517c62acc55d8a7b2ae635fc399848d11960ea496c97009eab0cb442e874311723664006888311020244193833103ae4dac148935a9d832aec686c68f157d14a655892d515890cb642e8743012222e46cc8be3183e14a46868ec10fbe220c193832d23c63d54451520b874a0e7c0a5920a9eab0ff41cf96ec9d831c1c38586ad03e64d041578291108514a625e94a1006e14a2686c74310ba22e444085cf1b3260bc5f18da3295e346442c8d0d1d821f7c4028f551aae23827aac875067641c47aa4ec18e1607cc15782bb056a147cbc24d0da9e221743a188b91b3252bc68c88590d16368c44085cf183e02445f18ec107520cec02e8d0d15620ec45624d0d95a22b2453e8adb15aa55e43ca8d0c9d83024442e87431172366444085cf1b4635fa581cec116062bc26bfcab315762afc53d8ac52ae61ccc2468d7eaae73e0c56254af860a5522a15cb15163e1e5458c53df891a2cd29dec48d11953d5619d95e507b2345e2b494e69a1b123439988ca90531234a764529900652ba048c09103961d0c3508bc5060a57f2048d5a31a2e12e4ad18d1708de387442e8d0d0d421d0c36c8829260e07cc456942b11722f8c294916d067e0d847aa86190122563a68bc6a10e8621749de95731a2d14a668688b910ba1d0cad1942b0bb2002c3508be31c3a1b6468b87c710524f7c98381f300663d5429495af9f323daa760cb031d8150ae68688b92b461a843a1969910ba2f8c2cf849700521b6452c975f0b8a21f47cc907128563daa6e4ca67160a372456f4d0d8d42568c42e87431b32345c441846f1a1a0c9c5db4d178d42345c9de55a7806e0bbaad1c6a12b3721bc007558f95722ac45628a5f08962abaabdc03303e555d632785c90b7955ce74d8829200d557e42e888111722ae2aaed5ff0b35552e3a78c02a8870d7ca21953f866e4e96040800ea70708146558035284d28de9c196af146d3e5681393a5074124ceb5a890baaba295a04dc5c510be026c2cd8521093a002c2378f95014a19c60a885b88137014c562809b12be29442e2885f110e0d940d1ca95014734dc558409b8b8a217c44383651562014c2e2885f110e0cfc1b2902100ba068c54a88c5102a07ec2ce80a3063e0c9455d82fd0372297c55c81651e824d94201840112aa242c47a809b18f6444c05941a392662602051c3c11589014e2e2885f2a7e557c45781a31d4a300c05186710c2a180c02986a90d561ab4976859b2cf25b5463640538b8a217c42d954b104e19640a89519097212742cd80530115552e2e2948f18da12e402b849d0115449e3158dc49f0316fc2dc81512a9519c60d1955f01461a8475688951e51028e0d18ea52abe) (ReplayFast.packedGroup 6 0x50ae1ee889d0a4a4d04181800928463c7401489cd00a25122a11c023024e49aa6e8c3dd113a14949a0830324da0a1c75680291fb2049c0cc926a8e1f0c0c1ee836125560cd419b81d9010601e4843828300521c3c292889c8e1f0c0c1ee8361066e01e419a92ab03b2020c8438199001e0a0c01488af11621c3c7cc94230066099c5bd84f30d5e3742a11c303020220342098dee8e1f0c0c1b0833700f2020c95581d910be1734007830310b61c3c35780a102024fd2843c30307ba508a6bfc8b11afe421c5705423a8e24b426bfc8b1115e2b8c4568aeb0c0635fa843c3dd116222bc57188ad15d618ac84394231b89421e45888af15c618ac45683030af22b7c42f885b15d6362c4508ae90d52421a6bfcae503b22b746bf8ae0a3cb262c8f254238606277c9f9c9b323c94d566e289b71d214d0618183dd113a2f9c62687d1023a57f40e593f4a67b2afc972d2b315754b8e1f6889c9dd73bac57b52d98f3622321e6c321063a044c13f83cca2ef45dc2c4525f8026057a7e4c84f05f60bf44688fc924be23e23f0c7e1098144c63dd86a3226141ae602906b13910bce14682f2a55354f4a875279850208ea932c74524c9314617c8c50a39b15cc49251b78e16218a8c5c02304b650b279bc8b51e6d449e42a91178f7e4fca87dc5ef08f5434ea5895eca1470d7c199506186be552cace504f8a92326a736ce6d1669406609486209f43028404f8473001d3b064308707299e2f622d9c8610b66054441a4ebf8c564e9a6e9c06b0b1536ae95488a09aff15cc2468589180a277c8934c73891a1ccc2b08c732565267e42f8dd28ce30c1469394bd0ce11d7e2e2836128e6021c3af80d701b622c48db49998ac21cb49ab9043133e266446f8a2322ae227c90c43ad87fe1cac64f8f11221a4a0c47a88e9075a1e8c8c584269ad321743508fd51abf508c3864cf78a420cecafe85990c352fde42f85a902fa58bc7f980351d7d05fe344812302fd1d8e83881290d5e1d8a484d07102521abc36f87638a4211c46d580288d3b125c83886de8bd70d5c5fb4041987a30142b98891111a162413f81130a2223a446980211212285c60285730b1214444d9848d08fe1eb434e8071008200fc4e487630bd51a7660285890a2242e434e88c88007000c01f85eb041a332629884e697bf014c5594ba18dc62ae45aecc8b157924a6a9b892896332adc515c639191124360a880d88ebf217ca398b5d2996148430f46c59f52413a34dcfd509721a8439f9061032e086c33b452d914a22847b58abf07fa1f7c18186a91f1e0fde7a78bde871b0cb455c874310ba2f8c048833306be222c296838d07ee0d8419690c714be2ac47dc8f8302ca4d521fbd0a30d560c0caa4800f01024734971438d86660d8419f832d0e8621745f18ab907ee0e3455743f781221d0c42e8be3111a0e3c3c58da30d521ff49a084750f010e3652b88df14be5bb434d8ab086670cb4048874310ba2f8c6b4838d06661d7c1fb86c51f32243497a862b14d22b8458c8acc8d8b35a43628ac4875f0ebc67b46c58ebe28ac6af874310ba2f8c1c6809125ea005c559838f14a227cc4dc8ba115ca2ba42468e510d1e1e547ae805d0d8a1cccb9281ab14fe1f7ca70833927a633225d0c75f17422aba6afc74310ba4b62664c307298d2e866b4875f0e8621745f18091065a0e3419983f70c6618d451592f5156617844a383ff0762294452589b912d62c64536848d0b1216446c688510aee2e6e1c1901907012c660488d69071a1d0c42e894714ae237c52a89e514a226e44f983b107fe2f8c3af832d06660fdc97a80171566059433484270aa20b0c15c8abb048212340d585891b1a21343ef92e50d8928ae3a1885d17c602441968d69071a0ccc3af83f724f21d7c6b4832d0666553c3a1885d17c602441c683f7061e28ac05695290c6a18cc3178adf2e2a2b2c760848d14a2292c1ff83b110a215dc4dc896b1b1a0e0c1c0859102160a947d043f795c62cacb688acf14a2292c1d889b912d62c642f089b907fe2bd46bf884d10a236346338381054a0fda58ccaf51626229e2b98d7e8ebf0ccc1c68d69065a024418181d9218e229c595875f15e9229e453890d111a29444f989b90c562bcc58a8b191ca21234347805d0d8a06ac19c490d8c562c7a453c62b28550cce0488d69071a1d0c42e832d17c62e6c1998af515ba2c0457892f514ca059433289df187a251c86990c715910cce5cd80911ad20e343a1885d065a2f8c5d0833315c61d7c6dd8ace8ebf0cb40488b21071a07648638b13164a15cc88b8e7686671d0c42e8be301220cb46b4838d17362e841878333180a26e44ef8a511cb21994331888d1122143c13f875f2e2a4bd46af90fb23b91d7e3a1885d17c602441968d69071a2e6c5d089b914a2224413f83a9136a262c18181d9066e243497a90c7285633242b985e509c239dc3af8ae52c36229a863c6a921453326bf48ae8921b26e45288c0513be2c1c6e497c1010601e45858bd919910cce3a1885d17c602441c68b9b06662c1c48681d91051243656f8dbb15950cce3a1885d17c602441968d69071a2e6c5d092f5218e243418181d9091a2b945368b1502ca474c332805d13be0ccc19b490d891a2b94536890d2c1d431e2c485731ed6076455b4ba196562bbc58892f514ee4f7c0b2866513c2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xe23ebc67107ce0d5c3eb87411d6a51fc1818525292200a4173845908a203240b8958d190e08c2a3fc7d70e820d5c1f3948106691f5e33887d705220744a3f47d787ce0d5c19e80830a4a00a4173824101921162338c3e706ae563c33842198fae3f0c22882e104324a26384883f101d3f0e0a2958d1b491f5e22c845304324ad438446718ce222541f383570fae50dc29295391d5652440918fc308a51f5e52394a48ce3225494483e7148e0d5cace95a30e8a1d0433885df0c2614943eb55a390c222541f38a4706ae1494a52833d066e5f4ca488859297a048c386821908b156761f383572b1f0c1c67d833500fa0a4429280288ce30f9c1ab86712b1e0cd40e194bd2a31563e4308305297a16fa338c86107ce0d5c052814f0286113c1178671066955ee55d8e3f15813a260a98e88a1f31aa401c84dd21f1559635094408faf3ad4ba687d6a51321743a390a4948f291c2928ceca14b22c46184f878e8a0bb411c4dc3911e2b12676c3571f0e2f2cab24a4786ae0c141838a47001e563c6768dc3092e148c85b9491010e0cacad14dc38a4a33b4523958f1c3a1f4c85b8357292200a40438017214933b6523958f060e0c1400783571a5a370c70e8eb50a4a1f5ca488291010e33b43eb4dc386ae125c2918eb50fae524414880872b45291e1ab87450e8256742918a471b863ad4a488087234d370e6e1957a948f1d04291849d0e8a1f4c9448a472af61be4043801704615676292959cab631d043a287d306ae1bf437b823705c24a2aacec7410e8a0c1c181830506ae2f2cace87d31d6a1f5c007949105ce021c00b82310dfa540cad895390a0556c601a958d089e114445b8180ab3b2f2c3a38713060e0c1442b83570f1655ec044808716f600a400b82e7046207bc37e800f13da540c27c80390b2a187c0ba844f07fa054c2dc966126b728ec61e888d26b5563eabd832b060a02245bd808701020d5c00795a32b1e5672ad1c5232b3b00a4676c01719d9563e42b86a9105a009c28c928b08f61c0c00b823caaf71aa4ac7959d10ae20b4abd85252b3556761ab9071066d566e1ab94372c3e582c3ee87fd251555ee1ab957aab1f1d043a28357286e146cabdd4371d5955e6a1b851aaabf009484897328a271ff435487b7108a144c3c0553d8f6e15a44205537a8da103422a4f398e9e174c79c54db8baa486aa67cc4f09f6047440386a91e5e27acbe28b7b0a350dfe354837ea98f1aa47b954af95ee1ca457e549d85020bc2980ca3b13664c0294bd2fb252d51c6005808a9fa7065c0f940018362000492d831d02263f4aa2bd0370f1150ae3978866a847215c44252fb91420aac4524e698e861d1c0c64c5d86c6317254fc5611cd126fe55980f3156e2d7455c88bd157a1f9c38f8a2b156a217c2e48a9f1dea46e44428ac514be2a5419f801300da474c4dd89bf1372236c48d8a511146430c4489167239b43f47c94eb98c9e029254fc5c9115e217c4428881157a2a7c55d874915821f9c7ee8aaf239a2a541ad8eb8a39b22bc7ee8aaf10be22043a6874903193f767ee950e953f2af42c280f3156e22bc42f8885110215cc35a91cd254e1d3c5578a7b29e22a548c08c51153d49b631c8db4a39b2af455d87190d1a16140798ab70ae62b048e6885f156a18e43f38e46a39b2aec2468abd0e321a342c280f3156e15cc4578881110a21dc3a98a5f06be2a54122806d1076232a796d2711569134e39c88db19ce36b479684d2a2e70d6c45e8888a0df60bc04395dd284114b631c8e2b0a593eee35187bb1d1b1b646f0c52120d1091680788af0c260ea49548e8d048a258c609906e9ba317242d64245848a2ac26bfc573156d316e34691cc8c27184c78e470f98b22a72046c35b182101561ee83031ba20234004800b00aa1c3c040833724d621f40138873893a166a387c05518b60ff46e88d7f0dc6510c04688b1115e1c3c18183dd284621d4406887310b63eec20980351e464c3ca6d487390be3eea02ad443011a002c0048dd1115e0c0ca1580551bc21eec35195b31a361b6202ad44300aa37444578f9907ba0c0c04688ad00a20cdc4398cbf1ecd01561ee83032856510c04680091ba222bc42f885b197e378402a8051066e21f4a054de187ba4bec9fa4d7fa886374445688b1115e1c3c18183dd24da217c42d8d7f28561a8465f8ae714de2be45918b172a420594315866513be26cc10688a901ba55ea6bfd26d10be0c0c046885b288600246e888af0e1e0f746bf8de12846017443a807d28ae4fd43548a6f15f22c8c58b81650ae618ac8b95457804e186aa11d443011a00246e888af06060f7493592fb804e008c30d4de198b6023442f94431ba222c4457830307ba37842e280530822478c20983a5006e015497d526da8863744457926d1612508c7e18c5aa8933cec5855423811a1a84437526da84649b4a15c08d07ba37840e98eaca4db0f74181870f288650ac19b887524da37baa15cdd1011a508c005887327b62af2a11d44318b649b61fe926c98b70234004830307ba316c028955524d549b662c8ab69fb3217c2de4e2d9f325a6a6e1c08916f502366e888ad115e1c3c18183dd112a510c936808d1d5a096c716408d9fb20664141800f011a049ca1183370d4a5272046c00f011a00a419b926b0a4221ec6e14dd1a8563744a21c60303b1) (ReplayFast.packedGroup 6 0x1bb634c89c903221bb267bc48d14c917b656783ff0bd904be3519115025e33da6afcd5f0e0d3a0674086daa5df0c14977556586ba56da512d1c9144a4862a62d4c5113950fe3099071287d557e3178a9ca88f128ca2351b38d420d7c0e893ef04820a340e891b2a7b712e49ed4ba197422adaa9cc00d0d4e59a2a89c6d9092a00a2a23c7df1fa93f3683c89370769225e35081d127de313444b95b6906f0f9c63887cd106e3f347a14f579eae511c1774e118d423842a09c2ef10892f4e9a087bb17ce2f4c094941280fb01f400755098fa24fe2a79c6a1202e35a433b84b72b75524e43a8336a4331ce490c548186c217549b8547f8c565bfaa0cc8b118914f0e42a8857242d4e9e45e8c30a737217cbd752ef86060c1cade941c9fe31a8c3d98ff0a30f047c898c45308b20ac4178504f8d461e1c83c822913cd3f5e354873f2bc239ec3dd80550db21454114912e9f2f1d1c7524ef78a4244c2646c4bd29423232733d3c31261131e35186d90db641e44f384c688c71a8c88f8cbf202e0c2c2314db79b6e405a03ac0b7017200f403a4dd7907e1c347f595bb1ccd34561a081b70e361a344f8895d1bae1b0c92883210a22121c4289508999b31645864c6190ba3f5a242c8cd090a2e2a5f0c30307492ede3c185470f0d0e664038be0818b0c0c06283990d522eda062c85f060600dc130880d073e0afc5ee8c6106760cdc88f885b018a075c3b886af0b8a009c7cb81d909fd14663c187890a3213fa062c0370606447c42d85bf03ae1dc435780c5004e13fc7cb4c618606203442f80511e9e544a1cccc6110be0c0c0a591e304c60cec42d86af001e01441d0839900724c3c7444c6190be0c0c7a383d106b6478c19b839f23760e94205803900a2046443a8bdd020217142df94cf209d0cbe962832f0a42166a06bc5d306c2021c06b4ae190be12ec413948e83771c54b1a87a30375249eba692e28453076430c8055152a08a455c438b93e626e4493838b17a108a655981d90c32345444a88ad18c201541148ef715c215cc6668aeb274e29ca570d18715c133360ec861900aa318468a88ad112a2acc1148ef70ae633346a7918714c53bde3158ae1163629a40368ef7162e1d1c87a859108fa39447f08b14a1eb30144ef8eca9def18ac57086350c661f9c036834302ca1584765871f190a27844f184891372257c7178d4f2d4a53ca114cab31dee217c0ec86191a2a22b463081fb06d217348a08f45240e1c4cb4d82290c562b8458d8b170fce1584246868d25de1e8c3d095fb21ea27cc4ff8d6d17a2062464853819d222cc277bcef703b2186468a88ad15822adc7158ab482970e941cf814b08253bde0ec86191a2a22544568ab915822adc55f8b5d1e5a21743a386a90fbe1e0438385172819345655c8ab303b2186402a8c611a2a4e0455981d90c3201546308d151dee35bc3a7836925365f1c7dd97169adf35bc5594ef79a2a31840ec861900aa2acc77b8d6f9ade2ae49c0cab1230f2adc54a8a5f0ae64e9a77bcab91dee21743a3842311020da42ec4ef7957a2acc68a8ab5230e2b02765c5611c9134560ec8fb898c3076430c8ab306ca0f5c77688b10f16149477b88f70c360ff4091845905da4e6c6308b1316361f9c4528f9910be3b2c9c0822898c3076430c8ab3116223dc776852507ae3bdc1fe83650c36048c22c82ed27361e2c6308b270fce22ac2b9861911620d9431c8f9910be30447658a1d1a29318631581d90c3222c4776852507ae318477b539b964630bc58b53758c0a03ca9add46d07414c661eb839ea4f318d48b44af395ea2bcc4e3938ca4434c644464d758ae6474c2c482a900d601849104c6f84c635d25d5c7f9080a228a503ca0711190b066378033175507060e092792d21097e01c81f104be20241604f798d5a07c47bc8708a1f31aac25c8c55ac0e19342d9d5190b66581a4f6d22d273520d636d86d903a631523ebc7e314e117d62fa80388ee30a440eb451b904e20d2117c7412ac90896112885d07f21aa41168a4710de1494a52959a84532c843158b14844b41c403cc35721f201e4112800f060a51ea112c22d0ce2434411282910a350896112822d0ce243441ab82290dee1c0c11c82e70a3508a61ab8e4d044a43e435482290e120cd423a84b7001a1aa4116835706061e244f588cf0f8256c417096528453089423a800d03de4dd418188ce844b43e403c8a47045a19c48688b830d520d5c11288070ee2393438881ed001e13e4a818334844b43e403c805d148e08b433890d117061aa41ab878b045e1dc472687070e221c4c3a381ef03da0894114800f28fe00e4beb89ed07fa10340b884591182172c58194190fae2bf457f8af3159251d443347d7960650643eb935b10cd50665a48b0127be26f2726c85706691dc614881c30fba003c28c847a845f43e403c8a47045a19c48688b830d520d5c3ef8771101200e4117885708f65d0c19a422f8d520d5c11783352a0658ca117c1710d520d5c726822f292546ee206839ea1f30d5c116867121a255e23ebcb451ce22cca3e0d419056e103401c4671804a008c1f2808329f21f72116c35707ce19c4a4087d70f822dec3e181772abe020c86a833d2fa60c0c183800f112a116422982e1045e08b48dd90f8a9030f9c45a8c71024630a23ebc8950fad51fe0f782251c9e)) (q (ReplayFast.packedGroup 6 0x9d61a08b77078209d45284c51a48e29ea609cd4f0b1233dc5364be3806a05d4327943c97bf22e452d4397872e2bba5d9c98122792ebe3d383c323312e4e25f853d006a05fa52dc88123fa22124e7c0ed074d24c65598bb312622d1c5a193a9165524c65c9972e915b2c84592878d164d14c65548531154518460c68ace898f16e42df81511eb219642a28780864f1eec114885f1ba239ec308882b0b8a221c65f8327172a180c263482b8d461eec36c8e7b2bc2145402a912e8c231a8c3dd86d91cf6125c23895e100aa413a114c85f0e9a374455c805300b608a4079885f28321d34752847717be2b045588ab714be2a5487a906289cb1d3435394d688ef1d34752801714b50b065378d4f154908a6160805310be1d346e8822888d75ecc40780351ca90b06350885f28321d34752805300b60b047ea8ed1139e5784bd985c108d6003c02b885a88d7395401a8ede8583016c029885f0e9a374475286a109722f0c0d581d108d612ec71a801705820cfc559966b08ee297c6e38a9488ef257421a446b80a61a843a684b917860744a4f800f09763a9442f8dd1043648cc7a285ab1fae217c42d975b05ee016497f8ab1086a30144ae901d08d62b345648a6120c62a5a21ac98108ed0c2e18394bd1abd0b6e17c8930845712b47218d4280b70c2c21a805b0e9e08ac00c82db105611b430884e5156a18e455b430b861620de6968ab29057304c16dc2db115a51dc21a4469adda47ca21ac30b15650b6e18582db086a2aca16dc05b0e862af41858ab310561a34b358be309ca016c3a1822b05b62adc55a84ad24d90c2e5f1805b0e9e08ac41b830b08831614234430b88820c2c02d874f003257bc1b38ff30baa58bc0a8949a8883016c3a1830b04561104af78bae888320ac41b858517c6016c3a78440906f016c185874f045622b41ad83e7106e2272185c30b09ca2ada185cc5129e21394640822b06153206628882b00aa139402d8743115a267c55894f11f3232045918db3160932062c28e91136a333c6c3978098a3016c3a18abd156208ac3088abb00b62f8c272874f14f62a547dc92a718a22aba5f1c4e51afe2acc2728d2d17c6226c609c5d3045622b442f899f110a18443128c6d0b7202f42cd8615233d2f8e456805b0e8608ac2728fe5156a51dc16d49cb8b7216fc7c081511237509c2cd489b9fca2ad2415c22b157518461158abb00b61d0c55e8a951ed6016c3a78a7b036e139455b868d0e2610d4559857323ed139602d87430c0603ca234cabb08832a5453d8ab32302297a21ac8ad28ce34aa185ca5f15624b5455c42af806a00cc40940cf951a55bc541405b819e11043e68ead172e08ac3da8d1d0616016c11482ed2b5d016e11584410f9a2e5c1858ead16061e2c308822b08821ed43e68d1d172e0c2c7cc8ead1606033c4158c71024e0474456885d18c2487415c843505de0ac415782ad0ada1c2c940868b10b21aac5d284a300b636e4049846909ca16844e5891b229248f2234ce6708d110d65818435113659ac54a8abb204a2afc6468ab2934f42b45514469953a2bc4533907708d10c2e22080cf0f9a3ab411588ad10be220c5f1830b1d9a10d444d8c80861722b442f8be308821f347568b9704561ed468e830b115a217c44085cd17c60dac44140cf88821f347568b9704561ed468e88ad134e2f8c06782291d9a56bc185cfb91add069608e92810742069413340cf88821ed4115830b134e2f8c45688810f9a3ab463881231a3a41c43e580cf0b9a2acc5d7cf5f1579033e441836b08aa2ebcac68881019e17625d7d5771d39033e22a89112a6e00e479980cf014a170429e8baf10910c2e4d38be3115a220c440844118e2048c08e87cd1d5a2e5c11587b51a3a41c4185836b08aa17646098bbb081a3206b358c80991b1a3c2344c81952a2aec53d90251ec22aca609ce9d006e12ec672870b0d5a07ca185c881110617340638c8110b2304c7bb830b1abe003c25b8e9d0fbe2eec7cc86551a020552640cc8110b61ab46dc800e98272164b458c8d1fd61c1c15e81a097c711043e68b9704561ed468e8be300aa3ee47b549a788821f347568b9710be2c0c115885d0f1618465598abb143a2af2220c9a7115a227474680271bba184430386150a3a2104220944500aa5bb43ef885f0c0e18447cc88aa888322b442f8b031f3208ac7478eed08820bb42228889228e2aecb35885f0d1a24c4609898d1566162c02e8ab510be168c049903b0bb13a3e09494e704520fc2746c9a710be2174456889d025208ac0149091183251a414596ed2cd6210c3ef8e8d0c1a17f458188ab04062c5434689c913fa4f2c55a4b15961218e458b420384062c52746c8ad1fd9269e456889d025222044d380290516212c33d8fec934f22b44418129004e377430886150a3a1104a7382291d360fc2115c8ad0e921f144d38e8d10aa220c44e81290516110401485210a3a3a3c11594e69d1b1f143a488ad1d19269e3e28749115a212c4d387c50e9222b44258855110219ec834cddd1fd9269e692906882330af4157884280a30c0c1ee921f074a014408c90868a634acc54d424d8a6209344a989a7006218fc95655a3824650f2acec17d117e1162acdc52505223c7c3ea87daab1f21142238840996b125c36f4c839fa2320c65a557997ca5642a4dc17d2935) (ReplayFast.packedGroup 6 0x3e42e7801705ea428c6cc835f118a13b412081cd28a113b6173945085eb21743a3821901f20acc00b82f506ca3b342768241035617140ee95990b9e54cc3868ac10e563972386cac10b8a173c55f87e30e1a2c846c08b068e1b34bc98444ed843203e42e2885d05ea077476685cf058613b4a99467da152503c54e44ed83ba56642e784ed21262c9c5928b210e564f347f744ed8b8a2afc55a8d85158111ae5dd870a86872b8c56f90731b010bd607c82190566173c2e281dd04d72b14ab98a5f15722a5455896dd02ca43a45ba422194be2a541a18ab081f308643a3885d03ba481c4408365044209ac07c85f9118903e6402880301f109ae11087df04321d1c42e8881240e0d946ee82b303ba13dc462880317760bd4135870d09da3faa135cc4303da11ac045c26b0bee56f4045446b81f611aa27bc5f9043103e607c803884431d1c10c82f5044200dc0f78ceb28090bd66ee82b30e8e17e404d422184321d1c42e8881240e0d9419f81dd1bba0acc2fc8ac5118a088442c86ab01f2104c17a860109390bd62cd805d221e3e54b358abb2cc62a543ca8a3681f32f643568859240e0d9407c826b0c4a054c4708f6a84430cfc384870703da088417a8035097a13b6add947085eb00e4a858827096e003c757973b0f1649fcb35859b00ba28dc54a42b38ba60da4903421983b203cc10c82b305ea3e5c5f842f586d20bd226ecab918c62ad2235c03504d62f647438b6487e71734050924c85eb175490342b384320bd407987470b52399a10cc0f310ba086476682b285eb03cc42e8ecc8567076407982f5056608643a3885d03ba307c722890b071d0ace17a81d903ba2a545628ab32cd62ac4b6282b300da3e0c51b42b394e229b453391f523f21a3c3ca848d0ae213b210cc21905660774acc82f503b20fcc26e867d0fae11ac27b8a7288d711ac0368aeb246e2b5a3ebcadd15923b3c6c6467d95ca41d46c68ad089ef1f5c5308d8d14c511ae246872b08d5137654c90a927a911ae036846b15be48dc565446b80da15c468688ca87e7566459a914f160229dc5a3962d155a4f7c6a342198566086417a80f310ba0fcc2e4864718ea0e746c443f383ba56640ec8ac1272a39141c78a5114a627cc71789050ac21cac40e8ecf21521f5c76e907285670acc45e8e66856723dc079426b801600d47be421983ba2b140ec82b3001a03cc5ec84f7280a07bc135846b2dbe5ec442e87471e9611bc75084dd03ba1f4c17a83f304325c9445e81750cfa452c22b421985ea0774acc87d301e61d1c159846b2dbe00345ec84f7280a07640f7826b07e6005c854821904820b0c33e96ed20e62dd4b62922b21c919f617390a6843342a4b35874710ba06aca27858720e622f410c458796ea0f04b628df087e707640ee8365043608841f98295214d13de07982b303b22f643a3885d0fbe13dc0f7856d002e08fc1b2972489ef03cc5ec880f2be22dca235c00d17b21d1c42e94bd1afe3b4423542b381e62f643a3885d001e4db40f68709101e00cc27b81dd01e61d1c42e936d03da1c2440782b30fbe0bd40ec8017047e08ec19f8365035624c227bc0f310ba13dc2e480a518e913de079874710ba003c9b6883089bb13c426e42f581e6377442e87471b3219f407990a31ccd07763018b9705ea13dc0ee83ed0b0e07341af9553067a0c1ca5245878c062e5c27b81dd10de0bd42fe860900b603cc42e81d90b0e5b4c6a788ff0b7a581c5ee918491ff0fb443f8879124d161e301805b03b217f443796d309ee077430180f310ba161c3e8c85906170c14185458780b6180c079885d10b61a2c27b85fd10de0bd40ec88fe89ef181c3048b9700b6180c079885d03b21cfc35087d10db240d442d84f7104e3b7c2378d1a89ef161c23784f71dbd161e162800f00b217da0eec60303b259ac43785fd05ea016c30181d9272a2b042c38ad503ba2b222c3cca910de17f417a805b0c0607649ca8ac118e6161c0ee89c714ca2bd489290f31c9107763f181dd2566300480e4587964a29c457d8587154d32a602d860310de17f48398ca898e7555c1ff87e3195121be17a86070bfa2e5c68488b118320a34437835b0bfa0bd4458805b0c0603cc47b8d1103b236e2437c45908a2051493742f58c0e17f45cb860301e621740ec8f5910de344468488b12bde48cc6088c190f160a34211871308b2032ca1b82f490df3d645cb860301e63ccc1f6886f10b2605c5ec486f972e3ccc1f6860301e621747ac8f4910b621bc9488f5f2be231cc2e694bd2c0e17bca814c7380b6180c2fe8c729ebf1cfca844f338bfa016c30180f303b23ccc7cb96d29eb317f430181d900b60d9c1b483611e675bb4aef4eed8b7a439c0694e8f957e3a36b968ac09ccf2afc55d8ab315825e3c55c4c7383b25b4a47fcac118e65bb455988ff15ca41d46c648ff91fe399c546978f150d399e2468f3b15d226645924e43a67a2b026eec85d256d36e68a48c7395aa2b245308acf15ae2b446398a7c85eb59ac8a482f49a0b216c0cd8bc2974b1ab442d44dd89ba34145d282c49aff12e47a544dd8a8e203cbf5803317b213726b7ccb31569353e312805b1ecd108e1b484229a571ce4168878d1f6e467268ec3a5101a099a680cead0fa24a92646c8af1fb9322e15d81f6959b197c8a496fb19162b32640c8af1be5))) (q (q (ReplayFast.packedGroup 6 0x114c16183a9024a1a7cc0f91992ba926fe45e8929a292607c5668ace90e30d9ca36844f22620bc4156887110f20e8c5a594fc8b5320841b380d10f6616a48a08e2c921b034486887b30c1e0892432d0ab1c3e2a82410c7bb0f161ecc0738772903b417c8008ac1152a29ec8d48abc8ee72b045628a9507f72af455887e707f629ea386cb47167a2c7c5498b2b125229da369ce99156119e60e581a881cf1a8c07380d10f664e6c32dcab70adb5a6c202c63915690a665fd8abc81cf034486887bd0f66039c044829906b62f2c19e86d714b2183c2e28e2c8533039c86887bb0f665bb430788c52b2a171481086d114b1039e3d9982d0f7a2f2c1ad80e701a21efc86887b305321d34369833d023e44c445e856d15162a3c2028c888adb26fc560429986b60a644414405950e18ac54243f994d618ac5344299917a08967dc969a81cf215c06890d10f7a1ecc11292c110ae4fb49e1885f01ce2f2c10f88bd1c59087e22c890d08a5039e42f96ed01ce217c10f422590be03443d9835b2dda087c073c0e715a62c54b33421f999a2c6a073c7e72e490346868829926ea0a6407390c501fa1efc86887b30d46087c42e873f28a2388420283f9044a0d6c9b892c3001e57142ec80191e9a196c0a3812701a10fe63df80fd01ce0a6442e94510e7e087c3dd87b3218a23146548ed6853319e456180fd155e1ecc8628ac115723f4451d8c3d05310ede5608ab9053331148868f1122d1087e351829909fa571425c951724d2087a14cc6a310c2216c32b928e81cf1dcc4328ac301fa4314b1e878b0f7603f486287b3103a039c35187bf0e7e217420283f900720a642ec885b0ca60bdcae28bc303562b144468a5112be2abc54a8a5f15660edc67e4299a40e1c345f440e7a18a03f407396f501ce21943d980fd00c6039c40e87bb0f6603f43df86a310ba1cfc14c84051b4a00e40f5856d043e097c27e8676880b13ec4039457107d0a6656083f32baa574c3179617205a4232073c865103a1eec3d990c50f16270456290c515721e2c3dd80fd218a1ecc4468a5513ca02b4868810701ce2bfc5648afd16ca108c57888c5138e3c44886862f0c82105c8a140e78f1603f43d9888d14aa2794525896b14a638bc52889b9015a17848688107189e2d1456c85611b8a42e433486350c66039c3f6840510420a64ab140e796de446448f83ff01ce570a627c78b0f7643143d9888d015a2d945608423118a105c52a89e501fa434408385611b8a365c33486350c662b2c886911893832aa45568aab15422d94446955f228921963dd8ac510ca1e2c697888c90cb1ecc560481d8f761ecc86280fd21a21ef43c58d110c0a313c083878b10ca270440e8aad1542352454b481d96b629047178a3b187a1c744468b2b15b62c04b24910d1e22207453b82f9022a0ecc7c549c194de2a941a5922290cb1e2c4328b3d1f7a1cd48e248659a9e1c7443288c10f1627045fd83fd1b12366619f8e5a93835cc44e0888e9b131e2c0bb812108a60b0c1d491989a9f1c7443288c10f165924aea8867148238bc40f93f711460b0c1b183fd024135265ad8c891476351e3198c3d221a49e2697ca5118d63f42627cb471672313c56b4d118ee603cc5614c4f95524de45288c6b169f1c8c43349c1a4ea29422a4c571138221aa07ec7bf01fa51440ec40fda18a1ecc07e86250f1619e42a48b451652206e8a2888c8a9303f431288a50f6615243dd88c10cf21e2c1fe881b0752396c19f8ef9169d206e3d9854901fa189433c878b111e294452a8c6b13ca313c5548aa110ce206c4504c4f8f66434407e8679020e1e2c312888f14aa27946a492fb1fa22c9c6aa866520da48bc88c481b9036198a3b9c7bf28a119e63dd8ac481fb434407a80fd025231ba07ed0d101ea30845ca87bf0f7603f40079071024e19e22a4d0d101ea1efc69787770bee1efc697877321a203d43de92c5060620347918039189e34442a48cbf1da65564afe8fd306b61b4c8db4d2f8d46425cbce4d118d4648c43de8e012e2503f627d85f7023a03f401484eb001d33fe2b8931e99bb15c4711886a97ef1cec5474ba98c563d9a040c1271d5a180c0408283210d2da63988b68933f52e4a6f490d8562528a057d2fb015d1d7e3508741045a401a236ca4727dd0c1e45e8ef481af217c1b3817d1fe624345fb40ab810e0d842e9801928e637b406b814317521d7c055846d060e12648608cdd06711d7e3af899e9753035c1b085d31bda050c5d494cb0155131e30f85170a4a1e0467f84c69a13179c2f2810b08be2dfa3fdd4671f9500ae015802d0ff533ae3178d9f180a26e44ef8a51114a4bec7f3889123be3e4a654c85d17d244ec39f86a10ba633645ecd4f31fea375a3e9c85d264d027e04f8bd88ebf0d842e6875f0d0a37b21c9c5cd06ce21744438c7326e230441f990e11eee595ca5e83932a5a43ec93480c121a61f4a651cca3063931ce5ec86f3013e5462098c13115c2595c600c4b90b652e5e00684b91ad12dce0a98da496cb217c2e68d7d01e60fcc43794cf07f200e2498c0531061249e63696dc921717e407948ff8e9e0d9492b88bb05da3ce401b8e9c85eb0bd4bc348cb90be1714aa544ed9c1213b45ff486f83ba0bd46f948318b8a217c81088870e1b0d9446244ed8c4a128ca4742f58432077442e87470566) (ReplayFast.packedGroup 6 0x3e0c267825d04d60dac14e838d0dcf2af455c8a4d13fa13b47c0429d94f6373c55e8a5f053a29342aac9fd09d90a7655e865f1562205455a919508023d62135c25d067e133c5588f8714be2afc55d88151f0607ec3a7835f152a09ac55c88b91b9e13dc8108abd156e1fbc796426b87821a3c0b28b6b16ea29445298a5713e6257c7d48a0d11be1afca2581b11e824d94215895512ae0a744a688c9090a117c629876c84bb133c55d8abf1f0e3e0c12e874f04d62af41998ab90aaa171448a8ab48aab221c42f8f80866722e42e7888884d73e1c4458dcf04d645b212ecab114be3a6453d8fc104ba0ccc54a425d957a2afc0098ab11f822a543738ab510be171444288b9157250d40b28aaf06064d0c489899713fa02dc05c85551ab62ffc9a6803d04b91b9e55e8abf095a245455c88b90b9e508c9a186e6922b3cf455e44cf899e1c4c55d8f8711161c648a3929b157a221c45c826b8666171413544cf95622aec7c38a5f1f060cfc7ca835f152a1c6455e8dcf157205944468e1b14a22954267891513ca02dc33280930c4a249a7cac36b14f61c6c1c68abc9f170da41b08f8a9f0f2aec7c18f8706ce0da41b08ab114f62a543998fc09f0f2aec55f8f8326a62af438c8f8715623e5c45c8ab90fde360455a8cd71f293e5e55f8abb26a62af438c8f871562174c7c191ff1f2b02ac7c5ca7b1f822a527c3c8bb01ae3bd4b794f819cf22ad231dc5790c76025c2d14f7d878a4e7a7b4c4031ed13d7e97e889081371d3c4658cd701353d662568bff232a280c2018f4d933a432492f4d4392be334c18e88511a853d2642f85c51cc53cce3ce8e09232a31e45ff4ea190c23a82791c0fb16f130ae61585c09dff2eec643870a9027210c2a088129df30baca104edf917e2eec91f8bbb00720b94421451b83863e1a04fc8612a3216e4050809f0a353b7625c84bb10c23e8276bc643266d3b4645f8bcb08a611440bd8eb985d600a2758ceb102920022758d6f702920402750c5c3097616e2743c6630cca143c6614e67891a1cbc4268ba71a9a06dc0dc81b12056238c474850f0b22135c036801482d748bc0b54e5d8e82019261fc867187e3c4a5f7c7f717dd39263a282ed25a6211445f93e49c8b18fc9a54e2d82fa22fc62e4e21827622926f8c1ab194516b62ea85ac8d371a6c71a4dcf8b9e486a61bc5cf186d36e60e994209b13183c41a4d4f9ea64e92193c3271bad324e39f95e089a70d3400986a111b6134c7fe8cca97b7175466d46378e922f6a2d2c6a527491686a438fca82bf12b42bc89971386169431b809702bd035e2e792571d26006406b404799a627fc2d085a71926011c8ad4d2f8c5e294478990c9153e4bec5c649338b8a217c66b954b1d9a1d3c60f89329a3341e483f4cfd8ba6221a2adc1b10ab6325a29cc53919f934462b08d7b104a14ac67ec29f11e900b62b985e70bca000c072802d09cd32a6397902e989f01ac60d4c0b80ba58425a5c86b147630f46e78cdc962f4cbc96c88e92c362c4e8e788a295e7593491d8b8c959b1e8c1de81b91f462df254fc4031d612a4e3f68a6f8802228a0b3d22f02cd29a631a948482b718d40ad49c782261642020cc050082474a4e0c2fd00ce0c822adc84d10a2156a242d09b0d821afc0d88484937f1aac3569678934b1bcc9874971a1a220d2494d37912e2558a486ca47200d21c60a894b081d703acb0848658f1e1f8c54f466f8c165084336866f231d08ae346822a81c30d340704715a0aa302a0ddc01f03751c360068d188da31c84ac446cb8e523bfa34fd2912a4d139600684e48cf31c54b1a465b860a19e21b7c7fd298d0ae685182b881ef0dbc0ee40f1a8220772007c0f1001d03ae075800e811f03dc007407780ee003a03dc07b001d016602c800e80af015c007403b8076003a005c00b011d04060058100814f002c053400980120402052c009014918665b188690e4a2a3a2d4c5730912389208bc0d10f66045c32d43f98fce0b067968ab6822f03443dd87b307f23f8c06882f107f2045c07387b30f161d34752888d14a2294c52a89b91c5e279457982c10b52474c03688648b532c6c58b8b130fce4bda2c3cb95197d0fe608b874d05e21eec61c8ea510be039c3de878b0d460fe436e81ab158a2a5465f82f70b0e2ac21fcc5c910be126c005846f2a3e3ae42df42f1822e1d3486887b305e2183c49842f181a21ecc32d42c194d60fe4811416d80ba474a08bc11710421eec06880e70f7e43443de87b30f1605b482f860f02f622f4178818d05822c5c57c8ad3111a51b4528913113720d9c8318a6e85e342ac45142c1ad2e228a0b6c11701a2269208bc7bb01a2243430c8117121a0ff441080e721a21ecc45e817b2bb61efc3de87b30d4651b476c8455202e0bc48ea82ad0a2a1e2208bc5a9121a0ff441080e701a21efc86887bd0f761ecc35186d10d3e51b408b817b2f920bc41569280822f51b43c586cb2f92045c0b683a12f362e5413087770072540c25a8b0315823e64386888d114229443f389b905822be2365c2f123aa0ab401b8033073e1e2432c8d2709b21b2c5818ac11f3221c4386c70d162121c65038ff88d3f0ff44df9019125205ec89897c910fe0bc401b96b92b4516a63d991af00320ff441080e701a21efc86887bd0f761e2c560817706ce16a443889bf0242)) (q (ReplayFast.packedGroup 6 0x1e6c799458f84062c5431c94fb163d14262f3879f111a29444dc88a1114a4bec3f5813716de268c2c78509090e139a2c7cbc10b1e00fc84d44cd8d4639ec3dd89e7099a1b62075d3eb01d50cbe19780c492c70ea4062434783b203cc64981dc85370a6c3d487ab11da23c44ac82d70782271491388d080bf1e7c0db834713ee2954514896324821b0481c8a2f1e26213c349848b11da0c8402f88d090571cfc4154cf988fa44522fac0870d39060e35495ef0b9a217c3fd9657223e12e4a478cf91abe054443d81830bea036c92a808516f535f6a888f6092c34dc40488e6506d516be2e28e651e92013a1f1c5c510be523c2df815107c5057e256896112ba28042d7815e9a3b1c9c74a90e290234af44084d0582ea54da66fc8bd2291151e3c187870a8e13fa32ec03700661972640c8bd18912dc61af8f44812f025c04a8b7098fb25245144c738b1211f44934c15a71644da4a4c9e51d95077e39c87070e12128c0ef8948977b1a848034b9990b21ab435593a527412e5e03693bc929313544a48dac96d71aac35693a482b3100c0ac94ba945f1ce416687a71af127e603d80d293eb0eac63e49a5adf22afa4c6c88d0c5645124bfc5cf18ed25960878b8c8d931694364859a92b722bc954494d95822afc6f28abc9297172442f951f0b7e193cc0249438e7e2e5a493c73f1fc124568a4839b90be1aa442d9291061613f425c839b2a05244e3fe878290e701f4b0848218fc64b3a372c4010dc9136e72288f5239e136a38fc5c50e7e013a0d3c71f034d1a7619c81d312b6166c19b849725210ce619c833d10b21a7494847e19d5a0fb43f045a58d4e16923f0c6171d5a31340e987e10676207642c8cb525211f8675681d30c2e31342cc86df259a16923e7c7a316f9154e31485530cc51e5653d921915611dce01387cf27391bce8a481d9155d1b9e36e86e10d4e1a943ea87c907aa003c68e41c183da0702336c1cf04750fee07b85c905e60fec336860b0c1e31b4a478209233e166a1fdc0f70dce182c1fd46e78dce17248d146e7a0420bcc07b86e708de4e0c3a386f32cae576a373c85f0b92408417980f7009e296437984b9270e47ec42d42f381ee172442f82f3204222141af860b0ea60fec342c6f3084f12e4a7143fb8b92217ca8f85bf0c9e0f8ea13980510e50bce179866d2a3d0bce45782f31be50c1e96280c485e70bcc2e490f92522182c24e859b2a924e92179c5c901ee4684336859b0bf2182ca0685c9284221ec42f8c77002e50a401a8033134a0c1c3a984bf173a073400681f9046e5acc40882f312fe1e12183c4b9252256ca07bc5c910be002c66d836101ee532c04386850cda182ca7e919f291d03de0058307158203dca4083e32a0e5c921f1d48110be17246be8cdb115e2b041c181c915890e0e181885f197d07265588a7b157a2afcb0292f30fc103de00585c910be336c4578ac50392002c07b8ac115762acc3cf888d14a227cc863933c81ef03dc0e4c5c910be002c6408cda81ef002c97a85c910be336c1838ab12dda1d1c4578aaf0e262b04056865f157629ec2948ac515660b44373879f091a3b1c5288a4b14ae1fac3f689f312d6237c35f8427109e40241c1400b8b92217c00581c907c622bc43b8c730c1a03dc54a8e69155d03de45785c92a1e03dc5c192a92cae12e4b038fab08f6193428143e38016072418383e30e8e37ca1f1c1c900161c4c5608ac515762ac453d8a950f3e3f020e4c85f1ba22b142e4800b1872217c6e888871d4a07241f18abb1a0e3e2c55843e3ab3237cc87c81f18d52595a0e4c33f15822abcaea80c32ef21e7c88240c394a2257c5de400b9582172442f8d7d001630e444080c30d42315487c84bb07c619b4a1085bd01425c3c01c81c903e25d44b938e3487c7002c42f85c9158235f406186a121f2341433b41b38336216a061c85f1ba230e4aed80c30ee61e2cab686a32c25030e5628a9508c655b41fd400b90be17246be801915821c4c39f800b115e22f443d80c303660f8c2fc878b104241c4703881d1d6250841fe96ed08b70a1c1d143e383661cfc54a885f15622b14aed83c1276a29ec55e86d1157e1a8c2c38cbf092e0bdc6f886de83671cfc562885f0ee6576cab68587197e116c17b8a950f4a2ac453d8ab307824ed43188ca300de019c0d940c399be16f2005c73f10be17246be80191dea030c63a85bd2aea16fca0586250c9a4bac65584bf00720034005817907c62e643ca95da87c71e2c626877280171cfc38980d3024e0404005860d2842576c12987950f1620841f1881d07fa0e8a3cad1ab1ecd030e42f85c9110a030c3ca8625287a1a2429e951e8f2b1cfcb4d46d18f1e1b423b6c2bf2c8d1c66c0284be8dcf1e7c98b42db982a0b6a267caf915f61c7c8c4429da48e2a52135c48d0f2a53b44fa8f5c84bb2a3473c8a8284273e1c7c18abb157e097452f82130b9e495c53d80131b9e2af438d88bb082e20543f7826b156a217c7a48885152a013c19f81b7293211f44f789f912862ec44a5896503c6130c10b8a2f04de0a8416b894f12ad09ae6e78abd2ade280c4c685f924962ada109c8bb14be2ae4135885d0e8623dc6308c31204229ec19f8a95156a5b740098733036e52644fb89f9123227944a58213042e0a6c3628c631fce4732135cabd0e321b9a12ecabf1f0e) (ReplayFast.packedGroup 6 0x217442b88550f061e0427a84fd053600a482e8283050a096c557837d0676452447f8f6a86fb2abc9d2807b152a452485d88ff08690a6e2448c151582085c109837d05362aba1bec85521650cce10b8489182a2b0410986051e3d0a6e06b885f2dba3054560848910ba215c6dd8ab111fe51f48a440498912305456082170426215402486052f8901262448c151582085c10987ff0a4e451c55d868d01ae2ae442f96dd156a215455b889b05363dcc3c081070f1622349dc8a4b1316318c97d85e706fa012409b8fa48537035c55c8ab710be226c2448c151582085c10987ff0a4e2aecb6e8ab510ae215426c84f909de179450389b10f522954631889107fa59f41d48aaf07ea41dc80e421790be035cb6e8c1515822ad48a3885d10aa085c55f811705362fe43ff8ab711361e0492584d926c6270a14dc85d042e2afc08b8c151582442c24480d71572217c55a885506660a6c3028cd08667360c4ec429b891230545608217157e442c24b885d022e3fc43a480d710ae215476394512292279c81a828f1dea2aba10bc0d71572217c55a8e79228d035e60a8ac10912035c3e482168457183c78f40d781ae0ccc54a8c15158222e4244885f156a451c42a84ad042e1b6436d8fbd08fa126424b89e714f61c9c1158abf0fde378c4fe8a03217626745578fff10aa1b6424c849704561b6c45c942110ba215c147828924160e7c20588128457217c42e88552222151a10bc0d7182a2b0445c848910aa084c30782172a7a292401442178912217c3ef912e81af0ccc54a8c15158222e432f848910be2ad48a387130e9e1d242fc8abb04262adc44d863900d2035c5588dbb155e085c42e9104842f21540afc3f5284101a631c84ad0d1a29ec0db8c5114be004c0af8d1d045636d42bd80690916120417e89ef1282497414d821686673054560848910be2ad48a388550c1e334455d82130d1a0ccc38985f9156e226c31c924b1c8e270c3ef89b31ee636ce26c85e48667305456084890b9e183c42a8cd104262aec45c906f14be197c42f8ab5228e0ccc8b9835f1562182c7ca8a7b0052323c2568a490fbe517c64a812b1e9a280a668c7490faa20d260ac85f156a451c6598ab910ba30548888ab6982b217c55a8a2b228d122642f8ab510ba03cc55b863915662c0c8a384ad1b6644cc6688c151386122461e89b30bce042c31c8a2b11222234704905699a312b4668512f956a0b046c085f9157144965eb8a94a20b217c88291118bf205ba882c85f0fbe0b0287dc3d1237543d6397873b151119567c18e5a8a33195428c9269275914663c485450cb214640199372873321841cc96ce8303008c0c050f38d561ab49f550e9911a2b04873c79f157543963928b38a18b4a4486250e182e2028406a50d3a0925c3c06a50cd833a412435281d6a18f0f9c898908b25c543168248336a15b0ab4a4e507ba5f6396483d50a7801a507284bd1cb28b542362b98c1a8a1315cc3cf8a07111a292c4c58d8b0a11422e22c828d22611a760e9869d0dbd421e39a8d7a9acb35944484cd986c21cfc42e8cd92902024444b88c4a0ff105c46250778ffe3e3a82bc27f250d413e36e86e110b21a9c35287d500fa0cea064c1d106ae0bb43a592c3048208e477b94f92d02005c0648cb69def0d5c3a581d105da090496183e5178a1a94a709049002d0ed645c86a3022e442c4208567076a1e02685c6a70d4a28ba1bcc5e706f2229259dd63716792c76131825b011e03b42798028963700cc0a54ad996362b643da88b5113a1ff43da86a921161e0258dc7b5116a2c7402d8b3317ce3eec60c874b0a2e3bda56cc7b5116a227402d83d715b220546858b1b116a3f1c57f85730f6a2c7455582f9091a2cec34693b6963b0f9c44e4b1b9636016c58e4a358d521c1cbec93d1146939c67388ac4a07308fc12081ed289d40be16081d92e4940b636e846f178539c67388abaa04b1e7c5904d45947630f46a2888ea047169436e501d874240660078028a02f1cbc436500987fa2f2c2b48e0d8a4a383445150018e9632727fed37d1ff30734a104ff58972252a69ec8670ae634f27f9c3e72f6d3e267c488669fdf1ecc4894feb8ae638927e6ce7b2a121eec36c90791d5a1452193c32710ba1aa43dd86d91cf60154ac58fcc864f1eec73d86a913ce1e0c4048fd310ba1aa41934ea9850a3aaa438c6a909721c442dc88710b7d0b4e95c82d2858f207c75482c69fcb1a8c9fc4fe3a52233b27f0c3592b393f5e12d83a49f970d5c65c4fbd8db21b6c24c81cf283d1f263e494209f6f0c3c7ce8ab9156238b4b4e4fab8d1a2c1a2a7c46f0a9d3ea63a592d296e712647f64827904e2dca7d1c3651e893e863078bc49f33249c866907e9f2f0d9c2ea888492271aa44894f8b8e8a4b4a7c0c46120ad3d8645b8fc69ebb0b9445f817d2b3a115c83894b29eb3009c01186208d9b1b345174f49a8a2483c8138bdd18d93d067a793a49e670ec49cf4ef5af6a0e92763d4510c0a4fa2758cb9507491a762cc85930d3908d6848833506760cfc02e823510d53a661898e5e9d2b1d1403246298ab218a43314e1b90c244426f8d70f2c21379622f84e69927219c5f988248fcb1a4c17f89248d9715643f286ca97832f9c88a89091a352c7e60296ab1e1102e60888113017128be03d859a93ef00343588546938b)))) (q (q (q (ReplayFast.packedGroup 6 0x1b74149849501ce1f62668c9e71c5131b635286a70faa003c83883a098a307443a6835f23663bf2616c3c1184f05946f442b185623a72612c4b52d85275e39c878d13ae46721f7c30323ad05ce09383ef066d034e0b993e101a53056787849919d9288e57081ed03de403401c93eb18d913b651189ff09d92fe6aad820487c714848cf83e2974b174c1b085f4968342742734b358f1a2b92542d1bd0cb128ce3ca8ac09457021c756889913f9289e35180d11a3128863518970941718549764a03860a2e924fec35d29a11a164308684939f273c55c49d9852a3ab241fc03710b6068441f49cf95762ac45608a5f14f65b749ab497b86d630d24a0d66512f523863958ac090fb021c1ae81d1067121e6a738fed2b4e15aa157c499055d21be02485cf0c6d1de652f8ab1203629ea336c28d0cd9165e01193c105122f122c7c1d11bba0d7c70e85970671130e04485a52fe200a222dcaa71c562aa2226c1511a4d07fe38e81ff0fce28cc45041ff8e3a362c0ff8ce9141507fe38e844d17f604fc47c893d0fce130c4468a5114a627fc6358e2f1ab621a440f818f03fe079a226c6950fce3cec95c82a30b1e5c12208c7e7148238bc95c881e879b581c25d943c85eb1a943539048855f1f1c370428b83863f2a07ccd771575031ea2e886680cb00cc07d845b082200342268065060623840a994510bee180c1ec847917c2216c14180491c9a0cfc1e640658c061134208800d08b603ec0198065018e18940a988e110b2012455f96e71ece228417a81f30e86309a063c03301f6113403282270092022c2fc845b0822003401a85f7230a1814741847910b6031c07c85d3030a05541fe88a31c821f7c4d287431e9503e6b6e80492dce3d9c07c87431abd031e05385d3018e508c462916d2e31089ea8b9185291d0196226808b0bf2116c208800d01f600cc46182272a2e51448c2860116b21de442b917110c20ff4157806505160e9478b828110dd0a2e226822708b6022c2fc80fb0066545c8c2877910c20194157860122e20ff45ac945111860a2c149886f90862d34acc95a91bd6417a3bccc2d01422b0c7b68a3b187a10ec562444d882237ec27e86af28a2096c8d582932379089e2fc845b01162b0c5ac812b044e1954aa74227958a2b0c5ac88a1157e2a544358a3b187a23aa045c411001a116c2fc80fb00661034791877911c2216442b822728a24614301860107a65e6c143828110fa05c40a1808b0b82113422885dd117621e443789ce889b055c19f844d12820d9443f8fed139f357cad54941928210ec5288a5518d627944358b292a5e19924a0cb492a9e36c4595487d881a3c8c22d80fb044e1804bcd945105021de430180350bee3a0c1e98411001a0554a9b844f067e031c045887d079b2b14840843a818f031c05e859a844f194c208800d0ef2051c312840d01f600cc470885705ee2164791845b0bf200d41ba860328a218041e9979b050e0a04a9b844f079a25040d0822706ca23042b592f8879b21f419f84170bba0d8c5a0886b147630f44ae843b16862ab48a78b351f5a54c43cb83cc9283051c227833f0ca618940198941139e230477095231d2a166c5a0805d10d628ec61e895d087639b455649cfaf9222ec9444941806a0abc4a088bb2b55250646080651de523fea2e8dea8ef3103407d860128a2137612d979a88773e0c4464411887603eca28825b172a409c2068b1b20e2104442a9764882303ec47f86030bf22e54a289027081a1044461843b04b62c6c14590710bee116c42d86a90ef201944218df2882303eca288b95204e17e41fe841109b923fe5ca88fe88772e5401a843b11ff054c907445b81f6250447f97c308b603f45c289b184b6514222dc4970d4a00344a088ff01f600cc470830328a23a2c72e845a9283514402480fb1282125c5ca85872bee409a4a0c049187603ec4a0902710b20c0c745874d08b72fd436f829308b525061fe815312821cfc3a4900b2bd2554247fc15328a226c44ec894100ca054c07d9451136227644a08e5d0b36103447f814f028a17e44e795450bb9276607d9451029e3cfcafb849701fa2e5481a9610939f35045138f2a936303ec206815328a223fc2ca8599128201944d88e5d00320db4beb49b181f651442cc89410b2a18149c393590116161c37a95e8928300d474590b10d4a10ea47fc6011a26074c9638ddb0b32169472e86dc90bf5a74612485da7d658423e0c79d0f3623a22c7d74b144113667ce8ac289175c3c2de44898396303221ac9e120f50fe61df8d2286fb3bc457c43339f562c2214dc16f2d35085e5478a83150a28ac545416f8b1e01ca06bd5f315c501260248ac500b62b048a3885f10ba0fe4301816e8093217c55a914701ae2ae4b6e829b156e226c02484d90bca10d44e8404981ae2ae442f8217091230545608213156a21540248d831ee501260248489182a2b0410b821306662abc1be82610072098c12d885701da122c44883a907421f0455883c1152a0224935448b81ae2ae414d8ab710be2ad48a38a51086b334c927437d90ae21543c387891e3e4c944e7945e8667035c10b8489182a2b04109885f2dba21746dd8ab1066623fc92b836505da200479c433390ae21548a4947d19ea3dca14dc0d71572217c55a8d830666085c2448c151582084c06b885f2dba) (ReplayFast.packedGroup 6 0x4dc66341979142292c4c588a502334bec2f285e7026e14cc663409d8b0a065c55b81d9155e03cc024809d057245247668f6b2d6a5cc475b96dd14a2292c4518cd712be25ac1108715152902762c28119032e2adc06880f30d421cfc445809d124e3a2ca37409d8aee5b742c28119032e2adc06880f30e7e0764557847d013a4524b158ea514a226e42c894dd14bd02762bb96dd0b0a04640cb8ab701a203cc445809d1286346a2bbc5850232065c55b80d11ecd142e23e939681a303cc35080d0832f2ae431585730232142c0cb858908fa5a6c88596e6832f2ae408c850b0c5615cc2c280490e7e1a8445087df1faa1c24251902d032e15dc3c58c728aef18ac97d88a1114a15cc4468a07266629445258a550a66262c4f285e7026e15dc5b74765807e042c07245778fbe1b8c31585730b0a012455a8dc51afe162456093c7007611fc15c8765119a375454a450b8c5615cc4da89b913162944096c88d1122043613f85e7021a179428588a511424bec09b85331719046655c8577156e15cc315811915762af40cf8d33136a26e472c8ca50f521eac4c58b8b114a4bec2f3813716dd046655c8577156e04b443b811914a2220e4dc819f9d222aea08cc8bb0e860124446843b0f162e043fe837f108204649f281f3033e1e1243bd0e90c56294452a89b913ca37149c045778b0a03cc55d8577057221da2bbc12d0b0a2aec2bb8877a6c22b022bbc1d9181e2aba096cabb157204b455b887714aa2794525896b14a226e42c281d92dda2abc246906d2e4a3c442c4859110a215dc55883b1173504b62b9862b15763a444da8c051372262c4ef8a510bce19944468891025a09fc94b48778b0a224407981d92e620ae4bea476980da0102387c3c1156116d65bc83d1060621d42da45fd96ca2452068c1d901a23e62298d0511355137eb6e8dba848f45448aa8d74830b4b2c0119186823f047c0c24245958a091c26f8245152a22bca1f805b134a5b1a122c4df048e2b141228aaf00b617f49a295e10a6117f602d8049268a2f3a122c24709be2b143068abb155e016c1228531934a3632122cab30bfa091452f44df89be2b12123cac5048e137ea218ab72a561e2c4ad8c8d0c1a01542fe805b09432b0455f8a951576297c559872b0d1e1c3a123cac51562091c4e98aba85b7334cb5442498092320439f8c3717b1091e0788ab7201e016c02486b5049225fc9d391b906b61c4c581824705ee3fcc67d8ab3107606ac02e8a84848f1c4c02d89a5155e17f455f8ac10d1e1e3448082db141a2acc1238cf68493183412442db8d6a20ec7b74249955e2acc0788ab7201e17f402d8573049229745388a7319ee238417c9504849303c455b85730d6a016c80789a5115e012424684a106ca23dc4418e850e26092403682da894303c455b86b500b6403c4d285fd0092341c2508dd10ea639a412444a18d6a341c2b984a104920be48c08a8d0f1a2f22124c5730d6a2a9c4d390330a622f249de89ef060201ac43b42478ed21dac27084e309be0924125824716fe24944da88ab1ba62e2a455d10711552dfe180837b119a22ae455863f16dd21de5d889250ed21dac17f84e309be091c5bf470f8ae62e5a2fec5fd00b62b046a188af009221dc2ea888506ce03dc2d691ad17b62adc387895b134a49c4a9d470f956e2abcb768e690e1d350e45780490baa016c8d68bdb1fba576a101cb2f0406362a6a0c9c3180a367c2c584871b55222604783a08d3f391497d8b6e8b5f0d9c557830f19be39a444443e387c616ba0a8c5b92a32054434f4d2fa4e22ada691c8c5110134764f08cd31e16511c9384d1986d64dc2621cc430b79039e024885b172a125c39f85c501ce03446ef4d05856a4eb234fc0a5300a1a7a5decb5510d511c635284710db10c16182931c813b027439f86a1177a485c70e8e07252212543114c219eee0124350873f1b6d303e8a48b8180923b32542c48d181e1b1a505d2912bf2308487f845290231984215465980ce2e022a3c3591ff50c368578b22844b180c7b08d2d044901467e383030c063ab412d948d00a210e40408cfa81771fe45c640639f8e3d8493e85c7112a282c75686150c06226408180bb2df645240318acf280e372a081c25b2356462c2a3940d09f22a142dc960710ae204205dc3631416180c7b08fc724fa185c75686150692226417381030b3201ec66c830d00721964ac9969f2fa2503405d85ba861b02847278153061a16ec430835e99b312d4761410385ce0d8c90890e10206336424b84710f0e41e418688610ea2574411c4cd9ae1e151cb08825510ae00e47b885bc94171a8c35786b1141628ba4fbc6a30f7639ec36c8499092e180c2a382831d59041630a8ead0c0651a40828e1886931854756860304b227da0a4c349029132160fc95d110021e0a628d1e30295305e48788f882931cc40db8c16828305040a480d8984b0f0c9a88dfe933356442b385691a0a00e237cc3c10c5e350c69745198df21462473c5610c5e45723ecc7eb16dd048e02d88b106b60f9c863812329891c7e2468998898f239c47c447580920da467e43ad82ca123439585611d9632144ef806b1e121e841d6435f88ea3092073c6a30e7e0124bd78587092e131c09392110e3d0336024874d09ca0d7c0e88b7118a2005c0668cd926f6538419e9291226a)) (q (ReplayFast.packedGroup 6 0xaec15a8ca709c902960618585013a012419680f3156e029431b93850e92172481787df076a5b9c31c97fd16290296024809d018622e45ed832d017603142e481f102fe029401a864f261e547a0f8c5bf0b7a1934987417f8186027419688b9018a172410d80bb10b201245ed8bdd02fe00dc019930f300a16e435986251ed6229413097a082ff172445c817f0ace4c3c01c894b27d50316024809d018622e410d8585065a03cc55b8e9b111607dc3c580c511020e2c1cc85510882211c7ac82ee818b0274061832d1172012474d858501e62adc0fb878b017615cc10d81f10d5e031414d803710020c1c42184ff2d7d086e05d85850186027419680f3156e086c3588f8303ed086e05d80c30092398c2c2809d065a03cc55b835b1172216474d8a1b00ba48843c5826b073a29440eb8d6481771614061809d065a03cc55b8573009222e45ed8e9b01760d6c73191b903ee1e2c13589d114a222441d4839d1e86017410d91d303ae26d419a8f4705ee2abc49283790c720cca1cec02705d63b441ce83fd2af1086e09385348177086c05d80c5813a030c19685c90b0a03cc55b8573009222e474d81f103ee1e2c14d8307018a13965578ab1080a36ea183c0271a2d031618180491d361614962814b04b60bbc42187df205d02ee10d80c3013a22e40248e9b065a287c5ed84e50aa215a42b3803902560e2c05d89f3018a14241838e851a962aea284c09d0b0a030c19680f3156e22e427285690436159c01c812b009215441c580bb13e603144468a4b13722f6c74d8aaf0ae62aec52f8a7b157a1f948818d74818b030c04e804911722f6c74d8f83060e3e0c05d8049013a030c45c8bdb065a142452580c48a1326e42c280f3156e15cc5578abb0fca1eac6ba8a5e818b030c04e804911722f6c74d888b11220ea406285288177030c04e832d009222e45ed8e9b11162944446889108760ea413f80c5155e5bb459d960f2e4a0eec63387a901750e2e061809d065a16140798ab703ee0e2c97d902f0ff22c52272c21b0882030c04e832d117201242c280f3156e15cc5ed8e9b02fe07c40fb878b034d128696b88908883030c04e88b9009222042c28bdb0fbe20bc817817f82fe193c34481431fb105fe01c864d02fd086e061809d11720124196858501e62adc5ed803304361f7c45092710c4a2ad42e48c1f237220bc0bf421b8b0a030c04e832d01e62adc02488b904360d6c73182e5073a211c3c581f6873b1a1c2b49460843700cc01b80c3013a0cb402488b917b6086c2e4839d0c4a547c38c85bc873b030c02497af1ed5086e10d83998092027406188b917b6161419680f30cba0a5c0198ab703ee0e2c14d855102fd0e2e04e80c3065a22e40248e9b143e16140798ab704d62944448902f04fe2aec3d4848d29da26ec6738ab109a24cbc722853717190a6e04e80c3065a22e40248e9b143e16140798ab710fe09ac528889107522aec2b9976f194109ae4418ab684371614061809d065a03cc55b8573009222e474d81f103ee1e2c42182ad0f0507de2b9888d231a29420f8ca1f1f062aec50e826b166d069e3c193d9108d05be01c85670c9a3e7a08bc64d0739030e04e804902de22f47cb809d02de22f408b888b0186069c47b8df2834f030c04e816f082e045c2c28a95031a2abc0ec8ab70a1230e43a98ff503e23e0c25040c3822e05bc04e8c9901862adc2b984408187045c2c2809d02de326445e804901e6076490d874318c22abc2e4833f034e030c7c1941a834f1aa43fe837f1b46292481b93c5177105be04e804902de22e40d38a5b0b921a6a0d3c09d02de22e454a81170b0a1754a6d91ff01e6287c55e8abb156e1a342b9870f11222944246838a82df2a5408b888b0b0a027456081a70baa03dc0b781d9156e07dc1b49207053505be04e8117152a069c07b85d511161614aec8369240e3dac079816e834f16145608221034e0764b358abb14be1e7c0368a36834f222c55b85731ce104b60248bde822f0274024812d0b9218dc560821b022e5b9c3128abd157e547c25181a6822f086c096809d0092172431b80f710ee3204110874d0d46045c33a86db155e06ac892421b813a012409685c90c6e161443b8c811e8a13943a680f70e2a2adc35090f918aa086c381891507324facaba4915952a245452f4877825a027402485c90c6e03dc43b82491a3121de096809d0092172431b80f72bb619d443b8a51214121de04e812d0b92012431b80f72bb619d4b7f86252a3e128c8d789ff129919d602485c90c6e1a8c08b965106be252a086c57313a22944086412d8e2a2adc2b985850cea21dc55a86392d52270c61e89b302590436086888c8ceb02740248c810cea1a6a48ac06d26362bac574878f2441240631c898b263e1a7c2f388e1923e039208cc119136922ae62c8a668e2b02742c280f30e2a0764557873f009221dc60f96ca90ef1a8439f804917b10926350873f1872092238ac09d009232042c281d9155e03cc38a88b918c25ca410dc6a10e7e0124a668fd5043640b238ac58503b202740248c8101a30344747469b952a297c5588d3714a2379c55a4509956e2b0455d84050f3e22345258573023107de55a8abb0c72142453d41f583ea07dc64582bd1f1d15de02486a10d3504664c588a50232228215cc62b1316229497d8c470bce) (ReplayFast.packedGroup 6 0x16c55d844115822ae42318b5d0692185475680490ba6016c2d686a910b6040cb45849d145d118e02485ad156e0d9c558836914f6016c5608ab9144a2ad2220cac1157e269475d43f39f7203941b48361099a3d9a1dac3b515750e7654a858514f62ac402d8ac11116091455c8dc513c2278c4f489b91c5e237c519913d134a1f9c5578abd03b220ac0cf8ab6864b07640038aae81cb016c562806115660e7453d85d3156e01249b78cfd11022ac419f836111722a547dc81a314a2292c4af898b064a03940db8aba81cb06b40d5805b158a2ac47f88abf2dce1a845e281071b7622843f980e4864b0f046518bd7064a214417d85e70bca2284085853301c90ed602d8ac500c22acc2e9936f1562012467e8361152a0f0444088b9067e0e7453d81b70e661b143d587a9076a2adc7dc81a319462944525885105f60bf44af92a11316342419243b580b62b140308ab30ba6012467e833f26de2ac41b08a95078222041ce8a7b0e6606dc36287a90f561e2c35a821311722ae41da8abd0df2452455a8aaf07e6447ca2f89b1170a1b321dac37f1a0a244a1cec74f08e90ace35a888b102a37cc395879f102a197c5588049111623141598a5f02ca0e6c53d93d7152a2dd461e8c4a873715844a48a291ce90ace0308ab3056602ac53d827515290e6655e8b5b01f20324560438b93c22944b6b43838d525eba1bcc91f0ec90d362b98a2c8327064c9f341458ace15a445f9631179630a40a2817b190e52fa1a0c35320990cce0e890070dba148c8d3961e865b0bd4a7040ff81fe0912183c2eb2a6d0aee00f8553207a1e842af8c930cc619a414f862d02ca3af215ac08305ea2f1214dc3631e6909ae52189e514d1091e17693fa844f113c41c845284431c5c98692132a01087ebb88a8a8437058c6f440e59a6e292c4c588a508064bec1e0869f11f2247c2c085e70eca18c417e80e483e30724445830f00c2012455982190c4a5b742dc804f08de148424e8fb90e9a07c441842198392085e55883c11572309c52f4203a5f6331a0fbc0490e92118a0f8c4970e9e11d400b8049126608145ca85871d8e51445ee8f490d9e0ba411382bb0475072607f8ab0821b2d7c2c340ff957a030c2fc8ab701fe043450f80cd87822aec53d81b7019a34da07fc0c30b9e061408680fe830b0124880410d818604340e48185157907263a682f10d463ef20c2c0c310de2b041e080c310de04340248c7f157e1a5418782210f1e5d245288a5314ae297c4af8a0d11be512c0ac85f91ec63d9c5498ab709c613842f18b6f27720bec466417fa1762eca086c0c30bf2030c437818d155e173c0248ab70c16183ca10969b0c4a18e455a85b9281a2b0449081c881ef391424188f4819b0d043468a5113e6257c4ff9241063a2fbc7228fc8818b492c57840c380c22aca05dc6390d1a2f54667898b0af6573c25892630bca12bc5a040a5926e4f4204ec6ad0d5641249d04061818a2aec04e80c30b920184066817f156e16140ec8aaf0d52031408680a51f061a2c05d81f08187027403080cd02fe2adc2c281d9155e1aa406284f7021a02944d28f830d16030c0248c7701ee06140f8c1f113e6352a0f8ca51262e2bac9f18ade830b1aac3548049022e31d43238d6282ff031455d8573018a018406686a91f0639aa086c09d014a018406686a9134a0314061858500921c4c6838c030432172455b818504062cc2066c0a501fe031606680610d42027406180c523722ad2066c58500c21a840798ab7014a1a8c4d2927080c30294061809d0b0a0124030835b2a8222f48dc93a70e26033462487d301e6085c55b8b03021a294452989b919a627fc717817f0c725aa20bfcb0d1612299c3f38246821b1614061806106b6027445e80cd0fa603cc55b8049189255048dc80a5112222341d4827f02fe074c10f817b005214140868b0d16121f9c24188a307fa5bac2da8aae821b1614061809d00c246e41ad88bd019a1f4c0798b03156e18e416d810c819b2aec024809d018601849d38713237255041ad80a50b0a033455b8b03030a26943ad8e6f112222341d4879f14e62c342468ca10c7216243468d41136a49249e34185830a22343cf8189a4e22c320c2ca51137220a2066c061014a030c04e8585017622f407988f703b2012463b954106b660cc0bf821f0ce6282c78a40bb814a02ec4f980cc82ff0cf419a81852521033656092b3157d02ee2c280c3013a01249d3871323720d6c0528a511a420ea455f95810d1e3282030c0a50186222c2c2809d017603342e48061156e03cc0ec8ddd073605fc52885291a4105fe05289f31c8503de7c18d0715ca500c59840618186029404e80cd01ee172405d80490ae605fc5288a53137225147178e9115ca2cc4536858923a60aa423f806100d606246ee8c03165a1c4caa184831c8a2a4c9968b8c83132cc45728d071512567c1a68013199636b40c48d75119a2ebc996893b0fda3fa20bfc0c3014a02ec02497af2fa9033606680bb15764f8c55a40cd814a2b0205dc0c3018a1cfc2c2888b014a033402480bb01a30c2c42d40bb956a161405280bb156e076406840bb8186031439f80bb0c724472062cab1014a16140798ab70ada2b042c2888b0186029406681c907062abca838d8c817716140619539111602940668049205e1f7c4d28e3503e6))) (q (q (ReplayFast.packedGroup 6 0x2b147818ab102ca199c4f08cd313be190466a84a5155e015454a8603156e226c62c9235192e100404b408b902a026c55a80ab1572014c3a380491116022c55d879f131a360455b87df134a4abca8a8a348117018455980530b1e2a5440a800b01562ae404d8ab52dba1d1c00b80cd06ca52ac6e28d1d156e277c85d8aaf1b02022c4d2803901fa3cba066ca9514be03066168ab0813702ac55c80530e8e002c52f804901822b0402d90a31d9a2b1454a8ab100c20f040b28ab30b8a24cc04d86a102623ee46f4409b80b62b140308ab30156026a060c0ab00a61d1c40a89311566018456280c11e062ac2060c0ab00a61d1c40a893115660184562822915762ae40058a5f01822a5402a83ad155d03060558ab90016297c0b280530e8e20544988ab300c22b141148abb00da1584a5640ab80a61d1c0058a5f009209140308ab30b9e373c61b92071bba2b04558833f152a02ac55d8b7714ae237c0ac82450782002c52f8ac115762ddc528895f289627cc3cf806115660fec3958ab512de2a4c0d8864116de233484d84810d7d02ae029824500c22acc3a3800b0d42005c7de80ab1fea288c33694208157014c3a3824500c22acc3508fbd1b9e17e4a1082c10f7e2692029c0490182014c55c82450b9e06144458df31f462dc40e48a9480a703040058053158a02ac06685c50306014c05580cd158a030423b88cb01cf2aec1598ac0819b002c52f80ab15620594073865f2dba033455a40ab81ce197c0248ecd01562b04b6e8ab51bf25aa2073c65f157a01240738ecd158202acb6e8c8881570d9406080490b8a02ac61a40e780a62b1432f80c10016012407396dd0b8a07c407940e781ce03fc55a418383e22a5207fc0c10b8a002c52f8ab102ca014c562865f009237a41e080f3a0c22a52073c00b14be2ac40b28053158a03042ce889b1bd214a41e08a95173a5142029c65f0182016c02980e5adba5a6a066c66505b62782060c00b14be2acc0798061156e09142b98ab901822ac40668ebf1529033655980f3156e018412280c115722b1402a913881832acc030824515722b14024836524661d3c5608abd03060432055c74f0e9a01241b28c111be5002e02480e50ba60334005887b01562a540608ab1182222ec073874d240e37ca073c0ab152a030455880e50ba6039c0ec80ff0b5d076600580e70e7e2aec0558a9501822ac40728a7b0092084455c80cd11762b0455f89a513ad03fe06680ab152a030455888bb15820124005887b01ca174c6088ac501ce1cfc55d879f04222ae495780ff11ce2ad207fc0490422174cb2b8393097221c428c960681cf012407280ab152a030455882111572033445d8ac1001621ec2e98c11157a37cc0c68aaf19662ad407f86a301cd03fe066800b10f6039402480ab152a030455888bb0ba630441088ab915822b143898865157d02ae07280ab01ca2e9455d8087019a002c43d87130ba61d3c9038ac1157a1a342cd8a2b08fa34c456240c1882e0334005887b01ca174c060874d0e9e481c55d8ac1157a03fc55c82b3158a060e0298d6e8183105c066800b10f603942e980c10e924dc456080ff157241fc5ae81038c062ada060ca7b061e002c38980cd01ca174c0248abb02062b147e082750f1655cc56088b90e86030455e400b81ca174c024800b110d040e53d80cd00b62aec220830f276a105c56082d1036e040c45780e500321d4c354860303062adc55a92710fbe05fe8c58eac819b077455c80e500923a4c2e98cdb152a2e8c53d8885067e2ac444080cd158a016c3018ac1156e0b440bf873f157606dc6958abf0ff6040a0bfc05b16ba2b02066c1dd157203942e9804919b62a545d18a7b1d262ac4440888b03b22af4066874915821b4455f86a3196605fc55a80e7155d033655d80e50ba60124440871319b62a547498ab1174629ec7e0878b03b21d4c7c38abd03ba03068a48aaf223e033455b80c113622e1451740cd8e2603320ecc0e50ba6012466d8a95174629ec7498ab103b222020eec0e50ba6012466d8a95174629ec7498ab11102091407f81d98e862b0439f8275157503960248ab300c22b14122805b15722b0407281f71576076444285cd2dba2ad486e8abd08462acc0308ac500b62b041228ab90ac22ad43138ab703ba0c94a0b8a9483b304345598061158a07dc02d8ac1048a2ae42b081d9156e3ee433189b7033d07665598061158a22c4558805b048a07640ee8aaf0bfa137a0fbc0e515660184562810d0e7e450455a834700c2091455c8ac500b62b0455b8d1d239104365598061158a016c5608245157a03cc5d040e595660394030824506ce2b141b483611f720e72081cab1152a2abcb76966b13e90396559806106d209141b086f280170d9c02485d31102040c562800b0bf223141da836715620d8454a83c1112230f41b48a7b22922abc0fb8c21157e2af4b7387270aaa5b72005c36914f60d8454a83671562040c56280e5158209d455d8ab707e603fc350817f155e174c02494211d161664005810d08c7269479643f386ce040c07280490ba6348a081c0490b5a180c1f98361152a0d9c558836914f601242e9888100b62aec2208ac1112a040c3ef87e7157a1aa43848d050f05040e02485d31102225408180490ba622644404103809216b455b8361152a0d9c558836914f6) (ReplayFast.packedGroup 6 0x297ca10945115723ee40b2877922261992032c049186a1714027859b0662408a030c88b048a016c560805500be2af43018ba080bf043402ac05314f6002c52f805f1562019456080550e7e2aec0458ab300c2091438f8ab88117015439f805314f60194560873900be2ac4046800b14be01242e283fb157202ac4a4839b158a261c41d89cb22ae1aa425c96572dd90156032808d0016022c0488ab300aa2ae47fa82f30c1e4a443508d8912e250844f685991d15015604680911566171402a808b00a629ec0328ac10e72017c558800b14be197c4a4839b0182261c41d9157065e5bb2048c0651582002c52f805f156201841228ab90122278c765409180ca2b040308245157215840058a5f00be2ac40298a7b05a21ce400980491c5e236c67384d31af2332c26b86bd1575015604580651582017c558808d00a629ec0058a5f009230d44438ab30b92018455c8ac500aa5bb438f91571576134c4c2408b80ca2b040298a7b0016297c009805f0da62ac40468049152a0dac61a88871566172403690ef1afa245c2698aba80cb017c04680530016012402d8743158a01841c6897b1565017e045808d01222ae40298a7b0016297c009805f116222ec5628ac100c21ce42b08ab30b8a03cc54a806509ae135423e84a30b362964104951880cb265c67390bb13c60194557405f811a017c02d8743158a4084061405f811a022c019803500a6012402f8abb0e7e1a844a187d3204230c45e185770cee066c65f880e80bf0234045809100a6017c0798ab300c22b14078812280bf022c04680911572014c53d800b14be2a546be8ab3053a2b042b08739026228fc02f8aaf13ca0196032938d156d024661c85c9117a1d0c5f1408d811600d40298a7b00160124046824500c22acc6e785cf1582039c0ba8c77117a30dca1e8a95053a0924389814d02a6576455d879f036e1b141d48cef215a0e8a046c091102a012404d8ac5011a033439f80c1214a04c2046d6dd156a002c024958101fa105c0788ab7011a014c005914902325f9a07ecab31572002c52f8ab11ed601548ba8a94819b026c5628091102a2ae455a8053001603f44e7409b81225b7455c8ab50116026c55d879f00c22acc0958d81131a1fac3f68ab7228a23d4032916b155d026e0308ab3012220540558ab9156a022c019805300921cfc3508d85157e026c1ad8971258651f46b481f30606029471a8a270fbe34ba04dc053156a024455c881500c22acc6c28abf0d421cfc055808b006601248a48dd7155e40540f9840d093251b476c4091adba022c0298ac100b62b141c68061156645245578065156e226c04d8cf50121026e560805b158a014c1c680611566022c09586e304261d6c04d93c71496068a045c08b1582002c02480cd01fe2acc0308ac5048a22c40788ab9156e15cc2b08fb90cc64d544f08abb13721cfc61897e6811b176404640ff819a105c0458ac100a629ec00580ff152a0a74098811715761e7c51f815115720fec55a85f9156e226c31c81971119054604580cd01fe04c40298a7b00162a54560811715761ce452f80130cbe158402f899d13ca410c26a847d094605440acd6dd1b8905462e2891b2a31045e04580cd01fe04c454a8ac100a629ec39c800b14be004c39f86a104922ae42b081170b8a250c57085b3094613544cb90bb1bfa2aba08bc08b158203fc0668249157215840058a5f0d421cfc0298a7b0e72004c02496dd1bae405423e811709ad04c654a8ac100a629ec0248ac5048a22c47e38ab9157e26944eb8abb0e7e1a845f490211bae164c80a40ff819a022c560804912fe2ae40798ab501fe2b1407ec8b11f8e03f207fc08b15820334079804912fe5b7455c85610016297c1ad805314f61ce400980ff0e7e1a849618d5f0946135408bcce713c6371207fc08b15820334079804912fe5b7455c8abb0f3e206a07ecd85157d03ce024835b00a6002c2e28f8d02a22e6421340cd8116014c0058049019a09140308ab30b9e039c7fa83fb022e1cfc350937100720dac185860f1b1225c46dc89ed1ef24e92073c24500c22acc5588ac100a629ec073873f157609d454a85f9156a012407940e780162ad412280611566173c0298049110e0dac07380f38a5a2ada073c24500c217e455940cd81ce2acc0458ac100a629ec0668abb0e5a2ae4558800b14be01244e793570b8a18941cd85bd1076349c5cf40e7819a2aec0458ab915622b040298a7b00161c7c52f40cd8116030639f805301562b1419389a515822ac40058a5f1572014c06040ab9572014c00586d315622b0453d8a5f009202ac39f86a1002615840ef87df018331f43ca40ab81ce2ae2045c0530016012402d874317762b140308ab31b9e0244109838d01360dac61a96dd0115026e024874306fe34146d186a91cca17140528bb88123016c562806115661d0c029800b009202444b086a11faa4c1c2e29015107e56ea045c05b00162a5456280611566373c10b40538016297c024805301562ae404d96dd01162b0402d90a31d9a2b140608a94811702ac55c800b14be014c0458ac51e062ac40b2809b2dba158433389e113720334ac085d91bba5f9a066c0ab01365b740058a5f15722ad42b0805301162b147818ab102ca199c0668d1d0205033655d8053013602acb6e800b14be2ae455a85610116)) (q (ReplayFast.packedGroup 6 0x4f6a2ecc74b257d0d0639d83408baf0d147db45d5a3762c6a2e9c35d112d173e1ab94b48b9b009c68940c186b203022e4c6af19b111b6350846c8b8b1a8c7e645bf8d5652da2dac30321f516ce42c92ee8b5f0d5ca48442f880210ba184c6a91059041618481048b5b1efc7f2458f8d4e196a2c3c8611afd15de638959a8adb52bc22545558d424fba2a9d1230881133695884cc8a6711bca8d452d8bee2ada28cc723169e12b451c8ccf22de02643fb87f9182d142638e86ea8733211442082e508ed01deb87807683bf1aa40ef41d787323db2032c02900fa2f34b0581d68017002c03244f780162d6226cc00b09b113be00596a089db002c70d44e5801644a2271c00b1eb51386005946489bf002c2eb437380160dca269c00b152113360058b288983002c57644b18016231a1b6c00b06d90dc60058370895f002c5a244818016230223bc00b118511d60058b4888d3002c2ee445d80162c3a226c00b0bbd112e0058afe8883002c5554435801629d2213c00b10c5108e00587568843002c3a843fb80162cca1f9c00b0eb10f8e00587548797002c5a643b5a69a4bec47a421b878a086a1d6d3a52ab902960528706873b35dc55e439b8e5e49ca1c9c00b29162b0a1c6c00b15850dfeb8785c086d73a1491c8a3b14121dac5468b2f1b1e2a9a1b4c06d21190d9e5ca888881a71e0c069878080ef01dcb08436587b2094c5f04361a9961484108937d29a64b14a1d435b8c5637144f089b91d22304c55143478c6649e2195c32b1e810cc6b03844d2a31027642c809c865f06649c942a192a60a82193cba915c50b6e42c82da864b1fec44c8ead04b60e8a186cb950ef65942185c5250a2e1e12179d09506190bc678c802885b71abc3ba800f07490b46241869e85834af40a542b38f661a8c152c7830f024f94a77429d8d624da213ec7170d1a0d14a2c822103720bf444f8ba7119a117464a427983ce063c0028d5c84eb3c943a5877284df3094124c6652ce209169a7888c84530ffc9468421123e2e2c13790f684330ec46a942178b4a1b3cba04213909a1ae44de4211810e56d2104c6a5196908163fd889503ef32bc12d8eac83e30bf4468402b8c6a00ac45041df90c21c1a0eeca3b187a23ac45041d988a6113c45a90ac83931c5c3468a3b13e22f440db8a4119ce2574602848d039200541a596a318a6399a0e4c7170d1a28ec4f88bd1036206e46a68a4119ce301424684d70a1e35b20d1c48d0d1a1c5c7e88d9b147606e40d88b1e832f23a43c89066830b0a9c6634183a23219a20b3c78102b74f944224151a5f60152099c55f12a104c60898c1a803b09fc4b98a0f079600740898e510f5904b61e8830306760cdc1ab81d6807b00f446641238f3637aa08cc79d077237fa08bc3e71e6d041630b8104821b347c57940ff868a21a451d895d20a601bc4288c1a81fb53542dc40f3962e0f0c8ac40f185da4002073ca0101c31c943f8869517de4654704813f198d034e130825b163a00e4277920920310336176835708a1030e13c9046818305f42e8860b1bda2f2c6ce8018815744348b4409b8d1a2fbc579409185da5672046c11323b900fe1d582f9130626044af896d063e0e04ae182a5027200fc0858c648117208c40f827d0a1e2e2a034c86b14724c7c5a58b8c80cb2c0457f8d5515b901865dd930680bf1ff4422405b80f6034a02aca4313ca09ac8368cc680a71024663897d18f624bc0b3404f98d609ac21a40498d42243443e948a808f4a441fb400b80aa002c562805b1582091455c804716ba2ada023c00b158a180c02f400b80c201240238055157a013c44591a500be197c55d84c500a629ec38d800b12fe2a542fc8ab707c62ad444d806880c301240238055157a013c44591a51172017c2e78885067e084c55d805314f61c6c346800b14be2ac4096971d00c21abcbd78aaf2dda36ec6c68529128e3d7c3fb8a5114ae04cc4f988df1ae60382030c04700aa2af4027888b234a002c02f85cf009222e44858ab700c2189431c8b9329c901860298a7b00aa2af40278abb1562323c023888b234a002c02f85cf025a012445c88850cbe084c262871b14be32946dd8aaf065e2ad42568a9f0af6265492f40479572013c02f8055157a222c8d282131576014c53d800b14be01240238ab50b8a0f8c55886d308962abc030862519363ee2030c00b14be2ac40b2805300aa013c10c8de912c62a52023c0130e3612b43178d810af632943fc89ef13ba26548818d71008e458c0ad88f4809f015455e805314f6002c52f8727009e2ad4256806115725b746598ac10af6265486d847d22163cf2030c05500be013c55a8abd10de17e458c8ac0809f015402f8abd00921714032874915821f9c02786c92f5e5c9402f805500c20bc42e28065009e1b243a48ac1157a01241ad897f0d3a51445d04061809e015455e80650e922b043f38061158a014c53d805f0e4e2afcb0284ed098254748dc8ab0809f018456280650e922b0402a805f0016014c2e28a7b157a1c9c024804f2bb6125c2c38abf25e21552032c05500be002c02985c5157a01244408c3500ca08145fc8d2701160dac66f8c37117610e45578ac11e922e82045c05f00aa002c0328bf9040a349c04991a70932012461a833f157a0d6c04581d3245a57947f2846881172ac4005805300be) (q (ReplayFast.packedGroup 6 0x1084371823d15723f442b08a3b148230f467381a907ae59ac55781590b3a3114788910d11ea23e44718993002a135c26a8f81096505661c68ab91fa2290c4f28158847b13dc8bf838d07521efc55d41879576061c11e8ac11be62af454a838d09ee306430a81a3156508f655d8187157a0e3490684f709b2088c3bc851d1831088e56283a9071a06766208d76830f2aec1c6920d09b213dc19f823d030e05f40b88177089210c42228ab904462eec7c5851f18e204820c3c23d15760e3490684d909ee061c55c819d044631741fe84d909ee0bb41d4838d285628ec61e825f1fda30643c58dc284bf136427b82ed17ca147a111c38d00220ea439784f715823f442b08a3b148230f467381a909ae30642468615156506761c683a9285628ec61e819d158222640d4419d89ee111c1d4838d0e5e2a5445a8ac521763e245578abf0a2651b20c3cabb071a136427b833f030e0b840f78239289e0674006825f04461a6a12fc033006e0afc6d2870b10c212f2111c4f709b20b84019803707520e3439788b708662b1412f8f89157d061e1d4838d15761cbc27b8187116e22fc56287951581061e1c684d909ee061c34e82ed03b70ff48388852830f0e3456083a915761cbc4338a3b187a061c0d4cec91589061e1c68abb09ee08f490684d907d2061c0ed83cd156a099434d8223071a2aec3978867148238bc0d4426587fa31648cb41a989ee0e345608abb0e5e136419f82390586403c55f883b2451061e27b83d72cd60e343978a951582219c51d83a909b2061c0f686ad064606ac0dc8265035209a47b08ab3091a2c7a132c857201e4a2211ec3a91576136427b833f295640e416182ed05ce2b043e583eb07ae59ac132818703da1ab411e81ab1dce1f4455c8323871a1cbc54a84f710ce4c4451d8abf13e225747b0924106462acc03780670d8e232499f47d1871a2b043978fd10ac24c445208abf1c5e1f4a132c4f715760ea41c68ac10f960f5c1f5872f04ca1f4455c8fd10ac2324c520883b1c5e1aa43e9c8230fbe50b23e8c4f715760ea4560917f0f950f3680685cb07991f2e1c687bf8e5e2b143cac79f2389050605081712fae050432581548ef705c45dd4779916a0bb494987cb18e2306414d47758c5e3712390c7210e3a134a3aec50707411d668e991968eaf4a9c55747558802466a3a9d2fb09b51d4635584b908f51d3e34088428e9b03bc0aa47498bf617fc01440f1917e03c23a3c73d1dbd1d0e2fd85ff1d7222fc2a0884b0a0e57d239fc515171d0a0614082df02951ce63a588bf05da05d464e95368e672f2c2b48f9e848f22fc123874b05da3ea400b8813057a08ea396cfd30e151c363a582ed16e61b622f0d4cb092e4a44a6585210bc257f408e81cb00ed140619b833b03a20dca238c6a10e7a1c3436c43a790c2357a162c52d0a2e0b120f5cb95007211cc0f583a688d724943ae88a085c71d04350880503de0b8c38588450a661b62197c1990962479c3a586a7065e03d432886a50db214842ec432f8e9614b4304860708e21404bf580290a760ba49e04199913a181ca3440eda0821cf481a819908e600a407683a2811f21846af846b0066023c19783a288d72eec1cc94a8887b167c39e871f28da4104396840d08162eec7e9846b29423abc21e88408e5b1cf438f8b9520823c3438f8b950d4233441d0800f10691a9e3538e968e57090c1f74727854632b238fc6a5092e1b6238dc6a10e823ca2383c5050e0e412a10bc74b03a2331410b86e08de3182437847198ca2584238ac337066a1b9e43a86e6874f19441d34707848651a41cf43b5a63e0ed2381c62b07151be645187f50db91bce08e8009038e1bc630380288dcf2f84406832e8dbb4d346338b6e88cb00cc19785d4800b2dbc4d1868f175a3574002846517fe1bc438d92dc86cb21841818a0310b6182430386ab005219442e68365209226fc36884ec8da74d3458946d18c9618c401c46cf93de40a2366c8b50d9322743038c1880f71ab4355807a8d8b1ab4b2b46bd95d62cd457446618cc22c3235cc73517ed1986585878f16211436585878d160d0576286815d0cc22dbc2f289a31bc91ace2b98c3d13664ca234ed20d1c5a136234dc33f237e4832344cb53071901866438060813b1a8404e4687903e143c41146778e5e4d2216cc6431c423aca169c2d305b106ee00d81ba86b716141ad400185f600021afc4b906bd02be31780ae80931d0402440ff8e6a03fa0d2c0230349034e14e80d283ff1e3c0ff467590c221c2339c8570fa11976725899e8b7f21842df465b8c9a3a8230fc023124117862f0861e8c431784310461b8bc2186a004c5e1001104062f081008a07178428144ff8bc213fa329d689156d1946bda8ab68bdf17bc55b46018c022ada302c605156d18263048ab68be717cc55b40ef81de2ada2f8c5f1156d03d607a8ab681f703ec55b44f189e22ada303c607156d192e3298ab68c93192c55b46478c922ada31bc647156d17fe2ff8ab68bf717ec55b44fb89f62ada318c651156d13f627e8ab689eb13d455b462d8d56218400684b91abd189e28e8e0c86b715cc1ad435f8d5e0d7a301cd3f0dcd17f68f5967c80cb4a4403245f987725baa2fbc85918d9133e2678afc868b0d1456641a5825206922f1d3bf089512be94e84ae8bbf340c1c645dd90c2) (ReplayFast.packedGroup 6 0x60c562920d152a0cfc35080ef0e162ad470890410bb211f410e817719d64b842c98ab280a7012c1c681db030613640268159158213dc906833f00a6355c04c405391460e3490684f702e2012c0ed865f03062b140ac8ac1009a2a541a5841709b2046c01c8297024a2af45a78a3b148630f485d89e51e26014c31a88a0824b00e43a58bbb05c60e642cf856a8237076c26c804d02b22b043a5811b157a03bcb77411b80960e340ed8183158a05645608a95069613dc20b8723169e387c51d8a41148630f485d8a0113ca3c4c450813f00a60a9c6ad86eb157e1a2c3ff80d589f61e0204cc65f071a2b143a582ed089e0ea445096dd01320354077c6a119c902661d4865f071a2b1431296dd0c56026406acabd18822d3a04cc74b0d42218494f8039014205542de85c101f603bc2e384b929fe00a424d8e608097076c1c6818309b201340ac8ac10e96483427b87d502ee03545288c6b169e2af4350811b156a3394430929f0072028402588a31c3e0ff4368874c80970564560804d071a060c56281db09ee483406a8a5118d62d3c55e86a109b21d2c08d8ab519ca1ecc55f87d502ee041c3c582ed067e026422783fd0a0e012a08dc4f7071a483402681591582076c3ea817709b20bb419f8d8118c6026470540d58f164ff2025c7f50fe62a54b358aaf283630bc49494c1149622943b38139124a2dbc0258da681330cfc27b84d9071a48340ac8ac1009a1d2c0c181db0cbe1f543e387df047a1ecc55f87ef157a1a843fa87f302ee041c3c58ac5152a0d2c20b83a90866049408d83d5111e2abc5288a5519a631ac4f288671e22446447c890f01323394430865d1c963b7401c80d50b56055204cc38d03b6197c54a834b156a5b7433384c9013108f6176812105363a741ea958c83b70e3426c804d02b22b043a584f705da2a54906833f1572175c45f81db2b39060e26c804d02b22b043a584f705da0e349068417067e3ec43e288430d921f7c70f8ab922fe56720acc159114a013427b8417152a0e341a5815904be2ae440a8183158a3f4479d8abf185e290c4f28a3b180a158490684d92dba018c55986090c0e19a411e8029021e4eccbef423d8c6a327c2b0866918ae44620c1c38d1fa2327c52189e5147630f42b0823d1e26228c31a87ed0305097e0ac838d0e6a01349068a9509b2097c5628f3b1146229455f87df0fce18943518abd0e82099451d90bb155e09a455a8639014a449c3a440a5814a27ac3a442698e82172c2c38861299a07b4245426590ce0e3212fc4f702b201348bc8f3b157d056602684f702b2274c1c6873509b207ec27b8ab91fa215845208e2f1b962ae420b81c882b30e3439a84d903f613dc20b815915723f442b08a411c5e072411ecdcb071905661c68ac507fa1cd40268a95241a13dc26c833f02fa05644338a3b187a42ec557823d2fa2113c1708d8b1dc6228455f87df0e921acca108ab2847b36bc5624159871a1cd40ac886683530f4ca104159958a2a5451d8c3d22be42ec09f84d903f613dc20b815925720b4c204897712a9056644f8ac5152a28ec85d8a411c5e30f409f838d241a13dc0be83fd0e6a205420b833f103e208c3c596050aae331c14b82a702b236bc2274159958a2a5451d90bb155e29045008c3d180a0e3490684f70e6a013426c82e71b5e056455e85090dde2134a108fbf1565056635187411db2056401c880701a61e041d08857126d05661b381571e5a1d220abc5cb21f101361c68a95241a13dc19f8abb0e5e05640ab8ac1047a05f412f83fd08a6113c45b82c3158a1e7c1328fd1009a290444f91b0809b2b143cf838d0e5e3f446498a3b148615744f88c3d03524bec18c831706220f247c986c111d204dc09d884d009a46d212fc38d241a13dc11e815909b2097c45b93fb05ce3aaa12fc8a50c4a0e340ab8ac115762b143cf8df3047a05649068a9509ee3cec55f825f0256190c09c8ab52982172c4308cb1155e581c2de970f0976141c76c425f871a055c5608a9515762b14132872f09b207ec27b84171e0e097a132c38d0e5e235c69a425f91461fb463388f512aa2dbc3cf872f05a620942ae8b8b0792471211ec38d02ae2b0455d872f152a13640fd84f715723f4451d8a41187a38bc111823d158a22943cf91eb1a6a3c4c31a8d1111d108f61c6815715822a5455c8fd11482339c2b08abb0e5e0d2c90684d903f613dc79d8c9f157e2294b6e863500c62acc24684d7114600543f684c684473f445208e2f0ac21cbc20b8dcb039318d4319889f10465ac495c8ebc830f18ac027415795760e34906833f02b213dc26c82ed2b3a2ae4a158a4313ca29045008a3b187a2a540c3815702e231ec33286690c6a15440e48cf1158a34d44468f1308761e2c579945f19c22af20e4c4f7071a48340bb84d905da0ff421f81c918e22f94ad641c9958a37dc451418795760e34906833f02b213dc26c82ed2b3a2ae4a158a4313ca29045008a3b187a2a54227845907fa22d45628c6318ce09ac45190bb23d634d4789843b156a43b43ef8aaf15e60a5c2068abd29521d140ef4159871a2aec39784d909ee0ea40c3815915821d140e48ab922fe5a3c56241c9957a13dc11183d7155e0e34a158abd152a13dc6238f11175623d447181c9106d05660c383a9071a2aec3978a95069613640fd84f7102a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ba47c781f70d4651a424c8274800f0e441ff831f0aae040c040860d00f644e427b842d159e13341d5800710d21d2c51d895d063a1bac0d58e7a8723020403d831f0206168c3e2862b114a228434e83fd0fbe1a8c04294970f060fd4a3483e10722179a34ec69d0b46040c76d8abe8d3b155c55e45e79ef63c943a58cd08bab38cc58541f185f607c22d1c60d1571155e040860d09ee01ec18f912b03560ffc08281030a8630746ac4543a2722b3a082c07b0e7a1f1438f912b0b3e0204a348b951d5a041438d828905063cac66885d51d5e380477f43ff81022a5218fc60d00f612c447e8d01063e0ffc29f85ec863f2b3c56a8ad70fc6387c08142058a8613fa042c8a511420ff43ef81f680f7040c03d860d0e9901ee03d860d020632ec04241118e5e2c82042c7fb11421f7c45283fd1132081203dc38d0206168c45087df25f61834040811109ee179c55c80ad0b0a2afcb738a9515763d9c3f9868f0e5e50ac51d8a4313e225744f2880b1fce000403d921108fa09ac35f88f90b024c0203dc86100ba01ec042965710b631c42df858705ee155c41e8745063e43ac68283a913b11a2643096070b7a12e4362970e8bcf168c040860d02062ae427b886b1486279451d89f1157e2a5455d872f1fce202c558875314be4cac47445a38c1a168665d81028223040c088860d0f590f7e2528c97012d044608881031d5a0f7c30681c185021e543ef83fd040904461c681031d5a09b430680810b42070405684f70f2a0a0444f82ab10d6290c4f28abf157204443f9826b1fce259433241c189ee1e54140889f055621ac52189e51472333c51d89b306ea11a40e0859b0af2432c2b2847d0bce2dbc48f87650b451686081860d01021e541fe8ead04da185430b805d0d1202b4088c4f70f2a0a0444f886b148627942d08ab904d63f9c332841b02223ed2344d10f26b21eba222c44501f6517a2d1c4f710d6290c3ca8281113e0aac4f28a3b12ba2a5455d8ab115722afc92887f31d0e32a22d0c86b1472333c51d895d157e229445092fb0fe62a5418f885105fa2ac455a84031cfe168a2a2c4e319d1116e22d8a9c8a071c9c5df44f986022332040d00301011276b5d970887db0ffc56b434990c2280a179c3fd25a25bb2140d271114218ac58240dd8af21e5431c83fd0bce03746f741c1960a18ac6e440819d5a02043e185a10fc2185430b81030c1a12c4140808707da006417987ad2996171c976914d093a41e40e093670142215c77642f38606523412d85cd0baa380408084ff0d390a06040860d0b4212c43f0810306921d320e0c6af28be3dcca1684f92ced02063f086150c2e3ab4081860d0102021c0e094cb093a1d3418195e50d1217320e0c7ad2aaa056e1fe879481031f8430a8ead02b602042c98599093a0a042378857139502060ad860d0fc21854756810301020704140929105e61baa140c33b038e0a02179c7510a0600d42a28e5483831f8430a8ead020a0bca040c60d02061f84277815b1d5a165404086eb002e21845b589cb09724a449d281c709c21d140e040818c1a040c2778017010219b63638ab889df32ec7b3415b8c1a1f8430a8ead0206056c2cc849d001a0bcc3a6428185020cea179c3032bca0a060e684ee82b719b41c6860d02061f840ad846308d2005c2cd80810f59056e4358a411472290c5008ccf13ca0bcc3158dc90af25aa2040c30316d6216c6948ead0c1a04141408081274a13843a2823b0e0a1c040ad847a8f7f1f7c79647adadda1e566178c5916091de67428d9315751d9e7cd96e68e9b44e455c46ebadda30bc90046c78c565b9a359cf4f1a9e0cea1a4c7b50692168444c8ead060650c4270808109dd1ab66178ae28d3b517ca29469b95d64c44572468988ca04021f6c3ed13f919b61c985ab29a6183419f8bf107ba4aaa2ebd42b15751306260942b15c916ae3448b550981159609f93348abb1c6c7564557a8ce22722a8cae50d7a1afa221c4432c4d14fe61781028a7b1d2c9cc451f811215543a08e1d0932125c01493a503da19b228ec5fb0e922f2c17587b92c8a116226ad29128f64e92264c8590d621abca9f44c789ea1e1a259c1d1103a3052245c0d316f111261e880d524aa141c01c80fb1bdd111607a83cd1eea194221fc2ed20d110ce28e8fec886339246de43eb9c921e021e6c4fd0d5e1e021ccc40d1c9d0d2e3568e3c830712ec0c1432389ea5b0a18cc317176e0c4218bc8590d5e19441d2431184b646ac28385f32f350a6e3508e1684d3172c92a811a8473172c08d41c5838a07b411c42658b9640340ab88610915097e17383d304b65fd211ec17d047a141c3a483d32fa108f627d861f0e9100be0178644843b4954354829d0f0213ec27e84f50a0e00e4a36836683b71fb43ec41838a7e3b0206ac6a9100e0352092c1250f01056646a8a1711ea223413f801d0f5a459488c934e82731e041fa812589ea00a208dd00d285d027e4508da10cc50266430809f1dba16f2026c2ed18e222d402640539fa22fcc843404d87d60a6a025c4d9009a0564560874b09ee0bb40ed865f0096014c3ef884502362af435080992021046e0ed865f00961364026815915821d2c27b82ed00a61f7c42293e50fde2afc35187808133012c26c804d02b22b043a584f705da014c3ef88450a7a159401a81db071a) (ReplayFast.packedGroup 6 0x28ec50489f107962c9459088ad2d4e0b3c9af81f680a72ac45608053011617b4b9680e900a6022c258955715aa30bc30386090052313438d92e3229103a6003808b00a603a408a810b147655ea085c08b000e1f5c0ae85ed188a4d345498b6f129e12c44ae896d2e5a555c56a80e3185e2a9c44e8607212103a63eb815d164e2cfc59883ed15ae03a43cb87992af628ec602896d1b1a1b4c37c876111d20ebc1c083850216397a0aecae320e62ba45758ae5158e1b2c3948867147628245df8f11221a228c1bd824b16de423c9d54115800e014c3c580e92af6001c0b48abe820b478441040e9967e55ec598868f147627c40bf4053811612c413a886101d21a849a08053113a51a42908c3b0229014e04584b101d24d04003878b189a182402983270ae613dc4358a3b180a162452189e513662b045498ab90c5641b46c5866502ba198a029caf515fa3b3c02940e986ea022c2588007020a12a427b81b1050e22b435e903310d631ac842829116622cbc3c98d8b0f222a4c9a68c450c5623bc6618b8d12460efc03780e911e50a4635e886b147610ac560410584ea218404580070f163ad414383dd06061494014922d0692216c08286ab20910a1e1ba81b109ee0dd44358abb148238bc51d8a0909ee0a1c1488ae915d61a6c39481b907050a4651d895d13e20a441a28729068610ae39489f112ba0d146028a93269a31142ad8b6f20b2423cb2a4383948238bc51d8a0908550d0e5208e2f147628242158b24852328ec4f88b3f0d1e12ba143c553134e2aa45538a99154242a46c9876b188a3cec9a682cf03161c9a0d8cafd0ada06c213ac375011612c42f382910ae609d49a084f710d6306c51d8a4313662794140845b0f2a0d0c849889f210a01bc201906d0d3e238410642758bce0a442b9808b06ea12c40038275095213dc435867d210a306c51c82810f2a0d0c0379075080624041c1828689530f7444e42759d6a149413a4291811612c4148819983320c763048c4c8523022c25886090c0e51a444e82758bce022c003878b04ea12a2143c31d068509d60148291050e51a4003830306764b44960827500ba0ff419f8d0718362374a24957e876b18bc3cc83b511d10c7627b867d10d6290c4f28a4119ce38bc51d8c0513e20c72254ca9500962ac44358a3b1482290c4f88c051c5e339c4f28abb063b2ad42b8890509c60c747d7912d1c4e18bc25445e78116001c76240e385f20eac0718d5885f706dc2b9868f10da2da451d82fb05fa27c4602880b0d86179c89f4613901623a22f3c5732ca914362b18fa681170e34045850d232e184ca7887b511664a9c3518be70bce3a9c34e8eaa8c27022c309919729e2001c953966b0e022aec5598c5b15791c060258bec8c27022c28687b50ffa1aa43c185e791663aa4309450d8bce1434af345e78a1a022c38085e7225653c40d58ab110d628ec4ae8a951ab22aba380d197000e53c4025966b15762acc55f868f2a691b1660289f100962aec5598abf152a1234347872f0ae61634361831525451a761478bb70f0e242427f46878e8a069a2f3d4f10095155e19f804b288216aa286d2a70115140e3978aba890b1c7424244a59c8a120c54992dc830b04fc0c244298c6e16e213bc42904ee10921e7cb6f11ea2e2c99f848f1ce50b2620082c91422474434383ce890b21ac5208a01281228e49338a3b180a15c467f8a9316de23e40f891db0d3242e446641918322079a215c55b03ed0e463478b7c8707143458641b183622bea033c72910ce28ec4f8895d068a301454f81db1b2a01bc033848484eb0f74181921f066a0d74082411585361dca07ec86101f903fe430838281170e340458ab0807b333c2b884a520b619dc3f2803c811709d4b7681150a0609d456091970aae1004201865f000e2acc7e88a3b180a228431e88ef16de23d449683911fa2291446f8a411c5e1cd42d4804b152a03fc474928301160ef421545a3a4aa21843518f8f29be0d7cb28442b88565c2c4c445578d461f7c8c58eaa8a070f842718abb091a3fac8cb442d8c9200e213ac115000e09d445186a30f761f7c3c087830a2a44541418eaa84eb228c5608007156609d455d85030fda197c2ce84e3085909d60038ac115662aec13a8ab48a0739148cb442d891a3fac901412596f604921b3c26306cd045608a8abe84eb123439a9330822b04547464169947627c43f18f3b2b0e4acc6874115871a197c0038ac104ea2ba457d87351fa228ec5228c0511be10b459791970ae616a47228a9307222a9c27b80ff28f223bc47c9283171a24b41de842b02d25a8c08a847f03e110b6003827515f6465c1ffc573073509d6560873515820ffc0038ab3232e3f446c5863d0fc62904717912104e906c67758af715361a3c27b88691b2228ec52081b90362282471781f687ff2b041ff83e11fa228ec602839087ff2b041f08fd1147627c497243e1800e2aca18ecafd167e2cc4347831c84eb2a545588d8b1e7604fc3f1827487233aac3ac831f83a64dfa18ec4e304f3476c6cd83150ced09d654980ff059e2e320fbcd8b1e761f8c295813f0a0505fe2578afc820b14d443a89cc800f001c1c6407b8d4605fa003c0070c1a01ec57191390205020613c8d5a80f7001c306807b1a0212c40828ae70f8a2b8c04081031c3e30bc76d87df07fa)) (q (ReplayFast.packedGroup 6 0x22c0038ab30cda15cc029815d0009042e02987c510d63db419f84f70b564364290853c80b32afc09a818f02161a5400280531ed6189455e87c50e7a3844795886101de3a0c02c4135800a0f84085884d026a13dc4358a3b180a1a5455e817f00a5063e085868b07c2014c00287c501165c6439e8e1108fa37840c7886b1eda13dc2e985aa831f2134711417f909a05763e28e1108fa162209ac30307ba2d5c304860718360c7c014410b9562022c0858ab9026a13dc43596e70c6a18cc5208a0114762574602800507c2014c3e28a95157a09f43f78c8f2e4a0cbc53d872517fe454482c900505fa07f209acab102165b9c0858135169e2af209ac08b02162ae4319800500a61ad440a888b1476282455e87ef232a5c941fe842f05e60c0c3838a1504861824303876b005209b43d8410b87c2014c00287c5011644ac39e86a11c2206ac23e810b026a13dc4358a3b1472333c0ae8f2b10c203bc0cd8e8300b2189432586d1104e3dac5dd8e4b0be22fd202cd12b03361a843e2852d0c12181c02c85d908e10576558895d180a13dc9a696dd11424bec55a8a950fe642644fd89c11cfd04d602987c51c2211f439e8555025216ac66e8ab4825319cc795406f8da202842e04005800a0e32018c9f10252202c602868f0ab640ac4e482fd227e163418a9524800b01bc260806f00620014045800702ba2c8457b8135165d0576037942a826b21ac2b988a1114a39146dd87f3083a1a7c332891f13c2277c4dc81159366162c3b2820c80df00c40038a3b180a01bc56e8e9115c901be0188005114228ec4d98c05000e39146dd806f15ee2cbc2b987f302ba162a037c03107c23ecc51d4067890e2e9a018c0052dce2ac455d83e102160014a158abf0116290c4f292851482339c51d8c0513e200c4003868f1ed60d9454a872f1cce09e2018c00728562afc52189e5250a28ec6028a3913e21a3c55a95811f5e0ed46a64005800a18ac0854005800e042c319863500ce3a140188add15d22b9457387ef0e2e35dc7098a3b1482282450095832b7e0a9c5c38cc7000a0dec125908f139100c6033810b0c6a18cc003806f09ee00c455d886b148a237c5208a011476045455e8a950e2e088208ac86b148a237c51d93cf2f0e2cdc38b81b0806313dc57d8af715f20e547808a9b29d61c5c1ba88691476290445189f114122804200880b00620a84002406f80ce042c31a86332dca228c55f8401157a0bcc55d8d77048628ec5208a0914020012033cab1157601bc08586350c66019c08a83e1157e228c20088f509ee21ac51d895d180a27c454a827d0e5e04a66b58612822b022c00383652e49019e037810b0c6a18cc312889f157e001c0298ab30fbe473c471806706a20d3c2d58393002a1d1476085d709462904397848d1335019e3fa91cf000e2acc4358a4511be28ec60289f10d1e019a037c08b2db9019e3978d6b00ce23a46618425091a271a033c79924261b02029c38d011612c4029806700de1f7c0038bd317ce04a455c8e1f03320fc41478bc080df1eec5f381290d461e0c3c08285178d019e0338053011612c4003806f15ba2bac5728ae7280203a40d18a9880df019c1e5808b000e05fc27b806f026a09c45598115165a2a8c45088690c6a18cc51d8c0512ba09f452288df148238bc4518c8f04ea063a13ed6a52ca909d62af8c5e831f2e3494196b1077a204208ac88b000e022c033817f09ee01bc1e5813504e22acc4348a4313ca29047178c6b207a063c4348a3b085618cc4348a411c5e40f46c68a3b13e2291446f8a4313ca280455297e529d606ec1648561022909c61e588691476291446f8a4114022bf45988b3915522284110c68d1c26257460289f10ab6228c6478b87211e09f4b2a8faf18f104d6003808b00ce05fc27b806f079621a451d8135215608843f3842b165908860bf808b00ce42ac003813500a613dc03783cb10d228ec52288df09622cc459c940103625c8456b86090c0e51a478e41b18ff21fdc31a889f0ab60fe4110905880df0f2c4348a3b13e229045008af5164e2c8c2978b2115422a4c2ad868d29d62fec5f788a1090a19e4201919b079e12940378d1482ff019c1e58053011612c400380e9021605fc09a8e1e82ff219c52189e520da05fa033c053011612c400386a90216019c5e98fbb09ee1c4c3a088692292290471781690fbe387c0cc8ad70b6e2b1a0b4c7bb0f061e044f385152229019e5588abb00ce042c1f08ac100a6022c2588e1f01d205a20c7c8a9083e4a1420184010ab2454a0b4c72910ce13dc0b48a3a82ff219c51d89b301d24d346c3862b1a7a057610683790d3d019e56083e12af628ec0338abb10c2042c02986a902ba13dc0b4c42b15290576029808b09625ebc0748d87155d019e56083e11576290c4f287ed0fd6042c03387a30f42206408accc30cd1019e51d89b30116042c02984b1156a3354557811500ce2a5208ac0e907ba0372074c6090c0e5052029c38d01d2022c02995210962042ca3f81992e49042e0458ab881d3014c07483cb10cd03a60298e850796022ca908007147629044f88a09140203a456e8ae915d62b9435e8ae70aa20574b7f8bbf259e1a6c208850906ea063c138824c81d3022c029952107962b0407488a30ac2317a082ca0913e204146b040e9aa4236345208a011c5e) (ReplayFast.packedGroup 6 0xfcc03340599582063c02c81251f0a001455d8abf16c228ec5048f3b0fc60ff43958bbe831f2b040928d072ad628ec4f880591576021655f96211529016606e8059010a063c65d80e8831f04940428d0710ce28ec6028abb15662a5452f8a7b00da397c0a4408580b203742d04059810a0164074818f158103a600283d7060603a430486070052096ca468be10872524a0c7c0dd010a049468388671486279451d895d13e22ae47c28abb15662a5452f8a7b00da06dc995814924b6520c96f884f0f9e44fa02cc0dd010a1d6c1ba9497114a0ff402c800506062de4a4688750259016602c8ab2810b00141eb9497010a2dec16d822d031d08c631d8cc6845b001409283f3044a18b4b2b41fd947627c43c6880b0705062627e852c80b3012c4358a3b157218ac135800700b2228448f81da82bb00141f3830319721b9c67d412583120494559957b147627c4721412581ba05740fe823115825bc43ef87e7024a5534b4d4125800a0d5c1f386a9045a0f3430492912d0a0492118c1fd000a05741ab8189002e08c421086090c0e16bc014853529ed09565688d4d159108c600286a9045a2184af8885b04964a420fec75b01ba0624abd8a3b180a290c4f281fd0c562acc0b0800683fb229c57a41619b8a2ae20aec0dd031255ec52189e5147630144f881fd042605745608231155e5bc48868ab9188a09ac40c88f51b2e19a45838a6702c24cfa118c2211565057606e8005031207f410986090c0e2dec0148c1905ce4ec411880dd031207f4109969b2cd6012c55c8635155e2b0455d8ab3152a2af4886815c849713f41af847a848716e42de92eb046b2f7429642318d52218442d968b00ae13b436885ef2d3d088655d8a9514be01b48c94213800a0f5c304860716f600a412d82e727620c620fecab32af628ec60281fd20c629cc1ad8a6a83fb2a841ad8aa883830374b6f418983f600140bf82250d5206240e0886110b60bdc0fe8ac102060374025886b148627945208e2f14762574271947915762abc54a8ab914be0aec629853f1fb606e41d9885e83fb00140bf82250312070443086a91f8e0f5cb2884b9139622542c980850b92189428385c117ba0c920e6d09b0d7d070606e804b10d628e46678a3b1582040c140879528f20aac44f8ab915762a5452f8ab50af20f7c91a418f81ba00141eb81c102050626002817f044a005c06e83e706ae040c75686170c2a0b9c1189685039a16bc42b82410b2a1bf44e58ac10312290c4f282810f2a0ff444f97d122122ae20c4ce3f157505fe06e85a11ecd05ce3158102822b00141f3937682174ae4153834081bb00144e980dc81ff1d7c00240dd81ba2aec30680f9958238fc51d8ab313e24cf206fcb0d0c722bf40c48c590a92037c155853702762682071ca9b0ae22a7206ed00f000903462b98f208117196419086b70425019e35480d080a70c0c1b98714800f18ac2b98a3b1472290c1358c0513664f1c4f291770b12179497d848308be2d02002c38d15620374002806700a61d6c40a808b000e012c4358a39156639142b98ab90c564f1c6c3811481bb0e3406e80670116001c07c80e315ba2b8c563857302160f7418193f3147503e6033808b01f1038e029800501ba32f42d580670eb62054045800710d628e45598e450ae62ae43158115278d03760338053000a022c00380e301ba03e675b86ad1b0e2ae2071c38d00961d6c40a8cbb10d628e45598abb157215cca00826b278d03761c680670116150c1818053000a019c045800701ba0cfc0b9861b0a2e0dbc07140dd800a0f74033808b000e037407f80e395662aeca008abc81bb21ac51d8ab513660372033c00700a6001403380f901c6022c55791490e96578209acfef05c649da071c6a317a617147a884f50a2a411407140f98c0e001402987b5088a51a463780f9026a31a413083172b2504d6a3483a304b6038a033c067071903e63da844528d21bc4296825b09fa3ac2071c6090051019e002875b011603e409a80672dda2ac427b8ab910d628ec4b6895d2e4a4d346338abd0ff22dbc557894f01c62a52033c06715610576346871710d628ec623855b23e2476a033c00500a604d4003808b01f213dc4358a3b12ba301455c934d1566057455e8401152a311c47c8b6f157609f438b868d0ab6423c82c89c90372019c0f8415d8f6a228c3ef829d0c12181c014813928d2096c18b4135811603e427b886b148a237c51d896d00a600143da875b102a1b8c3fe86a90f06090c09a96ed156259acb92815d269a518c14f8aaf07122a520aecacf18462a8209ac00500a61ed43fe86a90c1204e207ccab1026a014c002815d157a03e451d8f6b0116001c0298815026a00140ae8ab32dda2ae455e8aaf2e4a4b9c3da8c8f0dba05fc3ef83cd252218cc31a88f512aa272430390910c1200a455d839d211e291446f81b114f607345a8818e836306bc6cd418f84da07ec0e68277046a123c661417f90a20c0417f8abb119a1c5c2438e2482bb1ed422283dd17c21824303965c826b014c00287b501161ff435480d522f60f343c184f52522424430485ef0be6049409c825905060954207833b00724124b3c811f02a90016002838c822b18ac61782d11c8a247c02c89df1476199420e886a80b315cc6028114800b0164045874d00b200140858a3b180a))) (q (q (ReplayFast.packedGroup 6 0x1744338c4d156628ec36f8c05276500c601e800500220d641f380ad002a037420b875b0f761a8c3f080550d72219c51d8a43180a279403180510de2171482281d3084611f428a8d1b08de2d9c19e8e4d0f0e52c402e8ac102e216440ec8af51d1200c2031c6b910ce290c4f28a3b13662ae4315826b20264bec332820d0212001c314911880ab1f8400283e70d461eec9bb80ff03a23b4c9489565222a145424a8b672d86186c805854d1cae14b2008cac1000a105c06e806300ce1ae4025886b148238bc0088a4313ca371455f8f3b00b245242b08a411c5e3f3c02a406380ce07ec008804b00c60054002841710d6290471780851ece4a540874011958200540318051009601ec01e80dd0022452404a8a7d1462290c4f280510d4605a4af0877508462b2c40486f70dea01bca5840518f7600143788607022900460028363042600143dd86c90d46578443587411482339c55c85610022014437881cf05ce4ec4b60930280231c4c008823319f2135a04ac611154101ee08180639582012c033862b1c0901460028c1907d2111c26384f5206e41e411b403d9582005406e803d1f0a01ec4358a3b148230147178a0100a2018c2778ab901d23d9c5598c450c6a5b7c04a9521155e55448868a7b220e23d439b8a5f157a2afc8a89389211e374c0cb40e9800a0f9c9a0815d060610e41d088752aaa1bc204acf2b0bba0492031c00500a20f9c06e807b007a00543dd806301d21bc42e281d3025e5b0494881a1079a1f7c22684230cea5bc2031ce3100cd014606e80951eca5b7406e807b007a452404a8f650c4a014400a81270c3a2abc3038199112a0014226842300c615bc12189e710aa215c36c93190a2a346c2a78506824f01ec01e80dd229200547958aaf172a12e4092c44d0661014604a80dd00a22ae204ac03d01ba452400280150f7602543788607155e0456351831109f6187a04ac0150d4601ec01e8f85012a18ac45087df02d1025606e8a6b15420da457a407b802a1f8408180dd09de00f403d801501ba2ae429f83fd02061a8c3dd8371000a0a043ef87830f02279c88a82090932306427f8ead03b200d40c0407b800a089401e807b002a1eec06e91490a7e0ff40818e1f0fbe168c557407b802a00144fb80dd1542063456783d700f61f7c75688a11146108c12d862507fa2184a5886f72db20e8a01ec015000a00f41f3811529f24a443f08127259500f604a803d0381025606e803d00960054033886b147626cc07280950e82049410995e0824b1a8c3dd862b050203443ef8db30f0102563dd80050aba089201ec095007a1c7455e403d807a019c7b38095009621ac5208e2f03f6001420b810f80b2554207cc43923dd018e2268243112a181c42a86df093614542378062812b019c01e8ba9002a02163a08085039e1bc2042c6a1063a1b6a028c62b1ec900f6033801500a200f40e78b5d0de100f600a803d0d461eec06e9115089a1454b6187810fbe15342a58e1f00c708d42dd40518f760a6c38d8521005238c4304403d844a0012018c77515e100565608abb002a03e40bf8015807a00c43948051015a019c04280632af628ec52089f1180a339c6228aaf15664434788848d0ac223d426b88e3002a081c83e4063800a0d641f39567010e151c264822500c64a447a191e307e650943e187870ce64642042c067007a00c4394805116c228ec5218c0513ca02146228aaf15664434788848d0ac223d478485910cd2043c99f4085800a0d641f395670a8e1324112806310ae066c0b983f323c61dc46af91910f0d019e06e8ab880c700145158fc680631ca402880dd00962d8451d895d1572018c7b3862b02062acc54a8abf155e4154018406381ba01440258b6114761ca44ae8ab900c62abc54a8ab320aa44347888c450ab641641d981b91cf9018e06e8051007a2ae40028417015a018c081804b16c2311451d89b30c564bec5578ab51e2215e488d9119190501465608051157501662b081c880a3014401e800500b202141ac8303181a5d1467d81ab00ba4c440338afa810b1ca4ab58a3b13e2021202cc03d000a0d8c02c8303181a5d1467d81ab15660174033cd9b109a19da02cc72900a20dd406e804b16c228ec52089f1141238bc02c806715662afc0fe8a9480cf00140fd82230a7d01663948b25212622b4550880b177e0e440c581f680a32aec01e80dd00b2019c025957b14760254028406780b20dd401e80dd1572025454a8125020618240338ab303462af2092cb61000a105c082c62b012f05446174095800a0f5ca198c0d16f6478c1f785b517c20ff428386f3185e0c5c5db406796f6001435480d50c0e0c440144051950e30144f8800500a230349a38af480b30374109800503f62ae41118c2e807b2aec5608059007a04947c280dd16c228ec7b38ab9188a18ac55f8aaf1e765584082403d95822aec06e812500b258f47c28b6114722abc55c910d1e2231145b780951566019cb6e803d1569019e7c28b61188a3c448868b6f14be29ec5208a011c5e28ec60289f11a0e019c55e87e70d1a2fec64881b1207a06ec8478dd31fb5025606e8ab9024a3e145b08a3900b22abc6228f11221a2dbc47a8a5f1486279451d89f11a0e58f40b996dd156a040c667932b0af248d499f87e5012a025c87881cc82e705ccb4d806790c2) (ReplayFast.packedGroup 6 0x27c461e8207148a237c106922f0806593c5c48276841b1c5c0e4cf7d013503de38b886914822804346935d147659344f88c3d040e03dc55840a383d20724051804d0116082c38b868d10d228ec4f88c3d040e29045008bef05da22fc0fe8a951e262bcc095863f28be22941fe8aaf045656444cc856904c251b465742078f56223c13d86c083fb1c5c4348a41140228ec0fb83bb273d07de61e8d1f0e2e1a345f7964d15e63f6c92241e980022af20e4c04d1f0607240ecc7171bd507260268001166e572c000903110d106d61f181c08147000402681b5152a028c092c0051be5028e00092391476022c0928c3d0145049691c8a3b28ba290450081250d1a2fbc0e483e3038207363c58dea839330f469a812b1e262bca0e0c8bf28be210442185672f21049620b881528ba161454581251bd503de07b8f7d11d106ee1188c588373496401441b5809a00040da8f831d0a48e46c78a3b279a2a320dacf83000251745528aa714f24f3c43494eb11420dac51d81e303c227c461e8a0928aa06d44478bb511460ddc12641b19476069e61e843a8003013400081a39bea2aea0cbc7a51bd50546b82863f25723e4a06ac86121f20c245ca900d007216f49f582632a1900fe62c8565040500060008ac0805703547744001800a00040158151152a022c3a2804d032e11dc01f86a90ffa063c0c0c6051e3d00fe7c1870f1bfd00f64358a3b18d642ec01e401f8b86060200dc00515de2b6cac282f9075636346dd8c67007e0e247b48425053e14e44aa82d50036007c90a8c33045106863c58f830d521ff43c1878127ca359c0d3419f8f06292442182ad05dd00ae0158151009a2b040cb8e5b05da1d143c58f830a2603542b5805e833713f43c4402b80562aea0cccccf1dae3b52081c78b02063e0a015c005152a1b8c0cc819b1a0e2d1c5478b2710d206dc51d8a41148627c461e88db13ca526469a91eb1e2641944748a19005643b20cdc19922920544026886b147630f4446878b1f06040c55741998116054410541978416022a0bfc0130171054655d886b000a01340008a95147628e461e815115821d140bf8477111a10ec3c586a90ffa063e42093e50f01062e9c68ab882ff30f4045817f0b8606047c18b75279a2ba20c0c74521f221843fe8da306120d2ca54900d27d616f20bfc6e3279a05a60878ab482a301340008ac105da1d140a88a3b187a1b8c0b4888d02e71e2c7c1805f0ffa144c7ef81de82d328e451d82810f2a227c0ae93cd021e2c120aeca4313ca28ec61e888d0f16027a0a8ca3b187a2b0444687450f163e0c3fe93f08003000455d4117999e15e408b856518b10006000804d025f43d46f541279c8a04ba000ca9501161614093804d21ea1b8c4348c6b23ea1eac3d48869147630f478988f112b224fc52088db12ba000453f412fa39e29bc26d4127952a1b8c0458585082e43d40268a7b024b1eac4348a3b187a3c4c3d488f112b224fc52088db12ba00060db906505ae083c0f48f7f000101d60098074822f043c8e7927080eb290c48c8b8b11da24ac483816b00e9043e667857918b249c476b8beb05562682084c7691475037620488a325720a9c411850921121bba045c38d1566012c55d8a95009a1cbc4358a3b180a257461e8d3501ba213c04540dd81ba21aa045c84d0d26022a081c7fd0439022e3488faf011503fe1e4939e81d303d478f844481bb28ec2ad8867147630f469a89f1187e5824474902b23b60bf489f8583174d01be0378866812f43f4452409590d628e46678ed700d102168fa8ab080f721ac037c0411475018e31b85bc80ab13f43a8404d800a2b1201ed1f5158d00c607d8011a04e1d22002c005009a274c1c6804d006253c40084031871a001402a8031000a0134807803c80a3591422a403d80c60fec2728051089611042b9803d09a601343ab81b714261b3a031c051007a29ec55d8abf00961cc454a82fb156501361c6804d000a01566968010809b0e3401e8a7b00aa013400280110f8a045c0288ab9157e2acc39d85731c3e38943f7847d1c222af202ac01100a200f453d8abb15661cc49ff404d871a00440288ab9007a45240258005082e18ac04b886a807b001401882ed009a00f43e2874b2526015400288b50f8a10ca02ac9d30009013600288b507ce33cc614403d800a00c4696806f000a00c4031804d007a01ec00288b52dca0154364407b806200f40378063010a001456c875b102a01ec5594085800a0134366407ba062012c43680071571018e031838d156600f4818804b10da28ec4f88c05000a00c445a86c90f160882031c03d071a2acc818804b10da018c51d406f800a00c4696803d071a40c48cb804b00cf21b451d8ab300c730140cf403d800a00c4696803c80ab387c55c403d956600f41c6800500621d1445a8055009a10fa02ac05500a3001445a805080ab012c1ff8a6d06d22a8a028c6c90f9a1bc201ec60d15760e34018803d232e012c80b86c5147500f600288b50ffa1ed47c5403180220e3200ac35902ee020c06d4011802a00f400880dd0062014435c8867148238bc56084ef1ece18943f08ab90c5e2ad403184232a4235ec3c580551d01018e002835907ce3cac2ee886101fa170405f833d00ab074c3784051807a001400883e7002a4ddc07f81d129f221f442c92952aca)) (q (ReplayFast.packedGroup 6 0x279451d8c05102a1d6c003928701d2143c2888c6f0cc61644312805d00da14b453184fd172a37c2005c00b1535006e00d8aa1039242fc567401b83f608c44358a3b187a00f4375801a846307ec3ad886b147630f401e8225000e006eb5a801a844b07a485d8ac883ab30146a88040835b18940c440818102003c5598ab9011e1d2c435804d1486279451d8c3d06ea0bb420b808b111a1e2c448809f075218940c48a95033328ec61e889114862794836826b180a282474c8abd157e1a543f7919501ef28b407b8cc70aea127c1518d5c831303a40a4c52d09fa13ec5ca875c810302040a44185815e2a720a4caa103922b3c85d8a3b099a21a2040c417031202041078aa5152e2a9c4358e5b147631ac1c581190f3630f431991651fb64652040c41703f6052485f81e7044a1a544358a3b148228245008f11175602020a4c14915a62b54435826b1482077450086330e4606120c4c00f011e1ecc351874b301234fa007c00f071903e6213823081ef3c4c96c82ce80ff088407b400f9572003c8a4807f155e023c435822101ee0134b738abf157a28ec61e92d91482280434a87ef232a1c8c3748a952b063c4c9c782a718f103de15987df1142228c312862b07fa1804074917103120c3203fc0f7082e003c8a4808f03aa06640e480f900fd0666007914901ee2ae4047841703aa205407c8e4103322a749e78d80833321ac51c8a411402097451d8c3d1e26290c4f28a39199e290446d954d16122cdc54592fb1fce4e3c0ee873b11d22e2c0cc922f027615f44ab86670b4e06b4265917c84bb097439280e1161612b416c862f0af6146207cc7b301f2180408a80a284cf2c8c59280e1150d0756b5d8ad31596229497d8ca505b2331a07bc00f229203da073c86901ce290207bc86b082e2abc07b8a4114022af40c7cabf01c229ea07bc0f71572023c07cc62b0f661a8c61788a1292e0ff43ef83f501a607541048f7b172a0f541d0400f811e03e4110800f031e2a8454e8d810fbe0acc9e7418f809a003c4358a3b01f2088404790bb031e109c1188d55240908c63a587b3197e1c7c5ca418fac7612743ef82b280ff079c1188e090449003e0078a94807b5ad4107400f809a023c07c8221007a099c55c8499092e003c0c7807f0fa9063e24c8497001e1d2c7f682e9005201fe3638604801f2e543a586a30f66063c2ec86a728be003c03f885c84cf1d2c69f8ab92dce18ac16d86e1039e0bc207cc0f91529048e08c8123171503e607c804c81031c8c04040f985da023c3a582d104ce109c43582c90932125c5ca8cbf01f20b5416dc6050fa90b26133886b011e0b44176874b1a7e0b5472083fd05b617dc352860101f1099e04782d105920be4435849709320b44176874b01f21f54179860481f32e54a3682ed0e961a9c7f682f30ca20e9440683a12ba203e413342f9811e1d2c43582d105da0b6c42c8603039e0bc4179c08b15710bc630282ef8c0200a216dc86b147630f4671808e85af171c6858a5927750b26176874b0d461ecc69f82c90d4e1c7c24c8c85172a51b42ec800f00ee0e8400b8439047d0b56435808b0ecd0b4685f8aae859f4e3c4744185a32a38240c28d5a85931a8c3d9870c85770fd41784051917e508417583d300a10ae63c582ad8ffa1aa492a8781031e4f94343408f80860e32002c005011d0aae00285e085430014310429f800a198214dc0051fed0a460028a4e80170014005428f800a13a2143c005072d0a16002867084fb00142944121800a048213cc0050bc509de00292e880e700140394275800a381a138c005287109b6002967a84a300149e4424d800a394a121c005172108de00285da846700143b74231800a553a116c0052b4908ae002928a8453001485b4225800a2d0a111c005090108860028476843f001423a420f800a2ab20f8c00514ed07a60028b0083cf001459e41c9800a2caa0dbc005162106560028622832300143ed415d800a1f720a4c00515b503de07b80e90a0e18c41074137a5721fa207fc8691472333c92540f78c0203a4bcd825b01471814014408b8c560572021cabb000204940008abd0086028c002871710d229045008a3b187a27c4346808b155a2a8454c8207269a0722045c04d01161c5c07f408b8e2e21a4635808b23ea2b8a045c71710d228ec61e868d13e2081c5208a0101364d345584043809a07a454a871710d228ec85d868d13e230f41038a4313ca28e45208a0113662574051808b0b0a59345f7923b15723c4c04d88ed11e2008446988e90c6a48bc483893d12a626a44528e0904a204ec09b81b70b3a06440218aaf0292437c07b81e71f063a8c8419454829315fc27385e881ef167445283fd0b0a437c074860103ce51b475183a108ce216407b88fa808721440a4819500850646051871710d2000451d89f10d1a30f410390bb2c9a28e45208a0124762ae4789809b0c6a23b449e8417139207c415c821f03f606442538ea2843f0bdc04588a507fa59ac10f80e90c024d6a10fcf831b1e087a0dbceb3156906560db819521c6520c23088c8842703a41d0880d0a0e1b44107c4fb0a5903de45094970fbe00ec27e87890a5a09843684081800a2cf45f788f9127a23544d48b432b723b6c04040a380020494026808b014607a407b820a841b1c5c4348a4114024d7451d964d0d1a) (q (ReplayFast.packedGroup 6 0x193c2de93eb03661cf43508fa080af3cac39e886101de11cc5dd85c321f21a8402b94210b7a19ac2cb4007800e0e32028c1851565011628883c3250d001e54a8abd000e013455883c10e464e7a003c045007a001c552805101c62a72028c20f154a105c1ba80050e4621a451d8c3d010a103409a817500a102161078aa5011e00143918869147630f420b8375010a02d4028ca9b14ba15cc448888d0b52313ca2d4007808a00f4002881501ce03b4003886b147628e4667805102f6492c0c28af080a303b4047873910d628ec61e8f131472333c5208a01082e0dd440a8109081a1ecc0284007807a039c07680f1000d05ee57c81d5161103e640a807b156503c601e80e701da0114002808f01e2023c20b8375102a21ac51d8a41147230f45008ccf1e2603e4084c10916122cdc0afc117001d042606780e1161618e42ea40f98d46517c0af40f181e203e4a36860f01e21f5401481cf048d039e022803d000a0424206813502ea039c0f881e703d21c8c2b98dbe81cf023c39c841706ea1ad440a886b1476290461e8ce71e26061457c80e70eb605ea0c2cc050ed2474a0bdca8114ca1c8c9cf8deb078e42d494341758c9e05d40508f9f02aa15a408e82a0826b05d445f860b1df254da084c04d008a00f40428006816b22fc0be816f05ca373448883a9193a1c4c9cf4007902a001c5594085800a22fc04785c30352021430794210faa0bac09a81090d0656443ef88a307fa02d209ac8bf02fa56746e684550072403421b4085917e1d2c0424045808a0e3208ac44b043e302421a40858b865084175860f0faa021442588430a82204c08a868325320afc00b84572fee08ec1b84115a8420b5c81a871f10961504b87866b195616ea084c37108b103fe4348deb273e29041dd8a0117562712076c1e7036e038e39180fe80c32b4c565924b1b522d3a01ec38d011e00f439e86a1000a018402240a783de4e8a030c20b00c2192407d852d0bfe1cfa030c73d1776018401c85ff0e921f5416f88430d022112030c73d0d42159c2cb87488063018407680e302ea192420680fb006205540538b9481db22fc0be80e30bf60c1c3a440e3917e1cf45dd85ff0faa210442185691d7102d61b8845080c31cf435088610c6e339405a862d00c203ec16285ff0ffa1ecc09c40618e7a1a8403081ea816b1cf410586a119ca18dc430929f007203ec29685ff0e9214543ea8e60808b03b454a403d871a2a54022803d0099011655e808f000a011408480b506ea105c07140cf8e46033a073ca8115f61c9407341098f6617ec08a874881c721ac5208a01031d02d6078874b28da17fc3ea8742813f18dc45f817d1f3e15a42b3874928da141c1274045871a02d4002809f009a197c40a886b1476290451c8c05187a25b46738a01199e0b4454d8aa5152e2a74071960d17562d2c25690c91dae385439188ef16de235404a86ed124626bc1dc80450ac637fc268827308fe13e41c3409f813e01340768aa515322a5c3918f3281db0b44026409f8b3a001432f80ed013e2a9454b93cf154e1a543918e13095603da04fc09f009903de45088a31756572204fc0ed082e02d404f886b1476290485d8a0115a629f40708ad4813f001445f808f05da03dc3c587d502f6027c43540f785da023c3a58005117e4b4c40982bf057a38b400b886b047628ec0d5895d044a42ecb358dc714c103b654a80b5009a023c0768713217a21a2076c7b30d46571c69f40b58416001204fd1c7016a3512042c7b303810016002838c810302bc56f401b8ffa067a002c04d000a006c54a403d90d631ac042401b9aaa2ac2007c7c11119001e2b9886b0212306a002cab9009a105c00386e3102a0014045886a800b023c003800f0102006c002873d0d4200f44358417013e061454d409f882e21ac076826b013d03b657d80af1615027eb6d81dc807b2184672862d0a0e07ac019864b00790016007808f000e1cf4350859f10d628ec61e801b010251b4446878b087a1c7c820886119ca141c80880ed0009022e52189e518d618ac45092fb04d641b44d081dd07150206007886b217a4f7200dcfef13ce40fa007c007001e023c4358a4313ca0bb420b873d0d42022c00d800b1566396c057878b05c6027c3128ab5007b3394283803901f614b40d285170329006e3fe87b3043a04d481f400f85da023c00386a10b3e1764435808f0e7a022c302400ba5b621aa003c38d1572003c00d803d001645240268007155d00f655c804d001e006c8a48ab310d629045008a3b187a31ac20b808f0d6a205472d88910752020401e8aa514f20e2c07086250c560624553403d947630f444883a904fe301452189e50d6a3c4c01e8abd1476301461e88911d32105c0cc834d157d02064358a3b187a224472d827f14862794836826b180a290450088db229229f4c0f8a970e4a038478992870a224d3c2c48591109a01b418d92612231006e00d838c807b20543ad92870a1e144433185890c4a15cc0c4401b9572205400780810036002c026800790d6290c4f28a3b187a301404786b5102a396c135889120da09fc0038aa515324cbc6478b1711ea4a1c4818511269e16242c881652625001e51d8c3d11220ea413f8a4313ca41b41358c0514120dd469b93051d322b9c0578adf000e3c9cadf86950fde3b6c07b40079486) (ReplayFast.packedGroup 6 0x2b3c568881524762234623939f1cee007413588f4812701340498097041502de7fc8000816b000430596308127024c0264097812e2aba059cc3d1a3e001a049c093155d025e55d81fd1579024e81880931575001e0038ab8812721a451d8c3d1a3e29045008ab9000e2af203dc001010e181430085ae80b301443818b2080a30c3c000c38d152a0134028873500b20f0400084f7273d01b654980ee80c74a54434405980022ac2025ca931561010e1e98f1a80030e34026804b000100be2039244800b21ac52189191482236c51d8c3d0e6e018c009800501722242004cccf161a29cc66685790c7218ec98f8202800b19040098197000a2e2c52088db03b62dbc08588a2800b21ac52189190c86025a000ca95005e00040048051000a1ae4036402f952a00040048051000a1ae44348a3b187a457c51c8ccf148238bc602818d0086016455a8aaf14f6082cac08ab305523b5c07c8c3f012a076c47492b911460b1c01783fd0f1600ac3a480fb004e1372000ca9500020024002809300f62b02049c05910d628ec6028ab514be082c6a88ab280032a540048051000201ee39a806d90d2065c51d8a39156a30f4667857922be3c4c7968ed71716076a000c0510086000402c81fb082e001485f886b1476290461e8e2f155e457c07c80b50e6a255c169802fac0a48a455f400bac1a0252004c04b152a00bc004805100860164002800b031a218432f841714be29ec557836914621cdc5598a3b1486065c2e18c3d1232457c7898013171624ac0b580b7012616f4337900c8017010c02c80010e82001452f83691566170c32d873510d2065c0058a3b1482035461e8e2f2c0a2afc44787e31b16054479d402f805e2a52031c7a7059a223c13d8f7e805f0164004820b00a2167402c865f0e6a21ac51d8c3d082e2acc07c886b147630f4789892b02d6275485d8a431232297c03680b301e200bc09e8c670c890026028804300b2105c031807b0e6a21a40cb8a3b28ea30f454b8009153615cc44688910262516a03dc06300f60142016ccc90059002632d80090a0e037203dc0050086016400081050202063435c8869032e51e451d8c3d1e26457c4698923004226a44d98c05156615cc4488c1b0b12380c03d41018b9621843a08157022a392c08087df2e1e310a08ac741293e0992082c0590b96010c0008861000a196ca10811b020a0024aec410585ba0d8c3a081ef23dd018e54a800500b2010c00088610b9610a425c80632e1e12ec08d8101031a218461d8aae82030d8c3a082e1038900262e5817d10c2196ca1081a90032141c08d802304a600cc1d1800902025bdc4fc407ba3d20c4c03d40f1925621a4521891902d6228445280b30276076a02cc04d00962a544358059000a28ec5208a43187a38bc4f286b900a22ae453d85611f9e03c431a8dc480b3012c54a886b0086000402c805081e3457c7898085988a2dbc8b38b8a80b328ec61e915f148627945208e2f2176105c55c8aaf1e26311408287350ac207ec20b933b1b8a18d402c8b6f1e762e2c0428abe81df51e40cb8b8c81bb06a408a4043809a012c54a80431579015e12d8748808703bc1ba80430d6a014420b805716c628ec61e8f130e3a065c8af8a411402236c71789b312ba07fc3f38bfb28f2228409f8b8b11d223c4476897916de247424f893903ca0a9c07885810a1206f442786970642139c8f4405780a203bc02b8b6317f61f9c450813f147630f45208a011c5e301438e8375082e082c55980f912f2037208ac17d06c65f44a10410984162aca017c02f01f3457c8b38f13171500be09f897913aa00bc20440ef81de2a52078c71d0fce2fec450863f08124cec0f190c309961bba077c051157a42f45b140ed938a293205ac3630479023e3218bfc810b1414a36888d0f16143c12f86630052189407a814880af013402b8ab9152a014455e84d9000a1c8430c87e71476290452188a1187a38bc4f286351e26457c099813721d901ee7c084e680af015c55c405b956602bc55a4057809607ec20b8005252a014455e886b148238bc5fd80591911014656080058096001201fcacb2d760b6428c403da2ca07da003cc3d22ca3c4404d4005871a001c1ba800500a200f40268057007e355454a403f871a034402d886b0c7228e4667931f007d015e05680f8800f001402880070dc600f440a8057010a59ac068886b00b628ec51c8639021e30f4235888d0099015e01e8005015a20541c6886b1476015c03d804c80b7034422e8a9d14ce37045784057844a2a6a002c051011e001c39e86a10dc600f400288150b3e015c07680b506da016c07781070faa2f14014823701e21c7c1418033172a052a078cbbb0b3e1cf435087d5178a00a438f90350512165c5ca8eaf0ace3bfc668405b8032016a077c38d1eda28ec51c8c3d009a05a40078127022e2b7a02dc05b0b3e1cf43508bbb0ba24b840bc87d5178a00a4144874f0b2d03b602b96ed00a200f4452863908ba06dc56590bf1539015e0478005007a001c02887bf00ad039e39e871f208212f439640e38faa06e202dc5d10e7a00643e494210e3e40d402d40b5811e001c002859f0d42183c2ec4057917e1cf4a1087c924b101461c6808f000a001c01e8057152a20544358a3b00a20132042c441022a2aba02bc73d10c21a842e190f900ae))))) (q (q (q (ReplayFast.packedGroup 6 0x38ec0238007003e43d440a841711220ea402f800110c21ff445f85c328420bac10095a10cd60eb425c85b880bf21a400386e301162ae200fc6a90e8a0bb400f8ce500be144c2b54115a75e223206bc05b10d1011e0238064819721d42d7406583462b02023c065019643d44348a3b000e30f406b81550002011c0038065019643d44348a3b187a035c3fe86a90f021e0c1e6919123c64a4468287112bfa1d2412182591c9a0cec8248372808f000400380470ffa1aa4430811517060154a7141158002045400340d784420684446404780ca032c0038047041605ea065c065000e1d1420780cb01ae047c0aac5ff1e3d047e3fe87450d521e043c1919124ca40dc1748a490d02017a065c0010e8a1ff4354886103be161c94f834b29524a4436893eb0ca616f40aa9611019619fc08f406580ca067c3c5812e833f00040cf80070302019487a87fd0d521e043c183cd09ea478c9488bcb0676017455988dd15690196000819f000e06041ab874505da144c5e581a90f7206bc00b94f527a640dc5dc84fd00c906be000886b05da105c7f0805a83531ff421841818ffa06940c080010d5218043c183cd23c64a445e680891bb24e920d2c0010ffa1aa452383ea833f011c00341158d520452023c00110c21ff43548f53008e16fc2c384fd0e8a34145dc419984fa177a0c6c11b155d062600086a12d3106164358a3b180a30f42c4961881af21ac51d8c3d111a1e2c5578a4511be5bb41108007071e1ff442182c31ed63e4406b417b955e08844358a3b187a001c7b580d703424c5a02dc05b157105d60378afc82d72b5c5648119a2ce0352078d025164d0396a74800080c701bc5324007809a001c10c8aae800f001c558402f91de51ac6124007800e013200ec0010c1e03c2003caaf000e007408d8062803b2abc00e8007005e082c43580e3947628e461e8ab51566023c67f80ab158100be003801d01c9001e00e8aaf000e1ad440a811902d6038c068886b1476301461e802f1e5a2acc8b2888d112216241dc8511250e1fcc07f40e3800e109c79687df0c1e000445f81750932125c07192912ee905d600087d5117e05d42d2859b284219ec100417580021f546dc86de82d7105c435812398d6042a08cc001000e032407c8001000e00745578869147628e461e842702d62ad41058ab322ca15c467f81190d46048c3d98025004605248c1941d0267216c27e9290824700043ea813300021a8c091885b00520bdc0e9906a823315c45a5808f157e05d408c87f500d105e60008499092e1b54b66417591463f6c08c8abe82d7000400e8427000e5bc43ef8abd0fde2afc35187b3022b0f34a71401d803a045494a413ba1ca2a3a08ac001003a001c06480f881ff0ee447492870bf22c4a07cc7230e762a2a00ecaaf10d2007408d8001003a03e44348a4119ce28ec61e859d155e001c35a88150192045432f8ab322ca22444468573077238940378511250e2e2c07f9301132226b4545863d0a1903de40a80c3815a00ee0378ab2803b00044348a41140238bc51d8c3d155e001c061801d2d362af45608bab0fce07fc5fd916122ce45ac8b28abf17163f6c35189db0a4e2fbc29588230d2e1a643c582c311925b0c27e84f500762f2cad08748803b00044348aaf0b3a030c32f80f914822804673800701922af453d8bab003a297c07b8abf0bfe04ea07bc7ef0b6203da09dc0010faa167409d8029208a11f424d8b6721b61f7ca2f84ab114204ac8cd401d803a03fc55f40c3800203e44348aaf000e030c0b586a3027a009401183e502ea37ac3c5941d09fa4a449bb814908461b620bac001001a072c94895fc82d728ec61e8ab904ee352456041518002088c1ac965f027a008c1f2808302ee53e4898413d832a04ee86881368247009c35190d109ea5072061cabd000203e40038aaf019220544348a4313ca290446d8417175604ec52f81230d4604f43d981370046052436f81ab14f62ae47bf826b20da030c6f541498a2a429c24d413d8faa04dc0ca413b800203e40038aaf06b2048c35187b3026e0654011808321aa489494884fd2839048e4348bab147630f455c9165024504de00080270d4613d4a0e8133801a346c8c141239e22311c5b78123157d03e64348aaf000e03e408a8117026321a408dd4751581045e000860f2842009c0e987d504124a445e6859909850456635841702172ae4080c0510e0503e61058abd000e025c4348aaf082e1ad4080810514be03e46a48ab881f303e45934105948238bca8e800106ae074419c808921a212ca080c001012e105c35a88150192297c55c80f990d22eac52088db1e22311c5b788f5126a255453d8013042a078407c83b9273d03e602881bf22f903c62118a20812f00041ac85c70be9024e3f3932080172c1457a8f550015001e026800701262b9404b8ad0812701340038aaf0126025c5734093809a001c55787171e662ac2003cabb157a001c04984c5155e2acc560865f0e2e21a451d964d03fa07647c18a391482339c262801d14be037438b868d091a366c53d81af203e14c492940dd800222fc7c183570a3903560288891011a474a00ec001117e0d6428e4007882e2aec55e886b1482280451d8c3d13e2024c3468717040e001c00e4097a0623cca00ec05110d229045008a3b187a30141488ad31592) (ReplayFast.packedGroup 6 0x1c19f800d1f0a172c0be8019016b0364050816f05ca116422b8bcb07fa189a006c001006e001c19f80c900f20034818804710ce28ec5208c3d1402459455e81f715750036000803f05da02dc05a944d2d0200343058fe2807f00047168091007e054c20a8bcb0ad23d7203cc001019200dc06e8001019240c469c403f80021ccc0484037902a00dc01f86b5000e3e1407c8867147630f455c8a4313ca02b420b8aaf1e22459455e8bab188e44641228078807f03e44338abd1482280451d8aaf01662aea01bc001006e07ec06480bf007e2ae205fc0bf155d00fe0288abd188e105c00380ad007e2eac78888f512ce0d5203dcc6b020101e651d8c3d22ca3c44027863301fd00de20b800700f23e1405680f910ce2ae40c38079000e3e1407c886714760cfc61e807b155e459401b86b5015a105c40a8f11009e1894319810d111a03fc3cd8abe81ff223407f8890821b00040038f85067e1ecc3518137032a2f2c77d8083039641e4b9b8184806f01e407c88671482280451d8aaf006e2c8c0598b20806f000403c80071f0a03e44338a3b07c60cfc61e807b015a2abc20b804f0c4a10ec04b87df006e21540b5943309ea00a478f82eb02cd025e55d8161114500de01b8097001a12fc2e080a124f659d204bc185025205aa03dc0010032025c2e394cb28660504300914d25da00a421d945f13d501e60008aaf102a032405f80ad00f640c44338a3b187a01bc5598001000e0cfc03c85c7010e532c42c90e1229a10ec446945f13d61e2c2d940bf8002075c51d8a4114022ae461e91651e222af455d8c47021901ee55c8001019240c44338a3b187a10ec000807b019240c44338a3b187a001c19f80bf023a070c6d78e4c823b000442b8855023a55641198f1f2839047600084f509fa4124b0540bf800203248188867147630f4056807b155e105c02786250c66047405f87df157617f445140bf80021ac4006803702d612fc27a85b90b822f2c05f97d2823b00040c2852d046604744488f1f0752507442c86af209256d20c2c4fd25d60dfa0b5c52d023a3dca094c6af261e0dfa01bc0370c6213ec2968233023a3c7c8f6407b800203245578007067e01ec0eb8a3b187a005c0d380a910ae3d4c09487df157622844518ab902c318cc2fe412980024a4427e885905da233c0cd878113d6301c15b87b7024220cc11f40a9800218046764079800233b429094ca806700041ab822e803f00043a08332800f013472d8001003e001c3c5855500f221ac52288df006602a203cc86b147630f44468001000e007c03c873d02c200cc3c585551c2211f40c2812901a10586019816104fa37fa0b0c001003e001c39e818900661a843c5855502631d24077c2211ead01e6019801f000e01e40b080ef026200042aa8e1d10fa09d42918497002e00a4948851f052614020b0c079003e001c077806702631ae46f5406780021d0470e81d11442125c044806681df000403c8033003e001c3c585550d7221a452288df01535bb40cc40a39c8a03ba03cce5b0002001c00f859f0e7a0624019878b0aaa50841108878800b00145464067a5224762019c86b147630f493d803280ab000486883e50d421d0403c8332806700040338033082e007c00385550d7221a451d8c05187a01544488deb04fe05ac000801f000e155435c813080ab0004019801f000e155435c8869147630f444680332c0a0004019801f000e155435c80a315821e943d380a900aa0eec0b080331582019c8868ab302f3025455a41618002218431b8f2b0bba023494885c109fa08d204ac5710129023600088610bba172c2144055800221a451d8c0500ce105c00f80071592068c0468f2b08fa015494840a9800200cc00f80070aaa1ae49cf40a380662b04557886b1486279451d8c3d221a05841a38ab880cf000400f8007006611b435c886d031a0004019801f000e11b435c8deb0f16581400086011796019c05181790cae0c1437d80891bb2163a051c001208a028a033c0010d42181441a403380ce00ca01ac73b150100ce0008007003e1cf40549539033e039c0aa86a10db21d1c01a8033034256ec0f987bf0e15067e0548007003e21ac20b819e834701445649097159502a6003801f10d628ec61e927b0151068600080e70e7a05ee350817a833f016c000873d0d4254e4073817b8bba0e9a0aac73d03121d22046c05110d228ec602939f011a1642073c0010e7a1a842aa833303a23bdcab287d481530004097859f17961cf40c4802901120c14236871f25224354000873d0e3e4a4479581890b3e00a4044811d2c2202a401a80330f7e039a097c59f0e7a062405140eb9f0627c461e888f1d3e03ac1d88ae515ba1a3c6a640eb95a21a3c12a401f9a76007c21d404795924ffc568401f803e21ac51d8c3d0941007e00f804709c60634434401f803e019e3c58e5a803f007c0038815008e1d6c371806701a206a487a886d1472043c03e9273160d01f60878af080cf001c0d290f5003e2054023875b10d228e400386e302d1007e003801f0f1604bc02fc0010f723c7c43087fd0d521d1494f8ce50696161c115803900fa03aa00fc047000e007c02f90f500cd022e0458af480bf1ff4354874505da33949f885131de5007e0008007102a105c023801f0f72291c87a942100bd007e003801f21ea)) (q (ReplayFast.packedGroup 6 0x8bc3508741205a215cb93865c801b000400a804d001a2b0443e8087007a2fc47fe85d12842138c948859b13fa2aec3b1847d1a1a34c201ec0150079008e00a800d3059007e38e94a680332a041a98a64802b001c00f8f85007e008c00f800d000e0cfc0568aaf009a1ae402a8ac1009e2acc7e88a3b1472025c61e8015156a33fc0234015800205f404e80190b9600540a085fb011d025e08d804c811f00044308bcb0052074c19a867301fa1a14326900d24d20b74227829521a2110a027c04d082e2ae44338a3b1a8e013a02ac01f001a1ae400c8007009a2abc01f833f0132108c02a808f10ce28ec5608ab5157a30f432082d90155023e000817d0b5a4b0c35185cb002a434c868951280ab007c00686b9009a00fc011841710ce048c0a8403f803e001c7c2800d003e341c0118aaf009a00fc0718866808f023c055403f8002003400f83f3000e0134557833f007e011c0be8d070b9619cc0ab90d300aa046c4334055800221842e584290e9212ec0e38f790471011e00f80071f0a008c006801f1a0e105c02a804680e70944039826d0c5e02bc14d4055800202b40068aaf0446007c20b8007067e0fccabd8a3b148230f4500804d157210ec02780970fbe0154126809d10c21c24682830b0f062f2c0ae828d21163f0c09040559a0e02ccaa14023803e001c7c28007067e007c00c8023000205f499c4023809a003400f86b910ce28ec61e83b7155d007e00680a50046016c350801e809328f455d402380920294011865f03f6105c00680ad02fa015405a804c80ab000435080330e82155470e81d1205a215c02a82850a46197495a85ce816b0034003957b147630f408a80512af628ec6028a4119ce30f44f880b522c2459c8b288f112d20d5205ac4e316622bf424696291a3e459447240498002029400680070092016a052c1fb082e003494a804d157a219c51d8a41187a38bcb4d8aaf22ca2eac56087e70126459c4518b8b1dde276c4114099801a4a544338a3b148230f4717969b2aa22b048b38abf03fe1e3c7828ad30a5617e203dc00109f617fc2fd80cb0a59008e000800d000e0cfc111802300be1a8401980490e82155470e81d11786007c42b8055050a148c23780291796197417392b508a1017e006805b809a2aec012ca3d1581008e000800d15720134092929510ce5a6c3158a3b187a074402d965f111a04f4351878b004a008c0a486de80b700340268125252a0414433404780b6219a01fc125001b0004003833f001a00fc5aa83930e8a011c0c481d101b9011e0008007007e0034b76805f00f62d541c9804d0e8a0264a44833f0a06011c4338a3b187a03ac08f86a90f163c7c447808307521ff4b9b80a4813300047fe85d1010e215c948859b08de2f947a5407b800e2d541c987450b963dac312809880bf00fcb76800d04422fc4000800716aa1d141c9833f10c2017c1178e1d25864a4423780a11855017e5f2800110c21d142c3834b2522412402f822d2b69017e3a2807b10922104174805f032101ee0c1856a807f00040068007067e02d47c2809d00f600fc39e81890182200ca61800102fa3b44014876d010640ea060c73d117e03042b487c710810306000873d2586062476890d52992215c983403f800200fc00380b51f0a01ec060817d117e0134056833f21ea011c064407b800202d40038f8500320134006833f013a00fc20b8ab900f6137c00a805b10ce1c4c87a818925861f540148e111a4a125482490c501b61decac7405b80b6013203dc001000e0cfc03d873d03124b0c097859f179600a486281770e3e056c113407b882e43d44338a3b00f630f40c0843a816b0034073804d157602d421d888d0f1606a205acf3114a1029e4398000807f0004003833f007e3e1400c80a7117e05f42e580b4814f0004003803f001a0cfc053873d258605ea053c001000e00fc55c804d1f0a003419f809d015a218420b90f510ce28ec027807b187a189421d87fd026605aa01fc001001a001c19f874501ce0bb401f80a7117e005c0a282411092212c3fe82290aed029e0008007007e013400680e715760cfc08e82ed0e8a005c0b994f5014e09040d5810f089a2acc09b803902865464a6a812882874fac8798c00826f33943458d9a8253113427695190da212e4a549221029a302a087c0010252043c1948d27029e050c65b412980021d14430810f10b24a441948ce5097200e42e08e89028e32da087c001148e0bb43a2886119da3b9437f885a807f0034003833f007e043a050c86101423b74b878bbb1e95043e087804c823b00040f6851a821f039c176874502e622345288c6b0bad01f624a8e10808f00343718815008e219c51d8a39187a45940208af102be01f2086c04101b3040457a400d801a013406c8001000e0e4c5aa833f0e960744196969901bb0ad4138833c81b309f455e819d157500f6000800707262d5401b85c72996215c948846f238216e201bc361000100360268001102a001c01b800d007a036406e8f8481ff043c58440dd815a030407c80c590ce28e4667806f018a2be206cc001007a00dc45f8007067e3e140be80c980f25674804845680f30bac3a440618c8e10b201ec001001a032403c8abd15761c5c03088671476290461e8a01007902fe452806f0c722bc205bc6c12ae100360008037117e) (ReplayFast.packedGroup 6 0x4b60968000827308bc000413785160002099c87d000104c617a80008253280c000412387de0002090c051212d047e86c8000823b3f2c000411ba09e000208ac5b5000104462d68000821f1694000410d94420002082d3a50001040e824800081fb20d400040f7aa720002079cbe1000103ae2aa800081cf33b400040e58bd60002071c5cd000103867e2800081bb01448ee40dba8620002069d3f50001033eafe800081974dec00040c9abca0002062c4e100010306028945a817f4b1400040b5a58e0002059ca1b000102c67698000815f37bc000408981120002043c087000102ae19d8000814f0cdc00040a586060002038c05100e102861ec8000813f0f6c000409d87a2000204cc1d3000102460e8800080f30d5c000405786ba0002027c42701390046008804c8077000411083030d4603a48e182a505821b443be852c802300040038303009e015c0128815015a004438980f9031200ec04f8b5510d628ec04887488077000402780070606015c00880f90d421c4c0c4802501de1e2c3e38d9921b100460278815015a004403c80990076027e00086a10e7a5a64a1040998002013c03c86a10e7a5a64003830300ae0094077878b0f8e436419f8dea80f3000400880070606013c02b881500f2030c017842701061014b73408380020c0c35181f501620fda017c001010e532ca1084992629004600080070606013c02b802500221a8439e9699026200043d987d507b603d404183051399004600080070606013c02b8025015a004404c865f0416109c558809d157e00bc8ca8abc813b38dc000409b9612026c2b88ed6805f219c51d8a41140230f451c84030136033c1a7802e81372c2457c8b370ae24c7c079402f880610044338a3b148a237c5208a01187a28e404d932f005e5ff458588a10b62466a04dcaf12ff655f46604099800200440278007084e38dcb8c40118002001c181804f00ae009403c801111461f7c84f86a307ea1d22008c65f16aa21a45208a010b3a001c1fe8abd00222afcb738ab10b6204fc3aa401180020c0c074801080f3000401280070606013c02b8b5510d2291446f8a3b187a088403c8c6711461f7c15995bf212a5da49a682cb162e2afa03ccb5510d2290c4f28a3b187a2ac42008403265e2ae472d906d273e23d413f841b048a23a202bc00106ba074419680e480ab00043d986a3238616b4a09402f99fe00bc04a404f809a000402b802500f243d45aa88691482280451d8c3d009e2054056800700aa4e7c6f5843b07521e2c13f80990d521ff40698def07fa380462c809b00de2bc204dc86104d10266056809900de2bda04cc025015a01bc56e809795f2391404b4055800243d40128b5510d228ec61e800700aa4e7a02bc001004a01e487a8b5510d228ec61e804f000e021c2e880010606508421d83d9245a4dac12d95a102960b041d6847912e9015621d83a901d2015c5f0404f80f2009440a80ad000e088487a8055009e01e487a80250442001c4338a3b187a026444682b908750266000807907c600945aa8221000e0c0c6a983a926ce478c1cf814b241638041584097878a026a047cb5528ba1954023c007007b00f4023408181022b8a03cc04d00f2023c2818001000e0c0c7fe80f681230104559408f8a0601e40478025044220540568007009f34e402f806f0f160ab4027408f80020d74003830321820ea4281968e80f3013402ac02500aa140c02fc1b110cd0156003803d0a06011a01ec00101d200f2023c001000e03a41818e3917c220346f783fd18d2104c451852d029e1f7c023404fa062219c51d8a41140230f456e8af715ea0df457c889323d62fbc9a6935d15e659c410d40478efe13f43bb80a7027100f61318c6f0d624b143db84c6804b01340008359000e0c0c1e88025066e01749c89745007a011c35c8867147630148e98ab2808f00041ac8007004a43642fd800106b2001c18183d1004a0cdc244904921b213c49c88027066a433424a847b044644c4a4a8171294600e422884b709d612d4985403d800200941ac800721b20c0c1e883370912412424a93912e8a105c05688150f8e384407c803d008e05f445f8dcd08a610340b780c4808f219c51d8c6b021900f60008025000e0f44181939106b2436419b8489209212543e38e11004e0cd48669745015a13c442d847b0946109c00684b508ca00e414b809f000e109c00680f9102a1ad420b88671482280401e968f00a2290c4f28a41140228ec61e8c05000e0dd4133826b20da490c0ac403d882e001c1ba8a8115f2038457d800d084d00960268abb007a009201fcc05187a035201ec04d0002001c023881506b25d141e880ad21ea00fc01e4047809a000400383d106b20244ba28ab3015a0c0c01e81112062011c2b9804f08764794525404f800215cc00383d1060606a48f2878b14962232023c001000e0f441768399015a5d141ac8091007a40c45dd811d02221c4c081888d14a2295466989e5008e1cbca948e0f1409011e00083030b0e02848248718807b219c51d8c6b007900fe0be88bf1fc2373422983fd081a05bc05f8078807b30f440a84170876043400ac001000e0f440748b7907fa06b4452400d80020f441818212800f001c00a8b55002a001c006839280470a1c1a8828e801b000400a8007067e008c006805f03a2))) (q (q (ReplayFast.packedGroup 6 0x22443c5827f002e1d6c0108417005a205400183e3003e018c0e0801915ee2be4540812b0906004c05c8af2805b219c00f8c6b01b100ae052860101d202fc01580f28043008400b800306e6064c00380a511fe4e7c3c583a902a64af40a5802ba3c60312010c003002e001c7c2802b013a029401084271e9e00b4a2f803911fe1e2c14e810502b202cc09691e300861e1429d9568805b027408a840d06cd008600b8003000e3e1420b800d11fe4e7c3c5802100063e1491c8c6b0046001c1ba88ff00b21ea40608a43123204040bf8a6a804704045434021826a06d200fc573000e0dd443380232d1e389451d83c50786301461e89b323a62234288802111a626a449191e908be00b200bc0171f06007c0124017824a1d6c00f80170006205401795971476301461e8ab30ae62244446827f0046433c997851107364a1a017c007007a007e02f80070056000c00b801f1566105c05288670046005403980610e9201ec28380428047219c51d8c3d0046223200fc05f003e34e2015c40b04c2048a00fc0171566105c00f80238ae6001c1ba88672d1e389451d827f0a2200fa00fc007001a049200bc02b00463a14003811d0356005c00f8867147629044f88a01016d008e00380a5013a01e409b802302a2005c2138f4e802f049400b802b803e009600183931bd5005e00f8007023a06ac3bc8007014a039c3db8016803f007c40a812480470394096401f95823e0c3c58003003e008c01583928047000c00b8392803f007c7c1875b03f621a45208a391402333c012802b01fe008c001800706ea298c5728adf15ce120c9ae81ba80573e0c00380db026e04740968427028900967c1878b002e2af40fd8ab10047083455d4017800e036c00180a5013a01e4176813701ce04b40a981512386124c27981f90b92141c00b80cd1ea208fa00fcf8303f6000c003801116722cc400f8023041a2baa00fc0a50151004600380db05e1000e02680030e26007c0088007014a00943508048804b000c00884e2800734e401b87a70f16012c00f80250006014c0348639005e03ac5aa8bbd114228ec3f68c3d265e028a001c0370f3e012c00f80030056004400384630d522aec55a92710fbe445ca104053806e1e940258003004a001c1ba8adf15ba5a3c31c88170241012e00880530d7200940298b551bd60094015820b00a62d545de803715661e9c51d8c05187a01a4b06804b0129014e00f8011000e029402b813909c6014c01b806500d2219c2b891c5147628e46028c3d199e33fc8e591671dae01740128ab080d3000c55a4065821200aa029c01f000e029402b8139005f439c01b401f80ea014c00f8025005d017654992ba80a7004494a401f80a6009400f8bbd16aa00dc3d380031476301461e802500225a6c5598ab52c1a190c2b8804b00d1014e00f80530056004421180370f1e2afc0889420806f0044560401f80a61e2c0018011000e029402b81330122047c09e80cb0dbe017423e84950a2a219c0818a3b14824b246028a01099e53642c640038022001c0528037003e1a8400187130093038435c401f80224a54001c003004a007c017cb551bd5007e0018007006e0294aa381408007007c01580370f16001c0178011004a03ac5aa886b147626cc05686b9011a05d43d387a50f1e000c9cf401f80220194024801f027501260568007004a004401580370f16012401781750f4a1e3c0328b5510d228ec4d9939f04fe000e5598573000501b6722806c80cb001c0088065006d01262e580a50c6e17ec3a480bf023e02644a080c9029602f409882570b761b7c2378102806f00dc0088076806f012401b801109c6004405690e702e9012601585cb000e18dc34480528057058402486a1004a001c052802b1a7222343898a510aae2362015c01102c201243c580eb0d7200940b080490f1603ac5aa8869147626cc61e807100564e7c13f8ab3018615cc8b3878f000501260158071002202b4271804902e900ae0b08025000e02940158087111a29446358bbd00ae04e2043c161005600943c580eb02bd00ae008802b00ef22342a28a5080570044003807102c202943c5883b01e200ac35480fb010e192caf8852d049613d405f819518de01da043c071002209e4abd80250102106455a4071804a00440388b550d7221a451d8c3d111a0094008807116aa038c35c886914862794043814d0502062c40c8ac081c700940388b550022341c4348a3b187a22340038025002205840388d07014a1e2c41d92552d1e0ea46288146810f021c00380e30c02181406480990051038e012801100e22d5400386b910d228ec61e808702c2038c07d802b1119038e07182f080e305840088007014a015c09c813f09c638e2015c78b005620ea001c0ad1836044c01088ed1352241c001807082bf2d540af8bbc82c301d40128b5502c201d407c416190d2057e51d8c3d004a00445588ab9158209ac9918a93265e021203ac0530022001c032c0a502820ea494a968e80a700440924037804a004400380a5006e2d54032405180a201d2000c0530001057610b800082b7112400041598d6600020abc48b0001054e264800082a31354000414f8a0200020a6c2ab000105261fb8000828f4d9c0004145865600020a1ccbd000105069c88000827f0844000413d865a0002066c0cd0001) (ReplayFast.packedGroup 6 0x447c288150016003400a86e31cb621ac3c58a3b0116384460290d680170054008800d000a1c4c0018007014a1ae42cf8013017e029c0058372802b004487a8004802300340018007002202c40758b6d1ed9004602d8011001a1a84002871301222f1400380eb0f8e032400f800310ea027c0a18189293e034a008c50300090036002800d0e46079a006c00d252a0012006c00501f2000c00a800d012200440028713000e02947b68a3b180a30f45598891075202ac285811a802b001494a800d000a001c00f80f88027022408787d501f900460068005000e02c407c400f90d628ec61e8c05000a001c3ad80150082433c448888d002e144435d9056801b40c4002400b800e02c404e8003014a1cf42cf818900520074044843d01561b5c2cd860f08d10016002804c801300c40034005800a0044004800307250026003800301623e12002c00b00320034002801b0025001600680050032002c4348011147630f460286b5102a003c7be800900462bea007c02515b900360028019001600440068027001e006e7be8869147630f400d8009167d003e4348a3b187a2ba47018aea8013049c00740058032002c20b80050012004e0158869147630f470180128057009457e401390d228ec61e8003000e0dd459f8a7115f6065c4488013111900260028417003220540128ab2800b00440068007014a00cc20b80190016000c4348a39147630f46358375020200ac01680091c06000c5388005161500ae39e818928422ae200cc019001a0044005802b0022001c0528f2b10d228e451d8c3d15622afc3728ab5153e2acc9978cff006d00ae00380a51e56009c10596de804f000c00380a50e7a007c2cf818906e602fc0148089014d00660068007002202947958417001621a45208e2f147630f460283750032009c5608ab322ce2ad4b068abf1e0a1f8c99080dc804f00340088155001a004400c8007014a3cac20b80d6803300340038011014a3cac019800b10d228ec61e812f158200640138e030009009e00580032dfa37aa00cc29f1bd5004e00b80c080170044006802d0eb61b8c43480070026002c00c802701be3fbc39e81430ffa341469f80550a661c2a013c869147630f4602800706ea065c00d8add15be2244090888c80373df400d4019802221a400680130016000c003802b15620dcc7be802700322b0400dd32300d90066a108018801700b40018007003600e401d8373004e1d2452189e5147630f46028ac1007a2a4c991800b269a09240b18084807b020456e403b814a024407580cf21a100e60038003014a00ac1b9802705de027c044814e8057019c3c580ea80371a8439e81430f660054110801a80270044006800710d228ec61e8c0506ea105c01780391582065c015800d007200440168869000e105c0018c6b02022ae40178ac128f2065c05280331482339c35a858500760ff445588a3114a31643f6863f15062354009898f092220646f5403b814a010ca104039800e07340ad402f814a00cc3508fef0e7a1ecc3fe8d051a7e056c3c0870b1e4a2d9c102402d800e00760528f2a801b003400e8abd157e07fc560402b95662244446827f01a9008e448888d008a433a00ec02b001a21a400e8a411c5e28ec61e8ac115623df45498abd0126028a00ec02b10d228ec61e8c05000e0dd420b801d15662244446827f0232009200ec011000e02c420b802b001a21a45208e2f147630f463580030b0a00742118101021a008c2978b2714d6041c990819700a100ae0068011000e5a6c3128ac1005a00ac1fe8298805b1a8c27a87bd06464b2429684eb0ca100ae05f80a5015e0e7c07a965c801b0034015802d005e21a451d85851472333c61e8ab101362afc43486e5147630f49978a4114021a548ca8bef080600da017c02d0022013c003402d805600344348011005a00ba01bc8f50f8237aa017c869147630f4558932f157e1b9455e8a41140203b451d402d947630f46028003000e02940168891075205b40a7402d8f661a8c8e180e9002a00ec368852d0a2e02fa015c00d0022000c0038ab3003e0dcc01394210055009e0138099016900ae5588ab9157a000c4348a43148a237c4f28a3b187a297c647816504dd007e048874b02ba0abc3ea808901910066003807f1571003600f8019000e105c40a8011004a0034027402590d228ec61e8c05000e0dd42b9889100de37ac8678c4f0043144406040198032007e55e8007002202c420b8869148228041ba818e80332acc0088019022e007a00cc0070162006200fc869000e105c635810b001900662138082802f15cc62740158e92028405280e91fae1d22008c04d00b600447c1801500490046008875b002a011c00f8ab2802300540088007014a005c00c875b102a1b8c001959702d228e2008c007002200aa00ac867147630f421d875b00422acc00f80148043017c003801700061aa43fe81a51f0a07341fa8157053a141c09680890575006635488610252052200bc019002e000c7c28f83002e23fa00cc1250eb6005c0018021003200b40688867003e28ec51c8a6515ee2be45408af12c9a02ea016c01500590066010875b002e000c00c8193247228ec5208a01005e23fc9cf827f003e2b7404b8af6805f0064016c017011d006600b80c7000e003451d8a41148630f45008919111a)) (q (ReplayFast.packedGroup 2 0x3e140068015001221ac51d8c3d000a1c4c0c486a124f603ba004c017000600447c28815001a00540038375082e21ac51d8c05187a004c00485730082474c4468589112201ac01040178016004401a80048027001c00a800d005e027420b800b000a1c4c07b81890026034c07a86510faa01f40ca40138006) (q (ReplayFast.packedGroup 1 0x1400886b90022000c7c28017001a005400488150026003c4358a3b187a002c00380a51e56000455883a9157e4cbc44786e50f3a05e2009c0030022) (ReplayFast.packedGroup 0 0x38d009a))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h27 h44 h58 h59 h61 h63 h64 h91 h100 h105 h110 h122 h125 h127 h191
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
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
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2836,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z962,Z3789,Z962,Z962⟩,(R u63 Z1543 63),(R u110 Z2360 110)⟩,⟨⟨Z457,(R Z3099 u122 122),Z457,Z457⟩,⟨(R u70 Z1086 70),Z4037,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u36 Z1696 36),(R u110 Z2475 110)⟩,⟨⟨(R Z628 u69 69),Z3408,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1235 57),Z4121,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1901 u69 69),Z2638⟩,⟨⟨(R Z787 u72 72),Z3615,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1450 u61 61),(R u57 Z2083 57),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z2883 u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z982,Z3827,Z982,Z982⟩,Z1601,(R u110 Z2380 110)⟩,⟨⟨Z507,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z507,Z507⟩,⟨(R u7 Z1122 7),Z4055,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1745 u66 66) u100 100),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z673 70),Z3445,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1293 u58 58),Z4140,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u110 (R u70 Z1949 70) 110),Z2654⟩,⟨⟨(R u65 Z832 65),Z3661,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1477 u125 125),(R (R Z2191 u44 44) u59 59),Z2765⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2906,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1003,Z3862,Z1003,Z1003⟩,Z1624,(R u63 Z2399 63)⟩,⟨⟨Z558,(R Z3311 u127 127),Z558,Z558⟩,⟨Z1158,(R (R Z4073 u27 27) u91 91),Z1158,Z1158⟩,(R (R Z1796 u67 67) u100 100),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3508,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1386,Z4159,Z1386,Z1386⟩,(R u71 Z1994 71),Z2677⟩,⟨⟨Z872,Z3716,Z872,Z872⟩,Z1494,(R Z2222 u105 105),Z2787⟩⟩,⟨⟨⟨Z425,(R u121 Z3039 121),Z425,Z425⟩,⟨Z1045,Z4018,Z1045,Z1045⟩,(R u1 Z1649 1),Z2444⟩,⟨⟨Z596,Z3341,Z596,Z596⟩,⟨Z1194,Z4093,Z1194,Z1194⟩,Z1866,(R Z2593 u122 122)⟩,⟨⟨Z752,Z3568,Z752,Z752⟩,Z1417,(R u36 Z2028 36),Z2704⟩,⟨⟨Z902,Z3760,Z902,Z902⟩,Z1517,Z2276,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2845,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,Z3803,Z966,Z966⟩,(R Z1555 u27 27),(R u110 Z2365 110)⟩,⟨⟨Z466,(R Z3104 u122 122),Z466,Z466⟩,⟨(R u70 Z1095 70),Z4041,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u36 Z1704 36),Z2486⟩,⟨⟨(R u6 Z635 6),Z3417,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u121 Z1260 121),Z4126,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1912 6),Z2642⟩,⟨⟨(R u1 Z795 1),Z3619,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1454 u61 61),(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2887,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z987,Z3831,Z987,Z987⟩,(R Z1612 u64 64),Z2384⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u7 Z1129 7),Z4059,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u36 Z1751 36),(R u121 Z2525 121)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3469,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1300,Z4144,Z1300,Z1300⟩,(R u7 Z1965 7),Z2658⟩,⟨⟨Z840,Z3670,Z840,Z840⟩,Z1481,(R Z2196 u59 59),Z2770⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2910,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1019,Z3868,Z1019,Z1019⟩,Z1629,Z2410⟩,⟨⟨Z564,Z3317,Z564,Z564⟩,⟨Z1172,Z4079,Z1172,Z1172⟩,(R u36 Z1805 36),Z2570⟩,⟨⟨(R u71 Z723 71),Z3514,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1390,Z4165,Z1390,Z1390⟩,(R u71 Z2002 71),Z2684⟩,⟨⟨Z878,Z3722,Z878,Z878⟩,Z1500,Z2255,Z2792⟩⟩,⟨⟨⟨Z433,(R (R (R Z3074 u58 58) u59 59) u64 64),Z433,Z433⟩,⟨(R Z1054 u69 69),Z4023,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1656 1),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z606 u5 5),Z3372,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1202,Z4097,Z1202,Z1202⟩,(R Z1876 u5 5),(R Z2615 u59 59)⟩,⟨⟨(R Z761 u8 8),Z3586,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1421,Z2051,(R Z2721 u61 61)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3764,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1522,(R (R Z2300 u46 46) u61 61),Z2813⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z2857 u127 127),Z141,Z141⟩,⟨Z974,Z3811,Z974,Z974⟩,(R (R Z1583 u91 91) u127 127),(R u110 Z2369 110)⟩,⟨⟨(R Z473 u66 66),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1102 70),Z4045,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1718 u2 2),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z647 6),Z3427,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1270,Z4130,Z1270,Z1270⟩,(R u6 Z1924 6),Z2646⟩,⟨⟨(R u1 Z806 1),Z3644,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1459,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2756⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2892,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z992,Z3839,Z992,Z992⟩,Z1616,Z2389⟩,⟨⟨Z538,Z3303,Z538,Z538⟩,⟨(R u71 Z1144 71),(R (R Z4064 u27 27) u91 91),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1763,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z694 7),Z3477,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1309,Z4149,Z1309,Z1309⟩,(R u7 Z1973 7),Z2662⟩,⟨⟨Z854,Z3697,Z854,Z854⟩,Z1485,Z2206,Z2779⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u57 Z2928 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1028 u5 5),Z3876,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1635,Z2419⟩,⟨⟨Z574,Z3321,Z574,Z574⟩,⟨Z1181,Z4083,Z1181,Z1181⟩,(R (R u36 Z1820 36) u44 44),Z2579⟩,⟨⟨(R u71 Z730 71),Z3522,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1394,Z2011,(R Z2694 u100 100)⟩,⟨⟨Z886,Z3737,Z886,Z886⟩,Z1508,Z2262,Z2797⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3083,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1063 6),Z4027,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),Z2466⟩,⟨⟨Z612,Z3378,Z612,Z612⟩,⟨(R Z1212 u72 72),Z4113,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1883,(R Z2620 u59 59)⟩,⟨⟨Z771,Z3596,Z771,Z771⟩,(R Z1425 u91 91),(R u57 Z2067 57),Z2729⟩,⟨⟨Z937,Z3776,Z937,Z937⟩,Z1528,(R u110 Z2306 110),Z2819⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z2862,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z978,Z3818,Z978,Z978⟩,Z1588,(R u110 Z2376 110)⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u110 Z3200 110),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u7 Z1113 7),Z4050,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1736,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z664 70),Z3437,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1281,Z4135,Z1281,Z1281⟩,(R u70 Z1941 70),(R u36 Z2650 36)⟩,⟨⟨(R u65 Z824 65),Z3654,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1466,(R u110 Z2161 110),Z2760⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2900,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z999,Z3858,Z999,Z999⟩,Z1620,(R u63 Z2394 63)⟩,⟨⟨(R Z553 u44 44),Z3307,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1152 71),(R (R Z4069 u27 27) u91 91),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,Z2551⟩,⟨⟨(R u7 Z701 7),Z3495,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1319 u122 122),Z4154,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1978 7),(R u36 Z2666 36)⟩,⟨⟨Z863,Z3710,Z863,Z863⟩,Z1490,(R Z2217 u105 105),Z2783⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u121 Z2943 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1037,Z3881,Z1037,Z1037⟩,Z1639,(R Z2432 u127 127)⟩,⟨⟨Z578,Z3333,Z578,Z578⟩,⟨(R Z1189 u8 8),Z4087,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1852,(R Z2588 u122 122)⟩,⟨⟨Z745,Z3550,Z745,Z745⟩,Z1413,Z2019,(R Z2699 u100 100)⟩,⟨⟨(R Z895 u66 66),Z3756,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1512,(R Z2271 u100 100),Z2803⟩⟩,⟨⟨⟨Z450,Z3095,Z450,Z450⟩,⟨(R u6 Z1073 6),Z4032,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1685 65),Z2471⟩,⟨⟨Z619,Z3385,Z619,Z619⟩,⟨(R u57 Z1223 57),Z4117,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1890,Z2627⟩,⟨⟨Z778,Z3608,Z778,Z778⟩,Z1431,(R u57 Z2076 57),Z2738⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3783,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1532,(R u110 Z2356 110),(R u63 Z2824 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2838,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z963,Z3791,Z963,Z963⟩,(R u63 Z1544 63),(R u110 Z2361 110)⟩,⟨⟨Z459,(R Z3100 u122 122),Z459,Z459⟩,⟨(R u70 Z1089 70),Z4038,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1698,(R u110 Z2476 110)⟩,⟨⟨(R Z630 u69 69),Z3412,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u121 Z1249 121),Z4123,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1902 u69 69),Z2639⟩,⟨⟨(R Z789 u72 72),Z3616,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1451 u61 61),Z2086,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2884 u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z983,Z3828,Z983,Z983⟩,(R Z1609 u64 64),(R u110 Z2381 110)⟩,⟨⟨Z513,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z513,Z513⟩,⟨(R u7 Z1124 7),Z4056,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,(R u121 Z2519 121)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3446,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨(R Z1294 u58 58),Z4141,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1950 70),(R u36 Z2655 36)⟩,⟨⟨(R u65 Z834 65),Z3663,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1478 u125 125),(R (R Z2193 u44 44) u59 59),Z2766⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2907,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1004,Z3863,Z1004,Z1004⟩,Z1625,(R u63 Z2401 63)⟩,⟨⟨Z559,(R Z3313 u127 127),Z559,Z559⟩,⟨Z1163,(R (R Z4074 u27 27) u91 91),Z1163,Z1163⟩,(R (R Z1797 u67 67) u100 100),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3509,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1387,Z4160,Z1387,Z1387⟩,(R u71 Z1997 71),Z2678⟩,⟨⟨Z873,Z3718,Z873,Z873⟩,Z1496,Z2250,Z2788⟩⟩,⟨⟨⟨Z427,(R (R Z3050 u91 91) u127 127),Z427,Z427⟩,⟨Z1048,Z4019,Z1048,Z1048⟩,(R u1 Z1650 1),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z599,Z3351,Z599,Z599⟩,⟨Z1196,Z4094,Z1196,Z1196⟩,Z1869,Z2594⟩,⟨⟨Z755,Z3569,Z755,Z755⟩,Z1418,(R Z2035 u8 8),Z2706⟩,⟨⟨Z905,Z3761,Z905,Z905⟩,Z1518,Z2287,(R u63 Z2808 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2853 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,Z3805,Z967,Z967⟩,Z1562,(R u110 Z2366 110)⟩,⟨⟨(R Z468 u66 66),Z3158,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1097 70),Z4042,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u36 Z1705 36),Z2488⟩,⟨⟨(R u6 Z638 6),Z3422,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u121 Z1261 121),Z4127,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1915 6),Z2643⟩,⟨⟨(R u1 Z798 1),Z3620,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1455,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2753⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2889,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z988,Z3833,Z988,Z988⟩,(R Z1613 u64 64),(R u63 Z2385 63)⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u7 Z1130 7),Z4060,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u36 Z1752 36),(R u121 Z2528 121)⟩,⟨⟨Z686,Z3470,Z686,Z686⟩,⟨Z1303,Z4145,Z1303,Z1303⟩,(R u7 Z1967 7),(R u36 Z2659 36)⟩,⟨⟨Z845,Z3689,Z845,Z845⟩,Z1482,Z2201,Z2771⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2911,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1022,Z3873,Z1022,Z1022⟩,Z1631,Z2412⟩,⟨⟨Z566,Z3318,Z566,Z566⟩,⟨Z1174,Z4080,Z1174,Z1174⟩,(R u36 Z1806 36),Z2571⟩,⟨⟨(R u71 Z726 71),Z3515,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1391,(R u71 Z2003 71),Z2686⟩,⟨⟨Z880,Z3724,Z880,Z880⟩,Z1502,Z2256,Z2793⟩⟩,⟨⟨⟨Z434,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z434,Z434⟩,⟨(R Z1056 u69 69),Z4024,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1659 1),(R u110 Z2463 110)⟩,⟨⟨Z607,Z3373,Z607,Z607⟩,⟨Z1204,Z4098,Z1204,Z1204⟩,Z1879,(R Z2616 u59 59)⟩,⟨⟨(R Z763 u8 8),Z3589,(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1422 u91 91),(R (R Z2059 u72 72) u100 100),(R Z2722 u61 61)⟩,⟨⟨Z925,Z3767,Z925,Z925⟩,Z1523,(R (R Z2301 u46 46) u61 61),(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),(R Z2858 u127 127),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z975,Z3813,Z975,Z975⟩,(R (R Z1585 u91 91) u127 127),(R u110 Z2371 110)⟩,⟨⟨Z474,(R (R (R Z3184 u46 46) u58 58) u64 64),Z474,Z474⟩,⟨(R u70 Z1103 70),Z4046,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1724,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z650 6),Z3433,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1275,Z4132,Z1275,Z1275⟩,(R u70 Z1935 70),Z2647⟩,⟨⟨(R u1 Z811 1),Z3645,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1460,(R u110 Z2154 110),Z2757⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2896,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z993,Z3840,Z993,Z993⟩,Z1617,(R u63 Z2390 63)⟩,⟨⟨(R Z550 u44 44),Z3304,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1146 71),(R (R Z4066 u27 27) u91 91),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1772 u3 3),Z2537⟩,⟨⟨(R u7 Z695 7),Z3488,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1312,Z4150,Z1312,Z1312⟩,(R u7 Z1974 7),(R u36 Z2663 36)⟩,⟨⟨Z856,Z3703,Z856,Z856⟩,Z1486,Z2214,Z2780⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1032,Z3877,Z1032,Z1032⟩,Z1636,Z2421⟩,⟨⟨Z575,Z3323,Z575,Z575⟩,⟨(R Z1184 u8 8),Z4084,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R (R u36 Z1823 36) u44 44),Z2580⟩,⟨⟨(R u71 Z732 71),Z3524,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1395,Z2013,(R Z2696 u100 100)⟩,⟨⟨Z889,Z3739,Z889,Z889⟩,Z1509,Z2265,Z2800⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3085,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1067 6),Z4028,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1676 65),Z2468⟩,⟨⟨Z613,Z3380,Z613,Z613⟩,⟨(R Z1213 u72 72),Z4114,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1884,Z2623⟩,⟨⟨Z772,Z3598,Z772,Z772⟩,(R Z1426 u91 91),(R u57 Z2070 57),Z2730⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3778,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1529,(R u110 Z2311 110),(R u63 Z2820 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2865,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,Z3823,Z979,Z979⟩,Z1590,(R u110 Z2377 110)⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R u110 Z3204 110),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u7 Z1116 7),Z4052,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1741 u66 66) u100 100),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z667 70),Z3439,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1286,Z4136,Z1286,Z1286⟩,(R u70 Z1944 70),Z2651⟩,⟨⟨(R u65 Z826 65),Z3656,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1468,(R (R Z2167 u105 105) u122 122),Z2761⟩⟩,⟨⟨⟨Z368,Z2902,Z368,Z368⟩,⟨Z1000,Z3859,Z1000,Z1000⟩,Z1621,Z2395⟩,⟨⟨Z554,Z3308,Z554,Z554⟩,⟨(R u71 Z1153 71),(R (R Z4070 u27 27) u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,Z2553⟩,⟨⟨(R u7 Z703 7),Z3500,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1320 u122 122),Z4155,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1988 71),(R u36 Z2667 36)⟩,⟨⟨(R Z866 u2 2),Z3712,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1491,(R Z2218 u105 105),Z2784⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1039,Z4015,Z1039,Z1039⟩,Z1640,(R Z2433 u127 127)⟩,⟨⟨Z579,Z3335,Z579,Z579⟩,⟨Z1190,Z4088,Z1190,Z1190⟩,Z1857,(R Z2589 u122 122)⟩,⟨⟨Z746,Z3563,Z746,Z746⟩,Z1414,(R u36 Z2022 36),Z2700⟩,⟨⟨(R Z896 u66 66),Z3757,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1513,(R Z2273 u100 100),Z2804⟩⟩,⟨⟨⟨Z451,Z3096,Z451,Z451⟩,⟨(R u6 Z1074 6),(R (R Z4033 u27 27) u91 91),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1687 u105 105),(R u110 Z2472 110)⟩,⟨⟨Z622,Z3386,Z622,Z622⟩,⟨(R u57 Z1225 57),Z4118,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1892,Z2629⟩,⟨⟨Z781,Z3610,Z781,Z781⟩,Z1439,(R u57 Z2078 57),Z2739⟩,⟨⟨Z951,Z3784,Z951,Z951⟩,Z1533,(R u110 Z2357 110),Z2829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2839,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z964,Z3792,Z964,Z964⟩,(R u63 Z1549 63),(R u110 Z2362 110)⟩,⟨⟨Z460,(R Z3101 u122 122),Z460,Z460⟩,⟨(R u70 Z1091 70),Z4039,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1699,(R u110 Z2477 110)⟩,⟨⟨(R Z631 u69 69),Z3413,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u121 Z1251 121),Z4124,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1905,Z2640⟩,⟨⟨(R Z791 u72 72),Z3617,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1452 u61 61),Z2117,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2885 u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z3829,Z984,Z984⟩,(R Z1610 u64 64),Z2382⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u7 Z1126 7),Z4057,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u36 Z1748 36),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z676 70),Z3454,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1295 u58 58),Z4142,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u110 (R u70 Z1951 70) 110),Z2656⟩,⟨⟨(R u65 Z835 65),Z3666,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1479 u125 125),(R (R Z2194 u44 44) u59 59),Z2767⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2908,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1009,Z3864,Z1009,Z1009⟩,Z1627,Z2404⟩,⟨⟨Z562,(R Z3314 u127 127),Z562,Z562⟩,⟨Z1168,(R (R Z4075 u27 27) u91 91),Z1168,Z1168⟩,(R u36 Z1800 36),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3510,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1388,Z4162,Z1388,Z1388⟩,(R u71 Z1999 71),Z2680⟩,⟨⟨Z875,Z3719,Z875,Z875⟩,Z1497,Z2252,Z2790⟩⟩,⟨⟨⟨Z428,Z3052,Z428,Z428⟩,⟨(R Z1051 u69 69),Z4021,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z601 u5 5),Z3352,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1198,Z4095,Z1198,Z1198⟩,(R Z1874 u5 5),Z2595⟩,⟨⟨Z758,Z3570,Z758,Z758⟩,Z1419,Z2040,Z2712⟩,⟨⟨Z911,Z3762,Z911,Z911⟩,Z1519,(R (R Z2297 u46 46) u61 61),Z2809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2854 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,Z3806,Z969,Z969⟩,Z1563,(R u110 Z2367 110)⟩,⟨⟨(R Z469 u66 66),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1099 70),Z4043,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u36 Z1707 36),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z641 6),Z3424,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1263 u91 91),Z4128,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1918 6),Z2644⟩,⟨⟨(R u1 Z802 1),Z3623,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1456,(R (R Z2141 u44 44) u58 58),Z2754⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2890,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z989,Z3835,Z989,Z989⟩,Z1614,Z2386⟩,⟨⟨Z527,Z3301,Z527,Z527⟩,⟨(R u71 Z1139 71),Z4061,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u36 Z1754 36),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z688 7),Z3472,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1306,Z4147,Z1306,Z1306⟩,(R u7 Z1968 7),Z2660⟩,⟨⟨Z847,Z3690,Z847,Z847⟩,Z1483,Z2203,Z2776⟩⟩,⟨⟨⟨Z391,(R u57 Z2926 57),Z391,Z391⟩,⟨(R Z1025 u5 5),Z3874,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1632,Z2413⟩,⟨⟨Z568,Z3319,Z568,Z568⟩,⟨Z1176,Z4081,Z1176,Z1176⟩,(R u36 Z1812 36),Z2573⟩,⟨⟨(R u71 Z727 71),Z3517,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1392,(R u71 Z2004 71),Z2688⟩,⟨⟨Z882,Z3733,Z882,Z882⟩,Z1505,Z2259,Z2794⟩⟩,⟨⟨⟨Z437,(R (R (R Z3076 u44 44) u58 58) u59 59),Z437,Z437⟩,⟨Z1057,Z4025,Z1057,Z1057⟩,Z1661,(R u110 Z2464 110)⟩,⟨⟨Z609,Z3375,Z609,Z609⟩,⟨Z1207,Z4099,Z1207,Z1207⟩,Z1880,(R Z2618 u59 59)⟩,⟨⟨Z768,Z3591,Z768,Z768⟩,(R Z1423 u91 91),(R (R Z2060 u72 72) u100 100),(R Z2725 u61 61)⟩,⟨⟨Z928,Z3769,Z928,Z928⟩,Z1525,(R Z2302 u61 61),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2859,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z976,Z3816,Z976,Z976⟩,(R (R Z1586 u91 91) u127 127),(R u110 Z2372 110)⟩,⟨⟨Z478,(R u110 Z3198 110),Z478,Z478⟩,⟨Z1105,(R (R Z4048 u27 27) u91 91),Z1105,Z1105⟩,Z1725,(R u57 Z2499 57)⟩,⟨⟨(R Z656 u46 46),Z3434,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨Z1277,Z4133,Z1277,Z1277⟩,(R u70 Z1938 70),Z2648⟩,⟨⟨Z814,Z3652,Z814,Z814⟩,Z1462,(R u110 Z2156 110),Z2758⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2897,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z995,Z3841,Z995,Z995⟩,Z1618,(R u63 Z2392 63)⟩,⟨⟨(R Z551 u44 44),Z3305,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1148 71),(R (R Z4067 u27 27) u91 91),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,Z2541⟩,⟨⟨(R u7 Z697 7),Z3489,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1317 u122 122),Z4151,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1976 7),(R u36 Z2664 36)⟩,⟨⟨Z858,Z3707,Z858,Z858⟩,Z1487,Z2215,Z2781⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u121 Z2936 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1034,Z3878,Z1034,Z1034⟩,Z1637,(R Z2429 u127 127)⟩,⟨⟨Z576,Z3328,Z576,Z576⟩,⟨(R Z1186 u8 8),Z4085,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R (R u36 Z1824 36) u44 44),Z2583⟩,⟨⟨Z735,Z3545,Z735,Z735⟩,(R Z1396 u27 27),(R u36 Z2016 36),(R Z2697 u100 100)⟩,⟨⟨(R Z892 u66 66),Z3752,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1510,Z2268,Z2801⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3086,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1069 6),Z4029,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),Z2469⟩,⟨⟨Z616,Z3382,Z616,Z616⟩,⟨(R Z1214 u72 72),Z4115,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1886,Z2625⟩,⟨⟨Z775,Z3602,Z775,Z775⟩,Z1428,(R u57 Z2072 57),Z2733⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3780,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1530,Z2317,(R u63 Z2821 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R Z2880 u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,Z3824,Z980,Z980⟩,Z1593,(R u110 Z2378 110)⟩,⟨⟨Z501,(R (R Z3206 u122 122) u125 125),Z501,Z501⟩,⟨(R u7 Z1118 7),Z4053,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1742 u66 66) u100 100),(R u57 Z2506 57)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3441,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨(R Z1291 u58 58),Z4137,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u110 (R u70 Z1946 70) 110),Z2652⟩,⟨⟨(R u65 Z828 65),Z3658,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1471,Z2170,Z2762⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2903,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1001,Z3860,Z1001,Z1001⟩,Z1622,(R u63 Z2396 63)⟩,⟨⟨Z556,Z3309,Z556,Z556⟩,⟨(R u71 Z1155 71),(R (R Z4071 u27 27) u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1794 u67 67) u100 100),Z2560⟩,⟨⟨(R u7 Z704 7),Z3501,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1321 u122 122),Z4156,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1991 71),Z2674⟩,⟨⟨(R Z868 u2 2),Z3713,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1492,(R Z2219 u105 105),Z2785⟩⟩,⟨⟨⟨Z421,(R u121 Z3027 121),Z421,Z421⟩,⟨Z1041,Z4016,Z1041,Z1041⟩,(R u1 Z1644 1),(R Z2434 u127 127)⟩,⟨⟨Z580,Z3337,Z580,Z580⟩,⟨Z1191,Z4091,Z1191,Z1191⟩,Z1858,(R Z2591 u122 122)⟩,⟨⟨Z749,Z3564,Z749,Z749⟩,Z1415,(R u36 Z2023 36),Z2701⟩,⟨⟨(R Z897 u66 66),Z3758,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1514,(R Z2274 u100 100),Z2805⟩⟩,⟨⟨⟨Z453,Z3097,Z453,Z453⟩,⟨(R u6 Z1076 6),Z4034,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,(R u110 Z2473 110)⟩,⟨⟨Z625,Z3388,Z625,Z625⟩,⟨(R u57 Z1226 57),Z4119,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1895,Z2630⟩,⟨⟨Z784,Z3611,Z784,Z784⟩,Z1440,(R u57 Z2080 57),Z2742⟩,⟨⟨Z952,Z3786,Z952,Z952⟩,Z1534,(R u110 Z2358 110),Z2833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2844,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z965,Z3801,Z965,Z965⟩,(R u63 Z1550 63),(R u110 Z2363 110)⟩,⟨⟨Z463,(R Z3102 u122 122),Z463,Z463⟩,⟨(R u70 Z1093 70),Z4040,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1701,Z2479⟩,⟨⟨Z633,Z3415,Z633,Z633⟩,⟨(R u121 Z1252 121),Z4125,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1909 6),Z2641⟩,⟨⟨Z792,Z3618,Z792,Z792⟩,(R Z1453 u61 61),Z2126,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2886,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z3830,Z986,Z986⟩,(R Z1611 u64 64),Z2383⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u7 Z1127 7),Z4058,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u36 Z1749 36),(R u121 Z2523 121)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3456,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1297,Z4143,Z1297,Z1297⟩,Z1958,(R u36 Z2657 36)⟩,⟨⟨(R u65 Z837 65),Z3668,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1480 u125 125),(R (R Z2195 u44 44) u59 59),Z2768⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2909,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1013,Z3866,Z1013,Z1013⟩,Z1628,Z2409⟩,⟨⟨Z563,(R Z3315 u127 127),Z563,Z563⟩,⟨Z1170,Z4077,Z1170,Z1170⟩,(R u36 Z1802 36),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3512,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1389,Z4163,Z1389,Z1389⟩,(R u71 Z2000 71),Z2682⟩,⟨⟨Z876,Z3721,Z876,Z876⟩,Z1499,Z2253,Z2791⟩⟩,⟨⟨⟨Z431,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z431,Z431⟩,⟨(R Z1053 u69 69),Z4022,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1655 1),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3353,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1200,Z4096,Z1200,Z1200⟩,(R Z1875 u5 5),Z2606⟩,⟨⟨(R Z760 u8 8),Z3581,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1420,Z2045,Z2713⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3763,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1520,(R (R Z2299 u46 46) u61 61),(R u63 Z2811 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2856 u127 127),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z973,Z3810,Z973,Z973⟩,(R (R Z1582 u91 91) u127 127),(R u110 Z2368 110)⟩,⟨⟨(R Z472 u66 66),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1100 70),Z4044,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1710,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z644 6),Z3425,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1269,Z4129,Z1269,Z1269⟩,(R u6 Z1921 6),Z2645⟩,⟨⟨(R u1 Z804 1),Z3641,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1457,(R (R Z2142 u46 46) u58 58),Z2755⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2891,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z990,Z3837,Z990,Z990⟩,Z1615,(R u63 Z2388 63)⟩,⟨⟨Z528,Z3302,Z528,Z528⟩,⟨(R u71 Z1142 71),(R (R Z4063 u27 27) u91 91),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1760,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z691 7),Z3473,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1307,Z4148,Z1307,Z1307⟩,(R u7 Z1971 7),(R u36 Z2661 36)⟩,⟨⟨Z849,Z3696,Z849,Z849⟩,Z1484,Z2204,Z2777⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u57 Z2927 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1027 u5 5),Z3875,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,Z2415⟩,⟨⟨Z569,Z3320,Z569,Z569⟩,⟨Z1178,Z4082,Z1178,Z1178⟩,(R u36 Z1818 36),Z2577⟩,⟨⟨(R u71 Z729 71),Z3519,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1393,Z2005,Z2691⟩,⟨⟨Z884,Z3735,Z884,Z884⟩,Z1506,Z2261,Z2796⟩⟩,⟨⟨⟨Z440,(R (R (R Z3078 u44 44) u58 58) u64 64),Z440,Z440⟩,⟨(R u6 Z1060 6),Z4026,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),(R u110 Z2465 110)⟩,⟨⟨Z610,Z3376,Z610,Z610⟩,⟨(R Z1210 u72 72),Z4100,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1881,(R Z2619 u59 59)⟩,⟨⟨Z769,Z3593,Z769,Z769⟩,(R Z1424 u91 91),(R (R Z2063 u72 72) u100 100),(R Z2726 u61 61)⟩,⟨⟨Z931,Z3775,Z931,Z931⟩,Z1526,(R u110 Z2304 110),(R u63 Z2817 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z2860,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z977,Z3817,Z977,Z977⟩,Z1587,(R u110 Z2374 110)⟩,⟨⟨Z481,Z3199,Z481,Z481⟩,⟨Z1110,Z4049,Z1110,Z1110⟩,Z1727,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z661 70),Z3436,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1280,Z4134,Z1280,Z1280⟩,(R u110 (R u70 Z1940 70) 110),Z2649⟩,⟨⟨(R u65 Z821 65),Z3653,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1465,Z2158,Z2759⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2898,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z3854,Z998,Z998⟩,Z1619,Z2393⟩,⟨⟨(R Z552 u44 44),Z3306,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1150 71),(R (R Z4068 u27 27) u91 91),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,Z2545⟩,⟨⟨(R u7 Z700 7),Z3491,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1318 u122 122),Z4153,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1977 7),Z2665⟩,⟨⟨Z860,Z3708,Z860,Z860⟩,Z1488,Z2216,Z2782⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u121 Z2938 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1035,Z3879,Z1035,Z1035⟩,Z1638,(R Z2431 u127 127)⟩,⟨⟨Z577,Z3331,Z577,Z577⟩,⟨(R Z1187 u8 8),Z4086,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R (R u36 Z1825 36) u44 44),Z2586⟩,⟨⟨Z739,Z3546,Z739,Z739⟩,Z1412,(R u36 Z2017 36),(R Z2698 u100 100)⟩,⟨⟨(R Z894 u66 66),Z3754,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1511,(R Z2270 u100 100),Z2802⟩⟩,⟨⟨⟨Z448,Z3087,Z448,Z448⟩,⟨(R u6 Z1071 6),Z4030,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1682 65),Z2470⟩,⟨⟨Z618,Z3384,Z618,Z618⟩,⟨Z1216,Z4116,Z1216,Z1216⟩,Z1889,Z2626⟩,⟨⟨Z777,Z3606,Z777,Z777⟩,Z1430,(R u57 Z2074 57),Z2736⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3782,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1531,(R (R Z2328 u105 105) u125 125),(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R Z2881 u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z3826,Z981,Z981⟩,Z1595,(R u110 Z2379 110)⟩,⟨⟨Z504,(R u63 Z3231 63),Z504,Z504⟩,⟨(R u7 Z1120 7),Z4054,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1744 u66 66),Z2511⟩,⟨⟨(R u70 Z670 70),Z3443,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1292 u58 58),Z4138,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1947 70),(R u36 Z2653 36)⟩,⟨⟨(R u65 Z830 65),Z3660,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1476 u125 125),Z2188,Z2764⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2904,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1002,Z3861,Z1002,Z1002⟩,Z1623,(R u63 Z2398 63)⟩,⟨⟨Z557,Z3310,Z557,Z557⟩,⟨(R u71 Z1156 71),(R (R Z4072 u27 27) u91 91),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1795 u67 67) u100 100),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z706 7),Z3505,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1375,Z4158,Z1375,Z1375⟩,(R u71 Z1993 71),Z2675⟩,⟨⟨(R Z870 u2 2),Z3715,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1493,(R Z2220 u105 105),Z2786⟩⟩,⟨⟨⟨Z424,(R u121 Z3028 121),Z424,Z424⟩,⟨Z1043,(R (R Z4017 u27 27) u91 91),Z1043,Z1043⟩,(R u1 Z1647 1),Z2435⟩,⟨⟨Z590,Z3339,Z590,Z590⟩,⟨Z1193,Z4092,Z1193,Z1193⟩,Z1860,(R Z2592 u122 122)⟩,⟨⟨Z751,Z3566,Z751,Z751⟩,Z1416,Z2025,Z2703⟩,⟨⟨Z898,Z3759,Z898,Z898⟩,Z1516,(R Z2275 u100 100),Z2806⟩⟩,⟨⟨⟨Z454,Z3098,Z454,Z454⟩,⟨(R u6 Z1077 6),Z4035,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u36 Z1695 36),(R u110 Z2474 110)⟩,⟨⟨(R Z627 u69 69),Z3390,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1234 57),Z4120,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1900 u69 69),Z2633⟩,⟨⟨(R Z786 u72 72),Z3613,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1442,(R u57 Z2081 57),Z2745⟩,⟨⟨Z956,Z3787,Z956,Z956⟩,(R u63 Z1538 63),(R u110 Z2359 110),Z2835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
