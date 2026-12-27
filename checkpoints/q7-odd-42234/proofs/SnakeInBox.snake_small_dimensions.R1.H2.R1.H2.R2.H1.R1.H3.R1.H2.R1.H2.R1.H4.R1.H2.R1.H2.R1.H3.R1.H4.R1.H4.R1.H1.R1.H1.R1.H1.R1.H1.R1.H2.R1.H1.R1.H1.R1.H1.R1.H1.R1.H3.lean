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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139104127525053) (lf 286739) (lf 286739)) (node (lf 128104447385737) (lf 1376296) (lf 128104447385737) (lf 128104447385737)) (lf 5033746499) (lf 122610245099727)) (node (node (lf 47830433718291) (lf 3211543) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 128657088397396) (lf 12819226795) (lf 12819226795)) (lf 129206509478091) (lf 13208364209916567371814)) (node (node (lf 12684894365) (lf 3522881) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 132505178595533) (lf 130857723322538)) (node (node (lf 11476983971) (lf 3408231) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 14967070923) (lf 132507192058031))) (node (node (node (lf 1417373) (lf 141304224751809) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (lf 5704884293) (lf 141302345490649)) (node (node (lf 88520954912905) (lf 3277089) (lf 88520954912905) (lf 88520954912905)) (node (lf 11216124835161333678124) (lf 131956025983066) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 6241787981) (lf 57731273498665)) (node (node (lf 6375858207) (lf 3195211) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 1744981) (lf 62129722662957)) (node (node (lf 125905692565667) (lf 3342703) (lf 125905692565667) (lf 125905692565667)) (lf 4362592315) (lf 53332555767837) (lf 13577312605488242360368))) (node (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 1867876) (lf 7315267629) (lf 7315267629)) (lf 5839118407) (lf 6778806339)) (node (node (lf 10404224882845128286226) (lf 3195179) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557187619) (lf 136354877866086) (lf 3557187619) (lf 3557187619)) (lf 1695823) (lf 8121032745)) (node (node (lf 35736342732825) (lf 3473751) (lf 35736342732825) (lf 35736342732825)) (lf 105016045559963) (lf 188022327394326) (lf 139104396091621)) (node (node (lf 96218610196643) (lf 3408249) (lf 96218610196643) (lf 96218610196643)) (lf 35738356162593) (lf 123709890928797) (lf 9445818464107210014928))) (node (node (node (lf 46732801155093) (lf 3244301) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (lf 5436399625) (lf 13134568226422340206628)) (node (node (lf 2214830107) (lf 3227961) (lf 2214830107) (lf 2214830107)) (lf 11363446580124630417428) (lf 14966972619) (lf 61030211084387)) (node (node (lf 1008894837821505688) (lf 3440993) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723570860061) (lf 1117015867454570708) (lf 7584211047)) (node (node (lf 57728186064937) (lf 92369177608216) (lf 57728186064937) (lf 57728186064937)) (lf 106115557171377) (lf 53332690001951) (lf 141303956054201)))) (node (node (node (node (lf 1335443) (lf 1153060608667254972) (lf 1335443) (lf 1335443)) (node (lf 8560118005452542083208) (lf 117659019165736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 1008928926440472734)) (node (node (lf 118207768879251) (lf 3473689) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (lf 120410416439491) (lf 131407277777095)) (node (node (lf 14832607389) (lf 3178821) (lf 14832607389) (lf 14832607389)) (lf 66524279021593) (lf 131955422773452) (lf 1941613)) (node (node (lf 55528088969251) (lf 3539303) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472885) (lf 1810525) (lf 1080995317913796782))) (node (node (node (lf 385055) (lf 141303956250849) (lf 385055) (lf 385055)) (node (lf 129205167055019) (lf 125356405981236) (lf 129205167055019) (lf 129205167055019)) (lf 11953940565911115702338) (lf 123709890961569)) (node (node (lf 119309428007061) (lf 3227941) (lf 119309428007061) (lf 119309428007061)) (node (lf 106114751783081) (lf 126458870415456) (lf 106114751783081) (lf 106114751783081)) (lf 7315628109) (lf 8121032807)) (node (node (lf 14966595743) (lf 3178833) (lf 14966595743) (lf 14966595743)) (lf 1116998273120665752) (lf 1531274456545656852) (lf 68726792429613)) (node (node (lf 125906229469349) (lf 3457393) (lf 125906229469349) (lf 125906229469349)) (lf 4228341791) (lf 68725718556701) (lf 132507192107217))) (node (node (node (lf 1220755) (lf 3350935) (lf 1220755) (lf 1220755)) (node (lf 90673421238059478307651620) (lf 2031736) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687948871) (lf 6913024035)) (node (node (lf 120407194837147) (lf 3457325) (lf 120407194837147) (lf 120407194837147)) (node (lf 11289668610479358230546) (lf 138554169589866) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 7449747535) (lf 136905372803303)) (node (node (lf 10625612834976808796184) (lf 3440987) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 104466222637210) (lf 122610110881991) (lf 139104396091565)) (node (node (lf 95668787273890) (lf 3506553) (lf 95668787273890) (lf 95668787273890)) (lf 11806208975238511067168) (lf 139103053717661) (lf 9445818464106941382832))) (node (node (node (lf 10182981059645553156114) (lf 3162383) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7449485359) (lf 123158187999296) (lf 7449485359) (lf 7449485359)) (lf 1477237857751449608) (lf 130307766132933)) (node (node (lf 2214830101) (lf 3506491) (lf 2214830101) (lf 2214830101)) (lf 101716973625493) (lf 16040845519) (lf 59930565173291)) (node (node (lf 1335331) (lf 3539297) (lf 1335331) (lf 1335331)) (lf 68723839311917) (lf 1794139) (lf 7584210991)) (node (node (lf 89464347826477860678582280) (lf 105563317338136) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197728433) (lf 6376087639) (lf 140754200232120)))) (node (node (node (node (lf 2751668233) (lf 901214) (lf 2751668233) (lf 2751668233)) (node (lf 32438613270563) (lf 126455112319016) (lf 32438613270563) (lf 32438613270563)) (lf 1630403) (lf 53332690051105)) (node (node (lf 117658348609682) (lf 3195163) (lf 117658348609682) (lf 117658348609682)) (node (lf 62125695688745) (lf 128657222615126) (lf 62125695688745) (lf 62125695688745)) (lf 981897982156300482) (lf 130857454854310)) (node (node (lf 2214846487) (lf 3342663) (lf 2214846487) (lf 2214846487)) (lf 106115288703129) (lf 1745091) (lf 62129722712109)) (node (node (lf 55528894308389) (lf 3457387) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 53332555816989) (lf 1974385))) (node (node (node (lf 1433759) (lf 1157563659344281824) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 136351522422836) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 116561924366530) (lf 9445746397716005191888)) (node (node (lf 7969822190145161576596) (lf 3309863) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132503030833321) (lf 138553498501216) (lf 132503030833321) (lf 132503030833321)) (lf 15906480331) (lf 7584161893)) (node (node (lf 12819095703) (lf 3391829) (lf 12819095703) (lf 12819095703)) (lf 34638576115755) (lf 14295802005) (lf 139104396091627)) (node (node (lf 1026919682631049378) (lf 3359091) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 105565935583406) (lf 123709890977997) (lf 141303419347177))) (node (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 117660227125306) (lf 15906218155) (lf 15906218155)) (lf 127008023044291) (lf 1876069)) (node (node (lf 102815008776339) (lf 3195187) (lf 102815008776339) (lf 102815008776339)) (lf 33538661834773) (lf 6375989319) (lf 132506789388457)) (node (node (lf 106113677910169) (lf 3277149) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 136903762043093) (lf 9298240007368016167084)) (node (node (lf 1384489) (lf 3375485) (lf 1384489) (lf 1384489)) (lf 106115691421857) (lf 9298154428528259072156) (lf 2039929))) (node (node (node (lf 99516339658901) (lf 3293455) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 131954281152576) (lf 4228243495) (lf 4228243495)) (lf 58829040083011) (lf 129757943210180)) (node (node (lf 6241361941) (lf 3162431) (lf 6241361941) (lf 6241361941)) (lf 103366241058964) (lf 7583965263) (lf 13355938164705535475754)) (node (node (lf 6644080675) (lf 3309923) (lf 6644080675) (lf 6644080675)) (lf 95507501207548606221221916) (lf 1558297154291458074) (lf 7449960495)) (node (node (lf 128104447402149) (lf 123155503644696) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545776) (lf 6376054863) (lf 68726792364093)))) (node (node (node (node (lf 368669) (lf 7382745150) (lf 368669) (lf 368669)) (node (lf 96218878664867) (lf 138549740404776) (lf 96218878664867) (lf 96218878664867)) (lf 6778560579) (lf 1585320401457348640)) (node (node (lf 10330428900450345598996) (lf 3490077) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62126769446957) (lf 123159932829786) (lf 62126769446957) (lf 62126769446957)) (lf 5167996997) (lf 1908841)) (node (node (lf 4228112411) (lf 3457353) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 1761427) (lf 68726792478797)) (node (node (lf 95119098552483) (lf 3342701) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401632412) (lf 68725718605901) (lf 62129856716849))) (node (node (node (lf 1204243) (lf 1157561459784024256) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 1736788) (lf 4094009387) (lf 4094009387)) (lf 125358554316997) (lf 9445746397715736690848)) (node (node (lf 1269787) (lf 3457321) (lf 1269787) (lf 1269787)) (node (lf 1080961229026328744) (lf 136354743648356) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14832738501) (lf 7047258153)) (node (node (lf 1318945) (lf 3539285) (lf 1318945) (lf 1318945)) (lf 11584834534455804051482) (lf 1761367) (lf 130307900350669)) (node (node (lf 56628003282983) (lf 3506547) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 139103053766861) (lf 132507057660081))) (node (node (node (lf 46731190509587) (lf 3211529) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 126456320278586) (lf 12684992677) (lf 12684992677)) (lf 126458200121538) (lf 55531981545509)) (node (node (lf 837756402579759250) (lf 3473717) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339638464533) (lf 14027448519) (lf 1080992019110461608)) (node (node (lf 123705863938201) (lf 3318163) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504365) (lf 136904298930389) (lf 9298240007367613317292)) (node (node (lf 26940786647049) (lf 3473789) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744825) (lf 53332690034767) (lf 206716307046456))) (node (node (node (lf 954848893111279762) (lf 3195157) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (lf 12175256455500821782594) (lf 1062977070777794724)) (node (node (lf 10537361557) (lf 3375425) (lf 10537361557) (lf 10537361557)) (lf 35737953542169) (lf 62128917192781) (lf 131407546245323)) (node (node (lf 6644129827) (lf 3457381) (lf 6644129827) (lf 6644129827)) (lf 139101174472891) (lf 122610379350171) (lf 132507192090855)) (node (node (lf 128104447402121) (lf 131951596797976) (lf 128104447402121) (lf 128104447402121)) (lf 9445602263833815416992) (lf 123710025195727) (lf 1711436585126035516))))) (node (node (node (node (node (lf 548883) (lf 140754468831452) (lf 548883) (lf 548883)) (node (lf 6789194545579406164104) (lf 102265856147496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 122610245099679)) (node (node (lf 47830836387863) (lf 3277079) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 131955623329876) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 13208337187768711561254)) (node (node (lf 14832378013) (lf 3547567) (lf 14832378013) (lf 14832378013)) (lf 35737953443865) (lf 132506252353743) (lf 1071986469458493610)) (node (node (lf 93469629776035) (lf 3424615) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021021) (lf 14967070875) (lf 131407411994831))) (node (node (node (lf 1679517) (lf 141304224686305) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 117659824472116) (lf 129205167038635) (lf 129205167038635)) (lf 6778626117) (lf 123710025113761)) (node (node (lf 101715631349909) (lf 3424547) (lf 101715631349909) (lf 101715631349909)) (node (lf 11216124835161333661736) (lf 136354072559706) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 7315529805) (lf 66528037642343)) (node (node (lf 10805829787) (lf 3260747) (lf 10805829787) (lf 10805829787)) (lf 864792845361676440) (lf 186923151433796) (lf 68727060930637)) (node (node (lf 125906229436579) (lf 3375473) (lf 125906229436579) (lf 125906229436579)) (lf 4362592303) (lf 68725987057741) (lf 13577312604388730732592))) (node (node (node (lf 10109040946669330530323) (lf 3227907) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 4094009381) (lf 1884262) (lf 4094009381) (lf 4094009381)) (lf 6912860231) (lf 6778806307)) (node (node (lf 10404368998033204142098) (lf 3244331) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187603) (lf 138553901154406) (lf 3557187603) (lf 3557187603)) (lf 5436465227) (lf 132506789404901)) (node (node (lf 53328528777241) (lf 3490135) (lf 53328528777241) (lf 53328528777241)) (lf 103916399583387) (lf 1540282755446259734) (lf 132507057823949)) (node (node (lf 127004935774371) (lf 3424633) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779568176) (lf 139103322218701) (lf 9445818464107210014896))) (node (node (node (lf 46732801187861) (lf 3260685) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 116561118134336) (lf 3288719403) (lf 3288719403)) (lf 5436383241) (lf 13134550210374361710628)) (node (node (lf 1946378261) (lf 3359035) (lf 1946378261) (lf 1946378261)) (lf 11363464594523139899412) (lf 16040714443) (lf 61030211084363)) (node (node (lf 1008911880453079196) (lf 3473761) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738221977645) (lf 1008925627905638552) (lf 62129856897103)) (node (node (lf 89464347826477860678582308) (lf 98966247473176) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557171361) (lf 6510338127) (lf 136904835801273)))) (node (node (node (node (lf 1597603) (lf 139104060407996) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123400) (lf 119858042454056) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 1004422578034032798)) (node (node (lf 118208171548823) (lf 3490073) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 123159664394326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509461699) (lf 131407277777063)) (node (node (lf 8117414157133615939732) (lf 3342661) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11511056563710483300376) (lf 131956429430990) (lf 62129722712165)) (node (node (lf 55528894275619) (lf 3359083) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472877) (lf 53332555817045) (lf 1080995317913600174))) (node (node (node (lf 647199) (lf 141303956250817) (lf 647199) (lf 647199)) (node (lf 129205167022243) (lf 126455917625396) (lf 129205167022243) (lf 129205167022243)) (lf 125907840311491) (lf 123709890896033)) (node (node (lf 119309428072601) (lf 3309861) (lf 119309428072601) (lf 119309428072601)) (node (lf 132503030849705) (lf 128657893703776) (lf 132503030849705) (lf 132503030849705)) (lf 14027432139) (lf 66527500754985)) (node (node (lf 10671579287) (lf 3211601) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 1531274456545656852) (lf 110016382146554406048989228)) (node (node (lf 125906229502117) (lf 3482023) (lf 125906229502117) (lf 125906229502117)) (lf 11732417495893935505438) (lf 105180088500219139439820828) (lf 141303419363561))) (node (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 2064508) (lf 11879686315) (lf 11879686315)) (lf 12027736550504854511682) (lf 7181459523)) (node (node (lf 102814874558611) (lf 3178801) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (lf 5302214727) (lf 132506789404841)) (node (node (lf 10625756950164884652056) (lf 3490139) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 855787295844155546) (lf 14967038151) (lf 139104127590605)) (node (node (lf 126455112851618) (lf 3539321) (lf 126455112851618) (lf 126455112851618)) (lf 11806208974138999439392) (lf 9298167940976811344076) (lf 9445818463007429755056))) (node (node (node (lf 99516071190675) (lf 3211535) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 125357211287616) (lf 3154468903) (lf 3154468903)) (lf 1477237857751433224) (lf 130307766132901)) (node (node (lf 4093911069) (lf 3522875) (lf 4093911069) (lf 4093911069)) (lf 103366442524836) (lf 8781650092566125297862) (lf 61030076801099)) (node (node (lf 2617548835) (lf 3195235) (lf 2617548835) (lf 2617548835)) (lf 68723839311901) (lf 52233044189259) (lf 7449960551)) (node (node (lf 89464347826477860678565896) (lf 116558433779736) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197728417) (lf 52232909938719) (lf 136904768684216)))) (node (node (node (node (lf 145138219417609) (lf 901182) (lf 145138219417609) (lf 145138219417609)) (node (lf 58827831877675) (lf 128654135607336) (lf 58827831877675) (lf 58827831877675)) (lf 1663171) (lf 53332689952801)) (node (node (lf 1253401) (lf 3244315) (lf 1253401) (lf 1253401)) (node (lf 62126769446959) (lf 131955757547606) (lf 62126769446959) (lf 62126769446959)) (lf 1053955576194228418) (lf 1071984270166769830)) (node (node (lf 4228128799) (lf 3375433) (lf 4228128799) (lf 4228128799)) (lf 136902151184565) (lf 1745043) (lf 68726792478821)) (node (node (lf 55528894341157) (lf 3178861) (lf 55528894341157) (lf 55528894341157)) (lf 7084401006900703232156) (lf 51133398294605) (lf 62129856946281))) (node (node (node (lf 1695903) (lf 1157563659344281792) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (lf 125358017388738) (lf 8302034753247350751392)) (node (node (lf 7969822186296669536392) (lf 3375401) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132504104607917) (lf 126459138850916) (lf 132504104607917) (lf 132504104607917)) (lf 14027432133) (lf 62129454227497)) (node (node (lf 14966579351) (lf 3424597) (lf 14966579351) (lf 14966579351)) (lf 34638576115739) (lf 121510599237829) (lf 132507057873101)) (node (node (lf 1026919682631073957) (lf 3391859) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 105565935583390) (lf 139103322218715) (lf 132507057856721))) (node (node (node (lf 29138736029715) (lf 3547567) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 119859250413626) (lf 11879686309) (lf 11879686309)) (lf 127008023109831) (lf 57731139264581)) (node (node (lf 120407194820755) (lf 3375413) (lf 120407194820755) (lf 120407194820755)) (lf 29140480991253) (lf 7449731143) (lf 136904835899561)) (node (node (lf 123705863954585) (lf 3342685) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026805) (lf 136904298930391) (lf 8855504637150434525356)) (node (node (lf 31339370061863) (lf 3391869) (lf 31339370061863) (lf 31339370061863)) (lf 141300197744829) (lf 9298167940976408625308) (lf 25233924200))) (node (node (node (lf 117108525703317) (lf 3326223) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 136352327729216) (lf 7449468967) (lf 7449468967)) (lf 58829979623499) (lf 129757943210148)) (node (node (lf 6241624093) (lf 3211583) (lf 6241624093) (lf 6241624093)) (lf 846777897163456660) (lf 62128917192783) (lf 13355938164705535279146)) (node (node (lf 2886000675) (lf 3375461) (lf 2886000675) (lf 2886000675)) (lf 106115557187765) (lf 1558296054712582170) (lf 7449927759)) (node (node (lf 101716705222823) (lf 125354526933016) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545760) (lf 6376054815) (lf 208915598770268)))) (node (node (node (node (lf 630813) (lf 7382745150) (lf 630813) (lf 630813)) (node (lf 102816082665643) (lf 1474612) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 1585320401457250336)) (node (node (lf 10330428896601853558792) (lf 3178785) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 62126769446953) (lf 125358956118106) (lf 62126769446953) (lf 62126769446953)) (lf 6241755211) (lf 62129454243941)) (node (node (lf 6375596059) (lf 3490121) (lf 6375596059) (lf 6375596059)) (lf 106115288604825) (lf 1794243) (lf 68726792478765)) (node (node (lf 99517145063587) (lf 3162479) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 68725718605853) (lf 13577312605488510992464))) (node (node (node (lf 1543675923) (lf 3162371) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 1753174) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 9445746396616225063072)) (node (node (lf 50031738724379) (lf 3506473) (lf 50031738724379) (lf 50031738724379)) (node (lf 1080969475564880044) (lf 138553766936676) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 15906480325) (lf 8121098345)) (node (node (lf 35736342749209) (lf 3359063) (lf 35736342749209) (lf 35736342749209)) (lf 11584834534455803985946) (lf 52232641372183) (lf 130307900350637)) (node (node (lf 56628003266595) (lf 3539315) (lf 56628003266595) (lf 56628003266595)) (lf 35738356260921) (lf 139103053766813) (lf 141303419314385))) (node (node (node (lf 46732801122323) (lf 3227913) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 128655343566906) (lf 15906218149) (lf 15906218149)) (lf 5436399685) (lf 59930430971973)) (node (node (lf 981871590655615122) (lf 3506485) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538661720085) (lf 14966989007) (lf 1117020816129425576)) (node (node (lf 123708011454621) (lf 3342687) (lf 123708011454621) (lf 123708011454621)) (lf 33539064504349) (lf 123709622493337) (lf 1957999)) (node (node (lf 57727649128485) (lf 3506557) (lf 57727649128485) (lf 57727649128485)) (lf 106115691323553) (lf 6510338139) (lf 206716307046456))) (node (node (node (lf 954862087250813074) (lf 3227925) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (lf 12175328513094859710530) (lf 1892455)) (node (node (lf 12684861595) (lf 3408193) (lf 12684861595) (lf 12684861595)) (lf 66524816023605) (lf 7584096337) (lf 131407546245291)) (node (node (lf 87650737709102135901454371) (lf 3506533) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665325) (lf 14832853195) (lf 132507192090831)) (node (node (lf 101716705222821) (lf 136349643374616) (lf 101716705222821) (lf 101716705222821)) (lf 4765294659) (lf 123710025195679) (lf 1711436585126035516))))) (node (node (node (node (node (lf 548899) (lf 140754468831420) (lf 548899) (lf 548899)) (node (lf 8560118009301034123428) (lf 105564391079976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644392003) (lf 1008928926708973774)) (node (node (lf 1252017190694215698) (lf 3408153) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12819226791) (lf 136353669906516) (lf 12819226791) (lf 12819226791)) (lf 129206375243971) (lf 13208364209916567142438)) (node (node (lf 12684861589) (lf 3391811) (lf 12684861589) (lf 12684861589)) (lf 66524816023593) (lf 132506252353741) (lf 129758144315562)) (node (node (lf 1351717) (lf 3457383) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 14698504347) (lf 131407411994799))) (node (node (node (lf 1679533) (lf 141304224686273) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 119858847760436) (lf 102816082649251) (lf 102816082649251)) (lf 6778691653) (lf 141302345490593)) (node (node (lf 119307817394325) (lf 3178789) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751783085) (lf 138553095848026) (lf 106114751783085) (lf 106114751783085)) (lf 6241755205) (lf 7584161895)) (node (node (lf 10805829783) (lf 3293515) (lf 10805829783) (lf 10805829783)) (lf 1116998273120764072) (lf 186923151433748) (lf 68727060930605)) (node (node (lf 99517413531813) (lf 3408241) (lf 99517413531813) (lf 99517413531813)) (lf 4362592287) (lf 68725987057693) (lf 132507192107241))) (node (node (node (lf 10134659219) (lf 3260675) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 1917034) (lf 7315234853) (lf 7315234853)) (lf 6912925767) (lf 7181492323)) (node (node (lf 10404369013426501148690) (lf 3260715) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3959840803) (lf 131957099724906) (lf 3959840803) (lf 3959840803)) (lf 5436465223) (lf 136904835916005)) (node (node (lf 53330676293661) (lf 3359067) (lf 53330676293661) (lf 53330676293661)) (lf 105015911211163) (lf 1540282755446259734) (lf 132507057823917)) (node (node (lf 127005338443943) (lf 3449251) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568160) (lf 139103322218653) (lf 8892402629997261095088))) (node (node (node (lf 10182836931263069331474) (lf 3293453) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288719399) (lf 117660629778496) (lf 3288719399) (lf 3288719399)) (lf 1477237857751449668) (lf 13134568224772871192612)) (node (node (lf 4093878299) (lf 3391803) (lf 4093878299) (lf 4093878299)) (lf 11363464596172608667668) (lf 14966972615) (lf 61030211084331)) (node (node (lf 1008911880453079192) (lf 3490145) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 35738221977629) (lf 1117012018962530456) (lf 62129856897071)) (node (node (lf 89464347790445215167578120) (lf 1245208) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197728441) (lf 6510338079) (lf 140754200363224)))) (node (node (node (node (lf 13020446866) (lf 1153060608667254972) (lf 13020446866) (lf 13020446866)) (node (lf 8560118009301034107016) (lf 123156577386536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1614019) (lf 1843297)) (node (node (lf 86871620378770) (lf 3522841) (lf 86871620378770) (lf 86871620378770)) (node (lf 1450033) (lf 125358687682646) (lf 1450033) (lf 1450033)) (lf 129207314800843) (lf 128108608413863)) (node (node (lf 1302559) (lf 3211591) (lf 1302559) (lf 1302559)) (lf 11511308769138242289688) (lf 1761493) (lf 68727060930667)) (node (node (lf 29140078370853) (lf 3391851) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472861) (lf 53332555817037) (lf 1080995317645164718))) (node (node (node (lf 647215) (lf 141303956119745) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 128654940913716) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377182403) (lf 123709622460577)) (node (node (lf 6789122479188201341064) (lf 3211559) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607919) (lf 131956428636256) (lf 132504104607919) (lf 132504104607919)) (lf 13758980293) (lf 7047274537)) (node (node (lf 12819095707) (lf 3342673) (lf 12819095707) (lf 12819095707)) (lf 34638710399019) (lf 14564368581) (lf 110016824881924623630434348)) (node (node (lf 810742502202319010) (lf 3506545) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115691405487) (lf 105181121531399715726917660) (lf 132507192074449))) (node (node (node (lf 1237139) (lf 3449251) (lf 1237139) (lf 1237139)) (node (lf 11611234469) (lf 105565599039546) (lf 11611234469) (lf 11611234469)) (lf 118211393151171) (lf 7181459491)) (node (node (lf 120407060603027) (lf 3211569) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286643) (lf 138554572243056) (lf 33538930286643) (lf 33538930286643)) (lf 6375989323) (lf 136904835915945)) (node (node (lf 10625756967207516225564) (lf 3178845) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 103366643761306) (lf 999917878962077846) (lf 139104127590573)) (node (node (lf 126455515512999) (lf 3187075) (lf 126455515512999) (lf 126455515512999)) (lf 106115691421881) (lf 8265136760400524181660) (lf 811059))) (node (node (node (lf 99516339626131) (lf 3244303) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 126456722931776) (lf 4228243499) (lf 4228243499)) (lf 1663051) (lf 128108474179749)) (node (node (lf 6241394717) (lf 3178813) (lf 6241394717) (lf 6241394717)) (lf 103366442524820) (lf 1712209) (lf 61030076801067)) (node (node (lf 2885984291) (lf 3228003) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 52233044189211) (lf 61030076833839)) (node (node (lf 97318121824421) (lf 117657945423896) (lf 97318121824421) (lf 97318121824421)) (lf 106115288670369) (lf 6376087631) (lf 1153058409375531192)))) (node (node (node (node (lf 1245321) (lf 770110) (lf 1245321) (lf 1245321)) (node (lf 10994520702001000833058) (lf 131952670539816) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 53332555735073)) (node (node (lf 18143619768341) (lf 3277083) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416605737) (lf 136353804124246) (lf 35737416605737) (lf 35737416605737)) (lf 1679437) (lf 127558852591782)) (node (node (lf 6375612447) (lf 3408201) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 1794263) (lf 59930565189709)) (node (node (lf 10773132750418941878306) (lf 3195245) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 9298023808194401697964) (lf 68725718605909) (lf 62129856946257))) (node (node (node (lf 1695919) (lf 1157563659344150720) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 1523770) (lf 3288703019) (lf 3288703019)) (lf 125358554259650) (lf 9445746397716005191840)) (node (node (lf 7969822190145161576584) (lf 3408169) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607913) (lf 128658162139236) (lf 132504104607913) (lf 132504104607913)) (lf 14832771277) (lf 8121032805)) (node (node (lf 14966841503) (lf 3473749) (lf 14966841503) (lf 14966841503)) (lf 34638576050203) (lf 121510330671253) (lf 132507057873069)) (node (node (lf 1368103) (lf 3424627) (lf 1368103) (lf 1368103)) (lf 105565935485086) (lf 123709890977949) (lf 132507057856689))) (node (node (node (lf 46730922074131) (lf 3383707) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 123157785346106) (lf 12685025453) (lf 12685025453)) (lf 117661570228418) (lf 57731139264549)) (node (node (lf 120409073901723) (lf 3391797) (lf 120409073901723) (lf 120409073901723)) (lf 33538930286629) (lf 7449862223) (lf 136905372803241)) (node (node (lf 123708011454623) (lf 3211615) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026797) (lf 123709622509721) (lf 9298240007368015970476)) (node (node (lf 57727649128487) (lf 3416479) (lf 57727649128487) (lf 57727649128487)) (lf 106115691389105) (lf 1826911) (lf 206716307046456))) (node (node (node (lf 117110136316053) (lf 3490067) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 138551351017536) (lf 7449600047) (lf 7449600047)) (lf 58829979639883) (lf 127558718357668)) (node (node (lf 85837127663781805736280084) (lf 3277119) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1515577) (lf 6510223437) (lf 13355929156955920744490)) (node (node (lf 3422871587) (lf 3391845) (lf 3422871587) (lf 3422871587)) (lf 106115557187757) (lf 1558297154224209946) (lf 7449927727)) (node (node (lf 97318121824393) (lf 126454038577176) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933595480224) (lf 105784551419033653416149022) (lf 208915598770236)))) (node (node (node (node (lf 630829) (lf 141304224751857) (lf 630829) (lf 630829)) (node (lf 129204361732267) (lf 102266661453876) (lf 129204361732267) (lf 129204361732267)) (lf 55530505150531) (lf 1585320401323032608)) (node (node (lf 10330428900450345598984) (lf 3211553) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11215908654132681343016) (lf 126458467762266) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 7315497035) (lf 66527500755045)) (node (node (lf 4228112407) (lf 3539273) (lf 4228112407) (lf 4228112407)) (lf 136902151184553) (lf 1794195) (lf 68727060930661)) (node (node (lf 125905424130211) (lf 3285391) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808193998979228) (lf 53332555767885) (lf 13577312605488510992432))) (node (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 1785946) (lf 3288703013) (lf 3288703013)) (lf 5839052867) (lf 6913040483)) (node (node (lf 50031738740763) (lf 3522857) (lf 50031738740763) (lf 50031738740763)) (node (lf 1080969475564863656) (lf 128658296356966) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 15906611405) (lf 66528037642281)) (node (node (lf 53328528793625) (lf 3408215) (lf 53328528793625) (lf 53328528793625)) (lf 11584825526706189451290) (lf 188022797295686) (lf 139104127639757)) (node (node (lf 1324083581899038754) (lf 3252619) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 35738356260897) (lf 123709890928845) (lf 141303419314353))) (node (node (node (lf 29139004497941) (lf 3178765) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 131953878499386) (lf 15906349229) (lf 15906349229)) (lf 7047012421) (lf 59930162274341)) (node (node (lf 981886983818403986) (lf 3522869) (lf 981886983818403986) (lf 981886983818403986)) (lf 11363464596172608782372) (lf 16040730831) (lf 1117024664621465768)) (node (node (lf 123708011454617) (lf 3375457) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860085) (lf 136903762026649) (lf 62129856929895)) (node (node (lf 57728185999397) (lf 3539325) (lf 57728185999397) (lf 57728185999397)) (lf 141300197744817) (lf 53332690001999) (lf 141303956185305))) (node (node (node (lf 954862087519248530) (lf 3277077) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040468655) (lf 125358553464916) (lf 16040468655) (lf 16040468655)) (lf 12175328519692063703115) (lf 61029808365639)) (node (node (lf 14832345243) (lf 3440961) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 12396716473473078771788) (lf 130307900137643)) (node (node (lf 11208532131) (lf 3539301) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 14832853147) (lf 132507192090799)) (node (node (lf 128104984289445) (lf 138548666662936) (lf 128104984289445) (lf 128104984289445)) (lf 5033730115) (lf 123710025162959) (lf 141304224653533))))) (node (node (node (node (node (lf 141841429446674) (lf 140754468700348) (lf 141841429446674) (lf 141841429446674)) (node (lf 8560081976655523119240) (lf 116559507521576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11880144576919061954627) (lf 1008928926708973726)) (node (node (lf 1252047977422446610) (lf 3424537) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 16040452263) (lf 138552693194836) (lf 16040452263) (lf 16040452263)) (lf 129207314784459) (lf 13208364209366475784230)) (node (node (lf 14832345237) (lf 3457347) (lf 14832345237) (lf 14832345237)) (lf 66524816023577) (lf 123159329751244) (lf 130857655943338)) (node (node (lf 29139809902627) (lf 3506535) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 999920078253801626) (lf 1080995317913796814))) (node (node (node (lf 13691617436) (lf 141304224555201) (lf 13691617436) (lf 13691617436)) (node (lf 129204361715875) (lf 123157382692916) (lf 129204361715875) (lf 129204361715875)) (lf 55531042086981) (lf 123709890961617)) (node (node (lf 119307280490633) (lf 3195173) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030849709) (lf 125359358771296) (lf 132503030849709) (lf 132503030849709)) (lf 7315497029) (lf 62129454243881)) (node (node (lf 12819112095) (lf 3342667) (lf 12819112095) (lf 12819112095)) (lf 1116994424494424216) (lf 186922681532436) (lf 68726792429645)) (node (node (lf 125905692598437) (lf 3441009) (lf 125905692598437) (lf 125905692598437)) (lf 4228341807) (lf 68725718556749) (lf 141303419363565))) (node (node (node (lf 10403094675) (lf 3326211) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 1966192) (lf 7315365933) (lf 7315365933)) (lf 56630687883331) (lf 6913024067)) (node (node (lf 102815008792731) (lf 3309867) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840787) (lf 136355146301546) (lf 3959840787) (lf 3959840787)) (lf 6376005711) (lf 128108608659625)) (node (node (lf 53330676293657) (lf 3391835) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637226) (lf 14564384967) (lf 139104396091597)) (node (node (lf 127005338427555) (lf 3473785) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238779502624) (lf 139103053717709) (lf 9445818464107209818288))) (node (node (node (lf 10182981046451145187346) (lf 3326221) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4228259887) (lf 119859653066816) (lf 4228259887) (lf 4228259887)) (lf 1477237857080344584) (lf 13134568226422339960868)) (node (node (lf 6241361947) (lf 3440955) (lf 6241361947) (lf 6241361947)) (lf 103916265447589) (lf 16040714439) (lf 59930565173323)) (node (node (lf 1008911880453062808) (lf 3514795) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 68723839311925) (lf 1117015867454570648) (lf 7584211023)) (node (node (lf 89464347826474012186542088) (lf 102264782405656) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557105825) (lf 52232909938767) (lf 140754200363192)))) (node (node (node (node (lf 1122313) (lf 7449862207) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 125355600674856) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 53332690051153)) (node (node (lf 117657945956498) (lf 3162395) (lf 117657945956498) (lf 117657945956498)) (node (lf 35737416622121) (lf 126458199326806) (lf 35737416622121) (lf 35737416622121)) (lf 129207314768067) (lf 130857454854342)) (node (node (lf 2214846491) (lf 3227975) (lf 2214846491) (lf 2214846491)) (lf 106115288703145) (lf 1794261) (lf 62129722712141)) (node (node (lf 55528357437477) (lf 3441003) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 68725987057755) (lf 1076488969238724782))) (node (node (node (lf 148439304618014) (lf 141303419248833) (lf 148439304618014) (lf 148439304618014)) (node (lf 1053937981860438178) (lf 131953475846196) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 141302345441441)) (node (node (lf 7969714099905612644488) (lf 3227943) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751766697) (lf 136354475212896) (lf 106114751766697) (lf 106114751766697)) (lf 14832738507) (lf 66528037642341)) (node (node (lf 14966579355) (lf 3375445) (lf 14966579355) (lf 14966579355)) (lf 34638710399003) (lf 14832803989) (lf 132507057873125)) (node (node (lf 1026915284316102818) (lf 3539313) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115691405471) (lf 123709890978005) (lf 132507192074417))) (node (node (node (lf 1269907) (lf 3482023) (lf 1269907) (lf 1269907)) (node (lf 12684992683) (lf 116560715481146) (lf 12684992683) (lf 12684992683)) (lf 127007486173379) (lf 106993846205060452603936802)) (node (node (lf 120409073885339) (lf 3309873) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834789) (lf 138555109113976) (lf 33538661834789) (lf 33538661834789)) (lf 7449731147) (lf 136905372803301)) (node (node (lf 123705863954589) (lf 3195229) (lf 123705863954589) (lf 123705863954589)) (lf 104466155389082) (lf 123709622509781) (lf 9298240007368016167116)) (node (node (lf 126455515504802) (lf 3219847) (lf 126455515504802) (lf 126455515504802)) (lf 106115691421873) (lf 9298167940976811344028) (lf 24831082546))) (node (node (node (lf 117110136283283) (lf 3260687) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 128655746220096) (lf 7449468971) (lf 7449468971)) (lf 50032947060803) (lf 130307497435301)) (node (node (lf 4093878293) (lf 3277117) (lf 4093878293) (lf 4093878293)) (lf 101167217803412) (lf 6510223439) (lf 13355938164705535475786)) (node (node (lf 3422855203) (lf 3260771) (lf 3422855203) (lf 3422855203)) (lf 68723570810909) (lf 1558297154291458122) (lf 7449960527)) (node (node (lf 101716168335525) (lf 119856968712216) (lf 101716168335525) (lf 101716168335525)) (lf 7121298999747529801888) (lf 6376087583) (lf 2072701)))) (node (node (node (node (lf 1376393) (lf 7382745150) (lf 1376393) (lf 1376393)) (node (lf 10994736874783114616866) (lf 136350717116456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5704818755) (lf 1585320401457348688)) (node (node (lf 18143619751945) (lf 3440925) (lf 18143619751945) (lf 18143619751945)) (node (lf 62125695672361) (lf 138552827412566) (lf 62125695672361) (lf 62125695672361)) (lf 5436448843) (lf 130857387475110)) (node (node (lf 2080595991) (lf 3424585) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 1761475) (lf 59930565189677)) (node (node (lf 10773348923201055662114) (lf 3309933) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 9298023808194401697948) (lf 51133398294557) (lf 62129856946225))) (node (node (node (lf 13825851550) (lf 1157563658807279808) (lf 13825851550) (lf 13825851550)) (node (lf 3020251173) (lf 1572928) (lf 3020251173) (lf 3020251173)) (lf 1026937276964839618) (lf 9445746397716005126304)) (node (node (lf 7969822190145161560200) (lf 3424553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 864788446912544936) (lf 131956697071716) (lf 864788446912544936) (lf 864788446912544936)) (lf 15906513101) (lf 66527500738601)) (node (node (lf 8191210140627843104918) (lf 3490133) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455804051498) (lf 990910679573102740) (lf 139104127639781)) (node (node (lf 56627600613411) (lf 3473779) (lf 56627600613411) (lf 56627600613411)) (lf 105015844126878) (lf 139103053766869) (lf 141303419347153))) (node (node (node (lf 29139004465171) (lf 3178761) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906250925) (lf 125356808634426) (lf 15906250925) (lf 15906250925)) (lf 126457663250626) (lf 59930162520101)) (node (node (lf 120409073868947) (lf 3424565) (lf 120409073868947) (lf 120409073868947)) (lf 33538930286613) (lf 14027448523) (lf 1117024664621465828)) (node (node (lf 106113677893785) (lf 3277151) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311931) (lf 136903762043033) (lf 9298226494919463764140)) (node (node (lf 31339370061861) (lf 3441021) (lf 31339370061861) (lf 31339370061861)) (lf 106115691389089) (lf 53332690034775) (lf 25233924152))) (node (node (node (lf 117110136348821) (lf 3178773) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 117661971955796) (lf 11879702699) (lf 11879702699)) (lf 58829979607107) (lf 129757741613220)) (node (node (lf 10805813403) (lf 3350935) (lf 10805813403) (lf 10805813403)) (lf 35737953542185) (lf 7583965261) (lf 13355938164155175485482)) (node (node (lf 3422904355) (lf 3424613) (lf 3422904355) (lf 3422904355)) (lf 106115557187741) (lf 122610379350219) (lf 110620845065368920025317422)) (node (node (lf 128104984289447) (lf 128653061865496) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933327044768) (lf 123710025195735) (lf 208915598639164)))) (node (node (node (node (lf 147339658756124) (lf 141304224751841) (lf 147339658756124) (lf 147339658756124)) (node (lf 102815948431523) (lf 105565196386356) (lf 102815948431523) (lf 102815948431523)) (lf 55531042021443) (lf 123710025179345)) (node (node (lf 10330428900450345582600) (lf 3244321) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11216124826914795126824) (lf 128657491050586) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 5436448837) (lf 7047274597)) (node (node (lf 6375596055) (lf 3162443) (lf 6375596055) (lf 6375596055)) (lf 136902151184537) (lf 981902380739608722) (lf 62129722662989)) (node (node (lf 99517413499043) (lf 3309935) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 68725987057749) (lf 13577312605488510795824))) (node (node (node (lf 3422724115) (lf 3195139) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 1835104) (lf 4094042157) (lf 4094042157)) (lf 6912794691) (lf 7181475939)) (node (node (lf 50031738707987) (lf 3162411) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959857203) (lf 131956831289446) (lf 3959857203) (lf 3959857203)) (lf 8707854109071898132676) (lf 7584161833)) (node (node (lf 53330676293663) (lf 3424599) (lf 53330676293663) (lf 53330676293663)) (lf 11584834533905444192282) (lf 188022797295638) (lf 139104127639725)) (node (node (lf 1324114368627269666) (lf 3375481) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 35738356228129) (lf 139103322218709) (lf 132506789224625))) (node (node (node (lf 46731190542357) (lf 3195149) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 136351925076026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7047094343) (lf 13134568226422340206660)) (node (node (lf 1286173) (lf 3178809) (lf 1286173) (lf 1286173)) (lf 11363464596172608782356) (lf 13893198023) (lf 1925227)) (node (node (lf 864779649745649816) (lf 3408225) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723570860077) (lf 136904298930329) (lf 7584211051)) (node (node (lf 57727112224777) (lf 3383707) (lf 57727112224777) (lf 57727112224777)) (lf 141300197744801) (lf 6510338135) (lf 141303956185273))) (node (node (node (lf 1237015) (lf 3162391) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 126458065109076) (lf 11745452199) (lf 11745452199)) (lf 120410416455883) (lf 13208364209916567371846)) (node (node (lf 10805813397) (lf 3473729) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 123709085573325) (lf 130857723322570)) (node (node (lf 11476967587) (lf 3359079) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 121510733373595) (lf 132507192058063)) (node (node (lf 128105521160357) (lf 98967321215016) (lf 128105521160357) (lf 128105521160357)) (lf 6644342851) (lf 123710025162911) (lf 141304224653501))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc424e8478998b017416f4cc380c2149a42ac97f10aa26fc3e94cc18ed61a0265fc2fb057e0d4c16e4cbd90ba007a65dc5d50c6d32e60c88b4c996f0e7c4094cb586ce0bec659cc9d0fed2bd657a89c2996301842924caf8d6a32b6212865e99570c043eb4ca984de0852653c6b100c220f65c8865e907720f441d4ca5873e0d441fa4ca3888a14f2650caf51265327e4e48b950a4932764eb884d909a270c3eb4c9b8fe6212e42589d299330d9c3fb4c9780c20b7a64ac4251927197c57a89769923109432f8c8f92f2148a646c02f0eee21c44ac899e99172e0c330491f8742205a21bc9cd123d0e5e20584ad086d0e561cb802107292efe4128c8917361d1c5df4c89900e20142e48c12982b141460a4b9b871a2e6a643c4b7096619c2642c781038e1a4263fcc7f1907170c3a5880298ff2f2c63f4c8182b6171431a4c7f900620142e28b9a98fb2cac2484c5188a6314263dc4bd004e17143ab4c79897210c263bc68f18eb1a543c081c898e72a9c2a98a8c98c7318c35f86b1141d31c63c087c898c7318c55b4c6d98d21d2c3a68c6c98df31a43a4874718db2c5c0138c6b871a201a634c803100a0e2c58b4c6785fa3196008809e98c71ae450a4c618d3e1ae45084c5f824a04c41fa4b178b762c5a4d8c85513621f3a62ec38905d9235615683b6916b22d446a4b398f022ce262dc75b10212f9608184bd17c9316615a83f098af2ca43e9484b909631564e087d298a72f8c3e9491993562462628c77f0d1d313e3848670989b1b2c3e24937970e2702428c9370faa21444e44c4b84b2009a624c3190fd1311e18c87e69277215449d853c988b0e845ee48b593aa22d2621c9c5127d310658f853c987f277c49d4c3d89f624cc5fc861698770a6c0f54c3996a225ca61bc02f075621bc4ce88f4986b06a43688672986713fc25f4c318c8a1a8c617c4450cfd30b60d486d10e5e19ca43fc87f139a226a5f7c4c717dd2e9e1878ba698570dcc175495b861e0ad41f7487392b62126017884910e530a61ae8338984f13ec30d4c258bbe3002611c97f13be244a5fdcbfb0a5524c649889d512bd308606b834e983f1d0c0134c1d8712201a45ec8531179306e3b98810916f271445b4c1997222d3260bc5e3103130563a187ca98271d1c5f24c1195e6235a607caf3126530363b0863d0cfd302e31e8682981318f43b0869b0d01301e3ba8812980b139c3e44c038bb630063b0881097ff2fac4424bfd850a00da5fdc9330c3a2fe6426896097ef1b243f24bf597d623ea5f9c5e317e3186c5f7c4c910212fb618987e897d7275446a4be98d521f625f3c91512eb27544ba4be58e92009a445c96711151a1e3b5868697c721344e1488f939a223a5f0c81509aa204a5efc02f018621ac448c9cf11212f762ef881497b70e7c40a4bd98ece20425ebc2b507ed2f561bf834897a717a440a4bd18ed2204a5e7c42f004d22e61ab87f6909f213c45c4bcd8f9e234c4ef89b097971d340134bc98d9a2f1e18e87e6978b1dcc5e1c5e310212f062ea8810977f171c4014bbd8fee2eee4e08bb993aa274a5dbc84b13a61fda5dac553176720b43f24bb18aa21faa5d7c3130fcd2eb63c987f29757176c40a4ba98baa20525d3c2b507f12e961a9833691bb214c46e4ba38aa62d525cfcb9f12612e8646a8b9f90962e764e087d697370e2c0134b998fb227044ea88d505c12e5e2938b9590a224da5c9c8210fd12e46293897992f226ac49a4b8f8a4e2e361708b8b926e259c46d4b89922a2e1e4ea8930970b0c5c3f54b83964623625c0c6450ed619fa5bfc76110252df63ed8b7b8cfe2de65a889be96ef2ca43ec4b75938627144d34b738b1e1fda5b8c4430cfd2dbe48c89ab138d2db62ac87e496d726fc3eb48af937a22ba5b4c33711c721544714b678a7a134c4084b658d8a1f9248dc85112352d8e39b880496c31d6c40d4b5f8eb6204a5aec31316b720ac3f3490f937a243a5acc6450f9d179e2f384490a792d5e3ec8b27964e23525aac8290fc9231644a899d11892d4e15f835d05b92d464ef897e969f12e40134b4d884a198a5a5c63d0cc12d261788b47870e0e140134b2b895e2caa5a2c6750ce612ec3a28026968719d433984bb08612d062738b30967f08ac3834b3d8c7e1c2c3784b3b83861b3434a4b398efe00da59bc7790e0d2cd631f87130ddd2cce4e8898b93be262a598c289006d2cbe2588251004d2cb63ae8aa8965712c44014b2992ea2c9e4ea89c0930b26ac4c24af995f2001a592c1850ced2c8e4278978963f2c7c49d4b21907e001a58fc855125d2c7633b86710da606b258dc51d1633146c0064b178b72009a58ac38316012c4e380870704ba12c40134b1190d62c3e00f8b0d9082217a585c75d0d0120ee41d80069613018c583c007003e20ec4e6885c960b1abc3304b0392fe19fa580c73f0e7a009a57fc37306912bf638e8afb86ce1fd257cc02f107e273c4354af790d600ba57ac7f315e721344eb4af19362277c4df4aef88161bfa576c51715d714640064ae98d461f52573c6af0fa92b960cd82ee95c71a8c3e94adf835219d256acadf15a92b8617d8a3695bf2b5c0d48add946e2b6e1828a0095b329fc3518a8295af0bd41758ad5946e0bec50d4ad395a62ae4560869b15952b4e5698ab30d462ada569c69d0d5e2afa568c0f9004d) (q (ReplayFast.packedGroup 6 0x211e431801e800f211c0034845908a001a421c843000d303634d8c0c9ceb18fc6e14d238d72348a6ddc63d1b75324634f8c909a3f0c0468f4c6f904a31ba618c75d18611a1e3228686978f1b4c5e34d378d4234da640c827190138361268e0c9c2720847094e73862630aa6ffc30f1bfd36f62568dbc9ce31b4c3f54e6f84960aea736c14705f20f12735c025073939a65408e678ebe204a732c4530d2d2d6631b863102ba15924d9c9d513662d62731c731100939861bc8e5f97ca0fe272ec15707f1396e27484db0f9139663e184dd0f95395e35a8c529cab12343c186fe932326ac4c849d393a61f5a729c1b508761a5271cca7b19d229da46bc9c511ad26360d3867290d727544c6485f9c7a1dbc017886b139e217c71c871b0e32007a728c7390dfe12b433849d393a62702727c12f0691393628286368133014c04c4be5900a2f944034e4b8e661cd40134e4996022012723c223068d391607887f690d321a40174e4389021bfa720c251045d34e62228d389c7f12b433b442988d211ac1fd84289c7b169471dc36f0fed38e63fa87f306de0db42d1801e9c6f179440a4e3580ba0dbc16f4e3381e20b7a718c17f068d219600f895910c938be2f4853c9c5b314c4d34e2b8e1a1fd2714c58f14f1389e31687ca9c4b1f0c25b87c8935326a44d589629c4704a41fb4e218fee2ee449e4e1f8206009a70ec5570fd1386e2d187f29c33056c1fa4e178c7a29f241fc83f000d385614e8b0d803e2c344664e1386f2201249fc9c5127e14fa708c70b1501383e02380f900f938360bf81b09c1706041a34e098b1e1fca703c185036a08124e9c9d513a61fd2702c24d068d380e2ed8d5c9c0308ac1a34dff835230aa6fec12301ee05826fdc15501aa04da6fcc6d50fcd37de36987e69beb1c743fa4df38e3a37c26a3c79b12ff351c4bf4df18f3a1fd45dc89a4983f1aa453f4b13869e0d1c07d8b128ea31d1460f474f8e9e00943a84def853a00bc43488ca9bdb1acc6864deb902637a61d08a369bcf008c010875287672cac01343b1876600c41d845438d5211143e98d110a85367e4eb89610b4a367c3fb4de58be620526f1c45509b2139c3e24de18b92171c0134ddf8b8617140134ddd898a14f26edc023004a0e4a6ecc4fb0eba1a94386879a9baf0bbc175810500f1375652d835714dd374e25b8506992318f46484dd18daa34026e7c9b30f9d37360ce86729b972f9c2334dc99a16293a6e3c2550725371615f8a349b8710946e0c7cf0cbe2c8c4db44138b0e104c2494dbf8c7a18fc55e4869939a21a26dec40b092536ee33f8c390cbd346e3e78d1b0a79266e4e6899a9b7300bc042886f133a220a6dbc2bf05b936d629189790cc52e2634d842508ca2e242914db38ed633a26d8c7130fe536be14d87a29b5b1a6c32f4da98e3a36a26d5cc0f0a4524ce4e289329b531094650cca10a45369e3cd8d87134914ee29d846892ef27144bb4887938a221a6d2c82b17ed368e4158bec9a6718f43508d32981b1c746068d4b0fe5245e4e289169b4332743f94d9f81d61862652cca510253676212852a9b370c6c1f74d8793aa361a6ccccb707dd365e0a3861c9b2b11146c9c53d0cfe25064c2894093871c743f989d7138a270c6c8c6af0fa5363e0e186909b1b2eec3ea4d8b8eb61bfa6c4c6c50d21361e4e987f29b0b176c6954d83935626a26c0c5db19e135fe2f48cf09afb11146bdc4fb08c935e635d8d778fa635d649b85229ae7176c4084d7183521b1c33a4d6f8e1635aa6b6c0090016147a6b5c63f0cc135a6363867090db21b40174d67888a15025bdcb7b0fa5359635d884b1ab1358e36186709ab71aec6ad8d249ac31d6c3e34d5f873e0fba6aec76b1021356e5fc87da92cb259c4b24d598e1a1fca599cb330de1355e5dd87fa9aab1c243394d5386ba1fda6a8cc3f12b9353e3f9875b0e121f1a6a6cae70e3a2bd26a5cb5113a135264ee88dd05b9351e4ef89a29a8b01d405b4d4395ea1f526a0c14706ce34fe30c87f71a7b2ee44af4d3b8eba34e6322867e877b0ef430c4d3783222d2a69acc5b0f8d34ce0c886629a63155c6244d2f97b60d22696cc5b0dfd34ae35d8d2517f21f4a694c1470c31349e03082e09a4b13ec30b4983938a260a691c19105ba2e0c5a64d2180c22e7e5cf85249a3f018464f87d89a3b0e8440a4d1b927a27544d94d19888a2c7e212853d163e148a68bc307028e1f5c30c8bf997f2270a68ac3510fed310662085249a270a6c0f44d11987e26fa687c6c10fb1343614d879c9a1710942914d098eb61f12683c5890c6d341628e80d89a071ad462b8b4c9a030c5c3f34cff8bbe185a67ecc570cc1217600f8479086e217267dc6af19f31f6c594866095e31f3c57887d899ef16cc4034cf58ebe33ce1d0881299e31d7c4084cef87422eaa480cba105c9214e429890099db1d7c6744ceb8eb633a62ef88108ff3167c2928c0f0ff1339e32f8ccf15e72bcc4bb4ce589f61e6a671c4fb0f45338634e87d299bf1a643e94cdd8846197a66dc59f0fe53366411880c99af051c1d083c499ab18fc38a84270cbd334e364881d0fcd334602882ee999f1c4c3fa4ccd90221d6c3474ccb8c7e1c2c357865e907f273c41f4b2189f61d7c3cd48419082107c5904cc9828a2c46588802e9607111427d879b1346277c5814cc78dee) (ReplayFast.packedGroup 6 0x300455444cb8d9e132c651893d170e205440883a10ec22414541895d80c2162c2924905987e257440a881107520e9c3b08eaf1505132e36286cf14fe2afc2c58d2512c2257c4998c43120e14942b8856f00c2016c05e84ca90eb21fc43a8a4b120a286a783c6c5088a28aa782c75f1e0719146ca4905920a28fa780cd1d14d13bfe14d82f707853bf618f87ec920b3a8451d890514793b6e061806710f6224a482ca01188a3b6c48286c50fca1f9c2ae8ee10e8219c42178533101a2e6c1914ee789ce1152770c6df1cf92416482864514da33c45df8abe920b0afc2908d1b128626c4464843b127a257c46989050a7e20544088ee10eb6061477d8efd1dce3bfc3b08ac51db229c277fca6d1db22af277eccf10ed63b9c55f4efb8d8a1a3a773c7411dbb1b3c33948758a4221fc3288ea11dba2a945588a33159e2a5c50c82bf05fe1f5c4e08beb120e21d44a14edd9dba289c5128a231dce3b645168bbf1b0228ba77ccd730ebe1dac51786c314553bde1488b109dbb28ec5008ea11df23bdc4838beb0ca2292451e881507420e9c1d488110a4221d45348ed91556192c32686eb0ede15d443680bf108521d617f881507420e9c1d488110fae26fc4e48c3f12ca14f429f84030cfa134c770886d030e3b7443a4ef9857e3be450b894313823a943eb4ef9857e250c77bc9c11deb3bac524487f90fe290276fc2910f413b7642186eb1dbd21fe1958edd10fd3bce3308af70e2a2c3a778c35b1ddf0ea4776c3a716213bae17f87d69dbb3a8451d8edd14793ba636487e69dbb28fc76e8a1a9dcf311450f4ee5817e2c1a76eca011dba2f72042c83f110202126e4c55d1b913b760c882bf0a423b744d888c91a36257446988d1120a2654770853e9dc721ec4304ee1823a0e9c40884d310c621a443e88a11dc615c430c80bb1dc13b8e15f85910b1a32f41ac82e31b6e00ec17e80669dbb3b745254ee1865e052417e8db69dbf01042ba4edd8c7e3b6e1958e81148a3b6676385c90b8e3b5e5808b9b10093b561cf8eca9da7282c551819105fe1f5c75d89c09da3116c2914ecf857e250a765cea11029372618f87e890ff3a8443f8a55149e295c5298a510b163b2c5c38dc89d9b3ab40604ecb949e2954529858b127a257c29e853f0c2e186440a8811098a044413a8863112a3b242b8894912663722764c11100820384060487f943621fc51c4ec79006201c1c68b0090ff21fc5204ec5874e0e8475744cb8a7a14fc26588151d870e9c6dc487f947a28047508a3b10fe28fa759c709100521fe2c58ebd127a257c29f86170c32044475982f705fa21fc2b889491d8324cc685487f822202ec05f814910fe0212759c1911d8219043218d0b125e24e448188dd0ae215bc6db80bb017e125c7594ec183220afc45188c90f9e25245ca88dd0ae215bc29289951b6e02ec24b806106b23afe0a4884711413af62c58b871a15248e0a4847b1246228275dc2bf170e2fac4a182e11b6e1904321806300b60d6441d8cbd1d73167475bc4270a453aae3208eaa9d6b27c475789ee9d670d645834eb191360522757c58b0c2e18645f788631142052407080e90ae2149449989489d5b224457b4eab8c862be2754c61917e616745884ea79d4e0c1417d89fe9d4f281417f8a1e9d4b280417f8a1a932b0d4c4ca4ea19d422a64751c5e915153a862ed85df15113a7e10e87029d3b08ac5894e9b955e2b2c4fd86190c2e050c09e8e9989f213cc5884e979776333a74ac077070e0bb2749ca0106122792748ca450e262902747c309002207aa746c751004e3a2e21786769d130a0c14381829d0f071c34b4e858456392c3804e839c961bfa660c64519813a0651a8e7f9bd2205273eca471cf733c45224e798eba1bba73bcdbf0e26197a737c63f0cbd277e4ef8ac50e262ada303c0310c11181630380330c0939863d587b10dfd373e0998090965b2cb45554c7f94020c0c4f249df8e1a1c7455a49d5948226d450d496792ce1fcc3fa835d144e163c51249cf8572095c4e6c24b0e0126ae00489aa938b0d7438e89b5137b30443fa49bb8dfe25bc3ac49b98cee25ae0bf896a936f1af43ea49b583222d4a4d5c06f133b0bbc1768259035d259e4b387f2932b0afc17b897183220b724b7c6ff04a21c1a4b6c14706060f2a4b5c24d0359259e52a858f14a525660c78b4a929f2094730494b904e31fa47bc2771cdd007e47b801e800f23dc003402f92b200ba492c9591249225e4ce889690c726744314847933a211a422c99d1089248e4ce892290eb26f443a4843937a210a470c9bd11c122a64de88a890f726f443d485b937a216a327c9cf0c9d0b264e782c8928f273c4ca4945939e253a490c9cf124123064e788c0914f273c4534879939e21e2478c9cd11e122fe4e688be91472714451417b938a05ea4a1c9d51b9d21be4ea886e920f27544a348e593aa2392481c9df128923ae48188ea911b240c44640f592ce03d2021c967008524164b3894a91a3259c4a144079356101a124c9ab04911f3e4dd87ce919326e43e748a3936a1f3a44cc9b70f9d193e4b5864e912f25bc327487592da193a438c9710c9d101e483840690df241420342c991a20b22124c8c9049105ee451817a81eb226407a4867912e03d2021c875008500be438802e90c721bc017401f90ce007a430c861003d))) (q (q (ReplayFast.packedGroup 6 0x3eee28a8a909f7331a46378fa3160239f27dbca011f4a3eec73f85df101e3edc7e28fc311fa3ee440383511b6e236c5ca851514ca0f143088d0a9f7316ec7e3835318263ee27dbc32b0eb60afc402880306a2376c2dd8db70726234c5f58255049e23ec7e68fb71f963ed27e6c75b1f7229c43af870114dd3ee61e1829b1f713f2e3e187c70d92141c26b87031b7e26c27e4c4250ccd3f1e6098b011f4d3f164bb88d71b6e0d441a98f9d100d3eee0c88fbb1f5a31a27ddc1911cfe177c2f28fbb1f873ed439b87411f831454549875f15213eee0c881850656201440185bb07263eec7dfca6b1f6219ca7dec76114d93eee402825506a2203c2ef81910eb63eec5f588fb07863ed414d8fb71f713eee402825506a206340c381910eb60afc2b48f9105be016c7da8fb71f720a6c3af8769078623ec4728339066e231606188c5042d3ee628a8a929f6f1b3c3e14fb58a2a2a327d9ca6f19e229c27d7c80510060d442c48fae9f6329ac7ab86cf0ec229c27d7c06105be236c5ca8cb09f5b3e8c6368c6f16023eae55b875f15693e9e537875f14e13e9640885df1f4a204c1cf8deb1f3e0afc6348fa711a631a47d18b010a2a26c47d4c63f15213e9e15f8db705c20d4403088071eb60fc412b8b169f4b28040c88f9f1bd53e8e2dd8c6a9c3b0c7c70e41db8f36076c3cf4fa18ca231bc6314f9f98da29027cec7090b762c5c5808c130e9a29bc5388a6b0c7e064435986609f37192c4514f9980c239b45fa82de9f2f08843804f9398de28543af8f929f2b0d6415f8193046e283c19b8c6d074228127c9ced714253e4615f835b1f1f018c16f4f8d82520fd27c5c2df01c60ce27c4c01103d13e1e378849d0ded3cb633a867102fa3cb27c2c8911182085c19e803d01853e0e4608af69f031cbc7bd4f7f8e7619da7bec01108d53dee36186729ef31c7c27c879a8e2b18fc38a86f09de718fc3b88ef296af064435b8b571b6d3dde0c886669eeb132c7b9c50f14713dc61378bde9edf34745314edb807a3b6a76bcec70b7216ec76b44cb8996286a7b6c8dd1396343a784c5ef0bda3cf4326883f1e122bda776c7d713822e1c48385230ae215bc40a8811017a12642678eec9e8b164c75b4f0b8ef21a3a265c4cb147d3c261d38ed38ee2204a75acaa90ec22ab2265c2bf1e8a132c5008eb505fe3c2c2ed85e50bc629e45528ed315361f5c4e089c9170e2fac4b28f0915ee21b4434889b12863cac7b58cb10a4614941ff806300b62c3c421849f02e2187465f81489ed716842ce8b0e9e570bfc792c2bf1e4913d627a861c9e17280417f8a390fae27244b288111ed63b4c54d8aa50eb63c2c54f8cf10ed62a847958a9c9da71f447694f6b902a0e841d383a91eca3aba79fc58d161d3ad65258f3f1d693da62ab87e50fd21b14367831f153a2a847b3c7611bd53c261d388130eb61dc47858a9e9d6b28f4408875b102a0e841d383a9057e3ad4542858b1eca3abc4b0895f1266228c48385230ade10943758ab91e162b1a75ac8110eb620541d083a707520afc1958a390b163c247b28f5d0aae27cc75a8f0b12c2257c4fb88a3120e1bac2b74f658b160afc17e8061196224bc49c890311ba15c419782de9e13064478485571ec63ad4760cec112c13d8e17e8b8c9e131fa417a8b8d1e1227925c6c061171a32c27b0c59d1e613d7e35c8b4c9ebb3be43f44f5b863e27927accd2513f13d5e53586c514d93d562c58d0a9ea734945414f2b8d8631447948f2a9ea301844f04f4f84ca21a27a6cd1d14d53d2e40288070b922c027a4c72d003e26627a3c3a910293d1628684ca9e8715443f24f4188b6185a79fc5db14793ce679c89c09e7b192c4a14f3b8292187279cc2bf13653cde0dc81b715f13cd65f18d0e9e671634798c4f50c2d3cbe33a86711e5b096c0d64f2b8e821f02794cc870a0d3bfe50b8eff15953c9e14d83c29e4b0d64791c18d05b93c860f581e902d606fa78fcaa515622b346018ac29e3b0a6c4b64f1b947a3c5e2ed8a3e90ff1cdc43f8f0f9bc2200a77cc9e5063e28da762c4fb158921fe3a6880504b2093c33b87010e0a10b42718c7c90eb10dc65e44cb90fe21d452584cb1d423be453b8a9514122a245118a8b0b160bfc3eb89c113922e1c48389650a4a15c440a8061017a3b1277ccea109963be47878a3d147e20443ad8a390b1639f43a087c10ce213b420a86171e2b24c42914f13927626fa786c9650c2d3be67868a27144a3be46b98a2d0eb63c2a786c699057e3c4c7868aaf0fa627044df8943187e14f4408875b0cfa3c2c5548aab0d8633c45564f138d322a8c3e989c1137e250c61f853d10221d6c33e8f0b153a2a7c3618cf115413c3634c881510223c341d483a707421d6c33d8d5d1e163c4c78a8ac69e1b1a6440a881107520e9c1d0875b1e163c5c3618f190b163c343af8f1a9e1b162c5658f0d0fa53c6e5638d2b15893c665408cf115053c5e5608f131e2b1f4c2c58f0d9392347c4b28eae9e171cdc37f8803100a2cac78644cb94763a842658f0a9e2729fc6ae8a809e2310540c286749e1f1cdc40188050ce212e4786c1090b993c2e750832b0fca1f9c2b18f09863e3a02783c1c91aa3002c0be8b4289971b3c2658a21144e28947838a2f0b1614f4482cd511a49132e36286cf09962a846008a9c89971b1436784cb155a) (ReplayFast.packedGroup 6 0x40bc57b502d90c640b443e800100cd3ff67fe8f72a06706341714f318b463cc2238c3a707520afc1ae85e3101e21b457b8843161e3e1423887190c961bba818c5510aba27b2817c5e31f722fbc2d18fdb9d7e186a7e8c6e9042d1846255850681330e9c1d482bf0bc6177c308886315ee22544418b0f04760cf40618fdb01313f3e7e889d717c63f3a816c86315ee21f47c28067007a228c376833c9fa33f445f187d70a1e2a12815c8db1116026a7e8c5691fa240a64738d530b4638f41d383a9057e0d746db8f252042061c5878865067a2bdc46385e3042e217c408501d87420e9c1d4901ca04f36dc7929025830e2c1a80ec7d713822fac7928b0f15ee178c80e5023837e078a810c2bf1e4a0b7c423803d112a030a80ec961113a407457b501f97423caa80ecbef0292186a808c1130c313ff62658ffd202228fa6aac2bf06ba1da43ba826f155a2aa419b86c911ce23ac46b89dd1b6e26d43fa81851aaa2a9a80dc2bf13ae274446b88a311c60ce419b81790dda085c00c818d0186406602d82e2a02f2f84806c2bf06ba218c4348895201a354c3fa85a70b5232f45b4cf2504762da4469500d857e275c4e888d711c6403419c5015941a0afc1ae8aaf05fe404c4e08bb911ca1fd419b88130e121b94107875b0e022aaa809caaf1a1e2832808c59f1aa6274440a85e30bca204c1ae82bf11c60cdc137833913ae24cc2b4900510c6225480580c2a01f018c171500d857e3e4416f805b0185402e0318524a00b016c2924ffd89963ff48028a3ea013261444c4b678be22d9a803c5f1183540165008de91fee0bf42cf8d5313ca276c4b289d7188624cc80185df0c2e3b4429e50039c3a28ea7feca01074e0ea42b48ffd155e0bfc3eb900185fe0afc1ae89c1137e2ee45f588e51aa61fd47958db71f220b7c254818700b632f443088431362223c45f864b01863ffe10b833c9ffb3fdc7fdc2ff14913fe630c88110c2e04e426483f307ee21a412a889b0736037c0a44ff78b3e354c4ed896513ae235c49983a707520afc1ae8db71f223c9416f818700b6106c7dcc5e31f71106e434841b15ed132e2658a1a9feb3a6430b4ff38c7e28b27f8ca2f0ec228aa7f7ca2d0ebe28ba7f6c05f013d3fae72c85069fd3201c402874d162d3f9e4348af71ed62e7c02f8055083732f420d883e9fcb248457b48419fc626c433182c510813f8e3218641107d3f862ef853e8997132c51f4fdf955a1d7c55544cb8996292a7eecf6b19613f6e02080869f87236c4458b9511b224640308011084a342c633861508d53f065668b7f15853e960c0822c9d870ea47614f759f2a32fa27ac7d713822fac7928f91139225940c38f951f860ea41d3880f1d51132e7ba84f509953e661a98f989f270a5465e44f59f4a13d47c98ea5142d3e4e27a8fa505fe0bdc5398f9310223e8c6378c6915962c043af8ac69f3b10942934f938bbe3aee28a8a9489eb3e9415f8f9d07723aec7c98a490fae27044e48beb12ca3e4479282e100c209cc1d483a71d52178c27a4ea99f8205247544273857e1f5c4e08beb05c201847928f91139225944e3884f102620542f285e304e613d64348af7113632f47b584f484e709a413986c103c5194e29389b10c7e190c31e8653037e1ddc14b81e29fb309a413981e29faf09bc5884f9387720afc2b48191030e06347c987d7138227245c38beb12ca3e447e18f95101e0ea41d38ea91f8205240308fad17de306c3b786170b3a2194438c9430a4e0ffc4384fad8fae27045c38fac9f2b1f5c40a85e30bca204c4e08beb1f2223945c38187057e3e544728b87031a061c0c882bf0b3a3dac4328af712861dc43ba826f10e20ffc19b82db0a4d3e567ea8f950a463f2e1ff89429f2b2114421889510da030c7e54f9398da2ae275dca1718da283c3eb89c11d761f5c4e088e518da283c7ca818b1f263f0a7e5c26f067d3f0e3eb89c117d63e445c38811102617942f183a71f5b21a44368af7197a3dac20d8fd510853e767d285691f5a3e742f285e30bbe3f2c53987d713823f5c4078fdb1f863f627edc1911d753f663eb89c117d63e4447282bf100a200c1a8858906720cdc7ea8f709faf1f5c4e08beb1e4a3e444e48965170e0afc40983a710d221b457b889b197a3dac20d8fd51086061c170806109eb052427a4fd580b62e7a20dc41b0a453f4e5ab8a489f973e947d68f9d0bca178c1d088131f963f4646e89cb1f9f1f5c5244fcb857e0e841a985691f220b7c02d8a490fae270447283391ee20cda7d7c4150ced3e7615f881507520e9c1d08a730fae27044e4897517d625947c88f251d523f040a480611f5e0b7c7ce8fc786a2201a7e0c89b113a21a47b58fb997de185a7d6c2bf0ad2285c50283a106a61f5c4098815138217942f18beb11ca3e4416f8339066e016c7b84fa5857e28047d282f705fa28dc7d18fad0bbe3e7c7e58fc118d13ede7dc89729f5b0afc5008fc705fa3f2c6348fad1f4225cc4bd8c3f172a20541d483a71f6e14f44d884d30806190c57b883f084a016c2934fb79f4631bc5808fb70ebe28ec70e89f89f9b257c6924fcb83223e7a7e3cfa305fa31a440885df1f3e06447e0cfa112e62c047db8fb98c7e26c27d0c7091f423f227dbca911c3a27da7d2cfa51f6e3ee42ef8fc118d13f165958b9a9f833e8c6378b011f81)) (q (ReplayFast.packedGroup 6 0x16842ce8aa305fe3bac5f1901c933f20541d083a70752204415f8ea9159e2a8c5398825159633c43b3905b0ca7248427aceaf12c2257c49988a3120e148c2b783ff093211ea139c5db0bca178c5058aa514f22a8c7ba901f1dd6418c13989c9074e0e8482d896510c6299c7b588a1104a05245508e990c3906362028f3b1ec6280440a83a1074e0ea4408858909ea0bf40c68a87150a298c655901f104a27045418f1912ea2fac35e8767198a2bdc5878495095212945cd82491eee29f2124c7371015063617e881507420e9c1d488110ad20afc2d0859d00c221c45678a73104a2b2c67887670ec22b1c57b886d005e22447b588af133e0d640c682971e4a236446988db109e238c5ca8653067a092406187930002408a329c75b041e1c0439b8653157121c603082fd102a0e9c1d48811057e32ac80f89c1170e2fac1708191030e3f9c4328c1b0ede21c227ac81507420e9c1d48811057e13d45438a8514c60bfc4128a830d7a1d9c3ea8863138227244508beb12ca3cac8378e3386b638ca837c1491d32186a27ac5a1149220541d083a70752407c27a4f639ec628027cacf6b15ed3d8e2ef8f631f2a145453b506d901e416c3cd906b89522c3a7b1cf6314713fd657b8fdd9182085a7b1c5691492178c80f8f6b20b609ca79dc4051e7629245008a391ec63aa279dca011e7628e47cac56914923dd62f185e51fce0e9c7ca4f3b947215a452490631e7609ce17f8eeb13822fac7ba82729e770bfc77589c912ca2f8c2f185e5074e0e846f48a4b104a21a480e8a47113613e479d4f63902a0e841d383a905fa3a6c5438a8514c632ac80f8825138227245418beb12ca33147fa4e9b902a0e841d383a910220afc8358acf14e62094565876720b63a6c0c68f629d37024c74d896112663f72835ccab1fce27244b28fb8a0d31cdc33b4cc5857e0d6c6625067857e3e627cac06105fa0afc65589c117d63e541704fe780c20bf415f8cab203e27045c38beb05c2061c7f35065867a083c3804ea9902a0e841d383a9203e418c27aceeb13922594754427385fe13d4139506385fe1f5c5938f90a03f0bfc80f50619d323cea82fc35f0fea08ec19b4edf8ed23b7a82dc3a9074e2bda826cbef09a611a2824c72912b13da61d08f68880b101450d4ffd902a0e9c1d487f70fe6185c7dc835f09462c42747c6c11d1d3fe62538f7c9d57275c4e889030ae215bc05f8333099e3aac4514f6986ae051c1e2446f88de15ba202ca011ffa1014491ca3f09972eac51e4405947e3da417e82f705fe0bd47fe84cb080a413451e858f1aa6276c4b283a707520e7c3f7832b1ff237a2202c3a707520e7c19587ef1c52354c4eb89d113b6240c4b28a3d0bb620442028ff914c510162ed893307520afc451856f0ae2133c37584050176148c30c8617093e248a714c59f1c513da65008f69147d411e54c8aaf20a20d7415f8d530fae40ee4e088e5067215b440a4bff955e3db4557905106ba36dc0c38185057e0b7c7928aaf16ae2a9c54c83a707520cac4b38d530e1212a42cd8b0f10ca2bdc46389970bda40ec5ff90271e7a2f64395503b93821f5434c867297ff23945ff4f699ffa132c82d8f8b175640ec3eb8aa31ed223744ee90489ed32eac7c589b515363da482389ee9ed32eac5ee8f691511416e82d88dd13ba354c82ec58f1479416e1d083a707520afc1ae8f2505be28f42c785db1aa627444ed890312ca416c6a989db12ca3ac67dc861910d203a4758505ba08a125e2ed8fb90c2e2bdc58784970add40a65518c9d1742213481450599fee29e454290578b1e045e64e8d528083045c02080c2a0ab0474089809ca0a718f435086629aab04648104bff807a0cf44a1826d1fa12f7e15f835d17fe2abc5b489d713a2235c47182df0672204c40a8be101c600f46aa811b17bd2da615f835d1aa61fd42548b6912a2039c078833905be235c4734bff857e0d748278bff13a2238c19c811b10292ffe15f835d1aa61fd42548b69109a254447380e7067122d615f835d1aa61fd425488b512a203b40788e3517fe027a4a8c5ab108e254245ac18d1e4a090445a81eaa09f413c828cf3513ad413e1ae8b57057e354c3fa884d11ce225c0788f6d05bd225e25482bf06ba16ac4a6895312a2223c00f8f2504761c6c46988dd067a272c06187d50002000c355889713613f5e15f89c117d623946db8337102609147eb504d8bbe292481887e8a08320548208f8b857e0d747c5504b8ad20afc1ae904913ae274446b88e305be0ce440a803d0bca030c449887b2086019a824d04110293e2e71e89d713a2235c4718f8aa08f410c40a50459c7a304471a50438bc6179415f835d2082275c4e888d711c60b7c19c83371026014c7b850418bc617941ae8d530fea168c5b48b0f10ca2bdc4cb8813057e0d743b8826f0ed20cdc39588e711ae26d25b4c2bf16d13b8e7718066a07f2a1417f903d8fae40ee15f835d13822ee45f588e51aa638f419c88150b461794810503993b6259430c409987420e9c1d482bf06ba40e43eb89c113922ee45f588e51116354c71e87f51b6e0b7c2d1824500a602645878847197a21944088af7112a22fc4cb885f0ece030c395833d0316085a81cc35d0fae27044e48bb917d625946a98e3d0fea36dc2d18245205d40de57987f4a06b00ec29f502f961e) (ReplayFast.packedGroup 6 0x1e720dbc649036e1a02846c40b095a10ca845c099143542262228464a10f216c430508590a625a2827d04f08c93ebe0c28faea1072bbc2185067882a148a830c14501e2186282bc83b208f10f429e504584ce07a27f3cfe702953f460bc8fd0a037235c16f4099813228fa80cc5a70b523bbc35f90289fbb064480c8fe29aab2194463835d057e3552474c35d11ba27744088d530fea1d9c2d385a920ad132e391879a880b2f844098187023609bc108caf70ebe3f7204cca010996026420288e904222eac1ae88150bca178c51c859f1aa63e2e4098edb857e2744471833704de00bc43188c7112a406a4b3c4310ced125e6088d52842308446f4447185fa325a108c82b092e11c48208a390bb6291c15f835d1aa6275c4e888e31266178c1d383a920b621b4448852500b6018c061833d12ce084442188a31d630ffc29149679aa60ea403185e3074e218c45089db12ca0e84830460f98220b7a238c2bf05fa41142ed835d0c1e354c4eb89d913a2235c4c888e316a60b7c79284708c1f0afc17e9045101e178c2d1859f0c1e259c5414497892e3b6c4ed896513ae235c1d083a707523e2c5ef8eb12083167c51c4f8b9db6276c4b2881113ae24cc7c58f5320160e841d383a91e6240ba7c5c5a50b46167c777876715053b6e1ae8d531c7a3b6a24bc3a707520d7415f82fd208a3e2c4eb89d113b6235c471890312ca2d4c16f8f251022061c0308a8319e21d9c82d8eef1f0a166424b4f8b857e0bf4822835d1aa63b6e3fa85a30b3e2a0c3928e9b97b23bba6aacb531aaa411a474c4cb06ba0afc29088e91cfe176c2f28de91d36419c7c5904113ae274446b88e305be3b6c19c506785ee28da821c50d0a1e3a8274dc2bf05fa41142ed904291d33a6c474503383ae1e82814c2970e4a1e724b3d05b1dde404c14b872511b2360c3cf447180a6061c23848e9a05220443b388150132132c287840511d20ee44b389db12ca0e9c1d48863114240ca4b3c32b1aa638f44b385a320af1c947775029880a02644158a4691d320ac82b8815102233c43b383a707520afc17e90452052235c7928e9911d2163c82ccd531a7a185a82bc2bf05fa4114550858f1756354c1d483a713ae27444ed88d7120625947928496a09f30fc489504b80320afc07480e105c6411e19e8187042d40fe4ed89651a4940f680e861a9e1b1b143f548e985fa2d4c0c38f2506ba0afc16f83a70752411482d8e9920263e142d18f0d11d140a61d383a9057e0bf4822835d13ae354c3fa88690b461c9465e44cb89962802329c2f920cd132e04c84050996194c5254fd78aae1faa462c0112051194e15f8821103a23147eb865307420d4c17b829b078623f447d88d711ca0b7c6db8f25067220544098be101c6061c08d85db0ed23d963af8f8515ed194e5318a670b16176c15f8815102233c41d483a71eca1d9c3298af6918b15a415f8a471cfe179451b83a106a60bdc14d881307861da43af88fd11f6235c4728f2505be36dc19c8337007a038c0c388c4a06713ec30d9073029140a67be8469082e112a80acd1d14e9132e28784cb1495404e17e8cc51e4a2c3a265d0130742132a809c405013220841958a671fef176c7404fd7954233bc5384fcf827a2c4219fc03d067d2ffe2868a6497bf0afc1ac903281330264524418d8e5e19c208bc83f20b502660c68099141a0bfc5ef8569022e29ec809901507520e9c8004bdf97fe411a08bc52105fe15a45ef83a9209d0266752818d022e026482b8a0a813315a404c881517c217943eb8f8b06ba27045dc8d530fea168c7eb4117831a045c8148fcf175640fa08bc59f022d3f3e82c8ff71f9d40a60c690830bb6412c814903ca09714847e78f8b0a423f3c82550838a4220547e790572051420633b907f92d61c1283ec5a1201541ee36187410ce541362c8904ca0f32b1c31f8ab8a0ef0e8483ac3531cd941ce27d8d2501da186a838cbe31dd506360c68a3ea0df13dc387879aa0db02740298086a09b02ec2b850238ae2126c2ba418d831a29227b8c47b0ae906360c68a4a9d5f0044233418d831a2802754c6bb0fa506360c6840505fe3dc47548405031a3aba80ec1491fcf218c4504f719ee23aba7bac6c1002241327b8c2ff195627044e48965138e246480f8811102a1af43b38beb198a0e9c1d4905b1d322c3c30b84a51ef9100e040883f1286100c29e4ea98d7a1f544e089c917d625947958ea89ec711b437f4ea990221d9c40a83a1074e0ea47544eaf9d5e2052754cea910c638cc450906e9e7f28dc4128a469e772c04405418d9d36063278cc00308953abe52388251bd138ce15f8e329d37176c4cfc50f147906360c68a3e90e30afc16f8339066e016c08d8f708b1b416c83684a1161d13d65c3905b161e09ce2108522831b0afc202818d04e6205440883a9074e0e842c68a191416285c5038a050b16209450a8cf10ece416c49084f5060234822c6c81507420e9c1d48811133e0bf44388a87150a29e45318cab104a407c4e089c915062fac4b28767198a416c5878e990b1a185a438c8151eca3a6c55185a10b3a21c24cfc815074220444cf8a87150a29e453182ff104a2a0c35e87670faa416c4e08beb1e563abc2c88f3e9d5f34ac5424ea9902a0e9c1d488110ece218c45083a1057e41bc758835b05bd267e40a899f0b16)))) (q (q (ReplayFast.packedGroup 6 0x39c8324f65817e02ec03349a185fe1b043ea89c1137e2ee461f8d530a7a20440788599088a11044d0426f84de28026b7cb951191319e0ae863497ff0be464b4405903e16fc29b863b0c6a136c259850884df09bc15f908b218e319c5ff8acd14ea0e841a982f708092ffe2ea82bf0656207c5238bff0abe15642a98d6f1eca299453b89ed06a60bdc8578bf508e135be2d98803100e376c12e839301f604042c3863709ae14225ffca47103e175415f832b1f3e3d9479e8bff11b2234c46d8beb1646240c47d8ef1215e299c5328fa10bda17bc5358af703221acc6b7892114de143453190bb108226c400190bf017e18f423d807f14da15cc2a684530b1218c4401873d0a1142be1d090b29f43207c8574f3d85ea1fa25ffcf65103e3e842f685ef21ae2ffc8588f3d132a290279eca6b0d663cf25ffcbff132a143454650d78bde17b4792881f057e42bc1d08353216636dc47e88fb030e228c47283371de2204c3768ff4a15f2d947b38a6c9f6f0e845bf4fa194ce42bc1d08b6516fe2a727b2c2bf0be617c42f48a6707420d4c17b90b311fa23ec46b88e51b6e0b7c79283391de2204c0c380e31ec93e7e2d986351006201c0808f2b84ba0e4a633ca4b105a0afc3068a471e56157c2ac85531f3e318c6338c7313da29dc0c882fd00c23bfc1708a9111b22c8c6b74c679f3e3cac2ac855f105a0afc2f985f10bd2319c17e89f313d627bc0c88eff18d227dc7db8fa098cf183486b875f21b6236446d8b231b062e544458d6f1de227cc53e8af700c232c4837894518ce03b42d650db8ebe3bc440990db032235bc6db8973065a262c59e50db93e629f457b9013204a269c83750d7a1b2436c46d8b9521ae3bfc4fb50d79dfe2a047cec0611f393e7e7958553147619444168f9e9e5720b415f90d71e5543763598d6e90e721cc2fa4f2b94823bfc3598a450c7e3cac6b750dba1b2436c0c883511b6d436e77f8cf7153d436677f8ab49f3f17a47cf50d78baa32044a550d58ed6204a863d0c71cfd4096008806105fa0afc499888711ae228c293809b05c23314792842107fe020481250d3881e137c22a50d18b8a201a867c6350c76136c28450c784de422c8638a4a971f10945c750c7a18e39f26b7c1911add431e4168efea18720446788761157909be1378a009dff3b1c2e290c289eb17fc2fe803684df13d485a82bf04dd101620290b289eb3bfc5238a4b2116431c27a8a48a1970cb44094f3d9e7a3f1e57b905b17a13cf60c882bf1e4a3e441708b0f00b642ec7f18f2b9646226227ac4f521963cac3af881314820bfc4db89c110d62d5c1968b3c9e570bfc35e89b7138e432c778891913822fac5c38f3d1f8e204c1d48a391e560bfc3068f9112ae2fbc2688465219b10945204fc785fe26dc4e08beb1e7a1af47788f2b170e25d430684d51f8e17bc86782ff0d7a26dc4e08beb1e5625d453e8b5715ee0d6c587871f08463dda7e3cf3d05fe3f1c86690d51535433617f85b31f6a2d5c21290d29f8f29dc28a8a789e7b0bfc2df8f3d1f8e2d5a865c2ff136e3bc44e08beb1e56271c6c18b870d7a1944865875f10260ea486690d11f3f3e7c51e50d18bda0bfc4db8ef113822fac7958b870c1a433c51c50cd8ebe31b42868a8920de17b477780df1295432e866860d2172432c54085ed0bde433e7c88956a19b42e42868a909de30e9c5e84bcb8e962f2a27ac2ff136e27045f58f2b138e360c35e85f10bd24334867875f102641bc778850f09ea28e2778c2ff15363bc45ab50cf85fe1af44db90cd0bd227044ba90cf21a22ad454f8a8116ae10942d990d386a220247bb50d18bd20bfc4db89c1170e25d435e90d121a643565ab84251a160d447bb858910131c2440450d39dae2a6a868ced714f1433e2878ed9153d433663682ff136e17a42ea90cb0ebe204c2f889c117d63cac4e4888b138e24646c186bd077218348378eef0a76418c4f78a7902ba156c2df8634a19742e46368a9ea193246c46d50c7a116292417f89b7138225d45f5881510221d9c73e90b91db23cac17f86bd14723e4452090bb1ddd43164d2879aa1873b1c72490c18716377a85fc2bf00b602fc02150bd8b7e201a807c2bf06b6403a85dc4270e3e3dda85ccb63071a252a85bc63f0e16197a79eced915693bfe15f908b216e42d4137ce7f04de3cf453983a11dfd3cf64db89cb10a637a48598a3692af218c57b89570bea2c3c21085930a45084608d821084df42d415f8acb14e20e841a986c10faa27045f588e51e4a32fc16f8339066e2f844098187023600f4137802f15ee20fc4638f3d042d42de4138a4a9ff32fbc26884688a7733140088f250be617c47fc88130ed2218c57b88a12026053427b853b01393fe64078eef09ee3fe43cd50b585fe0bdc5394eff9dfe0d4c202c8fd11f6235c4728f251b6e0ce42028336a1670d4c79350b194c6265453e50af94ce42b64ca8a9a8b1b05cc10b44f58be22fac7c8858d09e93bfe53983531dfd42ae36487eaa15342748528cbd214f168c39187f2a14b1694851c3610fed3f3e27d8d251e62186c2d28fcea1430a5c3d1509f92c2367c7988cbca13b0d7c84dc7250fe94266434886d119622bc84a8f20a12f09143fa5095854209041af87f493430e9c1d488491dde26841af877721271c6c3fa50918606051c1e4508f8e42) (q (ReplayFast.packedGroup 6 0x31bc53c41df83be143c55281e19046201a0efc5bf0b5e2a920eec0571401076e0bc833683b3018465581d7964e0b7a0bcc16d046e085a0b8c171032d03d629f8d110fad015e137908b0c1a24fc02b8a4701ea05e42af85590aa60afc1ae81d705fa27ac4f681db0be617a47c541d7857e0d740eb81db03b2275c4e888d711c611c419c881313da046c2f48eda83b30d7415f8d5308361654469847113da17cc80641d783b207840ef417983ae0bd417b82fd03ba0d740bc81910d661c743fa89d712ee3f220bcc1d705ea0bdc17e81dd06ba0afc10889d713a224cc471833706723bc44098be102361d7c3b08edb15ee15b445181791d62193a108c1d705ee0bd417e81dd1aa642742d385a9161e08442f985f11f8d08463c98a3683bb0d7415f8ef110262f840ee81910d661c743fa89d713a225dc46b88e30cc20b8c19b833902f2190408d803d15f107764f281dd147107861ae82bf177223946a987f5213a42fc19c872301ce25420eec45d1f621faa0ebc1d706ba0afc0f081dd03ae106c47c88d3215e084220dcd530b2a3ffa108c1d71aa627141ae87f50e12165415f847116a6061480685f310261e4c7df41e1805600b42f6901683bf23ec85741d786ba0afc3068be103ae07764eb89d111ae238c5a98f25066e0ce47788813030e08420ebd0bf16d103d6523805706ba0afc306880f01ea157c2ac855303ba0bf44f581db17be1afc4eb89d91266360c80c902903ae149439190c683bb0afc1ae83a103b2076c60883a707520d7415f8f9116a60b7c792818700b642cc5ef8c0f0835076e2f884d1098e27b435f801108e2432423441d993d629dc2f486bf002222d44eb89d9110e235c48b8d830a7503d602b8a4703b20d7474d89d711ae274447189d91b06276c0ed82fd074e27940eb87230e4a1c340ef81dd0bda416c77788c100c6412c05d80f483bb076c74d89d713b2360c4e888e303ae1c9439188d705fa203c0f085f11d5607720f0c7931bd1077e2ea81de83af0d7446b8933101e07845f7905b20323d7435f8df12052075c8078b0e9ebb127c2914eab87520e9c43682bf06ba203c80c905b1266228c7ae849f1d5614a47cd864d00b6210a7aed0190d7e40a485d4eab803a40ea0edc80f074e0d7415f8e9b13ae27644e888d71b06238c7c88b5305be3c940c3805b1d563d740ed87230e1a3bbc2f68d549ebb24cc1d383a917de106a755c2bf06ba235c16f805b1e4a3e442ca85a71aaa3e6c8134e9b9aa62f7c2ca85f1110728f43cbc5151475076602b81d905fa203c51c879708df17a44cf41df8b1237a44168c6683b3015c40783a1074e0ea4523835d057e183451c846f13ae235c5a982df0a1e28f42f685e920b621a4431889b11061e5c8098e350e4605340ec81de8f2f37ac3c9c9e5105a400a0efc88720d907660ef81d91be111be51c83a706ba0afc3068d530fea4274391870d03ca38cc07388d311c60cf41ff85f120b6230410b8179136111764168dc887ff143451d41e592a217b4777405780ae157c2ac855303ca205422e82fd07fe27aa22ec2bf06ba1e4c4eb88d7147211c41ffc3ff13d907961ae82bf13f22a0c54982fd08e20184812801111b2234c46d89b113ae213c61f8b95102a204429e852707520e9c1d0867d09a6117484c4057902a291c7ae805710221d9c15f835d13ae235c4bb83a707522bdc74d81910d661c747ee866080af20443b3876119e211bc17e83a7075234741ae87970e3a275c4bb86b3032219843208f7711ae0afc17189d11206238c4ec8d8315ee015c43c89211d563d942528f7080af25dc35981910cc2190c7bb88d7057e0b8c45b8af710da3f8c4578057037e40b414b87a308c607927aec35d0fea1c7474dc46f1a3a30043cbc2fd05ea3d743f5882d1ead11be1d383a906ba0afc3c989d713a2235c471890316a60b7c792881119e2061c3b38af71182085c19e80e3007a2c3c7c2883f0b3211ba3c9c35d0fea1c343918d53213a3a6c1d383a9057e38cc07388d911a6213c471833d10221d9c3cb87931fea061c0b981e2927f09bc845893f1f3d3e2e7c58d53213a16a42d39032a18f018c7774c1198222f7a85fc5ef0bda354c84e85990b3640ce5878fc6a01b3bc480b4fff86ba0afc47183391de22f8408d900c927f24fc7ff8a4883bb3bbc80781dd206542ee8058eeea077224415f801b093e14a402d8f85018605e419e41e18f3607843cf50018e3a1e6a7ffc35d057e0bfc4db89c117722fac4728d530fea427416e8ef11c661c8c38681871ffe0ce481d811b20413ffe71982bf06ba32f46aa88bf0ada3ffa49fc35d057e183456582ff16ae3bac80f89c117722fac4728d530fea38cc2548865132e1cac47483370dca204a474c9c11772354c1ae87f509522fac17f8e3311ca2d5c1d483a71dde17b4800889687ff23a44088cf10ec21d9c1ff8bdf00b6275c761893e9ff70e9c1d482ff203e3bac83190010b2a3bb27cfc26f148e20547fd8f9f102229243b38f2506ba26dc4e08bb91aa61fd471987231ddd2f7e6a9909d21650ffe82d835d057e2f7c1718187032242cc6a989d71266228c29483ff0c9d42ce2d485a71ddd42c62cc859b1ddd41964e889030add3e8647589dc9f3f0d7415f88d311ba238c4ee89cb102a20446788d530fea42744db875b0ece2b1c38487231dde) (ReplayFast.packedGroup 6 0x45c00b8a3920a2061a2d7c15d016d061e17f832b0fde0e547b68d5306ba162417f882f0f220afc16f80510a1e1434289818702ba18d46e780ae84230844524458d8bda306a108c26f03bd045e08b8a4903be078617f835d074e0ea415f8d0f1382407c8318bb917d623946a987f50b2a169c4a190211aaa1ba419e411783be0d740ee87912116045c10883350b1a156c54282ff03c116364fd89f3087b0bfc5ab433586ba0e841d382bf0c1a0bf40f0854f066a26d479282df15722a3477580110d8227044748bb9134222d2108c3a1042229cc531855b04de27a2108c65106ba0ea41cf8791057e1834417843d14720844524855b0a9e3bac80f89ed138223a45dc8beb11ca354c3fa82df1c66268444b443d84de292220dc7790d2109be17e835d074e0ea4775901f1382271c5dc8beb1232354c3fa8cc509520044360826f10223fe41ae8eeb13822ee46a987f50952407c777426f9eea2c4208bc1df06ba0e841d481dd2116183408b90b514e62d5c5358d0f13822ee45f588e51aa61fd45a98f251c66225c8588709030a23a460d85ae822f0774845882f03be0d741cf811704de29041088fd284df422c0ee81df07420e9c3c8826f066b0bf41ae82bf11b2234c46e884f11c627744e58d530fea12a46878ab90022064466786b90e52079c0f590951196233445f8b0f01ce163419e426f86ba0bf40f082bf0c1a26d479282df15721b0468780110a1e09bc474850d13422a320f0ca8516ae29f208bc1dd211620bc0ef839f022e28e41088a491a1e27045dc8beb1aa616240f0421185ea0bfc1f9815d13f5078615f835d073e0844417879116a60b7c0c2850f0a1a19cc0c3815d07ea1efc31d418793f627bc4f685e91341045e08b88dd13963bd208bd08b03ba0bf40ef835d073e0afc3068e3516a63c9416f8185030e014c0f0850f04223dec0f082fd06ba14343398699022e27444df8d530fea1f542548ac1152a401c777411785fa0afc61f89b100220cd408b826e866b2a5454787d50c8e23a441f8c1b20b5045e2f4853d087a110408b426f85fa2a8c6c688b484231d442e0826e83c30bf454286c100221f5c4e089c711d22ee448c88111aa622d47ba90b083bf077484581df14960e8415f81e106a20cd4108855f083627a4030847111b62e542938415084a29ac3a086cf0ce1106e1c6838b1052377c6098802866b28e45df8de883c30e8415f81e10422157c19a89e905fa018420d8a6b0c9f06445c7441b90521c5219ac39f10520cd45b4880c866b20a477f83350e12290452286b91ce90cd6367864e842337a44148bf7057e290c6378eff147a2914322876b1aba26c445185ed11a625244c7905b1e7a3c947c88b0f0b2611cc7c383350ae5078620d8a3883bf077484581df03c2292c1088a48880710bc6b1421190460d441d082bf05fe3bac80f8b57138226fc5f58c3f05ba0b7c0c3821120c6018402d840314d627cc1c58b9b0aaa05746ef84950a0a2a3431b8cbd0baa415a201c2ff057e0d4477589c117d60b7c108805b00c20b740c289bf187e0e843a08f7b080629b44f4855514ca11148038ec30a81100e3a088230716377c401421186a20bfc15f8eeb13822fac16e8187137e30fc5ab821114fa153c2ad850f151a27cc4208403102108461d0821111f12f7e3a08802964f17b440842118b7e170c5cd8a6283c3292c52481e10742407c83182ff057e3bac4e08823073e08442c486290b6617147ea8b2714ce3bb472489431e1229ba593c823164d08463c883a70742407c1088823101a1d0452041e190460e840f08c8914c50786411839f03c22da63148b2787ea0acc6ef484194fa2a6c2a7835b8bd22a320efc1dd2116077c524835b14960afc17f835103b22d5c1d08841104629ac4f9838b173605746ef893f8a0a18ea420c823057e0bfc1a883a106561d0447c85c30b6604245cd8393049e09647bd8a6d0d561f544e0884114de3dfc382870109c6102c63e48f98e82221e411880286b70bfc1ad8b571496221c520484197d6250c16e8645030a16be7bd8a6c86b70d6c525426f905e09bc3a8435b8f220e9c1d0835904220d6a137c15b04dd084617f82bf03221adc3ea89c1138e26fc4ba8beb109e0b8402d8841128622b446686430c7a08421adc823065e0d641ad83a10b5e17544438a6b21b231bc6408c13153620342f685891dde11cc2b990711291221e41187158e822012327c8230e8220346ef82b307ea18ac3e545af9dd6208c19783a1073e270448388070b1216cc2b88a9b0e8223e453341df94920e840ee908b05fe077c2ea85af150e298c6408c130c9e2d5c4a58a7c8c9f2a1c17f835106b60d64196864f14fa1adc3ea89c110d6208c1d08a63101e31bc77f8a79150217b438a8eee8c9f208c1d08a6305fe0e7c85c8a81101a377c15983f50c561f2c34c86c30faa3ce453f45af85fe0e842d78b570c9d16be1a885ae83bf077484581df110e28e247cc823101a377c15983f50c5634d2443c2ff16ae0e840ee908b0c9f292c41185bf0c9d1e4e28280268c9f200c5df874114d516be20d8a4a8a770acc3e3441b904642f2201c53f0a7a100c269905a83bf0bfc79a81de84df0fd43dc863a83bf2524197835906b6077c13790231ddd09be4088949065e133c2ba4211837e0a840f141df86a20e840ef8a8714c6))) (q (q (ReplayFast.packedGroup 6 0x4148cb519d85d6466e1bd837d004d466617782eb0ce619d408284bb232f097401351958d762afa8c9c229068e0a243805191826a00da8c7c0d5006d2f461338bd0a31b1b345c2518b8fe61fdc3918361197946261bb80cf0215461e3858caca30b12f40848026a30703dc06d5181920e15bc2b88815099e046401e80e304ea218c4368af7112a210c7f180c1058a250a8bfd17d0b8a377c6098ecd870220122bac5750ade04640738ecca2fb201c4018383182545ee5808391100d45e64bb88d71716198a8bbc44507fd45d63659173838a1a4266ec72719b945c67748a42a2df0d741b683ab11e232f28b6cf310c2e186427780eb16213bde6aa90290f3a41bc2788ef6a2d7209415a87caa2d3204c5f0811504d22bda8b3c01f13321caa8b2c06f00ee036a8b1c4f90b3a33fa8b0c1450b42186203dc04900f5457e17780491bad457614c8b10a2b70fec29e5159897610ca782c6a51e09455e81d87d2a2ab208476c5153895a12428a8c0fb01b1453e126822ca29b1a8c629514b884a35da8a4c3890206201a8a3c5e91021451607f83f482c3040c0b0514381fa036a108c4c70421450617682f1062e06ba3fdc3670ff544ee0af863692b32d2c4ac913aa27f020c2f9853ea27b1dd43404eff904e3bfa89dc189160d44e60c582c105c124de49b85268c9f018432751378daa1fb289ac6d516a9125e24b8b52a2671e14806513180223df487e8466a25f1ca4896c3690fe944ae09580da8f531ea431b464f8d7210945c8864ea2530d8c0c982e4a24f17a465145eb810617ac29f51258d4211142128eaea22f004488b51238b361fda890c5ef102901761b7805d05c9447e2ca8d768c9f064432787cd1699447620c86410cc5446e28187c0a2332fbc27e5117887e119a88ac59f19613ace2c48eb30cbd34f669e8c98a2270e9458851118bd214fa887c5d70a7d44362cf8522a21720843f3510989d21bfa08ac113022a2052883c06121e1441614d83671be123ee5dc88faa2071d7c3ce510182aa18ca87fc17502d60b7287ec4c509f940ce81982f0a1f7105c58350f986fe0bc287bc5890c6143d62ca87f6a1e720745fb50f18b2a1492877c82917ed43b614d90eb89f61e82791c3631e4543a61b182dd21cf08f41e150e58b3e354a871c59f1931421e8438012a1c322a40cb50df91f6436e5dc8c98a1b30a241da50d786ce0f0a7c7c3651f1d432636687eaa18f20545f0887297e317745f850bf8daa0c8a85dc9d719313f0e0308fc2a173072434b50b58ede21a2859c4a50fe542be01e80c0a1370db484d50999a22150284ac5db102a41c62b8839f01720d2262cc82518b141b62d387f28b5f157c2d7506387fa11e282bc5e12021414642388ef06e1412e0308714a07726c44df503386a2274a816c373068d40ae13e82b89c6f0ea471b41d98602076260bc767182d409e24f84a10a4503a681283c501da03a4292502581e603bc2925023939225944e38d830f420f0430e50218ece2f0a5ecc5f117b1407e2eb8d24a033209c403501786ba274a809c84b0fe9403e0c9836305b940361148700a00717547404fff828618727fdc15d07ed33e635b819119f13fe62a98bed905a2fb27fac6410c8620ea7e1c1911f860b827eec209041a09e415d4fd39b061e727e3c5571f7f0c843f44f9f85363e6e3b08df09f1718dc3ee8632937b26f416f4f85a0560b8269dc4451a753dc64828ca29edb051c6588931926218627b2c4550d2d3d760318f3d884e107c5834f399362274279ac6451b253c962ef8e809e131ca41b487fa9ad7064c6b54ef58e761ce40134eed80ea0bb2775c02300421d5a4a0c9410d05308e61184689db7111c2248af89d870e3c1c88026969f2014401838f07222d3a758c805100619cc0848c4a9d570e041c18de1004e12ec4014ded84b237b274dc9d70fe938d63ad87c29bdb03ec1ce4dcf81fa0d326c6c349049e0d3a6aac79b16ea1f52135c26b02e6085269ac349069a0a047204d0f835219ca640c36705ee06445c74c7d8d6618fc3af865f185737b4608c975134930361b5814107952e3e4bb88d70cc22e2e3e682dc880b16fc401880704ba101401384b70c6218ec1f1812902bd1016080810508092da60d48b578e761ce417582ef020a009a585c64313430b04451497f86da23a639487f4912f190c160894290831c7431e869b0ec2204c40881211082225c33f8dbb181a26044c184a512ea2ee44d38b4b0fea1e6c0798243197a2fbc43448978ec2204444b87610d3618f438e89a7134a25dc5dc8b4b0cbe1fcc3fa88130486108c0798841116b2c3c13748978ec21a6c31e871d0f361e7427b845b0cbe2c8c4ec88130fe61fd4420826f01e608fc58748418ec21a6c38e827104ce30244bf879c8e2b0d742ca82df1716149221ec31118550cd6095808c84df1344108c12115ed079602982c305bd07863228b0a83bf19ac33684be830f1adc3ea411783be07743c8908b022e0784524835d0c1a10f4775901f11d23fec19a818683c32924328879104de07840c3ceeb13822fac17f8bb91aa638cc15f835d05be1fd4472901f075218340c385550ab629dc44b88e91341061e77589c11772354c1ae87f509522fac17f8e33057e0b7c472901f075218344f5854f03ca225c4d089ec822f29240ef81e105fe08440ee908b03be) (ReplayFast.packedGroup 6 0x89c01b53099d423472983c19f071e0bc2745d307071e0e44745530785e24bfc2978bcb10154c163dd8634a6070d3409680daa6031dac54752ff80ee0bc297ec37706ea009a97dc8a102954be640592f787060e0401352f5900e200c1c18bca9d17009c5e58e8aa5e72cfc3808b1504ba12c43ac517f904645fa773c6911dce1a52978ca09060a2992977c81317c232328e6c2472399439e12190e6a5db036c013812d07024bae10f8346a5d30bd41778ea4a5cf1dec3be8036a5cb4b9450786ab15654b9634e86b714214b8e557858b15454b861239050a2870d341a3812d228540ee81d87d6a5bf1a740c98b4b048e0b7296ecbd315494b6e31e869d0cbd472631f91c8a5b309640d852d7802a080a96ac0fb01b54b4e17c81e4a5a33b0c40292cf84b60bc2791c83f161e0b0479152cd8352343c33a84bb232d4b2e31a8639096a1422964c10907314b1e12e825b05e54b16038831105d9347e3e989c912ca27045dc85df0b3e33a471e86191a3e3ee440a811504ea4072961c59f1b614b065808700a57f0e0c1c08341004e2c5c24385868f531e9c3d44e4f826a393a277c44309de11a295ec28703914aee2de85c1004d4ae638286ff050608b2847c299211d4ade2dc85bb256b3b0c724517ba2f6200a959c8211dad4ac66748a26a26f0c744159136a55f137c20784908917002c245822ea55b1b3434852ab8d3a4aa62c5914aa4df04ac93747b78c6a1edc31952a78c7a32ba952c70d14594a8e3618690a5431ad42128464a53f033c1a6529d905e469294dc15d0c7142be2b9856f023642ba94cc63f15e14a5e15983f8a52b1c2427687c08c23135c308529382aa00da948c5090c614a3e8458a1ca51b2104517528b8f864a2612582b6a50f188c0ad8e4b0f8d4a166798a1ca507070c1045279884a49e2940c76b145949fe12c834682ef05dc10b45458be6205408e8544a4fb240c40a88110ade09d42678c8ca4f7109422292798d3e36ea2ebc5d70c2d49de79c87f2a4eb295c0c88a0293ab2754500527385ee28022e9c0210ba549c652e871d14ad49be02580d89af71ac42128d7aa4db293c03089e69b5b18f46d64e299c5229ec2ca8a98a4d7245c232504f8d36111421284fb209e328a8dac287006d45be1b3916e822f0b2c08b4c958d3e325202bc1d100ad3f0e34f91b49cef0bf47e14c7d8e1631f26b5c3b91e49026616580988f131b7c73b47878e2e35aa2e7c787006a1e222e5c5cb0046173a8b7c36f22dd045e0e88116992b18f464a51b78d6246da7e1c6b91f851c5615f871483bb0b2c0ee52698d52365242ac6a910a9412e15f904a99f30bfc67c51a18c7e4682791c2f71e45100e3a18402a0931a8482452678d4a34ea8c3c63f230d45d63c091749fa308ec7e84fa584fe3e92903c4df240d453e0bf914e866b012c19a4bbd977a1f6a932c1ad0ced498e1bc8806a4c300240d18dd6a4bf10342868430a3db177c22291ed08c9332609f8cc8a4bb2084401525ba14a3bba92cc7f70c32091c08a916ca4af176c2c78616a4ab0b7417282c300cd480e5e89202a4a71c6c38c8b10a4a3004418181eaa49f115434a4d4789f61a943ae8d471a753e563b28f94a49b1b3c5ae4b218d7e2c82925cb0f042149262cf8da0a48f0d744de52458baa2f6a921c07524830c54177523f86ba1fd291ec1a924770c3c175523988aa333291bc82b1df946d631e91b4a46b05fc0d7523386fe202a918c52b00a20bca917c22b0e0148b603a82f099030d9c6408e9aa4572e1c2915229878a0f2c133829ea44f190c0b58660a3a31abc31f91d08acf14dc2868566a44b1dd44098271241d23a61af88e8a44714dc219c5110865488670e808ca43f1ae40088303028e0a6c27d861b12c2258c45b89171b0607ac7be865d19c548762ae90aa9b0f177c2cf8d870a79486e2138d76a433090412383caa42f12a4251861ca42b08fc14f52138bca48461d28814a41f18f4340520d8e2618fc667866106a206141754187860a061a905c72119794826106820b02fa06c2903c40f08ad48163988802a4071da43d0520181da0f128ffc55b1a8947f62cd8599161d47ee40a91f9823a14fa6c3cd8712792eb65c389331382275c4088bad0fa547de1b591f58b521fda139c5a704e54576149915ca3e71c9414c879ca3e315bc3f9846d0e121bfa8f7c6c50fcd47b649d8912a3d70e7c5af51e9876a06041a751e786d21c944e951e580c20b928f1c7250fea08fc3ce51e1987e2d9a8efc1a305e1301e1d18c06a3bb1afc61dc011060630ea8edc0611932303c87851bfa37e27028ecc3570fe9475e03c82f0898f131c26a879aa3ab226c0a551d38d7a34328e8c70b19f9473e09e8618a39b09041e14c318fa62ca4331485590aa30c28e5c0d7069947263898660a38f1c9c3f951c58b321fca722cbeb17720dbc72282e4a387073c1014af58b3e2bd28e0c56f0dc62042649c71d192532863868ca0a37f2ee48dec5950fe5461e3589186a3771a946724dd99bb2167c8dcc9a5177235628dbc4fb084a1e6c608865ea36b167c64a51b3884a16546da51b1882a19c2627c415189e1fca022c0b5016e011404851af8cc61f3417051ad805e46ae45881bca35328dc8d3c3571469469615a87c299171ae40c88c8b1329468e1bf8346a3431c2c377519f84561c128cbc2ef05d6)) (q (ReplayFast.packedGroup 6 0x29143868a46a8972c5c1c08fe8a8931d7488254478a1e31e22bbc5770dfe13a43c65445a11628d2a21ca5519d22942a20c8b914c531b64108c6c9ea73d4c53d543f8b6a009aa04d43f28121fca1a2c51b06894c069808a90a87b50f4540543f9aa628bc6ac8a2ca8734f8ca1c81dd1aee2882a1ed0d514fd50ee083810905e14f5e01993d6868b143c63c8344a87335dc52743d787ae0f6431c543783060032a1aca4f03ba2882428c8510a4550ce1ae8357143d50c652b88b914d550be3ea8a48a85b2d1c176533f85124cfaa15c82b0a7550a64108e1ca84f29f46bb8ab8a84b25ec5918b95138e1f4c2918a84a847466c178542196be1c02a0fd4130862009495c541da116296c7338a5ca8371fdc2cf8a811c562a0aa0cca1b282f077451a4345868a2c6aa05ca85158e502c567534f8d321b0c36394130b0e02e4a08934f10261f4c4e088e51fde30a4a0aca5b0ebe2972a09c4ad081610c29a7ca5f158e2b2c51882bf0e1a4d3aa08ca6103ba28caa07ca5103ba288aa06cf6f149d502e5578ac11bb22b2aa04ca5b0e1a2972a03c2bf06a60ce2a02ca6f21aa29b2a01c40b001949d693a8a1ca8032ad45078aa716422ada5f3cbe71ef94a069408a2a9b7711146dd4f4d9e9a295a9ffc40908a94ff6564876b158542e636690b895c32b8452453fba49229529fcc2bf27ef111468d53f5904a1f1a9ecc04727b14e369c68ace8097012c19a93d9016d277e4ef87f48733008c0128398868b143c1a253f3853629aa9f6c9df27da2aea9f8c28527df08940c153ed95921c2c56653dba63a1f520c3ca09030e29921a2c34527b54fae40a881327621d849d953e994be293c0ec89e6a7cf0a241408700a7cb4f149f1ca1714be015c51853e1905e1f1a9efc85321214f6e0058435086219b425693db27bb04d40968586a7b700dc5fe828103054f6607c80d8868b00cc1a293d7806a0eda614c2bf185124de49b87d2a7ab2a043228a7ea7a72a0c5178cc313f14f465cd880aa79f03640118430a7274e4c53e53cd92ee260c9e593c79b7e4f1a9e5cab5151a2acc9e4c44517014f1e3318789145a064450953c59d4a1f529e1c3111dd90d162878344a7832b1c86a8ac0a77f204c9cdcab50ed62aca1a2d24506891f6e75387da868b4e6c1cf851516be0d129dec7d315814eee5638d5d1581347e5618aa9158229fc5158a8f0776347a9dcc31726254eae9d58acca76f0c5c17553b5952e177c5585395a72a2a329d9caa90bbe2a3a9d8ca930bbe2ab29d7c44515214eb65548a8f19da2af29d5ca971562309456153a995263cd655f8ac5274e1dac79a53a7888a2afa9d2cab51aba2aca6dfcdbf156a191455953a39aba2b0a9c6d38d15954e866768ab0a71b2b1c542938d155d4e7e8cf85cf09d54e7654a85df155d4e6e0058434a733202c401837910714e5e4208aa8a72b177c55353938b3e2a9a9c8c2eb05e20c5403c538f951629dc5498a91271b167c650538b944e28cc5188a2f145a28842cf8d64868b19b40058431095a12cc2c384eb068a11649c4c68d03054e1e57d87f314c64e162cf8a68a7070e0c0135381896610c29bfc4a112a14df601384871d054dee38087331c964a7e8cd929ea6f304c4095834ea6ef0a141da53758256012c0484dc18e1618fc6e053739586165454e5371888a119448d88c8a6df008c012839aa6db02dc7388016a53720bc94d53658d3a4d9490750d183520c3c179494b904e43444a5476d83721db4340493f905e24fa9b5c2b50d96082a9b4c38f0e9220129b3c7c70f8209dc12586d1056d435e0138b4721ad4a0e0cd9282a6cb2de43ec53638da24b329b0c2c713614d1e0e19346a6bf1a3c34b86c703914d762ca8ca0a6b71b1c9acc19d1685421e0a28147210d4d5e42c80129dcb1b1c34840bb81763b92793c3051e4d4d56212935387fe28e29a8c285039136ae2128daa985743743858c2aa69f0d7491f8fa106711c560308a4d0e2a29d29a6c45100194d2e1b383c4a69346d434a53478d8e1a529a2c4510d2d4d0e31d85fd0a114d06284863aa67f09ec3e34b3189d204d45984fed82823fb299ec7c90f82095c15b533b9152218299cc48f25714cde2298036810f00ec04353358d7a2842999c10700f143f623390fd08d54cbe01180ff265d4cc60808109265f1424319532d84a60ae2995c4d908a94ca60d182ee83bf0bbc176899d03be2d1a993c0170ac202ca992c017016918be00b80b3015a18bc2b05323897a208499183f50206009c1288346a64712f412b8027264303f41a44e1f863a0fc41f982af1c3d42d63b890b4a4d31dac3229268a13342643e950d780e20bb21dec37f24660bb40388c128777177c2cf90d70fee0eec3eb89c912ca0ef45ee43bb87762f7286bc59f0bbe275c4ed8be312ca1f5c5ee83bf0c3115ce2ca8572a0d70d9c47e89d721ae0f1457d8c99048245a4076906a92df1c1c4b78fa4a63f14740064bf587862fd416e4e478702391a98ec9e526370c1c51b530f99124c3c98cc8051006171c76145d78b16109478a85d6a62f093c11853159aba2a42848c29b21214c4e0cd82eaa623201c401930f8e8e3b0a5e6c9950c7a2f328fec1a30ced42c64e08bb91de247f4858930d8ece2c9a858c3a9213a42c4434918aa3fb3bc44e08bb9213a20545f085ef10d22bdc8fe918aa617) (ReplayFast.packedGroup 6 0x77c36894cea9df30bc34291ab805e19248d55421841e50828bbcd1d1f7a20420efc80310161b744118e61095a3b0ca2241299a3a29ca069d4750d3204a40ef86c322ee034aa76ca4329da29128bbca49148629143e989c7130a45dc5c040d38a2a034a9eccd5d14894f3e5c08a4481a751d40ef86c30252105434c8a4901a61f4c4e08b8729de507a069c1df086212cc06993d92826400c2c3851d279d51965548a5528ca29a2934c5df24d12df617f844516f953c63df83f696f31dac5bc8c2ea92703b41e55439a8724ef43e98ac729132a54781c76b1e0550e64e08b871022507c3b58ac314fe4434554541f95922aac8868a80a7b320bc5ac85d50bf200dc1568c5b27c14d3e408881528c21daca6e41df81a604a40ef947496df1f4c5b78f7ca5d314e41ff41df8a2a077a952c70d0f39440641985f70b0e18c42aa949283bf143ca0f94130cda105434c8a4903be53c43e989c1177239f42ea858727b2440417841dfa8fa1a6420a866d0dba10c42599413254a161c9ec93cf25d200243ea89c71b06077ca1a9411287253d4a7b9485269e1c342d4875f1022280c0908ef683bf52240ef83110ac953f602882f0a54b19b434c92a5283f1b1ca0f52a58a1e10c425993e5254a49ba9f2ca5f158e2b2c6f48e66a54b20cc80194fd27ca5044a7a94f713824a943868bb9149a2bec50e54fd8c6218dc2b280a501560bbaa7dd459102153e64fc870d13ed53de52e81dd145d53d652d81dd14594a96753943303ba274c9528a2ea9e7246c4d654f1a86a5044a1c908b0b3e2952317d08b14a9034e09494750cda18bc36186d10a1e034aa77ca4329db1daca75ca3f297e2042a74cde9146936f652d8a5514b208c66d98a5081a700cc6de80310862009411881cd03060034069858729cf1754a72c81129c7290ca70c76b1489537e5308a550b3e293aa6eca59074229b2317c12928ea0d14287862ea82b04cca0a54db9cfa534651f94bf8bbe28ea317c62f0d8e521e28a941fa9862922a0ac12b0b0d18be0198dbd082a10c4259941f0c5e1a649c687d313822ee4a0a858728fb175473e5415906200c401282b902460fd4880c3511496506c51f462f821a1a642fd91012996161c09585150aca29243e989c71b0618bca1a9411295e51f47f781dd282951f6752948514b6280c52e870d1ded18be188862f28f70144a68541f9066532c28a926f9d024ec4a37875f15a904a6287812895ab51ec6799442825351d456a86d10d8619b41a284150d32504c218941f0dfe1c1473084b30eb61ebc3bd930b2996145493781290a2a0d445258a49297e1f4c4e08bb90fee52d42ef8a3ea4df521ca3e4ad5a8ea0d1434c926f299e1b1c72a850f15a953663c28036a90b077450d4ad5882a504c218941f29661bfc382947f09661d6c815820f15aa5214418812987ea04a40918586a90b145488085fb02aa15942c383ef01720c44a3b93e528222704472948495ab20cca658a4915aa1f544e08b87298e535e6798a34a99717ec2c381230c6d0a9610e82a504bd44262469108a99329542ef8a509f7b3ef4538526fa8ea1a64a6494cf0d8e49bca65842f168e5112a65c35128261bfc3ad8515149629243e989c117721fdc51f8ce9296949be72a926f0a4210bc5a393e528224f8c4e08ea51772532aa6ac2550735532e1a887f728ee18342b494cb01e2075c50d526f882a504c21894b3004612cc2fd81552202161c28a86370aca49bc1f2862f29a7014452494d1926e28e2a67c50f01b153362ea94a2a9971fd43fb84a912a21c9452340d9a82610c4a0f86ff0e0a529c011800901b200cc3c654c98732143c21851018bf64402a63ca6314ea443453453af957a3b149d7846484831e84120879a842f0cf419c826d042d53161b38a4ca987291c5218a4510aa28ea844ca3f147613ec84454c19946290a844d089148552fe3e989bf187e52f46bb859f147d52f653f8ca314ed52ee55581e1155152e67448b1aa28b04148a240cd819a0032a5bc061126d52d6545859f14ed52cea0994a7006d52c699d8194a95f24dc0788d76a7e74fcc50754ad806e3a1c00641d783ae1f52a55c80327a220e2a54c59f1551036606c930b09d2161aa45ca7d29162a1aa53c6ff05061c12a52c30113c9528e40894a19486527e3b08a46a93b2a1c5198cc313f9526e0cc8182a9331c7491f5497834a0baaa4ac24312a1524e41986370246057aa48ca41291f2104523548d908229c2a45ca83108229fa9cbcaa7272e2ab2a44c2ef05e20e641f283e30c75521e1cc82f100a237ac52f8937149d521651a833d06ba286aa41c35d067952069858700a8ff0884382547da116510aa3dca6519d229a2a3cd3d905e151de6e28a1aa8eb143c21a547394b24ecca38cd1d14d951be5488aab28c22f72a36cae1143551ae5208a451d2239baa34ca57074229aa6b5cab114ea35ac54b546794c20e8453a54658ed633caa31ca5f14e60e849e0546194b60e84537545fa8621fdc6d88dd4a8bb204ca2cd4590ec21d7c55e545b957e2a4c69c8ac4a8b32afc3b58ac4a84f0c4c17654258bf213aa85bc28104f6097a665d425216e29f45428a8319962a0285bd425284e35dc56390b71595515e1118704a8ab2a442ef8aaa9f533ea45465453a1aa4ecaa28d3e704461c04382848d0f19513e0988036a89b))))) (q (q (q (ReplayFast.packedGroup 6 0x546ca05800d01a6143ca098e39086212cc01280230a2a116405583452a5a54c41ce882f16b217e4a9355319c720d24705858327de18c43d59424aa5b143ca0980d31c7210c425995238a2a116436e952b0bf24e7aa90c86b0de150e61b38e2aa817147400685150a1e02aca8d941301a6105434c919f28161b4468f9439273a1f4c4e08b87283e1dac5be8ce914ee54046bb540ba8161f4c4e089c7170e2464a0f8d7d271e548453f8855150554866bb94c310aa52a2a8dc50f086212cc28a8459282619b428e80d32a3645fca96551d8dba54642e794252a560032a8dc51d001a145428780d310160de405594130cda1a648cf951b0da254742ea8a490fb626fc61f94c1147554762c383430a3a5472a8dd39901a54bae013837525d53816115834e872f466c70294228157143c05542c986e64f0a055cc79068a034c1cb92330a3a0b249c08435086219b401191d70a2a546c36286c30ac2159471c8833001a02ac31b85f92a4102ae05280ab2651546e0698345072e0b2421a851524661054a8d85610d9e3b84a91551b859210d4336851d2a3654be3f1855f1bad546e1a280d3072e147416484350cda4e0434c952f1dc2003428a85652a6238e4310951aaa630bc405482ea96f32b3c5618a9715921f4c3228b788c4317e43109526aa37161c1a18183036a29243e989c7130a546c522552f8a2a116428e952d8dba54640068e390b9e5094a95c03703824fba164c2c9086954a62cf8a80aa4f00dc9f78e8904f21f1aa92d225162138e606a85fb0b0d0b260698345072e147491984150cda0b2436786c512ce008c25994471c725464a91c51527564e3ca8bd45929a733a451f547b957e29fc55e9437a9523282770c51d2a3138e628e92332a32145422c85cf284a0d4477085fb1c7206d49f78b1a9dc30d4428e8587068650dc71cc6991a9729145218a47149607846a58e2a859319b40698345072e147491982c91ef610c401184b323ae4404a698415072e1a647708e38a8071d7c5234ee18baa4e343e989c1170e3b84a0f4e398a3a19b421884b3082a1a642c38515163603549c687d313822e1ca0f8bc128f613ac346818306860bc40289403126e1d7c71c547b8d321a2c0c1834328f60bc25e0c5150cda2f02880c66d1ef620cc28e91010c62532c2fc8bc1a7fe2f029f7d3ef006d2f06a5694b9006d0b2633680d3068a0e5c28e9233082a1a642188023092a475c5e094d30a2a0b2c195856928724e749d987d3163627044e389bf02d22e1c4358985298e507c6608b8121aa1dac32281b509a204841d189b103062bdc107892105921bdc0018478a9a7467c58d4bc181a60d141cb95170a3a19b421880230966009420a8bc129a617e42fd800d2a4300dc112951f8b060d3aa69c51d0d32161ca6982f1068654765248a452a3a50de0da9436aa3b1f4c4e389852a3733045214bc1a6fa39843ad8bc10c61475e1b9843d23ad545e06992330cda0d141cb851d082a1a6436e84311bfe008c259939106a2545ca8c851528164eaca1c87d3276227045c38bb91c56507aa8cd19f0019545e41986310baa17e4a7d95158dfe529c3c65403959624dc5414397895a0e5c8cd866d068e0d24a1180d715a2087ca0153bfa8d24efa92ed08b29ea53dc52b8a03143a29343af8c2a846308c452d4607806a181a1ccc1dd1451036646e89d51469034e28784350a1e0e6406986c50d9e31e492e80d91006207c28a950ea75f245c4c18a3f275e2e04a8a93a71525545648b9088aa2728d4a88d4591bd50e662878398aa1f516456a439981a619b41a28967004a008c63c86d30d9e19b41cc941928261b4c00b86cf0cda0c4ca8482ef0a2a147403c950f0fba02941fb82b904ee09e40c18b1aaa1f0c4c62483eb008a505405a550d8abe2fb2a85d0c327510e6601186d30d9e0e64a0c95098a3a511aa83cab3142229b44ca8a2aaa0752a453f5501a96a2a5aa61cacd0b3e2ab2a54d4a91585511e17882eb063201e2069d44701a552ce42587f6a8eb115c2a654639aee298a5beca8b15522aac5068a270c8a2df29f2c7f72866287464c8a4c9afb2b0c54b8acd1afa2ac2934d433298a287275dc7f70fe637543868a5d117229c20efc7d31aee27045db8a8681a751d406988031016077c75d86c30d8e49a441c8389211653dca7a8a550ebe20442ef851514a149a6a3a8ebb0d8e1b0c0ef80d31006202c1a887ef0d32209c934842f1d86540c52452698d8e1b0c1a884150d3210c424a93e524d2296c52e93278ebe533a934c5690c1a14549348a6f14ca29c45318cf11aee2f642f98ef110d252bc4a685aca4d30e843e989cb10a628047938a469d77077c069880324d24c9c55784151d7631bca314ebb95821a6456584fb23da3aea993c82728c549a60ef80d3264e49a29f4c6d1288949a634c8e5518de14543e989bf187e51bca32926927d2296452894538bbe328a934ca6524d229b29f4c3a128a63472993c1df01a6200c4118e558a2a530a0efca4903be3954a3a86c70d86034c401880b06a21a64a80883927a20e241c5838d07ca12b421792b92966422c0049477282a287403e8515264e4fa2a80c80b06a2200c4139501085e3b0ca8155058eb637aaa81cea729ee1f544e58853146a077450f89ff07423c9aa80d4130dfe53fe3ad94cf9bd628d20efd47501a6) (q (ReplayFast.packedGroup 6 0x52a466d8f610fee186438d8b11027e4b82ab4c36d0fed40469dd87d3138227245dc89651022205413a928124b21dac5618a7f1552217ca549010a4b32054408827515922a04555859f24b2336aab3c77510d101662878058aacb1dd433f40598da202ac34c80590a2a552c5be4f0383462c6a5becd1f16fa3c0a8ebc76b1b252df63e989bf187e2df45488aab0bbe44625bec7d3138e26144e08b870ed62e046608b7d23ae20442689501141229dc51185e5200a558e21f8f368ba700942e94f03958e2a549ce8f02aa971474aa551d799d22df27c1cf830429436e1a4834d050208ba02cc0590a3a1b44ab1851527a614142818413019e009c86d81ab23ad14ee29d8026aac71474368851524a602acaa5555fa1aa2912aa5c6772a8b146c9c6c1a30019494e34c938d15822a145678ac714e628c49e08a95074a0e8caaf89d7200e47dc9298afaa71b1a649c653a3a3c22c429c6c7db1d4e2f8c9d189c7130a5394521880f27194e8ea02881325024e8c86a906b15854e8e8358ac8a71309641ce40598b6216d401386d100b2436c0d5851d23ad436e4179545073e0eb41d788130eb614ec4abc503006d01662d885b5004e08cc2c4860d0da21a6486d8a8715862b2450c8acf14ea19143b593a3060a1f544e089c716f22e1c4c2853917021db40db90d5087e110c13783a5107e255c02c8b9ea1b71a6405586d10b6216d4013851521b606ac33b50db8b12436caaf89d72a921fdcaa593891a72290aaafcbe32abe1f6c2228ac0aabf260c5f187db2abd558612c834aaabf2b045c08ac6a803275c4ec89771b065224a00555daaaa2c5aaadc5df14ed556601981252595555e1278804aaab15f46c6555389f629eaaa8ca3f0bbe39f2aa7d19b288d553631583f48157143c05584b90a3610c2aa5c981130a2ee44e387db146232645395549945a326453750db952a3a9c54a8a2314ca1f5486d89c0aa8f140ca125545905e0acc97e83f507e2057419355438c7a30baaa0d4570afe3632a9fc0d7001954f61278704aa774bf41a55539940e2a0453e8a6318562882a9bca551ee22962a9ac82118d154ce1fa87df07dd3bde77b8ab2aa630a0c13f86968157146c055551daa3a28caa96c8292995267603c899ca7434fb49d08accaa530c4c175552789d21e2aa91c5f9166554765438a1915762ac473b89fcaa37410451f53a195922a1c55d93a11561531ea948aaaa93b0dcc189947aa91352247378a2ca91339bc7bb8a12a8f70d1c13b83f0a8f3284c5168a810c9e27daa1bc2ad07e9492e5e8823f2495502e52f939d025145468a8947899cf18fc67353ef941e3df44f95305a60a18ca9d7cac729122b029d6c2ad006d4ea638593a18c7e1d7c8db539f94420644503538f90221dac521538b806e072c1455389a5021dac561836714d9446655e910199462a42844c7f10a553bde5468ab7184a2a9a6a5cabd1a962a42762c3430e092f0606a834e966717ec01b468d89ca13a434b4345a7de071c01b41e1843e060a055c50f015610d2069d0dd140102ae287851d01a6504ca8c80ab0a1e19b44b384b30a2a077c22c94130d9e034c20a8699068a200c40f8b1b03c22af45488aab1d8a47b20f0c1e101aa161c2ea8cf127510786a2c86211022291c2ea939f27de06d40f0898712364222310d3ad157d0d16055850f0cda259c259851503be1164a0986cf01a60d1420a8699263e173c28a850f16664eac9c7945928f6352c3108bc101aa0d242c3834f06a21754107868d2751352e5628c2515552f065e083510a1e14549d5947b275e275c6ae8e2b27612f061a48e0b0b064e7c9f74b339c7250949f781b51c160d446a5468d8e1a2ccc7154621a7aa191455f94371585077e36284348157143c21a851d001a02ac34686c301a6143c0ef94130a2a158471c8431092a4e04336851d068a105434c919f178217e49c48347041e292452287d3098215a477b862114953bde30685150eb6509421d8ef70ebe2a4a77bc9bf187e150429e811f138e24643af90b51252446423246218fa6271c6c189c110d62ee477b8a468157147400680d3015619b40ef850f2702504c28a85612202116471c8431004a008c1a2919f271618849d093d3905e2d629d0c6990a2a143c2b08e39073a382c9f794250eb629243e989c7130a290c9c6ca451a7228ea9c5c50f2826548c06951018a2a116471c851d22fe54720efc51d001a02aca05868d0a1e10c42598495004a008ca0986c70d8619b428e80d3068a105434c8569233e077c71c9101178213042fc8633271205741a3820f14921f4c4e089c7170e2ee44358d83293a4e2c5408a2d198627da9c5d3d30ebe3bde7158d590e1a03cc3ce86f10de608fc325885c83bf14542878699271a4e2c3e989c1170e507ca63883103be0d441a3822505720fc417a938f1dee1d7c54194c31aed3bde40893b10be63bda9c7d38f152d3bde3e989c71b0627045dc85df156229ec5068d590e1a16a477b41df8fa627045dc81df2a02530c71593a0a987530c5415389aa36161c27583432711546e34584e903060d0c2c354c78d321454287938d0fa627045c3941f1772531ca8d8cf1159a2a0ca6190daaa374ec4a1c93b48d1b147400680d31016143c21884b328261b0c336851d273238e45e085f90b0e0d0c0c1868d0d165092a05c66d0a3a) (ReplayFast.packedGroup 6 0x235c83544498ee6112433f4177a0922bcc897411b92ea23948248865161e231c57b811b067605dc19c55a980b21b6aad3d19b2b2956964e089c7177242cc4c2912f244a5632ad1d08b14ad4e0eaca8e4727055686761880aab3f01840a5559d86c23bbaacdca552b333bbc851c5a92145565e3be82ad075a4a1c1fa559586920d1c0679586ab272ee48599576ab2331bc5364fd99fb2204c133827103c5563e39980ab2b0956362f185e515ee2c3c2d2836b0fed562e0dc8775241d5626254865eab0f088c01355858e66121cac1c5b1097d48064e5885313822ee41b592010fed42ce5dc89750e4e42cc96d55818c7a27044ba8427138e26149128bb9170e203c090867f09a255feaba8872aafb16cc4119204aaf7129c3f951f586de47d28e3c5a3238d48d61269234aaf3336c2cf8d9f1ffa4b843fb5577a3ee444aabac5f315ee2c3cab8c5a9204a1fda213c4270e4e197a477c84711de32f440888150ede42d477783a506e155067b581450c39521e266906290eb21d483147899382271c4ba8bb9130a47243c48db1199e2e0491290d50486129407988b4a41b25d45dc920ca8f7048ca2ac0f702bd512e13586f6a85f06448e453e9860a0c1c4f053cf94b21dac52d4e55890e4f4214ad3cf27d1016624482951caa1cdc33b851b00b250860ce931ea7d306ac58b8248a79f096439b81a31d86121c95c405980b21b7272ace5514911e5e5238a45147e33b43cb53c1948e28047938a369cab016472a538b806617ec2094059852a12243a0805927164f0433b81ab03462c5c95c8249090e3b0a9e0c2950e820164637938f946a290c6f4955ea7170a549c5874100b24fa29c5c7410b66221a929c5a90b4e32f214ac29514912da60d48b690ced2d5e3358b56a35701c4179518f898e13444d38983170144667de8dea964b08fc45a46698e122c9214ac6690dba074434c82950fa614545238a43147630043b085f12089239e4e08bb917c60d7491f870911cd0a5614a8a349373110c5c04669891226e4334872f2a953b86424892d1dc1239e4739421066d26e614a86690e5e1b4424489b8a08b11144e38985102630bc34283a7075246aa808c35d057e0cda7f4c2ff0612278a7c3c1b9208926e651a89b91026280408b8a1a93731d6c4dc87009dc3119c234849f09f919a614a86d10d3219a23dec35f06c20cb47c38eee8cd329243e989c1138e261451a8a01148629145c08cc121aa110c21f83a91e6e0b1c4d944898cd202aa14ac0590cd61ef439c8ef509120a52697c3512025347e1cf93ea8913033c8cd943b1a3d0a5602c87bd1dea1cec39c8295091229223edc3ad006d122606787090d321f6c97e84891a3f2df42ea8d2e96fb161c37e834c89131a6424447db8e1251b45be8833019e3b8437c86fd091a1424a5185d50a1e033c28a8b13069a0e7c08088130c6e1f6c68f876129853b86a6685869c9f1d845214b7d8b1250dc3edc7d513822ee43f98ac3159a2ac43b087da96b321ac37744898912292a3edc4fb1aa91ef614a94868913162464d444d873e517214ac0590cd61c2434c872f0da21d0c3a887b10f6a1ecc067844d25fa12243de942315fe393c03b839f075a00dc300829527811ef628785d50d321ef42fb911889134bf406787db284650ec2448afe8fb7143c3ed851516b22df23edc58902060fe417a942f13822ee43f98a4a889b539c22647bd8baa1a64808444d819e1ecc3d8844d2336508ca1d8349091303fc1cf86371fd11136287851524a501660558059089a19dc24487bd0fb6146c8c78b1704920e0c01384871dc1463e12c94512a8209223edc6d10f5625ac38047bda896200a3ddc381162d113605586772ae21b7452486d10156016433b848912d645fc22681a102fa2c5c401880b0f761eac3de8383004e12fc23f87db073e3fa628a881527664354a2a47db869e0a2c8c7444d8da201640558677091225ac0d682592396539c2264489a46606ac58b444d8156016433b917f18de1b4434c81ad04b23fa43dd87ab001a1f6c4e38985089a12241cf94e3102512260d6825312d651ec06a938a889b1224275843b089a4f3c55e93b3271d55ce8cf822b0306123438082870f19016602c95612ae3067458d556d8b1252ca02cc0590db95586055867683c30dd470581e0a8f725acab081aca1af0c4486b40598156552c02c900d1fda1b44055947b0ced55ae3ad8f96a8f725ac380875b10260e7ca1fcbc1006d40363be900ca86f16c4a1f53bd8aaa4a6a93fd27f03593fb6246877b0dfd016602c85d50da21a6428a956b1fda4eea92cc3ad286d3fb628782958596175419592590bf217ec9d78ac314222af453f8a8f277a00dc4e089c7137e272413091e1170e2ee44278c3f111609cc40888150a7e0e7c08e90b510ee0a540498fed0b522c4438d87f506a20da4536882f062251ea7f6c5250fee03bc01d8064852b2a3c29f811d10c623d443688af13ea0c2400883ab1e423fb414a8b10aad7145402c86990baa143c88c53af8fa626fc61f88110ed6440288cd3af0fa627044df8b87177230fcab58811102a44645618a7f14562a3c13a876f0a7e09cc08e956d0b522c44ab7c36d212555b629287f700c60db4588556b987e20443b59118a4b31f4c4e089c917c62ee44b28811102a496413a876f0ed62b0c53f8aa91b3e))) (q (q (ReplayFast.packedGroup 6 0x87216dc37b292d087610e80591b7e1a642b482db15664e6c55a8abb14fa1f4c4e089c7177221ac4c28cc1170234e486a827109a210fc090826f10e62304490859f19b61fdc38d87190f7a11e4a25443998ae572a16dc059043a56a434c856908721f4c4e089c711ce36fc0e887911382271c68a8975170e2ee448c82db1b7e27044ba8d15084e271c4c28bb9059622a47e187890bc6179485292c319b62af43949524915318344e089751a2a36fc6818caf030a09144544439843a01646df95a903a21e4434c8cdf1382271c21c88e792ea26145618ac9150e572c6608b8121aa109466a871711cd10e64e089c712ea2e1c5dc89191a2a2bd416dc2db1f76167c5168caf12fe10e257ac9c112ea34542138bb9170e0cac1658af50f124b0c2cf8cdb157a1fdcad284252bba42223c4caa90f122aaa57ac9c112ea2bd47ddc713195d2bd64e08975084e18344e3898517722e1c2b48abd244a340c65782452b022f84aba8fba91530b2c6df81d113822bd44548d1594fe1e2454048a9938225d465785a9138225d421389c7130a239438987f1157a296c65e88612b0248945a688bf115205e40ca82c5066d2bd65dc8b871b623454a2f8a81061e109491848e784e252bc45a45f1859e250a21cc7130e4e2a0421285a919862c3c42c892b002643f216dc975170e2ee46d887f7150228b45a6842505b614aa10ec5d500b21a6410e87090f621ecc39a8e4b0872143c55d8a7d0be21f4c57a8aa6887308743998e4b0e6a1ecc3d887092b66016434c850f01be175421c85f10fa627044ba8bb911ce572c7cbc7f3247e537a473c7d3138225d44e38985177257047e187f50fe60d7c4738aa9254e29ea473c5e30bca167c2d1952514fd17c6a1b86310c6e056428a8564843b143cad980592902295c55d95a91566087405585d503a21a6453e87d313822ee47cb8a29057e0d746a981d90b124e4c4f99585004e05649828555151a17c4473880f20893e5ea4095b3043a4ce42ea95a900b2570c0559585286e009c98f819b1f2e053c98285152bb5520610e80ab0d32143ca4095c1950e2b0c31e8d030fa627044ba95cb048a2e1c21286df0f2257045588eb91e9352bc7a455c1950e2b0c31e8d03048a1b7c3c895852b76009c25480df1e91520634c94810fa555ae0ac8026a90356cc10e93392b52074434c89c1138e2ee44c294812b8255aca6f851d138e26144e08bb9001a3e5c08695d50bc642942cf85a314fe288491288692bbf25fc65e55d593822ee42b48aa914f6577c15f897f2b02239aab5c7f70fe6091cab555c1a67202acac280270a3a037c30689bf138e26144e086992baa1454ae082bf2bc726c4af0c63d148557065dc8b8712ea28ac51095c1144557564e3898513822ee42b48a4f143a2964006897f216648947cb8cbd2b0204345f08868a9030874ad995a92902147434c82cb1f86270499c81d12bbe177caea85152a0157564e08bb90d324ce43fb8351001a066c175830f2ba93e5e7f68f96abbf25d45548a7b001a18f4859842502d232bc5a68729032a22aca5788649f8727045dc8a4f14aa537c52c8fc32bbe1fda99cc00b2671577e39389c1170e293c52a8a59084a569429595dd81de4b82a40c51d0baa50dc28d80ab2b0a009c28a800d29021eac3d686310c6e05642b254819fda066ca40814f260a576e2b280712481575645c9463a8c6109453155c1884a18f485992250be230c496d82452ae93e5e01b877d29010e564178ba6843b56cc02c95a90d32087455d83950fa627045dc850f00b2295c55d93931f2e354c514439594ae08cc36f87910d32143c53e87d313822ee41ca8a291aa648fc8fa85a722cd0e562878a570a3657541ca8a6a843b143c10e556b8fee1fcc39395c10bc61794ab58d5306c2549451555c194aa354c513556b943a570452c421d843a292c34c95a90fa627045dc851b263e0ac4aeb83512a361fda7cbc51b2b520ac428e956b29be00347cb95d70eb60e146f5556b9a2a5762907c2bf13610e5628e8cf32ad6003210ec21d2b6656a4907851d0baa146c1588395105e00347cb8fed0f5a1df49498636872b0e54aecc00d2baf0664110825ea41f1a64aea920f0fa557560d282b100420094187882f168e55fc17995d18a3a01e2907c9c7130a146c34c851d001a08847cb949b0eb606d4409920f29b90876ad995a90d32162410e95bb10965742ae9c01308d5574634c87d313822e1c158858927ca20bc3fb83512afe51dcae68a7f145632c44fa55cd8c7a250a315c1550c564b9c9f0557f863605741fc421d8d32212c2b486992b5256cc119860d2b7606941588d1504be08747f68037021a5734ae7957f0fa5573e52c88b914d957364178155174d55feabf9441a882293aabfc9c7130a48944e08b870fe61c9cabf958117c156ce2ea80590d3256cc3848e4b0a1e033c3e989c112ea2ee4ae695cb1575573638487f30fea16241a88b7cab972b0c9538a86ab93033ca1b8b7d2b8f040431b55c5890e467aae1c5152729570671e9524ab67146cad987010e0a1d6c2c28813073e0d3aadfd29f090e1c1294fd29f004d56f62bd9456ab77452c54355858a0a5612ad8c37b056256c2adcc51b0a3a1c04adbc22b001956d61118700ab6708ac98f55b18446069412f55af98de29caad6c9d720d655de1d19576ab57) (ReplayFast.packedGroup 6 0x26044c389751772259466e951b0f79576e4eb8c4328a628eaaecd5d928a65402aecd0a511d21fcc39395d59c6e2804ae1c63d2b16570cae9c4431621572e51c951b1a15571e2128db4ab8719fc3b98b108f7b429447487bd1ff9570602c95bb8d9e2902ad9c147013d2b56a37876b15a956c62ef8d18ab5f56946745593970e564c29153c7884a4f1aa70c0590d9e1a6428a850f1476290c6df94e1149630bc4c0897528d6433451c5593ab26149aad4c76b152156963b58a80ab37260c617559984a609641fa525b8e96496aac9c0f112a551fe2828b468af72c5c2bd873f28fd56462718492ab1f2f2c405867704b20e4aac4caab028e27daac2ca39143632c44f25581894a562242aca5914ba294442a8a5aaafb3bd437c85b50192161a5b4c30f16d139e63228e78aaf312344dd5575824e04c405a5271a8621fcc3fb92710e3a0d5c538542d861e50b2ab3ca5d23b229c2aabc023097a2de2a92ca87196228caa5ec59f1b561fdaa40c2ff1369519e53b8a8b25862a5aa31d4c71591512e5598ca31519503652c8ca314a14eee53f954314ed4ebe53591d914ad4e960ad8636a6fb50cc3fa53618c324ada99cca972a02299445c8a50a56f29a445c8a54847b0d6411e8db6a54f2c042dd8b15100d4a8611191caa50f2c5c3fe82af07e1496e2dc880290e32f84438523b861e0e24a4b8b16a4634adc8bd4953803e254c2d6421d8456060a02cc21d00b21b5a889cacd14ea3edc53050fd81fe0404176508993ce27a445c89fca08b2a4c4208a969f87209440683f902ae304a7ddc15b07293ed69b0883a9f1b1cccae24f61835e05fcadf4f49904633da74fc2770f8d34e63d995c71825345609a8f8c9a0b0a041a44cc786ea4bf4a1b8e4c89d711fc27584be98af0ab43be928696f334142c344eb8f4a13aa3d5ce4b0efa3a7a3c4d2fd075a0fd221cc00900f1069618781a50405087610e8a4884df22fc135421d9486087434c80592b5236fc0e884390ad21f4c3b5826f1ab910e610e8a44859f2164ae9421dab520b3c21c821d0f12297c68e95ae8f131cc428d8789162e14743d5800c859f10e410e80590d320b3c6638ab2859f143c34c82cf16f2315c52c8d1d2b21315e3988b1b0f57200c11587ab0e012de634c850f0fa626fc61f89c10c7a0b3c39888110eb6145437f880b297a250c2438ec3194610946818a2313370b4c49b42cf94861f4c4e48965059e16cc58b82330b12204440a8c1b0eea31bc4cd8d1d28c5266e52a8a4f149a3d848b09112887310e4524478985621cc428d83810f1110e602c821d08722902477c35305f60f0a21cc515087255f49d944398c7a55f434c87d313821cc421c88031016250c3d58e610e02121c12795a1004e0e0c3bb85df14a20afc511477794aa0afc51344398e622c5c2bd8e612aae1c12167cb170e6256f210ec21d08724eec34c8059043a10e428a8b79274a36fc9d78abd0e261f4c67e89c1137e25d45dc8cdd0eee36c466780f311de0b3c4d8486f81da48a23bbc72919fa090c3fa44398a1e10e2396d2fd2b2910e621c8a48884f109431e897517722d34213897f23ea062c65e8861086e11f44a182c3108610fc43744398dbe087402c95a90f221a6439687770872290436f87770c7a266c5308a33057e455a4cdc6df1836266c5278a210fa60afc1ae89c117722fac47290b31aa623a440a905b1dde230407880e705c6062c10b499b8c7a306c2128d030fa627044df8975170e2ee48598caf102a1ca462b959914391dde5598a7f158628ac3e989c1138e2e1c5dc891912fe47d4408881504ea09cc65e899b0eee134c26492a088731a6421c8cc78fa626fc61f8ca31f6910e636f87910d3218f46638a87087228cc2128d03032656ec2548f48998f1a6466387d31382271c4df89c917c626144b292251472205460d90b317722e1c4ba863d084a340c65782452b26315cabc8a26998f1a6466a87d31382271c4df8985244a306c40888150eb628e41cf8975170e18f42128d03195e0914384959318ae287c15a92fd105e4f841a383f50a0608a49494c5793620b4c293472d8dbe087402c95a90f221a6462b8cc715862aec543843914c218f460d8d030fa609144e48965102a0e7ca33905b1a2a251c5588f610e59331e62b821d00b256a434c8d39198e29fc52c87d3138227245dc896511d2204440a839f04ea53741d48d1529522aa48b687f69a730b2c34c8a7d14ae1f4c4e089c917c62ee44b288151a3a0e7ca348d15154e3d84abc4d1599aa337a663cc570596087434c8c1b198e1f4c4e089c713922f8c5dc90b3130a259491288151a2a29ec52788e924b5345640a90b3177225d431e8caf0e52564cabc959a998f315c10e95a90d323354663802701be306c40888150eea0e7c66f940d0c7a1f4c4e08975216632bc3948eef1a29331e1198c1b102220543ba839f198e345468e8a630fa627045dc90b32b3134565278a4d0fa6564c4e04cc78562331a66fc2b5061e20bc5a383f099ab1414ac74cc7861e0e1441783f098af56a4454821d102220543ad839f2b4e008c9be4af586e648ea473c78715e625fa10ec21d149122a639a95b08f7b178c2f290a524b632f4ab388128f13088c8e595d884df27044e3886b130a33045c090d504e21344137843f024221b449088af198e05cc0de421d8a1e)) (q (ReplayFast.packedGroup 6 0x20b42af8efc91332264a484b5b86ae0afc80d489996b601fc414951d05ea28e444c8313063a0c7c5da8a4128ee4494afc863d2a86288c6918a0891332d6c414807f1132154c3f255f9943a280caf889e6a24b28ac50895f113e9226651a8a4314822d6ca8e8a3b0c7a28e4414807f224a0c64a3b8898a24b20a403f954328ee0c5c500869f224957c617e864e9c4f0ad4105820d02fa4b640d883f904b6389aaeac2b5041608340be81cf050e0a143e4862d07ed550e31e8898a0130e8480d4899a0122262a8ecb5b00fe4e5e41487e6a6e329f45108a83138a281a2eecac3159a1a6c2ab85dca52b4e5c5584b5ba52a2d6c5618a7f1566540c6d48abea52b292ca488b5b94862d6c51f501b85f201846b5d01b20d52d6e28a8b5b1ad62d6ca5e95d496b757f45ad831d063e4e9c51f94772be254742cf95f8913318f444c8b23084a1a7caa193710cbe1d6c94a4b5b80fe2d6aafec07f16b9576602380f900f12c2e4088bdd13ae1dd41d2893318862c2c8028edb0a7952f6a5e95d8a22b303c88a4f499e924e9aaead5d514ad56c651d95b1148157ee25e84b50f95348e1ae8d22abf3422c52b8f498d3e3d22af8d08b149d383e70780acaa971ab4507407f8a1e01faa87c19117e951ce5468a2314ca28246158a909b2728a43858a2c9a73096c402407f80b201fc69c8d93103e16cc67b925b10061cdc5e58f6781f60404209858709ae18da6c9c07f00b234e428a8c6d0d9e1b4c34c8d9329ee4e9c3b0908b14a2280c52a8a4d088a177c27d829b134724ec4d187a09b2731b436784892a1e1cdcaa54d3980b201fc7b38d93103e16cc67b88031a7209747d18ddb07261d4c93ac0fb0202161c31b848d0a113e8e67b85b31f462e6c59584b729962de26ddc3f927ae049c5fe4d938a2a3d9c03f80590d32364c36a8a4328ee49d452087ef1b7549d655f8ab70c7a49d26c9c07f0db2364c6379472a3db29ac52b8a2914fa2a9c4f98ed78742194a6ddc5691b761d84af895eb2bea109427d91ed19e629426ddc7912a6a208476b870928b236ecaf555f59afa2a2a6ddc63d084a46dc6dd8a8aabd729dc6128a7aa74f422c52c43998f220e6452b527595264ec49d38d1aa47735bc2914f498c7a422c52792752b8d364e03f80590db220746c98f490b6634e44014d9380b201fc36c881d1ece1a64ad1863d2476422c2c48a5114aa481422285df279e364a91dd08b14a2293cad88a549ecf01fc02c95f72bea57ac28a8a4324763d9aafac0592bea01faafbc81f0b6633dc4018ec3096212dca659556a477208491d8c1c9ecf3d9c5288c2514a957d6ae18a46abe7177c82755f194ca309453455efaa6a20841898389183a2c5caf6c25b05d557ae02c807f2b861b62af4ce671555577640f8aacab8720749b48b17262156ee53f8ac32a0636a25c4ceef102501fe03f8a4296af0bf44f2407f96ae01645c486d300fe5062ad5c82d0abe057418f92cb00660112acdc6d303b9564e8048c2ea9c30a140e754438ec22b32865c761156d376625e87589a97566c51d4b578a1e14545ab4c23984619fa5abca4b16ae01fc34c85691a96376451a4f3589ae12ac2844dd9a8b2291c306944d29c2432c5224d4b9e6a51646a5870d288628fc8658dd914ed5386548881110263bc48c7948f875221ca865c64524ce26045dc886b1c56432c3784f3595264ec479a4b578a2a01fc5c48b5700b21224aa58ef5148e28d43b08f9519e628dc58d90f7862649827cac3190abe01c40ac936c96af2e2403f8059148e1d84244954b28861d846798b57062629946f48bdd14d12e265c48a4a9b6b094c12a82f09afb1094aa18dbb13021c8438f95929713290403f948e8bbb2ac454b863d159a109422284fb209e35f45c485dd0bc22454489897516a22d3432f9543048a3e523decab7156a2a9c6768a8c80ff290c03f8a4a823728d451d8a37188a28fa03fc50f00b256ec02c94e10f7a145436786d50d3218f403f95c3023629445018a4f149a287493a842502ee0bdc1b38db5200e45e42d395ac82371b54ad594330c7a20a436f8699084a5774a3b811b11464dc42af89d709da43dc9f255dd9412299451182f7057e348aad5ca071442298c4ca82f7074256aaae1ca3500b21b54a7087bd0a2a01fc34c8a3b105228e42138a01224b11146f4863d13ca449448a8913123a28dc4ba8b8716a230fc4298c7f02ee337407485452b85109e2af8c4880ff18f402c851519aa1b7c36a80170d3215a4aee8a511406293c22290072bce28742138915127a44942a089e700fe3d6c0ae855f0169579e1898b471831577602c851519aa1b7c34c95dd28ee53c451d811b8c7a1b5434c8a39084a401caf389b1023624bc66189fea9e320a436a8017063e05742af80b50c72011409894f08237109431e8699224a24544898975170e2d4461f8cdd0cbe148caa1958b194616a43f8880f0235579e4f189e1057e06444d88973169957761898b472bb957960ae855f016a011409883f2abbb18f451c8c19884a0bb41758051030a3062aedc17d0019576653593951a3952f6aec835707422f74a5e8a76abb3298c53295c18b3e56c23dec0592b8214543de95d594a2293c52a94df2b611ef651f87bd2bb61b5451f86992baa24f4aec55d58daa18f451f90a511d21a644ba8cdd2ba91ef631e8a3f0d32) (ReplayFast.packedGroup 6 0xd747104e2390560c7415a8e5b0c1204d47114ad58c8a18f42ea82cb15aa500652b8a5b2a261b3c88c4ad58baa500456a85d51bd22f749fccc0115592b5631e82cb15aa3e646df95a30daa583a56ac2cb21161b5456a8abb297a2a9a79ccc6d256636fa759c7c91ba7374c3e14dbd98d217546de8aa914fe2a3c52c82bf1d663b3c45188c912be275c5ca907d1e7252a47fe8ac29e734acc6378abd19da2afa759ca590baa51c26decc690baa3acc79c8dbd1edf30045494dbd9e72175480a8f6f256636f280ac5d527f13ce62ea8f39281a24f46e289429e7331bc51c8a3f1e72292a759cc690baa3acc80a95139802297280acc691d664052a78c2f913c940562ea91769e030c846fb4eb398d23c042ea901514a22984527881d1f32295ca06893d084a1a7c68c89751d6540566348f010baa0b2c84586d5202a583c9a7499586a60afc5ff899513c13e663678f989dfb207436a8efc9edf2974a6f95369e031fbc16595fd0baa3dbc79c8f00a80334745324f6f8baa3dba7d1c6d50f8531a603f8a4891333e8c63445e195961914563863d157219243238aaf159e0d742cf87f7010a275c4ed8ef51266259406f90051076226c27d85e0810b167c1ae82bf0fee22644eb8933221a105433c818501094e76a00939d1801520e3908193169550065578f39159e31bc56549598d42256242fc77110bd462e84e918a81bb002406e4405903e1012400c8011c254b161c392c4a6d31e44a41487f8a1e21fa641c82326d2377c988494b904e252c6418b9a9de71dbc7794d7d8d6235f2997cc632801389e4178e26a5db0084ae440dda5da0372202c5590809331ea788d22825720bc663404b8256012a979c22b25e54c8e083932e9003200499152d1804a4b4288bc69d2449315e356911680af0b2c02b41bb8c9206ea312c62518ad53762fd957ca93b0eb4a4e54878d42562a1cbc025072d4d6e005935a8edb19143b65247857e491a3d5c0210f55069615781a4a90719eca2c5275857e520a8a4c3df2291460e24c9486891700d424550638932418a091c1232305454e2059152a30b09748c24f39857e167c79c8d528bc332c430b861d0bc205227f6c7370ce5135e2f0813f0c3106ee3b281bb0d010e663978fec846300f410b407f8462135c1cc92750a2a01fa93ad2b3103e16ccafb8cf71006376c93a8b0080ff08c41cc92b309ae537426b823107324acca89807f2c2a585c26b823107324accb065617949e295452895f314ad5376a6e93eaac2b1cdc3389613a94e19ca14ac737052a19caa89caad14ba2a4c6228a70aa23146c5a153bf94f629dc6768a80a50f29a4b088a6e9ecf29a45378a650bbe3574536439984620e6441084d72a250e6611883991e9316ccafb8cf7100609747d18ddb1ece0e4a1ccc4d704620e647a48c6d2a253d26118807f0fca1f9c401880704ba145426b87531b76376c18c85629b770c7c2b14399846201fc2dc85bb07322f2c75843998462135c03f8399188e3d246dd94189e933bf492e4399846216e426b83992bde3b0c40287091b7e28e49df8a4728b237ac8db8a548733162426b823100fe51dca888dbb147e50d49438f4907314a1e55b8a2f13f239dc50a4dbb962e54d412b825b0b722e6c18e92871b760812a88cdbf09ae291c8f694592a22293c52a8a5b2c231c2c8db551189ae5442b06cde927d5135e118807f103a583426b560f903a583690285b32c1d135e1188c6f2b86207426b85b319ee200c6ed8c13020203ec31b850308253e6640e8f9889af08c440e807f2c1a583c637881d1006201c60987470a3603ec3f3858708260c84ac8803509ae4cf2b07c5b90b762c5c609880504aa3faab06c5152c193fae7f587caac1b08c403f881d2bff158c3f2525b96be1f0a7ccd25b0e823ac27b4ca39143628fc7cc89e491f722e447d8f68a8cb1ab43528a149a97519455542318a2a01fc6a582312bfe582e4168baeac0712c433855ff947657fcad755eb94fe57ac541519983464662affc07f1a962d741184c0f897219c244ccd53181e32c2118cd4b113208c45258a352bfe20b45e39484abff01fc88c8a35148628e4a3b8a1b00fe348c416835d13ca291432287cf11ba11c45e38a00846308c451d55f9a9422aa2118c2312b5f28fca50d4a119d1550ead78a7a8463226403f91191486550c1188a54aa8722646a5908b10562f1a6a5cd4b14954466afc9600a013157ca194d4b946a226408d90091a96446444c811b2012580c6a5c07f105257fcb048a35146e38d46a58a429c6b06a418b91989a9731fc71a9543148a1f34500876b0d5a352a71ac3a106ae23f44eb83c323b2204c14687091c6958262af83190fd9581e030893311ae330c78882e49f6f3edc5155009a012581651a91192c07580c5214fb79f6e28bab01cfb7148d515631b94550b0d4026804811aac031cbc3388673282641fa804c07f201150ce19087ec96b70e845ad500990521f942af8a3728ee28d4a198a39143640244f255ff8e5e19c433994130356068c95c55fd94aa537c52893e50bbe275c621940c95ab28d48458ad52bf31cbc33886732826069c0ce92b8810b111446b8c4311460b8c65185410c8e192402d811f010926be45e89aeaa87228c3228a44aa3b068c5a154a7a826406ea53914f0e093bf619087e69133292c44c8a429a47)))) (q (q (q (ReplayFast.packedGroup 6 0x313c49e945287331b3c1cc872f2c0220ac36782b51e521f2a68fcd1f2a2d43ae4998cb09a3f1f44042829321064bf468f9594a107420c58d508f819e3bd2841c7392b8940560d493b6852728ec1498a43147e3e666d98a449f1b550c53f4f61a02a4a522eec39f0bb939a67348a82903357a455645dd8bbe516440c42938fa2021414985dd1baf2c6c675c22b0ff24dec3bd803701aa0d347c6919a8ff31df4114937a8bbb3e643e8808505262c6c004822b210620dc6759573030617740e68285050e2c4a2eed48b0e124edc18b835105de375c0288c49252a1fe42ee8aba99d71f4404282931f322c6c84192950456066c0cf8f61253e12c46758b3ea10708ac004837f23464ee41a680cf1602511ca288f60a073008c81c50578ce619d425d954f207300843aa4fb1834608727ccc7d1010a0a4c7cc90390d9e41647d8800b03462d14011943b06fa033c94f8349044a0ed4019849327b93ec682c8fb120ad416601081ab1689415e8cd8027019e436a7d8c7431f6219c281ccf992aa14056a2c8ce89f330a4c7cc86cf0e5e3c0c3394fb188564c7a7ccc2930fa2021465c8b1a9e9b0c6477b4e358da638d277bd19b233a0bb40d58071004d32e60d1822b2ae61cec39c929e8cfb19dc055867285270a4c51d44d78d4a43aa149c293147219f45158aa914da1f440428cb91dee2b0ca818c9913a247845ee827509ad3bde3ad8f9928b21cdc37f8701090e088c58b92f8997333a4554467d85261f4404294d30cfa1d6c3b0876b155a2aac39795b88cfb1f44042829329a632e451c8ef714ea287c3ad86510bbe1dd43b58fbd1f6229bc39783990ff6403437f8701189e00dc20a893d021a3ce4886853d007224bc33e8edb058226c277bca3929a63bdc3b987751436135e2ef859f19323db44eb89db1266310c4b290051fc2135c6dc4ef78fa2021414994d319721d6ca2186cf27fa39443fd872f210532e63ad8f9928b21cdc37f87012826088c1158b1c90b3363411747fb8d9e06322d0cbb90ff50a4e50d8f4d1dee0a4c5328f4d14d23ef467445778b420f060a18618852740547a6857720722a3c5458a930c7a1a6c3b084fb236e1c2438f8721052625dc65c8858852725844d387a105260f042f285e315ee55048ae43c1934e25841e0861a90b3109427d869b0c7a25dc49988d7122e2d346bd846b031610fc29185890b423dac4058cbd10b20d4441d92d3002540e67a690392bf1411609f861a878320641e087a0a07340e480a8577208a1fbc34d85690ec257d2822d0152be640e67a68a46a02b3d34af547bb90061eec40245779e9a15dc5158a29251a28ca2bbcf4d0fa20214195857727553766434908f197915de94a948b1dee15dcadd8abe8aef15dc82245d38ba637627a6c7d1010a3d34585c81d22fa16e42dd92f7182620122bbc59f16162f7482b811d0aee2582585cb0b200e2f746748275186d3d3650d8a4b14723d34a808a65151a36ac64c4f4d94723d345359395272632644eb8c4328953d367a68aa914da540c64c89d7126610948864f4d9e9a28fa801c81510220e7c3ad8e9c9e9b28dc585c5df0b3e2c2c64c4f39891e56da312c625148657bc6ca4e55a08a2a326cad491149518965218a3900fe17e4189882d0bf617546ca8037262a0ab43be862507f22d1c66a8e249b2b01fc2fc95ef0bf617546ca4e27968e0fe26cacd950c7a29026caca4b148200dc1568ca3084a1a7c49e95e71b2a25d401185050eb651ac711ce4b27c136f62af804498d352345354085810a2922627c59f170e2ee4627910c958f06a48cc81cf841a082413c81ce810b02142f08a43158e28ec03f8c690baa4fe2634d5ef1496493451c8a3f0b3e56c2563c07f0baa28745638c01145d2b1e84586d51c451786801807e8aef310c7f04471828e40e2094d1d9270a1fca042cc690baa116c5608a5f010a17ec2fc803700b204a4238863d0c8a2ae4563857718022b2a2bbc82f055a1cbc3be87c288e32a5480a8ac08253116c6348a5f0baa04a2042c45b14be2b0454a8a8518d236f431e864515722b1c23883b90c0e0164042873718de4424a8a85771ca902163228ac70c7a2ae45578acf0bc21cbc0424dbd88b6297c5428ac1273a11c6a05845b98d21754165845b1c4e11c452c863d0c8a5002238c5fb0baa3d345218f390f9a18f43228a3908e2300452344718596388423886cf22322912238c01505962aec54689f306ba328c49e8beb08e236f45074fa398022ada7a6c5d528e21754165863d0c8a45dc7a686cf2232518440a4e2798d2116c2fd85d51c4e29fc52c82bf136225cca388fa3158631b49598c6f15662af48c38abe9f4720b453f8a59057e26c446988c9172a0d747d18e2113ea0184661847105be109450882f51bee2aca7d1ca5906ba0afc4d889d1157e48fc40887f723ea426c40a84a90ece3bba7b7c6d52865389e63485d51c4e2944165844528ee346a713cc690baa0afc9fb8a3a9c43348c0ae831f0abe1b5400b80449b7b1b546a9c31d1c4e44da56ac2ab1f45116e63485d51b7a2b5452c845b1e7251c222dcad5151e29fc5548a590baa52a456190591aa6275c4998c43221a116c29e4ad58baa0b2c31e8645280218f456a8e210baa3dbc56a863d1c4256ba9fcd4a127f1388663785d5059638843678e232115388655d93932896) (ReplayFast.packedGroup 6 0x3e7c2da9437056239641288b2d068d07ee03f86d5010a20a401980d5163a049c0fd878f226a43dc31b87c10f92095ca1b50f78a0a189c9c541fb810a01fc58e839f10521b54209917f03f6392c97684ed0fce420e17a8e559476292c51c8a371486290450d906b088a109434f926a83f7021403f8b1d0a36021403f88290daa1f9c72a82b103f607cca1b851d1c724c7c79c81829cab02141cf882924b52c7606a803310521b54804851d2842023c3c781370fca18a4316952d271612c43e0444d80163cba209c07f010a104c2fd85f9006e539c397900c882701fc36780851052113420980350a060ed428e90831caa3e7c2d885b5286e2c7478250838a061b3c41490091f3e16d4a1b8751056239627cfc63728f6057c08083488827021403f844d082639547cf8037210616c42da94370a3a2c72841c8290a3a420caa2940aa11f14741128b18a107466c1be850522753e7e72a86cf10523c1619187e69cab1b3c6dec8290abe1f92209c0851b7a1b3c4149009002a00dc1558c151caa16d406784129cab0aac3678751004e2b540d391b5040d36f641487fb2826146c63c84310a0a18c42af9454889b1b3c0428829006600c43f2844d29221e3c2da86270ea21f02226c7fb0a365084a098c7927b901fe04287d1089a116c2f08a1b00fe18924e7ca5714b229744208a6080ff02143e8845b0bc2286c189882d00fe17ec2fc85d51b7a00549308ac7250e542c72a89cf1e0a09ec9f383f902b63bd2782c3f307e2056c13e82771dea1c024e7c3b70f1a273c1f84e55968e0e142438739257136f6691831f02ba157c02286d3002d369e18f815d1b79328607f83f898d320b418f95e49313088c77a87048eab157c7df86d90fc9183e40f860e889b5334042844d0f764c8a226c0850eaa50dc2da85b10b1211344168bc7002e1eec634851d163a56ac5258989250e5164523944d09ee369a3aac085089a20b45e3801718d21eec3aa839f2b562c6c87b8a4b1312557c53f8abf157a169c2108ca08eab0214226882d178e31a43dd80850a3a005cad5808f1bf62c6c3aa80cf2bb239544c4849525d5395618993289313292c9438a3b1486291c522944d1436279450092671e0a2d5c00890d5130226242f98bb9117a1fd47c3916e98d302143dd8c69264538fe72a8a8e997327d44fc884113e531a6042844d18d232e424690830e5a1f6e1d787da9973146c28e9519211e161a634d0830b6a50dc77a822328a2515c2bf953a963b06acaa7444d810a1eec22693228b9f3ef440944ff98d229b2226c44d073e2c74a2e444d810a1134244d555286d113658e844d0a36116428e8b1d0b9e38fc04287bb001a1d54067858509120d1c10f8225004e00dc27f94248913146c1a88489073a4e24596802512cd122671a81a32a22122433b8709146e290c5259287148e3e7c50047558b0e36341a79413044a05fc01b867708fe1d5258ec085163a16d4a1b8ef52b792c7628e851b163a033c2c28ef52a312c7604290830a3610c471f87bb0b0e12342848b1d073e4ddc86c83b504524f9c58d8d0503063bd40ce81010c66157c65c54d3822a0f1258ece052b4e36341a786fd163938fe04287bb1c7e4c8aa5ec0d5297a38e2991cd95148538fe04293231c7e534c22680d50a3a023c09b86291c724e2ca098483096200341a7817f0ced534e04287bb264600cc018878d01aa146ca0a81cd28420e7c98f8cb9946e31fc1158cb90e020d340c1870906a219ac52587f513ae204c7f88a392c0e2792a10c51b01aa1474702800ca82b146c3699421168538fe0429323282a516465b80d50a3a023c09b814f0a360d3c6c6800d286e009c0bf8e39096238faa48c0d51c724e2ca099602a82b00cc018878d210652440a78ef52b6a009a991c033010a157c0a994912942005ca0a957502620c6405793230a3a01f2a0ac0850abe054c06a81371b1a50dca0a94bd8c6612ac9c554a1864239c2a48c03300621e3484185090c6616d4a1b8ef52b691eee40f85b319ee1eec931838325ee12dc59586370c6238e42af815ea91b01841715465ab4a29faa25c981170137e618e882b1bf14d8631e91b6900320844009262a113167c844814726c150ce36a92a6a817511c0678d04a587167c9614d059a0a0d325dbc351176d50063e587c104fa0ada9fcc06b00194fde9408812a76f167c88a53ab950e27f45198abb2be228629cec7f70fea518c3899392a5875524961939d14d5445688a8c98987330e4660539d8fe63264aa4871314514e1640990d52a924ff29bdc3191fad4c5652a8a7b14d227c4513835317fd335e66b89e2a54f0c847eb4ac78da60c5c563528d954e2ab48c38aaa810b14540425287a8ca2afc35f8a10a2ef54e454151199436291451b8a4718562802884c80b097e4bda7b0ca71250e29aa6c9cd93145d35f65208a450e16291a6b7c2590365347e12d81b2965b09741ce460fa54e1eea042c0851475177630787f6873335bc6584293a46a0d1a042ca43147228fc0428399052631bc52595c1148102161cc8d1f1ec2347c1cc85690fde02145548a7b154e2ab45968d7c810b0a4c3e880851a3e208493185dd1001347e1cc82932566347c7c6d4911485347e1cc948b252a2b0c55d93b5209e2b321ccc2930732493468f43998526347c63683991f1a28fc5218a4b0d9e)) (q (ReplayFast.packedGroup 6 0x1c2415383f105ea1ecc39684130ff206d4107828a8e5b4e6c3b59124854f1c241a882a68827104c520912518724f1a153c2a71d35104e55e8a9124f62ad2155c2ad27c2141497e926685030ab44148e250f921e2431687e482570ab404288290d9e0a0460a828309d502ae03f808522fe07ec41484130eb61cb4149801714961d5c15580370a06138c3bd812b0f4a1ebc055958325fa0fc417a87b3068e083c51c87f99b7e0a9c4c78e910de104ae03f808522fe104c0fd872d10520a4c00b87572a460aac01b877b1b7e140c525875b0c523964384812b07e20bd43d987f9131e1bc410783468ff3260c5208c6127760a9e5208c61054d1ecea3c8ab4825720a409583e30fcd1cb604288290d9e348c00a821b2c021e3c28185f90c52305472c92fd1c321d42314c829056650dc31b83ed0fcd104e03f808522fe07ec1408293002e104c39687572a4614740478dfb006e11647758dbd0c5213ae97e834688b3140c414942b015650dc28d863708b2056c27580268eaf331c2fd8da68e5b33543964413810a0a048bf88291a46548c28e8413011e37ec01b85030f921f0415987570c53146c23f8b7c8827548ca1080370a062c743e0429390521b546a9900900290a0604288290d9e348c00a821b0502141497e82931dba25ac1a342938a0a4bf43a287510f7250dc0ad80cf228a042a140c7c90f820acc3a18751286e4bf40ad80cf00f6042a10dc829063a575489b41fb80fe02144148293006218a40fd877d05060a241a3919b0a0a16c4a738f9e83f7021403f8829082607ec314829304c245fc10d839f04f60a044ce86990ff22cbc28287b323364a7c11990b7030a292c6df8a4114722d344bd8b23172a276440a8a3b280a2f842f991f704e62c42597c07f010a45fc1498629082607ec414821b0ff24cfc77594e705020d048e58d05288e096ca1b86310c6e157ca3d4341a3360d048c284b10b0d267671287c323364a7c8e580211339086e04280d72336141410d85d5165d035e1a48347019e035c91a9446991f3184aa58ab28c530a4c03f808522fe104c314875b0efa292c51c8a411476290c748927a8c5318a492286290baa0a4c03f8b2fa9ca2b5611487011c96033c1a74629852607ec03f808522fe104c41486290d322b541cf8a4b165e13b465b4b2f873e4cfc3848b1d14720a9c6478a3695ab18a434c829303f601fc042917f0826147410d87bf12ae292c51c82a713ae423c14581cb1c160d4474887f4854f25dc4c193c72795086e01888291f3e50dc10d82a70f8e0a2c8c28ad48c530a4c0fd807f010a45fc209862909da2cbc1cf8cb7946e286c9398e54991f275c57d93f6965f0214314850522fe20a4847913b019e009c15387c305162cb456ace0b0395255e74e8b188c5300c441487c904f60a9ca1b8f9e852707ec209807f010a20a4a918ad50c52255c3d68b2f076a14747cf85b10b6a466c149954e965f1eb401982ab0f1e049c6758cd50a363e2c8cd800d254250da4abc08500fe104c0fd86292a462b544ab85050a061ecc01b919b01aa323c1a685b5246a54224abc82912ae0ed428e861f1f3e1f1c2d885b5286e267612d954e92af20a44ab81271f1618e42d885b5286e157c3f1851d2a9e067c4ce495781aa187c1a48d8d069e1f1c1be9437165e38e2314c9570eb632dc31449578c52021403f917f082607eca918ad514960ed406a81271bae3e2c4ab943704aa092c1a64dd783f6104c03f808522fe548c56a8a4b0c520ed40938131073e1a6400b85050f66323c2c485b5286e189cada851d1472290403e8425015e4f3489289d72709323e06a851d1c724e2c79c870092af02144148f8b0c721f1c2c4855f0e1228e45208c95224918a6042807f22fe104c0fd952315aa1a6441486290f5a0aac7cf8589149600dc3bd8a391482109464793c68c53021403f917f082607ec314861f12ad18a60fd80d50c520adc12a824b0695255e0428957010a548c41487c70e122c7451c8eeb165a36f41a58dd71f3f3e7c2af86309baf15fc01b95470876290c522876b24f229026dece41165e002c01b8b7d88b2551a58ed2ed1c9518a60fd807f010a548c28e8ad510520354a108b1d0646023c09b87e90c5a18a4a9687c709624e2a58ec0850abe054c244930495ab07ec209807f010a45fc4148ad5163a0ed401980d516fa375c3c74b7da67a14148cd834d25160944a1b8b7d0ead2c76042807f10522b54b0481fb082645fc28e861f163a0aac01b85031cb21dec7cf8eeb286e01e41cb4b1d9c4a1f0c8cd95a70eae3bac12d944695ab07ec03f808510523c1403f8dbd0109187e15b824b04aa0d1a155c03328421e3a0fdc07f010a20a436a9009002a07ec2fc85fb006e0aac56a83170fda082c30f82870f912b5603f808522fe20a436a900903f617e42fd803705560054209908305561b548bf88290fca187c58e87c883f7021403f88290daa402400a81fb05562b5418b820b03822c6a56ac07f03f60aac018808510521b548048015082645fc56a9083873e43649bb87c9041613b48414ad580fe07ec042917f2276033c56a8b2d24cf423c1a34ad58556021441486d52012005456a513ba11e0d3a56acad5163b00c401a8283236a0d3c1a38207019e4e220fdc08500fe20a46e8808500fe20a436a900922fe07ec1da80370a06) (ReplayFast.packedGroup 6 0xd0c2c384df09c61a5a3bdc3470692087c30fc0cf0b0a30cc013439d8ad20604705834f019e0e722e9d437076a5552285cb1b0016002403f807d03f60f3c01a80330f7615a422d8625038605f40c083b5069e382c067857d0a161dec05586728a1713043a78435073a30cc8cd439d98c60d449f68a4b073a08cc30f8a470ba6142c3fa89d91322360c4eb897722ee2c2c6f885a90b4e4fcc43a94888ba7142c6319177148e174c6d493f28f5f2a0c55b89f92be228523abc9770cca0b4c45143cf96822c6a0fdc07d00fe07ec3648829079e2c6c004800b190a00dc06a85150fce1f942af90f70eae115434a8181069a0d3c1e68127064618dc2d8919a879f1b24785851b0a2a11521a2c2230e6a1c020fdc07d00fe0f3c58d800b0a2a07ec4168bc90f5e1b1422a8b7d006e0d14a4e8d6f165d2df6005800900620ebc3c58ad483f7145458d800b079e01fc22a81fb165e0d1401880d50f160d340c08696965f05f40bf8b7d0d2d07ee28a8b1b001601fc5978455079e01f436286cd001230e41a280310f162b541cf861f233654bc2d881fa8c3f204c30f8faa98730d4428a8b1b001601fc597845500fa1eec1e786c50e9e4fb434c800902fa096434b94370eb6335462584ed14961fd44ec8d830f36291a5beccd5068d2cbe03f85151636002c1e787ae8c3f187c52245d38fe627646c189d712ee174c3ce4b0b948e1e749f98b351489174e7d594890ba6142e4078e7c879f01fc58d80090016145422a8b2f00fe2c6c28586c5079e08ac06a834d23d64bca285c07f16360f3c8f585150016116622a868e879f508461c407d80fe01f4364850b163600240058c8508b200cc3bf8c5108b61a3c0e1817d03024cac00b83b5012239cc41587c907b60f541e787ed069a383c2b1445980fe01f458d800b0a160e7c28a84550d92116225fc0231cd511665af868e80fb01f4285839f00fe2c6c0058b0b08b214545a08ceb0d9a1b140ef874f12ae2df4739819f02fa05fc1a6929f0b0a15f425f4ceb80fe2d0428a845b038605f4739951116fb33ac5be94c2968312345a04ceba7da4e843de87f3265e204c40a84252ab63f7a5bece6728c52d063c18b3e96172c6c22c87a50afa1a2e2dc8b1725ee178610f834c88b3142c03e8341806a00cc1da407d80fa01fc22c86c50a162c6c0058009073e0d0466a93a10a2a11543de8e69295a1a5c06a8181069a0d449ce881513ae4ec44bb8933084a461ca0f434180fe116436286cd1636002c004850b045614545be80d5069a4bcc345818304b206cc1a095be88b3142c58d800b00fe14543d7807f0af603541cf822b069a01fc28a845916be4bca22cc00b001211622bdc77d17fa2d04348407d8a1601fc28e8b1b001614542bd8cd516161b34362801708aa52b434b83af01aa04c40938181069a0e0c1bf92f700fa16e42c385e116553356144878a961701fc2858b1b0a2a002c2bd87af88aa318230fd403223115ee95f857b0456202c1a680cf1601142e28a850b1616147403f86c919aa00d43bf845b0d1e113c26c800d1d3a070c0c08e0b069e033c30f882b0f920f843f3461f86a210ec364861f1bc61d44525939d13ae24cc62195cb0f5d335603f86c91636002c642803701aa0d3c0c0924e82cf023c0b38136996f103c00644dd90422f2225fc4bf09ba136434b4957a7421ef49f6835106e64e74997842516591ece22d8e0b25fa12fc26e84d90d1d1e9641092628a17145428545d3884a39a2285c07f0a16174ca6d45e18fba02bc3d98a470ebe44643de45d38a3a1e0c4ab450b8bc21e9428585d30b1232dc9d087bd1cfa4ec46d48a38996f01fca108c69a26600da630c6950d1e0a1c3c5450b8a16146c22a450b8a161e942f08c610e9e147428d8c4b80fe003421a8ad50f1644ec84794b9019e16141a384bf1895318628e807f2842146c5be4c39a9b23a725e0d34929592df622a8b2fa9b252b23d2d55d0f492cb69df8a82963b2a0c3af8a80933b1a440e38181287d1e9603f899d0a3a1e942f0850b0a36115421a800d15aa1e2c89d908f2972161488491a31a3d2b5634b94ad03022f023d9ca6f18fe1eca4ced3830e7a121c4058ec50b0d1e963d2807e8ff3298c5358a6f0c7e3d823d7ca8d272a14f23d2c51d0a361d5a3bec695236a1a3a3abc455167600322f0c51500fe1b143ab845b00fe1b142f047578a3a1d5a3bdc6c5271a415a3abc07f0e5b1b1428d845988aa11645a1462589c6137c34745e18a3a146caed951088b71a44273869488b3576c34a441394262d5c3d942ab90521b54804407f8a2a01fa140c6450de1086e3538d0c83f717ec09394bc82571a9c88240aba0722cb203fc0850fa201fc055845b0bc2286c92686248157021403f81fb015639cc1b9831305da493409580152bb20d3491a86d5043504ae6918c690daa005a055c1fb00fe02148bf882901560ebc1d682810526005c5258757006e548c51c850305561dec58e845902550aae64782ab0e5a2912140c08510521b3c01b85030bf204ac3148e590e8a1d44a1b815b0f5104ae28185f90f920acc1ed94370c6d02ae03f808522fe07ec05580311c4204ac14993ab14720a043ad877d191e0aae6df8a41224a4f1c4b98b51054f30bc51d428180fe07ec055812b010a0a4c0188e2122fe28e49d582ad10520a0434c8ad50556))) (q (q (ReplayFast.packedGroup 6 0x136414881d0d920034289851d0b962bac750804f009a012471a8b5d27ee058c0b2810b06fa3a020b1c31902c630ca9fbcaeb006611529f3c45503921a529e6ca3f146e292c4f288fb14694f1e6e887a71a1d4efe3f293bb905228fa9d7c6910f8a07840e453a18daa2e12923c06f001926f692394c513792b562df8ad4a72b1fcc3fb849d272303949705077947e286c4f28a3720ee28d29c6ca47148a28f46c08a3ea717525c013538594aa349452e53838daa20747a1520b8e3e482a9bbc8070e7e377a9b8c5590af116460c886b30e3a2e3a1e0c591078138a67148aa51562162c543536594522a6c553858b1ed94d2635a8af0a65f207c994c80510060e046ef531f8b12162caee88028c9b225c160872b0c9a250a6b5c3671ad54c668c29318a5e71b343f344938c4a124a975c84115414b3e25e85cc834b069401352bf83360e249c852a1838a0aa4105529f83da1a52667c3010586014c17045f192ea47245dc863f0be2333a946c803096e18ea945c3131d29421e49a8b871232257c23590870c393b0e40f88051006170c761519d85da467403b825b004d437e1b3829b21be0f0a93dca35247e286a93ccef50cee06ac0d192b9095e009a935c5b70b7e294c2ed8a5498c318042a48c60a4cf085437a49cd8e6a27343e15263835619ca929d0271aaa129c2548850a49f1b1c6875245821e03847f351eb8e321c6c43051e9940a0c244f451cb852221a26eec4c71bba1e6a836c72320d946560a583c8a3174dc45275177a876511a8b9c40f08a9451646885408e8b1d143e2513b950e2a0c4e18a7ca2331b0c3475109a13a494c8c550f78302072283aca7b14c6288483a89eaa18b18fc3579156a173030c19e50b7835219e2854c24d045d423e0d4831505d50a6614c87110f39420e3ce879b204e45727a4cf4914b5415e02890f8a013070c22d4f9f884a24da7bfc99d15963de635a8ab6933b1aec4ce4f6194f610945534f49a30e295a79ccb45034e009a0cac8a70329174e362877c898b1b342e940958b3e27044df89c917c62e1c61f89651b3e149429e853f0c2e186426280949e571cdcab08fec9d8b4764527439b87e20fdc97e8b4704ba04041cd40958222025480e4eab8b3e4f92743c369162139ae3548aa898231aa435a8ab296fb3044671444189f611046718b7d0c3539a66578ab69cab554c5414b03900e2c0c4014e398d52465269dca77150634ec53f4e21a51a29ea70cc2b30f85383e97287d49bf70be49234df1a30a4b3a6ebc185284536f65618a2b202e29626ddd4a51435366e5668a2f06ba2972597cb2f14b1354e252849f0c2d351e564863f1575347e51786af1451343651f89e52b6628da684c1ab1efd33ae27d824109ae18f49b28f790cfe0994ae94c9390d242a2633c7090e05312e2ad8c66987313b46844c33802e02b20d0c1a10ce530865e58027101609643394b7d827e45725a0cce116524b6a599c31525992cbe515835d15852c2e1f994d507ed2c0e6f38f2a95ab3aac40349a3a63a1f5a4cec6b11571255e9f68bb910d6255c4ef8dd5166a4eba4abcacd1592468455d487582a2366a42cc5070f891eee0e28ee48f67103c34747af8c7e322a3d2c2f713c11dee2ae94a08d1b1acc649468b888a13ec4d146298aba3efa311cb03158a351c523461faa0e2962304c97509f643122e9c78522e5160e22a877c8afb2d0c79781ad004a10c22bcc81f0fc9142e40f8f4889131894207877c8827293c52b8e7514b50d0e3c2870682c743f40b1427d8c7e584206bc07f01ae09f41a1807d0bf6180c41586c917ee36ec3f3434380fe01f413e86c9079e0d0c1e6cc85006d0d0e06b807f04fa1b24415807d079e1df41e6860908a215ec1a1841300190f361e78b330f020ab46388e250c461e2213ec07d079a035409a827d1c0a2c6a13ec07d079a04d406a86030062035c03f827d0066002c22a8b7c879b01f403f84890a36147428a83cd001a2d0430443cd8b06145428d807f0bf20f3458d44e9a46a0d32244c0d700fa01fc24488010f4a0eb42bc80372a4e1a2c27290b9079d122606b807d00fe122436686c50a36147428a8583001a0f3434685f90302255c1a6448980fa01fc1e780370af6077ca8f40d780fa175403f80d70d920f3c58d8c85006e04d462d899c8827077c61043cf89ca13a434740d780fa01fc06b851d1636002c28a8583079a00c409a8e050f16115456a43cd806e08941a78289073b115474343438c124cdc3be427d90b20d3a0fdc55f2941078613e82790d21077e13f82830d21035e03e807f0d1a00d40198b1b0b0647a203ec07d00fe07ec06b86c910521dfc28186250f921f0412b94370c6e18c42c3855f0c5251ea06bc07f00fa07ec1e780330f762c6c005851501ae20b45e481e10d8a077c3a7801706860e7c6d383cd073a104c739817f033e4a7a209c43510261d7c2098fee886b1ebc51743cd8b6250dc2be92fd0bc10d0e244839d25fa1dea0f0c82d001601fc22d87e702fa0604a8884350e9e07841e683d504be0d34a1b861e83c3116c0be862503c250dc3d940d79636002c03f807d03f60f3c01a80330f76142c36686c503be1d3c2e98343073a466c1da80d6873b11fc619434380fe01f40fd8033006a2c6c2e987bb079e142c362874f0016077c36684c1076a0e743bd8d6f0306) (ReplayFast.packedGroup 6 0x144c28f8c85001614348218ee70cca00cc91c466583020ed4705834f06fa036a28fc6c916ba0b9c6da840f062e1fbc27483190a1e31dc9a6942488e3103c18b87ef09d2143c20786c916ba0c6417a8db505ce28fc23889e913de33bc4f344719d02176c53388fb14a5103e6da82e7009a1b245ae8cd3285611c428f8665081e205c2ed8a670dc6294a207c515081d1b8e026942b1b6a22e44eb89331e4a28e2207c51f19a60b9c23886c916ba01346da942b0cca177c20746659562340495b451f88e250ac66990ab1b6a0b9c02680d71d42333428f86e31561147e28f88170fe6275c4bb89330bb629e454d8a9f1b3a109431f80510cca061417748178bb62a9228fc5db278d11c60268cd328561b248558db505ce2d7458f847114f6298c5438a7726f627ac0a3861912be2ee4666851e88e32c7c0268cd30d9236d41738b5d188211c454586e385ce0134553942b215636d46668aab1a0236c2238c6c916ba01341738db519a650ac58f8c41059611c45c3893312be275c6cf86190c2e1fcc3fb84a3048e1b8c99c937b21123ff482846e38d922d7402682e71b6a42ac669942b163e310449989d70fee091c1a8892f1206035c1768bb726f633349e38cb70ade11d46d886e314d655dc40b4ccd8d92151c7854cb7ab1229ba5dbc93313ae2e1c4af8a8d27ce519c038806b196e2a42238c04d1b6a2c7c2388d0b151911c63648b5d009a0b9c6da8cd328562c7c620937b0a4611c406b842514d627cc54d814721e21864028895f176e0bb2238c42514d627cc238943098832ac453a8a9726f627f488c81471e2a186258fc04d19a650ac3648db505ce2d7458f8ab114ea2a1c55d91190a4624bc49a8b87187e240c591895f1a3a14f430b8a610876117c06b8f0b154a351c56488110ade1b8c32f4b1f8d922d7402682e71b6a50ac7848b1f13ae276c4998c4312ca28e429e8f4122192c7e3648b5d009a36d4a158c4128be3c2c21d8ccd2862347458f8a62999b295c58f8a4e98831b246da804d28561fdc1a8943f05da0144038806b196e310428f4cb79e161de47428cb71d0531066668c409e1329a45538a7b1ec234742918a55125e24cc06b890323c2275c54c88150ade1fcc784849d2aed50fe29c942b21560b9c2b1542ba156154490e86c91b6a0b9c5ae850f28494e564a489d70ade15c47fe9394a84b28fc51d8ea1146e5094621853d199b10ec666542592c218640a389e488b31ecc3128458a5bb4b7454b54218a36147400681c31dcd36d66da831719a60b9c51f8a4b279b546c8d9c58f133d41760058ee69b6b36d417385892366143c51f905d14954efe0f082b6a36720749884db59b6a13a4ae18a390b1628f2174c2e909d20134ae186c926f60b9c5ae8a37147e279451c90f3947a051c2ed8619219b258484fc9331e4b433429144e985d236d47928a4b0d922d7451b86c926f627941738e29009a051c78d8a3d0c32257c5dc89070fe615bc38484e927ed3c963648b5d05ce0ba49bd80d71e4a28dc63f93cc9e4b3c946da5041aa36292a792d041149536d61738a3e9a03275c4998ce794f63d8429144e98ef23d8a174c2e7147e28ec3648b5d009a0ba406b82e71d4213a451b8a391482292c51e8bdd19d210942eb8275074a132488688691266427c4eb912e8a3f29f46d88a8089d320748be837f100a304ca1d80fd09d10ba6173804d0d922d74174831919a6103c7928a3e881f2a5c54694b514ee36ac99c42e985ce1b245ae856321e64efc85582f51e4a2a5ca5a89ed14ca23ec52842e799061b244148d010a3e002c63b840f05ce1de434881c903be1c1a173c04d283e013441486c91a021f942ac82e71472290450093f719ce1ae4212883d06a253f2173c51f0d9220a4680800b0fce1f942ac804d030a0b9c17481af1b6a096c3e187cb0ef2189c406851b283e292c51c8a41140228f435c91b2a83f29048d3c63f148931d651b91a71495147e36488291a022d745d18c750a3d43661a68347025a43628dac39f068e53a263ac455265600d463a451f8d9220a4680851f18ed339e51c8a41148a280452593f70d721094673451f8d9220a43f2855916ba1a3c34a875b0efe46d428f85fb00fa533a9fbce911495147e36488290fca15640048ba30a3d4f1e54d8aa50e262a7a9d7d0f10a4e44662128aba8f4f109441e41658a0a5002026c6c9009a002c0d18f7b275e44643d387e502ca15645a153bb9e862d0a9d7d3af105205929d7c6c9009a068c71a8c8500162d745a18f432656115463ac77f2679059602681a31ef61d0c3648b4500162d745a180772846058e8218e80809b01340b18451009a058c2048d71275e1b2433887a72546072401887510cea207421d93f710522d74a0f90ab05ea0c6417382e90c0e059463a807d27764f1c52553bba7764eba9e3ca390b3e4f3263ac5cb021602e463a41638d9244649e38162a83f4ebc41486c9009a4fdc2b18b5d0ce21d0c7a6851b28173a8474053f78a2201329f3c9ed151634a453253af809a1b24680841102c531d651d8a3d0bd214f449e89070ae228e42ca8a4a95d729d42ca8a62809b1b2471a8aeb009a058c995845518e2072422d4c7183c231c20b1cc752231013657586c91c6a41640268751004e19c425993af0efe1e049f3404d8d9200342898023009a44643d384310ce1)) (q (ReplayFast.packedGroup 6 0x60ca3d874f0df64ab44ce547b8d960ad4102499d949226743e989c1177251e63fa8a4aa7170c3c037c2ed05d601bc7bcc19b28bd26764ce8f789d2b0c3c74a8b4727154b764e08bb90fe64b72a33c19b09d1517e288800ca8ab1de439987c509561bfaa28c7330a0a1f02a23d2fd075e0fd2a15c55f21dd4f9e542859515454f7e2b28634a71b12846d7532994fa1abc541424b84960ae28e0c9c1120e47028b6d1d722d94c1e0be81c8a6071ad45354ee38316000489c82dd01de3b8a968c90313a1488e35a87d2a3af204413a8814a2cb1b2436681dc97af0c6c5eb40bf918220fc05f82169df328e403f8a3d188228fc4168a430ec21a9458f8a3b0aa63be470e8ff90fd2292c4f28a1b05ea1654008806121e224d449c8933109e22344eb88131f0e1fdc8369143a0aa45ba80aca43148e1d8440f85c5299d3be62a9881f0fd21f945218ef914821b3c52387610b8a28d480a8a1b062637aa80ac81f0b8a28d43f286d30d9e07722e2d329179617141c188069df3290c40f87e90fca194480a917f0daa28d45008c83143657c45e68ef8a28317a48eb50ad8bd2346a80aca41084a290c34f863d103e1f943f487550db2279418b8a1b1b8a01846be883c9ddb451c51d4e538d7e213c48c8d131ca6119a332c5e91afe199276ac7371d63200c3388e4989723ac26e2ceff103e1f841a890891b8a2a2446d8b951f3939062a9857895132ffc51b47e1900e1714724466f94ce42b4505462197a6288a297cde10a5e4c1a027c3131725011e31085190cde4b4440f87e1009e3b5402349ab9cce2a42027ceed13da4b444108a650cde2a2440e8a93103e2a2c750862106fe40544d58a0914ee162c02793e7069225a41cf93de9357144c31047e18c4219bc4d5839f009e2f52337c50f01ad011e310800906fe2f54023839722811886968881d1dda0dfc8a192330c4219bc3f082ed00f257646f3834d069208ac006839f01ae145c51d89ab97a628f23f0d2d10cde188406b914324662074410881f1dda0dfc18b87df0fc20bc4a2395d91bce0d3468286fb04560724348800d0a2e23de75094a28fc30dfc12d9235035e468c1a690d92606002c09680231bce0ed43838035092119be337914324661d3439b837f0c424b4477695d921b6002c93081a30fbe2d0a337d14324661cdc31080d725a2207440f90f90346003428b86239d4239f2310d14324664b441bf862117961d2c03b919d21f21f8433785368c434e348a1923322ca23dc72092d124661c2440e881f24461434287942b0a2226ac3ef8c631dce36fc31094591476188c51f522396021cf403b92229c830dfc13f81811c82450403b8b0091ef4b4440e882111ee3bb41bf87e10fba0bac8ce801502fe48d439e822f04fe082a8b2d2d1228648cc1bf91a3069a04b4a2882ed0a1e4592a28c34d025a1f84288850f22ca456429b538da28648cc01082510a1e4c0a8a1d2d1103a207c776837f0ffa517c8a194511bc2088c9c65451a2ee05fc126800d28a2041ca2a82ed0fbe1034338545180f2009c176914109721f7c33852d186fe201c968945128bf16dc06b52d186fe201440384bd269a0024a2a8e49004e34d402392d0a8ab00840839140a8a30dfc4028807097a4d348a182511bc2009c8bb810702fe4502776c37f06323bb417582ed01ae01c40359303049a009ca288805097a201aa28c37f06320bb403582eb1dda035c038930302fe00341268027103e2084a288ea128aa00c41178b01090a34b2a2ac0db1a0a0ed41a4545186320bb4035943f8a2e0032981c37f260526ae1bf82eb05da26ac91a807726074c0c8d1542b86fe0c5c9dc949705da467403780770e7a34d406d8031025a08bc8d15425920642529e3c90721294dde2c58ec19d8234929a6c37f100a201c5b18bcb0e9a03f4a1d81a321b54cf677384110d294ce652292bda30e2902928c71d1c113ebe9288faf1ef94ade1c788049c23384453e52398b4e1c643f9513d9aa6148a79bc0111dc11d763e682c10586210c79b913d10d9086e3ae821aa1031cdc8405089a1124ca24a6c94d095232f42d5824523c946062f485750a7a100423d510d85f641aa850c24b040d42467dc901d0c31422658a9376979b0afc5e640af80e605640574f418042088c9604e63904a398a78ac317081d3c261908fbf0fd61b5441b4dd382121742638c4b3097218da3c0d1190a451b8e75986e3267902260458089079a00320f0cc7103c21e046e94e9b8b1636d62ed8f6c9aaf1c448504d01a3022042669c35121e90ba66da82e897cf109435c84fb17ce461a359c4fb0d66487c7be891d122e214c4d39091101e43b2594cefb13334af434a453589720bc4a1d85350b991b9e5ee8a5082bf18c431c810302bd19366ab87d28817461408486770972102ca9e80268ae71adc3ec8b2923910b6e18782da807f2ee45c390f50fe6148c12380ef094e32f4423801f10fa26645c38523094e241c21284170e561934032803f007a250c37385728c9b2e1c29184a7200a193441d4003800600f42b98571199b133423d4cb78b1632162868a3898ef19ec51f8c419806290a5dbca3d163f17a46004af38fe62bcc7bb48fb971e3a6a371c507004a0ada332c81510223a04522839f0eb6147e74e84e98a22144c00644718d922d7420783170fde13a4238850f05ce) (ReplayFast.packedGroup 6 0x4f82992c15d26494a5e1c592968c9319244a181750d053cae21289ea903329541d0881899b316fc66c45358e6e41a4795853493332664347552f904e2032967c807259e2012761d17b0fc2461476154d98bbe288a595cb2b29b1545e21d95169fbb0c5c0d4924f041a095c7ee4df7916e245c6c18df6aa5b1fac3f38553106d547e74e8aec9fbb06a47ee551d948631de63b8a3ca877002ca8e4b4fa8760e445e58b4f0ced54662c58a0aaa2f1d6c77d5515a03618948a951ab8352493c5e587ff235532861c48c130f6a32841765513856e1f12a1dc805100e2f2c335943a8a6b14d44055279a69a1cdc8bd8b63169e042493c406d80da0032a88c74d24c52ca67978b290afa113c9ff550babb20bb2876c6bf21d9542618c855f1e19541e2ed94faaa0720845e3550188122ca276ec72f1db953f61f983f904f60ae2a6cc73716c6200c084802704b2102c4b354d58d9a4a9a595c73d10062caca62c4b92101301622a932b180945168a288c8a97b454c2718700a97308ac33893a522a6467a773c0fb1c0901a604e809f007601a2226c45b0d2a3b9c9ff844ca93b44a4170913905ca0b0c1b28f3c995732ac4e08beb00c21abc390893700c20c0489c865d199e0b940798f3ca937207c4015065a0ca1fca9eccbd31525107641f841d161d4e9638084e30e0939963c18e64a3cb479401a8229068e0a249c8c5170a2a4d963808707096212428f2d1e5076a08ac57651e59ce60dcc189923505da0d3428695d8a36f57c453d508786ce47927b8d2f7103a171c8be40b38aba0c6403a80b29bef0a6c35f8daf0e123eba3c0c96112be24cc5dc89070f0209cc3f990f5272215c240dc0d70b96011c50d881b147d30f64bb893311462d341698528903728e406b85cb1bee207440d85891ee2421c61e8a711eda27e261ec0d70b12172c023881b1bee207451c8f71210e30f4658936513d1421e2ed8aa1210e27ba875cb8712be387a843c5db14ce387c87589609ee328e47b880d70b9637dc40e881b0b12074419085571fae39c48648699294607b42ed8a6715422a743b084fb084a18f48db87210e3e421c2914ec1957e3b0455952af9a162ada7b8cf7101ae172c6fb881d148e28f46bf8a3a876b0d341a3812d07693dc606b85cb1bee1ff440e8a3f148e28f45228c411dda1b343ad86ff0d1e12bc9574df7947e28e406b85890b96011c40d8df7274a28e406b85890b96011c40d8df71ee23f1c36a832122e256c476a93d89f8f3f1c51c4f719bee206c06b85cb008e162451c8f711f8f3f1c51f93a5946e4d9650d8f6d13c914ae295893193e64d94535452b8a5628bc9bb8a248a571094498852b14ce4ddc53849319d8227e2295c061028e24c42954f71947e3dc436692f30fca0c842b14f71948637dc2c48a3b1ee2291a9b0cc3d19614b765128a6715323db44f749a99352185a95fca7b0bb629e270fc4fb1b2d37de06b8f1a9037035c2e58a39063a0de470988210e1212f470f8bc90b9a0e7c08183f9056a4afc40d8a9915421d8440a8df726c207b240dc0d70b9628e44108bc91c2612f41bc8e1f073e0c742e6810307f20ad495f870925ba2ab43b0881b0b96208418e85890bd22e4c6fb8c9118e54b762ed80d70b96208470984bd06f22f6c70f52bf95522eac54e529f8bca324a895c023097e44ac1a450fb94f629e472a9256a14343c4291827300be015487d4f7984560d326ccc775074e204a5e7c58f20ca38224cec82f2749215642a8a5e83330664850949a90eb00dc0e3930b0f0a0a2a3bec1c71d121a4239fc6730ce206ac5e746238ebe27da0fec3cf0ef907e636392cc83e3271c6c1879d148d07b655385db153501ae18781ed00d607c4989800c83e310440f841f7826601120f8c30f03ee1e0c0f882ea83ef07b403580510df601243118ef5061e1c240fe868f0d2e1a6436681c5038607dc0fc800d10ea00dcaba851b073e0ebc0a883f9106215544ce873f15062a1453c8a4f21621f4a39fc99d0e7e1f4c49b92dd0b2a109454d499d959e2a1c88c893683fb1d6c3c28037061e0bac0a8830f1b3207f494f4759875e0d1a0f8c68f03e21a5a39fcacb15724f9c6d44623804600841c3807121a21d62024c049133a188c39e873f21ad26761c4830f056a20946098ba702063f0a311c30f07120bb437d804900e201ac95f800d0a2e1bec024899d104e01c403592bf001a146c3114875838a07dc43a8036933b2674363830f07123de24cec049293a096c0d4899d0ea552761c4830f05e601c460e84bd004e0abc10680a107f10126a4e80489ef326747bc404980920e2437d830f183a4ccc176549d80920e241878c5d05d601b412d8027133b12f460e4049933a1bec02486c7104e20941c4830f29720bb4028949ca9730e2418782eb03362c6aa4eca49287e27045c38a390a4a524651e945f8b1628faa1fca411b22291a024c8250df60124a1f830f0a324b3462e8de700f150fe1c4830f1602517c03682eb033650faa2fc38903db0c3c176404987120c3c1768049160203fc036882707120c3c175819b1636003475084110d2a07b45ed83ee809301244128389061e4b347bcd5ed0ea5012637d8023061e31740248078933b1b343a746fb861e144c37d83891ef20baa3a7c821175d1bee74a84bb0a2635c4187870927160d44a2f81c30336)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cac04789719e3653ea464c1dd14a922ee047881f1bbe201c08093430c69170e576850d1192145c45d881f293620142e18ddf04b2259a464d26103461f7c5a748bb8a1a145428b8b2b1282232440187e90b1231e417a8677030a22ec709947714723d6c5c68a1a91771b1434c808f12e2301455689f114d229ec5138a0d00c230ec2928b95117530160478c0518f629c45318a1f14ce31ce2ed93609193143428a86c50d322cac4a0808f104225c46398c05119231ee63d808f15422a0c517931f1b6931ee9b48c7b1416380c5094c7b89f60a6c87689a7116e245c7d74c738a2a54745564c0593f2300c4f74b2b9282023c39b8bcd0d8a143403f8c051656208457685170a3231cca09906912d64e9438084910f1a008c25780310512036c702958e98e7145c57687372102467c92f8c791bb60922602c50d179a49e43ef926115d92f364a0850d16bb1cdc3388fed2c2a504c023907e92e329b44fa8a9d157e29fc55489710b1643aa4a0c6d31c8228fc286808f128201fca8186d3254e2a246428a47146e28f44f28a1b196e43ac4ae4ac78da64d62544c6d3254e0054563499593ee2a7c4ae8a2c92e327d454e8aa912ba28aa4b6cd271435250628688fda6b62bb2464ca6714d2300c538481d94ea298c7558a68880b023c2ac84050fd1206e15f88c88c0b11144a08ca287332efc51c408f811e207498783991471023e1cc808f0c0a28e2047c08f0d92290c1cc8a3911fa18f4a3b881b0a1a28f451d844521590e6604786d51d6225b41cc87b58a421eba1ccc7b50732023c36a801728520c7c6d3855f198e04cc99247b5811e1b241cc8eb1103a25c4a14831f0f6a200c2c4940092e323f44b68521011e1b54327496d811e0e6440e83130712328440248d3a24a2aca3dac7470f6a2e6c72f43998732206c51e439991a6320c40d896d1d620e624b6c8d311fa011c40d808f0d921a6440e8d31146e320c750896d15522a2c31e84451a3245042c4917b155525b62c58d0b125e30fc677940c91a7023c3648a43146e3ac44698a41011e206c36a8a0114363c6c8bf8bcd146923f67588a4091a73ac4520808f0d92290c50d8e81011e1b5450081910c7a1a6440e917d0c0a1624ae38a389037023c36488018a1e01fa3d7ca410c9f286c5008a392be22792302c81d1ee232221ccca3d13ca28dc51f858b21e5095650e8a4f14ae193c501408f900220743f382f50fca023c12a8c130732201c1c68351262245f439887091d62234c40d8553180a155c8f68c730c0a27a450f8a63149a0afc73b460598e61ae43028a2115021ebc5274605884a52244be88dd10a61814736899513cd206e469881d07324c4404782550e623ac440087e522fa1c2447e855f2b4651dc40d8d6d0c7e026452d481b903628e435c8dc291fb20743f38399100e4c44047825518260e3419148d3903a09546098399100e0e348be94e8900320743f287e705ea023c12a8c130732201c1c68351262245f406f87310e123ac428785510ab215747658ea128c251a431f89711002288c5048a5119162992400d4610c7e200450f8a05149a064490788d290030e841d28a1d140629544f3880111fa25848a3896d1e6642d47c9497194ce0e8452948d391a636da400c8d7032236dc4008b8e903728345ee8a0890031ae45014605944e287466b8a1e8823284c9e48a08811f0954609881d0732201c1c6917d0e621f9477e931128ee0d44758808f0ab21044469941f13611046a3b8a3914362a244f2408f84aa304c40e8399100e0e348be94e90fce0bd477e9311011e51dc51b8f691469023e12a8c13103a0e64403838d22fa0ec43988efd262251dc08080fb1d62143c9c186050a22144c006808f026e20046df8410900340242c14411948628fc51d84450bbe346a1ccc41104aa1d246f08b171d621cc463d8b5d0732206c15a940a87333ac412a87491bc2162438489711d62095439887491bc210442c4881d1dd20ba49df83d5100251dc50d8a411eb629141cc8a389adb3fcc5144b5d84aa10443a48de11d621cc463d881d0fce2d747828df907aa20046b64f05903a2d7412a87491bc22c5c758873118f616247e3881d0fca155c5ae8f04882309543a48de1162e3ac43988c7b0b1220745ae8411103637e4a058fc79e363f1a208c2551d6210443a48de10b121c244b85401948656c451f4ed7953a324453c493183da24c453e4c73940a27fc50189e11dae281a602c5391556289c5068c7314d21ebc52a441196ba20743f387e504aa304c08187491bc22c5c758873118f64614208832307ea158c6028b39075e35b6a3b8d6c873318fc1cc4d6d943629045008a3f1eb639dc51c4c0598a23aca208c7e50aae30140058411133130166028d6d13312d7612a8749162e3ac43988c7b16ba011c78d8e8092e328e45208c911485189e54785e915390d6e1ad8a9a87c3286c52089711401095640e8803100a04243f283e1004e09543e586271fd50f8640e87e702120094afd85c30b8e12d41f09401103637441c94eb18e821b3c40e8eb09c9339244014279850e09e43e14d29944e34a450f4925a30e288210ac4cd042a231c492802f0bde460a9aeca15141e281c5058a19142610949ae5291a596008c0819290aa7b057441783f8aa731f141f487c097f33aa45fc8c26a52f4a5c6ef553796be) (q (ReplayFast.packedGroup 6 0x299c88a89ee857b0af41eb89e926c229c21ebcf6d193240fc4fc43359c52298c95f8a871a7a3d4a12ac58b0bb614aa091c50d0a2e2cac0918b430d8a2cac03d80ab0a2a25c2091c50d00f602e428a85190a2e0614aed81230d324a1c34a854706461faa091c7a50246298c4f48a6714e2162c639412382462a844fc8e9b1505048e12a89eb163a048c503425589f6095403089ef13c2188c2c585db135243b212ac255125e24e448188dd05ca0d441a9833513de279c2c59094866b2e1c4af8935109e13ec6cb8c3b2a31095629288bb0b161d7c4f78a0b024743b44d78c3a817302ac51f407b8156143403d8aed02d2145428b808f1c52048c11280b914d227c453d8a9923b62ac205cc169011e089471480b914c627ac95f8d41150d02e60b4808f044a38a405c8a7513fa205c7b640b982d2023c11280b90bb6299c9db89ee8173023c0b482251c524b7405c8c7b04324014291907d19321b3c9ac8b43082e27444ed87a5030a210c4818965092e224c2b88619027e030205cc08f0b9638a44978b871266240c4af89d70ade15c430c93e5270e1fdc23680b902721c241a8919f02160d34961817f0d9e2d12112ce29143e278c5128a27144228cc2ed8d2912c2257c4998bb921420da43fb41238156145428c851715da20ac6fc82250a8e048c36793bb2bb61a5412a8a25144e28ac2ed928f1aba400c51642558a2a143405581231056145c36793bb030a1f9c17a82250a8e1464aed8695011e38a457681b3066a28fc12a89ef13ea279c2ed8d5d200627da19aca7f257e293c6ae8a810e5e52e212acb8d28ee290c78d8d5d200629120d9cdf92115048e28680ab011e37e49d583b90a2a38a451e812313c6289c5108a290bb6422c6858781126615dc9ca41238a2a37e428680ab011e38a409181b303332d5c50041238a2a37e42868a3d0156023c9d582250a8e38a428c851715da048c0cc86c918a23c2c5e08695075e0604705834f06a202e412a85db273a4b442b8425593e228348db8aa6824714546fc850d147a02ac5768a3f0cf6048a112cdf9105602ac28a850d011e38a457687e50fd22fdc36782f5147a286c0d98a3f0247176c09142199962148c79589f28247400c091881083674eac06c835d04aa279a0ccc8d314fd048e327939a81b351dc947908b24da1772055c50d0a2a146428b8aed0aa602ac5da882d0fd20bd418e8123011e1b2436793ab0432115c11285ff006e0664a3b83350366009424887ab01b10cd6a3b803715da3a2460280d99b7e03643e74225811e20b45da85530a1a145428c854d2442049498286390a0a1efc6e98c5e8433143428a8519006617f4281808d0a9a18e431884e707da056c2e884bd0f8d048e0558553105a1fa418e8bb50a32048c4a586d9044a08642fe8b4e843307fc5768037038e060ca9882190a96377c96583e3203108960d98d6f1a71048e2a980ab105a07fc3f4831d05ea2ed428685150a32145c57681230d8a0cd42a585fd006e52b40cc878504490cd62868519011a1454576854d169e1a2401b8c05033208969f693ab26ba28f48c591bd044a275c4bb8f491482461c4e28a2c83ff00cc0aa85ff2595048e36c851505ea143428c8517011a07fc2a6920708ae13641eb86390c620f8c0ad81230b1231e42e88349097a51dc33b901b030a28e4a089409196e275c46b896c83ff145428c8aed0baa17f401b819903fe316c6024225954227e4517904b14b907fe0ff8a2b03ba29620ffcd5d29e907f69b783e31ba64d020ccc225075a0d3c96a83468157154c055854b0bfe06645d18e4103fa1fac191850d0a2e13145764199815617f42ff80370aa62bb40cc86cd0da61b540e09323103e1fa40ff81832a564c2c10c8ddf160506662a98199105232220ccc0ab0bfa17fc2a983350db2170c0cc4335815617f42ff854b0ba61eba0ccc5d50a1a145438a94e50a2a14645768c051662381496a8e008157154c28685150a32145c576819919aa328419187e91052207c36c8715066a1534903845709b200cc01a84e70682073459f80ab0306331c1da40ab92d602ac1a4812301b64c8431940ab897e02aa19ac08d066a04c49bc83491c0a44ac4b580ab8156259a650ccd50332154c28c85170da61b54991881f19421534aac808c99ab06642a9850d0a2e2bb45d18e410fd60c8c262d35926450aee576945d102608ac3ad939106822c4a0ccc5530a322bb45a78d19174639043f5832303864ab43ad819919aa1e2c0ef877d1a620d1ca67419995da154c68c87eb0646070c956875b002a06647208ba30a322d3c26282bb040e05fc69883b5299d34c625f93312711346636286cd0f5f14343d74b4f80662d3a66bc5150a32145c576822b233e1c049d2920709221e34144912b0a992d6e39283691f351c563d29411286a1c5465b8b5b27ca275c4998cb11f6e28723d2ccd713d21e944f14cd799ae0bf417c8a0499af287c18189fe998f37b41a74cb793c607744f34b5b8b2a28945ad8a529943115c26c803302bd322e13e8a9a99131f9485f87e898f7298c65889e88e2b298c4f48a1f0e2a299a15ecacd13fa28cc5589361150d0a2e145818304a60af2602caed26164e425cac1c325592d3e229808d0a9926565538aab0e162ab2492ca2f124a28a245dc9951501170e2e1874d17961d2c45d85150d8a) (ReplayFast.packedGroup 6 0x47b45238589073a130c13e8e5513d629ec83a90851b2d09f63af827d230e2e0c98a44c3955627dc54086531459104e047850f02c2059c2d98fa70ff10e76a3083a10ebe1fe20b0c0a502ce16e42d98b172a6a20845cd825702c20c4c0b385b3014a2084047850f00fe2f2463680d7073905861fc83f1024e0582052c1670b7216cc58b850f00fe035c28c84c318da54d4410910b17262e6c384825707c61a641fc80a5258e104a261c167162e130c1c7850f033f146c28e9177033e0032261c1670b66023c287807f01ae130ca6a926e8a33059c2d9850f01ae023c18f83210632130ea74941c82cf023c287807f01ae059c261881f0abe2d943f48c49063e2c0a261c50f01ae059c2619429011e142e52284e7a64e291a261c08f0a1e059c03f84c307c6035c410926e898b29145208a39148e4ea451f44c38a1e035c04784c318da54d44108c630e12307420944c3811e143c06b926e87634ce452341678a3a059a1ced08b14b6293c4f38a5514ba295c5f38a0282cf143c03f80d7076231b4a9a882117921c244038c1d1ade146c00681670d320e74209d4772116104a1cec51b0a2a2264a9185f91d120e720b3c50f00fe059c06b83b118da54d428d800d1042201c5cd84b7179230746b7877d098600dca659444898700cc1e795568763143c03f80d707621b142618bcb1842202c3398f031bb5130e287807f07621b140b380d709862c6c00584c5079e116c28585872bb6145407c80fb29d20bc484586e7147d131628a850f00fe1cb41d844c38a1e505223fc00b26b10ec6047850f00fe059c06b847f1606207c1d88de7101603ec2c385150a36181c0069527172a49721d8c50f01ae023c23f8b03103e059c92e808f0a1e01fc36680d70a2a0ec458d900903861e2c95644898046379cad0447f9632143c03f80d70a2a002c23f95f70baa17e42fd8455295a53a45b0447f811e1e5a1d8c0310c0e2de20b3c08f0a1e01fc06b84c3101654d424483ed0046120c6ed8079001a059c145c31715c9059e047850f00fe12241f6847f09060034261949b01ae54d428a85850b02008c1d88167006e077c0e394ff0515122626188030fbe143c03f86c50d9a202ca4d953501ae1224ad08391090611fc03c800d05de14540be845529fe1a5a261c08f0a1e01fc25883ed0d9a1b143a9825d100e207c3ef95ed10421226047850f01ae49721f6c3ed0f66124a1fdc4510d1d0fb6271878b2b2200c424443e386424bca1ebc6bf05361c2c5be90dc866b4bd46f0874d1d99095640f85c4844b0a140e642198c1a422ca7b8c0314a501ee003807b1c3a20b451f407b80f6001c10c8a371436291ca198a0124e628fc2868a390a2a28f4525859506ce2e8c34c86cf148210940c89179217508660478a4680f701ec33d80070f22086451f8a01044a207c80a8754844b28dc14d8a1b05ee145451e850d1472001c2ab8a4b0b2a437c5258a3714360d9c3c886a50cf653a47cd94a30e1251342ea8cd68433155c286851715da3efc5638a3f0287207c991407b800e01eca6a8a4280f701ec51f8143011e291c0038557103e1fa417a8e410a1a28e451b8a1b1402290c14d86c5148210940c88c7d148a42243f094e928ee0d445fa4143947e01ec50d8a01000e143428a85190a2e2bb40a18a47147228dc51e8a4b1486165417b80ab21be29041cf94e90d8a08645a1938902fe03ec1a742198d8a2d0caed817f21b236220a1d42b148502e61a0939081570bdc57e83670b22275a03dc0070a1a145470e9429063e20ac4168e2915623f5c5568a271552283434c86c51ec22a9c38e8af2800f02ac51f8aed0a2e1454286807b044a02e405580071506050c3ad8b1d0ec229fc10c85891c522084763421994f24afc7a9895f120e15bc2368b3f12de293c8b2869082874afc408400795da145c28a850d00f6089405c80ab000e2a844f781430b1238a44108ec7100e200c54f8b9b0ebe1d2c64541438a2a2a8427d850d0a2e2bb429c8cb1125e24d45c38b511b06257c30b861d0bca178c0a1821914160c7456382bd03da2a7476b869f0ec230249058f4f0f41086627d8cb1170e257c30e81430c2e178c2f289351232360c4978b510d7e0bf4af8801108d23df454d83fb082a108410c8911118a1d843ae879b0cd22e3210cc01f1092048e3b48240800f2bb428b85150a1a01ec11280b9015608642ed858b02d209544fc89e11a4a13ec4b0895f12c624cc4838d8320fa148c802856f082e1084003883b124e048c65e42558bb6162c030895d125e24e45c38903111a257c2b785710c2e186469284c3021e285417e80110136422c8eb8ead1d9108662ed858b0a1a145c576831d158e086449789030ade11b415e85db0b163b0412a8fa2857b2bb459d8547219109562ed858b1d82324440894fb0e12362a112c169145e278c5128a2109f6162c2ed8d2526ee25844af8963145224cc4838d830a4614942b784170842017c02a80071076249c65e8123158e27fa091c6bf1aae09043b3847a817301ec055850d15da05a428a80b9143e28bc4f18a25144e288411284fb0b16095470f894112c2258c6fb89fe817301ec055850d0a2a02e40918931147209542128aa114ce27bc27d814700c2149c5c3895f1e36186a091c5150a1a02ac03d80b9057a250409142bd9c520cd415e85db102e))) (q (q (ReplayFast.packedGroup 6 0x30ca0346078b3e1c2439b807d029e1cbc7cb80930a2a291c1f188370772276c4b2807d1dea037c27d8d2519fe18742f285e314a21476778901c88b728bc5198a271442145466d859f29b240fa1a7c7370e5e053c384845b145e28cc5138a21069e336a22dc73714961cdc0a7845b0e1201f41a78f9688b71cbc52343438e6e1cbc0a7807d1dea1ce438483430a1e116c5668abf1b36530c354864c88b7037c384845b0c0e19a45198a270a3a2872334cae3138e360c4e08bb90d463e5c5588a61150e510c7788e370f3627f415f81d906b23a62303c9f514560c046de445b8e12116c53f8ac329522cbc35d864c88b7181c35187d110621c2422d8b7f073e19a417a831b21164feca1a445ba4d2116c3fa46698e12055c1cd83f3051a0d447cd46078d461f444188709288650443e989c71b061e748898813051a0c6c1cf839a8a3b2b8c60089c10987178c5dc8ef1253d0d3e4eb8be31d510d0e397814f06862b2c042850d2762528a1a1c34300fe29221a1c14f044f290c3b090431021053e287872f029e291a0f8c6a90fa5053e1a78a4903e214540a787370e5e01f477a80df044e296453f8ac3151e3aa44e089bf1772478428e42278ad21a8c17a860d01be1c243b0845b068629845438a970fa6401c60089c1138e26fc11385f3170e360c61f89450f361e7440991131de2409c146839f02b616b426185252a4a28cc02d8db91acd116e8a689d686871d8435180df0e121fd41a18a4f0fa641b44e38c011b061e6c3ce924b10250d0e38487f30ec21a8c84e834309421e6c8a689a686871d8435180df0e122c3c5718227938e360c3cd8ef11022084440941f18a2a0d3c0a787370e5e183403e85691dea037c3848343044e07c454b8a95151e294457486a30ec227044e388111772360c263906d213a2e22113ca85149e2a1c1138a7e83e31c2439787371dea037c03e834f029e14540f8834314921f5c4e089bf1772478422d8a5915861476778906d213a2c447778de488b71f5c4df91e113822e1c4e389851b061a8c3b08b7f1802494c3ce812104e221a44368cbd115e0a5c2228649037907c628a834f029e1cdc397807d1dea037c38481f106872b345418acb157e297464e87f50fe60d7c2d38cbd17d226fc6cc8a9323c23bbc6f2886883e307c40a78a4283e3053c39b872f069e183403e85691dea037c38481f1150a293c543822795b22ba43b089c11aaa2ee43f9909d26fd07c61a787090e5e1cdc03e8ef501be089c5258a490ec22ba435189c1138e07c44088bb9130a2f44836909d0d0a22d4409422794be298457486a30ec227044e3881103e22ee44c28bd10fea41b43428b251025053e58d8227091a1be40a78515006e071c22d414f844e1be4246850f1636002c1a7873b286e01f477a87390e6e1cbc384814f0bf614547b281c302fa2d0c34c85090c6e18cc419856521ae1472113cb1b00121cdc397834f0e7650dc03e87090a2a089c1a18707229e3e9422d80330bf2161c8a886911dca1a6428ed41127c61f4c4e08bb924f5116e0058f6486871e0ca6e8036844f089c1a144599e261f5a1a7c51d1632116403e8ef50192143c03f86c50b0a0d3c3c1896f08b5116639d94370a1e145403f86c50b02161c37c84588b0317ec2fc8581069f00dc985834280fb01f477a80cf0c0e17541a746078c0e2c6a327c1152039181e7028b31167d0d3e37e8bdb069d09f639b8a4a80fb3bd40678b1b1c0a0e7c28a827d1dea033c58d8f790212161c24687370e5e143c03e873925fa20cc28492ec8ba735d43eb45cb8d8228522e1c5db1cf9164635b92988a974d1c9af454784f64cb204ad1d70129144e37d924e816720b470e4091802e02cc18c855d1a8a0494289850d012114ae6b98aa087033d2c1c08b151e1d14665b28f010d8a157462384c59652354422644c3870e0fba241c55127410fb618e8836873b40dc333438f9fde4ac451142b196721a4a11aca6914ca3e9c674417b83e6292c9fb8a4513ca28fc50d8a41147628dca68863f0ee21dbc0a38afb06ce275c4ed89dd102a235c621896510a60e9496990471e6218641e590b510da169465e8843032608d4160817a83e7279450d82f9146d059e105820920ba0ac40d8411b8a1e01e606b807f00f2059c0f994d5023507ce19081f284fb28fc5ee8a3a83e7157c864416780f237e403f86cd1a46131203cc1671bf201e406b80a5143653a45258a3928ee28dca7881f300c23a444de41f393ee27cc8358d6b0c7e1c4c2128756833f1a440f987c882cf059c05293ed00f2035c0cf838f07da104c13e839d13f109f613e806114e237ec52e441394c6293c58e8cf287db29ac7d58cf314ad0e7631189e719e627a213ec4250d6209f21c7ca1f1fde4a1213ec061234e20f20cfd3ed1576351c54389fd159a28cc88c8ca682cf059c41684c482cf2f2403f416195f60d9ca788d4880f301fc3668f15231a059c03c8c610ac501e628e8079071e161c999827c80f301fc78a86cd07da05840118079033d0e3e28e95d904fb146c0cfc28b0019059e03f918d0d9a154ca10416189060fb2052c50f02ce2c5c0b080a5071e067a0b0c167162e143c03f86c50e9a068458d40a58a1e035ca3b816102ce16cc052808f0a1e035c8f68a47073a296c13e8a4e873b104c0b081670b660294047850f01ae) (ReplayFast.packedGroup 6 0xe94a694b17888a2e0486a8987074a246c8038f369607310c65148b58e36357486a88b517012bce2cd8e3a95cb16245de4ad9a576312a568c425223d2b3659c8bfd0d251e3e3e18e590f1d2b1e15992ba957720bc59c911b167200dc15687c28a0f066ca3d4453896a141a044c45108a6022254fc5f323f529e64178b4707e60fc40ad84a18566009a167ccbd2416064c333401d803a12a4250841d1eee0b3a533c115029929863e98bbb23e91dce3b98b70939b106c4e68fa494a71b2c15a91a50f8a20bc3084a298bde48424ffc15d105e2f5a4e2c5250a4640147ae49af823a20522bcc55f0af126a62ac90ee92e3387c488896292db15645d94923a9d2248a4b3cbcd0899257635f8dae9273179482249318d8a5852491ce6714b524461818011109e394c78891dc91ef1b3c5aa48dd9e964c648bd45e7888a245449e85410bce020c77048d3988614f245dc5df13ae38f4803879723ae2c42453c18519a122662ae87ea911b560490d48718b6e52aa26ac4d504d221a241ec6b10e42063c7e44831890a00e2015c5710ade000c060802b08f5205e74581a309d11fe62d487dd80be2e7a3e8c7d713822ee42d3957b0ba51ece8fb9239197a55dc3d7d0b510251eae859911716211e963c5879716211e7e390836303262e2c5824797874a37923c5c7690f030e8c409477d85f62b9c5dd8afc8eaf179408a86188e5b17948e7403f970e00fc87847158586016c170441d9fc6198432f818b08391bf677a873e8dcf48fc7d090108db3055431b469b8df6343a302c63d0c091a2634e8cea8cd73e4443841298fde04a2334c6a72891183e0058ac68b5f0be484345938d36520a2bec7791d050ba678a82e881b7183c05240cba5660292006c0cb00190346068800c807300e400640098012036a046c0090119136e4f589ef21ea27f215dcef5274907f657487d50d5628520b0c593084235da042c07d0e5e021433440d99dda28f2042c07d0e6e1cbc0b08f1f0e6e01f4080816101b2021439787091c521b4c95387f313ae27644ed89331b06259487d81fd043243c4030868884332a8454e8a990ec246ea0b0c0d90da64a9c0e880851dea1cdc39787090ca22ed4a9682f515da05a45258161045619ac15d4161943651dca7492690b9e1fd40b089d713ba235c42990e9078a0f0c0cb88a722d10406286807d0e5e19a207bc10101ee3de20fec9f10a323d62095c05121e1036606c812b0e6e01f4042873b1dea1ce4397870903fa3f0436c815b105a136c0ee8219153a29fc52c91bd25fa275ca7e8933063e441c4fa44db9fe2204a10cd49f102507f606c807d12450366095807d010a1ce4397839f0dce03640fe821925fa38042be41fd81b21b9c1cf812b010a3bd4397882d02b6506439d87390e5e4bf470083f51e5e0ae4815827728261c1a06cc5af0dce0e7c095808500fa1cec77a87390e6e1cbc38480d925fa07f4a9980f7069107f615c8277068d03661cf872d01b208640ad94fd2a661f8c15c8035299a4a4206cc72d06a2374c08086fd07ee0bd43f181fd1c52036452541fd83fa18ec26d86348dfb4a1c14682b9006a00c428486fd0c763e2c2a9860a8dfb4e9ca7b8f9b149516be3979287002e0e7c095808500fa1cec77a87390e6e1c245238157063e1bf438a872d07360fcc1468351020a16bc9d38f9b28211cb64168219a1164e9c10c8a548e2b0c7c97e83ef29fa0ae413b87dd06962b449b646fd82560c7c03e872f1a463f5c47b46e7825601f477a87390e5e0d3c36cc82d0b8215640ad90ce8d2b2894344cff11ae6289a095c7370e121cbc0428a471496286c5218a370ec204ac500466b873e3b9c8da457d8afa1034797462f98fe28da07fc1a31f623a749f881cc810b03fc0428739233601f4397862f15da19a651e864fa94619362f48a3a8c5f08ac0d18e0127e20ed207fc0851c6a1ce47a6919b0e763bd4397928b062639cc87e82ed029e2b444168349073e498457693ea810b3bd407f928b01fe01f439794e90a1a021222dcbd3147503fe39796050e722d1c189807d0e763bd4397845b0da619ac17980ff29fa20b43178a11142a151c600462f9df2291a22dc31308b61f9a303c5db1539151e50685db141514664f885db13dd116e416834f9e36528a131d37314fd053e1fc854707e502160a7808514b2189ca38414fa7b22a82042c761299d01f60a7807d04c6143c042426380fa098c362834f0626466458d434f80fa143c36285150e6e1cbc0a788370a3257fa094c12929bd09f61cf83f2825347640948a6280fb09f4524807d146a1cbc0a78a47147e3aa44e08bb9069d0fb65238a3f069f40847788e371925098e287826286871da43274263869e292403e814f288a1cdc0a7872f0686098c1f685150ac50fb686483ed16c9098e0a7807d04c618bc131834f0e5e01f49f1826306861cdc397814f00fa1b1452385152822503c2ef908b286a537c6278fcc84c70d3c1a187370e5e053c384845b1496053c51f87090e6e01f40a7872f1f2e276c4b280931dea037c1318a85149e2a0c28a83e314ee20dc72a8e371de2177c5ec83b92079098e384873700fa053c3978f9713b625944e888e313b2360c4eb8933012615a477a80df0c0e2b2c52f859f09f63494802861d0bca178c3268769074e1e7c13190108c9b2bdc80e88910742)) (q (ReplayFast.packedGroup 6 0xb7c4da8061140a195c4f449978abe3e744f4491f94c601fc33d8beb17720d7415f832b14d63d5c48f8a71247e38ac3848a6f2c262cba48fc8291dd250ac17a8c9713d119be36286751686002ca80461f86ba0afc16f8b53059626d47a8939e8adb0c7c2af87e889b728f451c8bb906ba43d2155c8e517720afc57d83a10e124044107856d123e194474882ab1656136cae68a7e89b7143c5dc8afb0e1223941d09011041e15b448f86511d222cac1dc84db0ca22fac15f82cb0656573430f44db8ada1b54286930910522db2155c3b917d62ee41ae82bf0a4243945ff90f505562cac03f42ab97d62ee41ae87ef0cde2a6415584da923f2ee457d856d0f220afc47283a120be32642548c2901ce21944cb872b20221c4e3748ece8adb2ee464c88e5074230a40738afb0952404415f905f17d60d745fb803d10ca218465e88ab118e21ec4478a4715fa15b46db82f900ce1c4c06180291fa2250a2b6c16d032e326407382cb06560744a7b943902f200a43b480c30ada247a5fbc2df05c60bdc0b68a4710ca2bf45fb4c7b8d96469232bc6cd0556348c523871d26f905c632b81709843308464c4c738b362ef2636c6670cc2108c5c58ff501d608fc65e4c61904e3b6262fc511248d313e1ab8bbc8bb30b4429244f389e6176430b4c4787fa11ea61dc7d316ea1e8a610c5890a6d30763218c09858a26c25fbc8ab032d2a9639b8b6320d2200c2058c7881d703ac077809e916b002c5cb468d8b6e202a294c71911690d6e1ad86270bd24bac55244998ae21c743f989d71266204440a91d70ece046457b89210a52126420f847a8a531a34294803d1fc52fd655085db155926b67f6873712d619c4a5e87049263035c03f89310149099613287270e52218443288cf05420d9c0f290ff1085236e38e819105fa25ec4ed89ad11b644743308f7715aa38f43e6864308462184170805310852d763628b5c97d31054834409d828e0c0c04e48d99e1a01346d283228bcf111446c8beb130a55942f34bcd8d5a372c8294bc182aa511a5d9c82d21152e5e380870509c612425cac34721b20ed41428690971f00d4018860a971b20b45e34b89862e39c2041c08301022be25c1c523082a2cba5bec0610f4d2dc61d2813b26952b5635f82970e4a338a442c559103e1fa42df8ad5217a101429b888525ed2d862c592ae96af0d4c5fa439d873a17cc0c78b1096ab500c5224b4f8b1e1fcc2ed903e967715645f64b31903e4222597c6c50ce12cae3bc870096530db484b8b8a964f0e8c7694b25945221a485a8b268463019c0008230962f2f4c2f494e9200639f2582c7211609261e50090ed146d1d2e012874b24c91e3684580d71469050e0d3820681ff466c8f240b38a1a25e40598a47028654247ca80ff1c9e533a07fd5090aa65284624881f148e01fc07f8987149503fe57681a3045603fc74482bb0f19261e10d8a3d078f165451c421b946e28045218a45289a46e410d414392f2154c624881f149625e49bd81430d320c645238a411472035c1e3859514790f1e38e87f313ae25dc49983c6914f1d6c05c43c7884a3f24453852881732bb411580b91d39050e1e3855312f2050c62443c792f24dec2a98c49016628dca7486cd103e28d434c8a47012618345208a0118ea292c51c829b11a21c742128df313ae27444ee87670ed225dc47188530cbe0f1c3e69245067125e6306807a8cd31c3433448e78512513a468c71d23b12216051928c90372e5c40d47138b2a22e2352ca7f15021a9469d46b996ae286a207cf0708990ae60aa83f307ee0e1415c42678b2a42820f3c4250e26148c4bc8e6e82f7077450f4167942636cc504411b96523a445208a450236059c2ac9137140226a452186a107fe26a452193c9130e234428791271479059e41589e5147e099c3648bc91dd22ebc7a18a0105ea286c51d94d100221ae40c8942f12f625f44458965117a079c0f5826511f62f747989142823729145948b2b02ce046c191817b08e2099e5218a3f0a1a2c920bdca01135227942868a430c1a28dc3c88a3b21aa0e8c58b411b82ce0bd45958a37165227945228a410f223a440e886d5062e286c0bd8a3f105226a408d8f43148628f43b58eec82f70d9c31f814711ce2bec4eb89d913ba25dc46b8b8f1322214c32f92d3031639b491483cb1196233413388bf107610741fe8cc524cd059e5958a4116523a4444286d502ce05ec51f87eb0aa22cbc51d417b905215643f641679d222ca45208b2b110a1b543f789a92156103c08d8551002a3a840bd8166910b28dc4f28c7f14023204442840f143522165218a45002228dc6408a1b166228ec2a887e9105228fc0a3920d110a24544c0809d013e13bc6608b81242600ecab14b3194862914222920d28952cbe7cc8a429657290459586b914012cae595869914822ca43f780150d3e45c452187eb1052103c2a8816729a205ee0da817b10212cae51b8a41165227947488b2b0d3e290c4d4811b147e28f40a3858f1c12276c4b290430c312cae1918a010d4211c45214b2994823a44594831f06420c6451b8a0114361ae46404b2994822914748921d14861a7c5948a37165e20a451f876b19d228eca198b2a965f290490e8a430d3e2ca451b855d1d223dbc595c0911402320450d4b2990563722592cdb3147500fe2ca803e9633) (ReplayFast.packedGroup 6 0x54050895a8f9f1b440d4838716891a7e41480850ff61f0428191530dfd19fe20a818c865f15c4197881484c72b0c13195ce867308ac11180d1018e121401340bf80620ed205dc0bf01761cc441288050ef21cc437f88251f8902fe39888251376023c55c880316c63b545cd86d1095e531205dc731104a201404788251db22a142128ac10c7a1cc44dd8a3106f2297c15f80bf01760ad44d88a1712e634ca05fc08f06f2297c5cd8c6f104a3b645428731137628c415f8425158218f428292e3247502ee047837914be1e445cd8c6f136a209476c8a850e6226ec51882bf092a0d44560869f084a18f436f93f50eb63b3c4d887cf130225cc47587730cfe1a04331843f02d6064c05d80bf20b60ce24ddc389100926d6550808f1545265e347957922e626ea48fc91f1495259e1f4820b841608340e192d881b3036406b94ce8ceb19d42048b42923f36a452048e18e3a2a9a461c5a71d6d224e4e08bb9194a1fd22dec5bd127d207600680268f531ad43ec4713873e2d1c282867d0dd32ea431b467d897a358440946738da230521d3d46724850d763e9858b193d0cde1c4952885fb3a5c3e9429d8e5e2caa14acfed2a221cdc338901b095a504c6f095a0846308c439b86711fda011c14a951484631cdc7f6896b0e021e149838966842f093c6ef417b97a20a720b8c79d1bba472a08bc3112a79039e33980c3833a13a2014c0e711862ee41ae80290fee2fac1658ea7018608c2073cbb906ba05ec01487f717d6074410b8ae11c6500a60b883a7066e00a44728bb906ba48fc3fb82450952039c08b9011042e06443899166822f00a45dc923f06ba1fdc2548337074e039c0bd82bf022e0bf2073c17b02e22b2c4728beb06ba1fbc15f82cb0656037c2d280e71c662abc19c82f5105e05741cf8b0a874f0ee44728beb17720d7415f87f7074e19f42d280e71c660ce41cf830c8cfb030c10b433782f629245f58bb906ba1fdc06194a5046338cc10bc2bf00522ee41ae87f7247e12a417e40c380522ee491f824506ba1fdc254817117d6520417f8e330462459a033c5031cb21f2472d91850f5100a65f582bf06ba0b8c6db817111ca2ee491f87f7095203c4014865100ce211c8b3889510fa230c18089430dd20cdc19e8119007a085c0614231977248fc0bd88e5057e250c08b86e92021019e5f582bf06ba0b8c5dc87f701e248fc6db817b11ca08ec82f833d023200f40338595291a030c44988e10cfa0e84118467d97d60afc1ae8bb90fee239482f80670b3e0e7c1d38db7197e0c36165830d1d49019e5f582bf06ba0b8c4728bb9247e08ec19e803d20be04641cf87f701e20e9c6db82cb118632fc1808ea500ce21dc44780c316e60c3651f8a3713fe5292118c117061900a65f582bf06ba0b8c5dc87f701e248fc2548db702f6250c014830100a62ae47fa95de80530afc5dc923f1d221b7c5f5835d05c600a45204217a1ea019a014cbb906ba1fdc078923f0952239415f897f112e211c432889510fa231c11882170b2a00a21d3ca4702e305ec4728beb17720d7415f923f0fee38ac84d84a9074e148440e85690b3605c46db82e3161e211c432887d118e08c4180867d152a2f6482d8bd282e320745dc835d0f22426c3fb923f0952166c43288ab057e250c02b8170903b0e9c2908bb906ba1fdc91f84a921362fac16588c3103a074417f908b1c6618344a8481d918626d45dc923f0e3a0d743fb909b1c56239440e48c382f629221d3cbb902f6230c3c88a85221222fc44791f5132e0d7491f88e517d60afc02b891f074e0b8a461c99717721e4491f871d21360d7471587f711ca26d402b881d923e039c93a881d02da4384461491f977248fc1ae891f0fed00a65dc91f5247e239415f805b1286030c08c8028936b2ee41ae87f7247e12a484d8e2b11ca2fac15f8db705c60c04078884710ca225443e88c704620e9e02d894300520e9c1d48fd1217100a68088c2900523f424cbcbb906ba05ec3c887f7247e12a484d8e2b11ca2fac15f856921ea166c9f3884710ca21f44638057132e36dc17183010461265e5dc835d0fee166c91f891f89520afc17e481d86ba0afc19c927504da05e217ec2fd128519f628693e68cdf2a0c38e8a7c89b71b448d242fd848a4cec0b842ab863a39c20bdc4db02f620b417e866f0ab21fa418e81dc82f719bc17e84db0ab20aac5f58bb914e248fc38e870914d605ec17a8e7103b905ee1658b53030a19cc369817a8cdf0aac51b84db05fa20a42ac8beb059644dc6e4819913aa195e2ac88f6805300a406144db947e0bf41ae8bb916e6267a17ecbb905fa136c8728a3e8c3f2cbca53867c89b70bf432b84db00fe2ee41ae87ef065629ec91f87090c3e1944a4c939d15061de441586c9139a1c0230fcbb906ba48fc384807f17d60cac53e8b2f0d8a19cc0c28db705ea47bc41594a728350bf632b84db00fe0b2c416866f05fa29f45e486c5176a131217ec66f0cae136c03f8beb17720b2c328949915061b24691829313d6187c17e8a068cdf195c26d807f17722074a4c8beb0cde20b43f386c9148d207632b84db00fe2fac337882d23de2902337c35d057e0bd418e831f16a60b7c30f818500c219bc4f9465789b601fc1558beb17722e1c1ae87ef057e0b2c195881d14c6247ca4c8a710d9220a44cb87ed05ea)))) (q (q (q (ReplayFast.packedGroup 6 0x11dc2398213160d036e303881f0abe1fa418f8427011e16cc05280db19ee526c6ed8b0102b218d431d85f90a11181e0478a470c0e207c3aa855f0fd20c7c05985791f7e109c51e868916622d548a394728d1328f451a94e922ca1882303c81f0abe023c7df84270b8a50622f0c93d170e148c292841f1a01164e06883488a8f28a48eb8af68a570c7c51a82cb176645943f64519906e1f92219c34126c90d3e4b08c431c5e545c8a3434384fe43da12fcadd0fad08f63a18c0e83db10945c88fc8827b016c58440c3890e25ba02cc4fb19ca53cc2354057a2aa3b64630805700b21ff439b8b010e7a2b8403b84330acd016602b83890d1a31845df834e80af45546308bbf0a1e016402b837918c22efc09e8de10446030c75a8813073e0d1a061cbbf22aa31844388ed90686015c1bc850f0fa627244b2813d0b123784119823d04461ff44e38d83018626146c28a9d13de07b427d876106021cb43d08689051a2a6c12f85e1034e1b7211ecaad13f22afc5fa8aa10a563ccc396858d078208663ba8b10827b2efc630887100ae0de43e989c71b0626fc61f850f22aa4e641248709043204f455f912707fd030e5138a2f1fe235cc512868d0e12146202bcc61177e015c34a8bbf22aa3184438834300ae01643e989c1139225d45f58965047a2ab44fc8abf17ea29745508bab178a0c041e08f33057e3bbc11992df1bc2030c55b423d80ae181a02ccaaf15462b2a02bc343002a45544388c61177e0ee42db805904923cec40580df0e12015c5578acb14622b0455c8a5f0ec218f467289a712ee260c2c98dad0ee6204c2118eee80af1f4c4e38d83047a015c28c8a2e847b297452a823d14b1015e3e989c112ea271c6c18beb057e015c55689f9157e2adc71b8bc5060236645a092df10d2108c65e405780ae0c044f889f5047b1d843e740579de2015c11e8eb5154e2aa46aa879d0b2613dc70a423d9de238dc81088691196338c11e817a80b33b648aa8c61177e01642f08b97288907b61bc93990d1a162454c89ef09f63ffa09ecbbf18c23b6443891550fa6271c6c18519139225944e0890717d61b5c1a1801503da0c042a38b97027a037c6628f3b0b122cbc84a8a3e965f16249359384827b0ee409e8ef1165d2e5e1c583e907ca4822597ce4f0fa627044ba89c71b0635cc3cd881110262a9c55484f70422164c5874519944e3fc43e741ed8ad2146460089f4827b15a43e989c112ea271c6c1930d027a1d8463f8c010f3617bc0f684f710d2164c65e413da61a1f4c4e38d8315521f3c2ed8bab0ed22fe409e8c368a8f0c043e989c112ea27244458beb0a8e2aa45598a1109f606440088c3b199e31b22a3c569180207b469b854686872efc523850d0126455463083b9165e2aa456093b3151e34ac5fc80ed17b20d0c4084b2f8ec23184a7540c3a2aa2efc2f082490dba2e6c21780c320d121c68aa8bbf10e1181e6308bbf29462cbc75a87610c0d2a8e5518c03158114ae2958aac80930e24024880a90e31a647bf85e198c2455439b8fed0ce210bc2168b9b10e22e5c124824d1bc103762e38de10b6e4bdc06e85e097330bfc35b819117312e2e1b382e5171601443318415184133461b4921913a52f062c485d296074f842818505178200da45dc5df160622ea663d043196f400c27448eb8ece2bda081c08f10420c4c1c488eb22f6040c96746b3884a1aca307c85b10d9073e1908898814f183c0d48b89039e0054053924097e31e2c5884b6992d649fa0e7c1a90da60c5c7ee81ce83cb0d9c0a38d3f0b4a168c4eb89db11ae310c4b281e5208e475c9098bf11e462bda13dc27b1d65182635f870b0c1243721c8c10707220bb226acb69085e3a5204fc4d5197902765cd952e810f051c181809d010e027a653cfe508f532963858a6a930f261c523452f8a5e13a25cacb95147d1c1e3c18706994700d4018858284bf202c12f8de0972b290451b8a4713ca2804a68921e84a32e5411582510ea532861918bb0993f1ac452342ef80ea0c540d482ee8cf3325c2744257885e19e20a1c2570285325e0e1905c8e8b00843a282531689324e8fe84e8991728b46bf8a2e934b01cc08541d38d46074c3b0918f1021074e3518cf103a6314c4c741d38d4626945bf812110da22bc57b87611cf20a0464589d713b2260c5f18d8319821f543ce817303a606f2645c7f50fe603cc11c849b161d269632287611cce2f4413689a5254931fe3b089c71b062f443ce46798e8619e257ac19b15e931f6079895098df33845204c29a5ca1f4a5ffd2e51a852f36111953a963f3a443f947198e361c6465e49a5aa422692505cea5149127560d1843c92b325844ea48b39c2e29fa302c35b2945179e50a8a0914162c7c508435b86b638fa132ca11141e210450a41998bd2111431e8a01032206644f280110bce2f343028d1b127601742118419058625cc459895904ca07aa5fbc3730eb104a609487f296e71ad43608a0e96db3a446d04b538e3a2902597cf1b10212cae3558abe96170eb41a548eb871253f447592b695fb4fe4176424b84ee092a570c389258a3cea4ead1d71b3e42424e6c00b257126ee81292e0936b162c5cf44998b2a1c7483287f313a2240c678849891d70fe412b94fc8f9f1aec672420d848e459a050c1a9061e0ad43689199041a08143e790d129c2) (ReplayFast.packedGroup 6 0x1fc51e8829084e37443f790f506a2479463a421980f2043c173852100fe28f42ca8829084e37443f789d7237a43d458f8351048e479451a94e904c650c4a67836117c21c9c10c427980f2043c173852100fe28f40f3827923ae03643ba8626824b02340928079021e0b9c414852100fe28f42ca8dd1039a079c384819e82bf46a487a412580f2043c17388290fca1484213875b0f5a03640af80330bfe18e4092851728e9057e01b85fd02bd023603c810f10520b9c290807f147a109c018808d0eb620448a385d51476154c5d18ff90f5a057a046c52100f2043c173807f147a20a404683131b460ab40f787c70e12079a0f7c62d0a0a389a046c079021e0b9c414842703de154c5768031006a002c04684570a9a3014a7341ef83de043c03c8829084e1484173807f171e09840188a3d03ce09e413b84ed02bd09e6087807905ce20a46e88c8f0a4201fc51e8595044a275c87a80d9048e290439384250a4624d448c8a3708ca47dc51484d3162109de087807905ce20a46e88c8f0a4201fc51e87e3044a275c87a83511482578460c4225947a165484f41ef8a4201e408782e700fe28f42ca88291ba207340f387090f8609dc38041e78b2a09e48de41cd991e3a445208c9103ce2af20cfc70125121f1a03dc0370a0617f49de4079821e01e4416856d021e01e441681ef0fde067c03d8bc9264501ee0cf810f00f20ee40f785210c1a286c0ee8a3501ae01ec112419f83de01e408782930f6901e6290810f00f20734414835b1912154c24c8a3d00fe1b2477487791e160c8c0cf851b26550d6e08781cd1052286c0f785210abe50ac7b7807f191e290c5208a3d0c7a16542c087f713ae109461e41cd943607bc3f78521021e291c34a855f01660d6c06b8a3d039a0c84864860486b7043c0f78a1b0d2a02cc2af87ef0a42505c19090c91d0201fc1ad46958a42291c0f9868d01ae51dc52089e50e3a01844de468d8fde131651e8595123d01e650d80790a42043c26280b316aa0362262c10f00f2157c0f78e91105250ac7b78c8f148228dc6408a0080f307bc290810f093228f403f80d700f228d450d832303ba45949cb41fb924a28b20f7c10f0c1a01ec0f740e58b2a25244eb80e483df07bc51e85950a4207ec2628a3b0bd2530449e8bb9120e43d4072c0e50fe507ee0878b8d03f61262344c5e91206478433ac5470ae2224406041b3836624ba31dcbd313d907be087852100fe07bc06b8a350d8a13145d19484898b1b1426242138d8a2ed410941ef821e2e3429080d7146a01fc31d88291dd254143628ee51df607bc33a463b8a42035c0878b8d0a1701f42854499943627942ca91db146d089651e8a47148219342ca871d0fe606cc4e841cd947629042f484991401072e0e581cd044a0a1c74e449d95da08ac7d88701050e07321fdd5d91ef10ba68d885228367240c40a881123ae15bc2b88119099e30da0c0d2a1006d043e2908a3f030228f406b8a3500fe167c08782e9211637e474093e524d237a4a6889d713a2204ca1988d711c607cc3358a1a821f060451e810f0a2a5342087c521021e060451e8e7d00fb01f403f4181947e176c087859f030206cc291841529461feca7241b3947e043c0c085db0a42167c36288110eb63bec348843b0cea05f40d98709170506ce2ed91d7102220542cf8e09179e361c4eb89d113b6133c48189650ae204640d98af6807b00f407180c083671d6c33d85db0a4228ec69283fb0a46291c93e8039082e0ba4375883f1342286a0c0c5db0b3e24bc499890313ae1fcc3fb80e5848e15c4072856f093a205440891d70232133c588410f947e167c0d98a3d0bb6043c5208a431e4a325449789331b3e306c393872912062c3c40a91d70ae2046457b410f947e06cc51e810f0b3e18ec0c08279a13e275a0c0c82b0d921fcc58f87091bf21de420d87c104f218440e481810e0518ee344863b148d1a262ed859f13ae276c49989651a4a2d8231dd251148106ce51f85210b3e01fc52081b305d218ea0d9c10f0a42290451f859f036618ee6d48a468367035c0d98a34821f290451f859f021e28f46d5863a821f167c2ed8a411a1624bc5c389331206257c4eb85710c321fcc3fb810f048e45b231dc5210fee01fc06b926905d249c230fc061007d181e50d8c99146d16061b38a3688e72bfc1b995d9284d01f606b807d0c3d10d67da8928866f43548b34255a9a234720f6c1b72052099a06dca4b03da095406d8337143510162c08b1a866f207c761808f16aa535a06dc25503da292c06d8a35011e0cdcacd961508690cde047959b26e1036e0f682551496036c40f8405148228d40478337086b2d5467943379472036c6e289e484ab095452541ed949607b412ad32f0e122cc412a8885008e036c0478a47148a286c52089e514721ac431f8b7c83db292c51b81ed12962902162cc432981084e5c686c512da13120f6ceff011e19441098b3b2c160c4c34c833718ba28e46be818500a207b2109c0db103e101451a8a391dfe036c047821313c627dc4fc8f2b193e0afc6e04213819628f4328808f1dfe2d5440f8425058a0c745e487e71b7e1a64109806110350b160658a3d011e3bfc5aa80db0ca2318c21a8213057e57c4509870b1ce9084e3288a2d1ada364c4928e750f4e25cc163805f131626c437786f1058a)) (q (ReplayFast.packedGroup 6 0x5ae2bc850f05720c6450d831f146e0c84500855d0fca023c5208251148e15e478d816b05ce1d6c3b08a430d220d0c38042e7947a14347764251948e29145aa8c2a82d71ffc18c855d063e0c8439e850d09d205ac128944485733c6c0718321063226b473e407d946e023c5238a010536286c3f780db0a420ae4a4880d7014a01f451a94e928ee29041a9950e857314840478a470fde036c51f8d2512c2258c4998d83130e2d543b08a4316ba3c920e7c0d7013228d20b5ca3b1486023c52387ef01b628fc3f287eb10420c8451b8a010ec20a6c353868a81c7023c52580791472073c500855d147a48dc44c87e5146e0bd418c8829143628fc78d858f0c0e275c4e888d71206038c0b58191148105ae0c2808f149628dc76e8a45168a037c68e88110ede05aa071c367092e0b942b8856f1022038c267816a856f01e47b941cf8daa073a149c0791472267c27d871d0c1a28dc03c8a390fde163c92889d913b6360c4b2895d1c3e407c50089e520623c22142ca4315c631bc0508a4684ff25844eb8d9f0c2e1fcc3fb8ffd09464b8213cc891007909de9f491e8834b140c282882f19be2d1c5d3812702b62ff40d2426786d6524a131c723271908963ca84c91d0e1fd210dc3091f11040608080da83e70acca2341ef80e22d120f6c31b1cb9079e4e489650ead073615a957e828b051469f416b993227444818815074a0d9c2a388910ae200f42ee82c30181053e0838079147213a48218e7f146a400ca724125a3ae30da083ca370203290c06c850f147a053c0808c8f06ce290450081771902301c0c88727020e32642cd8124829f03642ac91351f1a040606c814f020205ac52141018da60404073416b81b2195c523836701b2195c0a7877b148a191416581f30e1a50e44eb89d913ba279446b899110a64b4c5b8850f1cf239f43c58a3d08ee11d42b58af724ee0b0441f414f81b2143c52180d90cae053a0b2c5e907fd053e0ee8a3505961fbc5238a010ec21a9c3349105148a1c24274822b116a1c0425f90d8824b32f4087ca290b1a21a2083c2f70c7a275c4bb88d71306447416e877314521d72072d12714ed036603c8a38814f17a431e8b51187e240c49d9487089244fc2b78447194d02363129172810b2d548a34079811a01e40878521010a0c4ca86882d1ff2582c34c80a7178e47bc03f85e7147a03644eb89d91266310c4c18d8301ca17a4a6040e595262a3c4f6876103d903662908079010a0c4c087882d014e47bc03f8a3d178e54347fc808d21ea46f41a8824705d606ac0a7815b004e125406c8a93151e1d842c68813073e56742398a3481b3148403c810f010a0c4c41680a723de01fc51e85e9058a0392053ca41021e01e4042960b0d323fe4a868313011a029c51e859501b22d5436f8dab0b2a43d48de83510e3a27e45498425183217a4291863d0bc224bc2f5927c81b316546d591bd0e3a030e8a38a92814f02140468079021e1484053882d00fe2f2406b950d0626030c175814f02b65744a1340c3870a2d1c1c39437090e10145bc803127ba0ae2053c08d014e25dc52391871489029e03c810f2c161a64189808d13ae277c1a88a450c7e3062042c0a7010a02ce28a8a3c810b01e4046810f014e02cc2a980850fde165406189d713b224cc45b8d8301b229ac55b89f30a464ebc139841700aa017c083918d170a2acc34c90cb0b1a28a43c591f31621041e55b8a6b18c6283c9f9830300224774689816b04ce20fc5ad91f3115a1da479040d98b2a342a061c59500f2023408780a70166021487a8b1f24e20d448f293b915d9029e04280790fde148408780a70186157c18c87eb0d321a3403f80d7219228d4a748a3b148231d4500871d084a36a45ec8ef10b52169c1ce88148187029c04287ef098a023429080d7146a036429080d729d228d403f80a7010a02343f78a41146e28ec63a88d11b522f643cb8cf313ba16a42d3875b10a64574061862f0785030e36692ad0186265a053c08d148d021603c80850d8a1484a1d8aed0a4202340538a3d01ae142a06ccb551bd5029e04286c501b1021651b808d0a4201fc51e864f148e148403f8a3d0b2a01e404680a70436021451a8e4f19e50216042849c81b3148403c943b011a029c06c875b16aa36240e4828504fe2c4c10c408d80f2148408782e700fe28f404688f7249a1b3c2a980d90eb61a7ca7285e92b52189a07fd30119e502362908079021e0b9c03f8a3d0b2a20a42138dd1011a2ebc1898da303ce1c2474882251292275c87a8351020e0bb407f81af05d5041e01282b314f207bc1cf953681ff57641a888291ef210e451a815b020e0cbc1fc85d50f7e3e2a046c08d01fe043c03c82e70aa6148403f8a3d0b2a20a46e881cd03ce1c2413b8165024a086651a8a370c9a34720b2c02502c904966e8852123360ed411182b70f861d6c06c40ff811a01e408788291ba20b9c6478427024a13b42828503006e043413c821912ee098c14980ff1b7e32b45204293821e148403c82e700fe28f441481250a0a02342818037021a13b413c821912ee098c8de89d11266109c6e88a35148227945008a43183a4124133426380f2043c41484271ba23a4407f8e910432043c03c8829084e0b9c14989d104c50a4e499852100fe28f451a8a41183a1ca413389e484c701e408782e70a42) (ReplayFast.packedGroup 6 0x1484052808d148e01fc500807d13ca004435f823114361ae402c81b514821c740c881e90a1a28ec47d836d06de09442118cbd09d205a402984191075014e161808100a63e12128c07f14021afc0c8871d11f60dbc1b6807d13ca00447bb897b12fa2c8c48d88bd13b23df40f587f326fe1e6477641e9811a0294118805900fe280403e8a1b148e06d452086bf13ca183446d89650a1a53448d98d24836b14340468a47046202941098a3f09f601f44f286c500b201fc50086b914361afc00894d1089a06d47968415085a11ac2c18915123a24642608bb9117a258c84d81e905223f3a02cca1b148e01fc50086bf00fa27940088a4b01b6208476c8a3f148a2d543048a410d8a2d947a1844d1e5a1054299842f00b22e6c4044231814a02345238b3b147e143451d82311496073e4108ed9039d08c60468a47014a143451d8b3b29a228fc27d807d13ca0c4c03f8a010d7e004411886c52332266421d84691232245c5ec8963134e475c56a8fce8463023452380a5167628fc520871d03cb2d3c4cf41cf99da2912052c08d014a036c03c8a390a1a053e5238a3b01b601e451c814f0cca28f20a7c2b701b502960a78a39011a01fc052807d0a1a2e520a7c0a51482023451f8a37148e01fc500807d0d662792052c08d0122292c51f8a37148e01f403f8a0113ca1b1411880a5020228e4a4889708203291c3628a3700fa279451f814700fe280427d891112c6410c30d4091947e01fc03e8a37148e28044f280791472024436291b312e102460e78a3e811b01fc03e808f0d922ce45258079147226a4026811b08363c2c1a1847101560c8c5d894d114760234633809081571b2420d83431e1636942a8808d166d01360478a4b00f228e4364807f00fa013446c92a30a5a3cb2048c08f00fe280403e86b91436292c03c8a39135228fc4f28a3703ca2bea03fc07d13ca01fc0488a3f020253440558a47011e3c546fc8a4b143628dc03c8367028e28e48d98d3e8157024451f807d13ca01fc1288a4b09ba28dc0a3810129a213ec30d896112d224cc429814f1472158c8c69585015641da128c0791472053e03f81010d9a19e2080c101148e023c083ca4b00f23212080c07f0a1a28e403c8a4b0202137451b410180fe040450d8317057904060488a3f00fa27940a383b90a1a28e403c8a4b1282290403084fb084a2feca4880d7146a53a432940ab81ae5242048c0db00f228e4286807f0d9a036c03c8679147101fe03f8091147e036c2ac91350fde4c8c1558b89020e286a048c0ab0c1a5344048808f29450246048807f2366292a055c50d00fd02460808a4b0122053c08080910156292c03f8a890906073e5208293148d02ae03e89e5012228dc0a3860d29a202ac51d40918c1a37e40488a4729a228ec48294c081230c7403f855101222ec20a7c14f14350406306807f011e1434071d4d1294502ae30c82c512c101fe03e89e5147201fc03c8a3d01b628fca4880ab146e038c6da8a1a81c728e403f8a3d00f2036c0558a3f1496011c7fb40ab947201e406d8a3f14960c7488586d5148e290c18f816a81231b54369831d17264c8a03ec07d0aba073c07187df0122286c0558a37172620ac08086d321924c8a080c091143602ac51b807d0aba040412a82510a55095607181010d8a29040488a1b015628dc03e8a0108ba28fc0e7882b148e29145aa860884a3073c0488a1b015628dc4158a4701c61f7c03e855d1726292c08086c514821c7422e8a3f0a1a534451d8ce90eb6143c2748b3f147a11b45e7410180fa024450d80ab146e117451f81cf10560944523409180fa024403e8075051613a2055c3b9039e038c3ef807d0aba02ac36a90c9020102ae1dc81cf01c61f7c03e855d01561b3c7868101948e040411342519882267a055ca0101c61a640e7807d148209445258c8101561ca43938a4710521b2451f82f71485038e03e855d01c61faa128ca01011e290412882cb24e60ee4523829b03220ae403e850f0a1a28f451d91470eb61444274822b08663a720e7c255147e01f46e4855d1892286c3148a010fd20bd451b87e5039e292c047850f148e28f414d83190d8a29040c883d7148a0e0415c4319811e310452341cf84aa28fc03e855d0fca073c52183190d9e291c18fcc2507fd0c66520807d0aba1f9434c8c491436372451b8629140232043938729039e290c12a8a3f05ef22ec1ff41cf80fa15746248a1b0c5228046e48a37039e1f9212ac07d0aba312450d86291402372451b87e501b604040e7c6c9148e1b140558a4080fb28e403c8a4b01b6023c51f8a4700fa0bdc52082550fd2155ca688a3b209e290c1f18a3900f2292c0478a4701b628fc27d8a3b0bae28f405281cf2462286a12aca3900f2292c17b808f148e036c51f84fb04aa524478d90cd0c2d095651c80791496208451b80db01ae28d428a825485ef01f451c8079149605ac3628fd7147624c403c80db147e292c0478a47147a52441a7901e82d728e403c8a4b011e291c06d8a4300fe31da03eca3902d601e406d831f14960c8418c82f51e3601f215cca37143628d4a74947716ad05ae51c80790642036c18c878c81c7143c1908a010632286c18f8a3702d6292c0718a470156290451e82b9020214444bc844d1476328c58b81c885cf2d5477642b9863e05ac071855d0a31))) (q (q (ReplayFast.packedGroup 6 0x1c41944cb800e285a264c007155d13160038a728983001c41c4325800e0c92193c007064d12fe0038aca893b001c41a449b800e2b3a24cc0071529125e00385648917001c5424483800e28c223bc00713f511d600386d688e7001c55c4471800e1b6a22ec00715a5115e90991d710d105161b58144889b29046708a42887f1ad48a5443b800e4c74524433b800e29220d9c70103661bfa05ec0bd067510ce0bf90a884df09bc34344278b8629a220dc75b1ae51016531858b14d10fc61a1935106950f8e5dc8e0887af466c8ce439d9c86009a1c2c58d0a8d0e068c983b486e30bec807431f86ce0bec65a87d713a616942d18be30e3641ac587921307460c7a1b6c72f0e021bfc308936686b73b6c161894286ab3944368874a869f0bec82386b5107e1e1c89c818b20c23bca19cd2171c3507ae35e81ea865f196449b432390160d1c1118de086430b0c421431f863a178c57b431d93822ee442f881086333a647ed43178d3a18f44e08975169a06442128317296e004a18bc69d0c7a27044ba8b4d0316064c65789c712322e1c212846b08ce128c21f813d0a4d0c4e212863d0d3a3aa427d8d03168227044e3819103262464915846b19563dac9ab42f784e230da162d1d700f90af627c84ca857303bc5cf401b848e23b44c98371003603bc6ce872a856f0dcc17882ed061e06ba01dc03b107d0aae38d835f13a50a7e1c48e6281bb172406e429391d21eaa148c2fb0faa272c42989c117d600641b28f8f00c6240416082c3126e2e7c212841701da20ec1e588a50536065a00ec2fb0faa271c48c89c117d625d43cf8425296e24dc6bc805b003a254a145c1150791089e4e38985044d0956a5780630cba5272128c3a510e5092e3d98369212508c629291290a4e129420f8cbd10860b0c7c7422fa33610bc64942278ec22f6422294ee84271aa421441ffa3be13a20f4d5d921f10796012855b257618cc255919f09d1077e4178e4d0139073e15a8672836b1aac3b686450ee643546ae8121186d06ce1148223067200dc240848b1039066637886f30c96126c266885c82d700a45ce4165856a0c3c1f8414f848608fc747412f82ba156c2de8d45168e0e5400b411b9de221a488441078c7a1dcc3d54103856a54f2080c0ef20a1036e3d0879d048a128c58740d991960a7a06bc8451141032e2d382fb0ba61f5c25385a1138102ae29394af00c902963eb89bf23c21f445884091950e2a1465a8a62811f2ce4951408d83be08ba03fc30f259901f64e4896503ce3ee461b407997c6079c4ac40598e121d443f98e0924f601cc0ab8589231228f2029c69b05de4c72027c2b507e22e9c8d28127167101361208b0e808f18f460595652359001e003804d1495001e02c8053000e290c02780470c1a2904420807f14021a8403e8b3b1436143c51e850d033228ea02cc007008e200451e816500fe28040038a43009e290451b8c0700a601f4023860d10821a844f28c1b0a1a28ec22287971276244c79b4053947e013c023800714861fbc6ca811b148201fc50083ff0d4218f422285df19d224ec60d875b12e6412466e88d31b3e2f74777839f0a3e28d2027c007148601fc500807d13ca1ab40278a3b088a014c51f94d1184a291c49d89131d5e10543fd8f9880a7001c023804f1476290c32b850f176e291a027c50d008d013606d808f148e011c0038226808f05ac003c07f140201f44f28007146e013c52380470d8a29040268a3900f2036c3598a3e809b14340264047809a321402c804f148e01fc500807d13ca00440038a37009a14e4029810d00f2292c06d8047147e28d4046888911fe258c0438f1d1c3e22041aa8f6a811b013c523807901b628fc27d807d13ca001c51b807f14020a6c35f80111b06213c48c891119c64774235865d148101660278a4700fe280403e89e50022001c3178a37009a286c1918bb10fd628e42a980611a1a57c444489111481013e003804d00fe01f404786c9149601e42388ca11471001e02680071042041a003c04d000e023c3648a4b1e860362003c04d00fa013c52086c5175e001a027c04d00a6013c51f8a4700fe280403e89e500b2143451c807917ce292c52280cb02050166029804d009e28fc03f8a0100fa279450d95f11472291c27d86bf00b2236c4b2850f24ae28f2027cbb50aa620b436481fe809b014c019807f140201f402680db00f228e44d48559148e053c0aa8bed105a25b49658a1b0d72084c34c812f026a505c520871d032223ec1a88d1504960d2a026c04d0f220234525804f01221b14080874f00b1013ea68807d147202941dc80cb147a5244027807f00fa422c0d99584814b28e451f807d13ca28dc740804701ae286ca488f6c81230234525804d0f2228fc51d807f00fa073c5ca408d809a28fc0468a410e3a01e40f28a38811b01e451c804d0f22024451f8a3b0d8a33b4522808d25161bf2046c07f1476013451f879100f228e46768a450d8a024402980312116113451a8f2d03920ebc21792fd1c01013651f94d1148e023c52580791472143c51e808d18b60132046ca47011e292c2c7807f08e201e451c8053021a19ec08d86df015649f44e8860680a70234523807d014a014c51c80791496036c41080cb147e28f4a4884fb1e36185c9bb8961148224cc3628baf2b09013e2b1804e80a7) (ReplayFast.packedGroup 6 0x14b429982f503ee060c0ae815102ae0fac1e883e7147e07d459c8c7b1c4a304c1cd418383ee290419d8dbb0a5a14cc0c18a3f038a07d45eb839f0a5a14cc15a83510676488c4e08bb9040a3fac5cd870928f108162968533056a2d7c71241f58676003c35a852d148e3aa427d89c7123207d20e2c33b001e1ad429692231382271c48c81c5148e13ec0fac46b084a158451c41c58a660fa41a8833b0d6a286c4128a4b00520bf451a8a4528aa4bf20c1ca41067614b429982f503060aa40e2820525b208240fa8606841300c401a857a83eb14cc29682a9006200d41a8833b0d6a209c1e98a4b10ea0bf4522418386a20cec52086b50a66060c413882f14961ae4523418383ee003c19d8a410d6a286c6dd852d0a66060c30482b500ce0e7c3ed8037146a04d40fa8637189613b42828a3917361094525846b005224520fad18524b5060e19d8a4706a2290435a87d313822ee40c181b19bea292a0c1c33b148214cc0fb852d0716060c0d88aed1476082c30381f50676290435a87d3138e360c104420b873e2f4c2f042098a660cec5238a410d6a14b417a8205051a3bfc5228d7d2205060e299837928ee0cec50d8a4706a214b40b481c305c6061416c8183262e318408f8a3883ef0d44520852d0a660bd495083e504160a3415a82af07ce291c362838d06f251dc0fb8169038608240c28e0d045a28fc171c33b0d6a286c29987d323a22704522897517d6318488e82e31472018c02d8fc91076482a116c33b148e1ad475484fb23a2271c2558a4483ef14cc52083510676291c3628379071a1ad411681f7147e3aa427d8c3b138e35f4255cd830f421d6c96041f78a6629041a8833b148e1b141bc8a3528ee2e6c6dd82f521822bb451d81f70ab628e43648637095612dc2f085e91cfa362c8a346c986761ad450d85d5023e455c40a8bd900b63f8c82d41f7816a07dc31a46c586761afe35a8a4b0d731c7480946a782a22ce2091c825056a45ac3a38c13173607b2088d1630bbe3aa435d84fb20e62fe44e389bf1b0630fc5ec853f02223afc091901c888f1a9c35184ca8607111c41d426b8b1214920eac02d0c8a13442668b810d0e1bdc135817306ae0e840de830303aa0f0a359d17f146919964eb86648d6330247da40c9819204da29dc5b10b6a009a271c82f0a06138c4ce853a839f20bc0e746ad8d862aea352c5b10b6a12844178e590f961f6caa646a1905e17ec0aa80b30a351a7e28185f90c6d1a6e06a83488d2b0c9c1f9468d8b6648ca345d259006d1a0e368882f056a055460a94468cfb0324277443382b618d20e6c82f039a1b4415a84db002a1e3c143820687bb4c1c349434b85da0bc40d48328856326c4370881085071b443c787c305120a0c1a34285a5ea20142dc92f6818f3dec36181a102fe0f3401380c7069503464cc828500620344219834a850b2ce41429336801b100c361867325fa3dec00683af075a2ce498382b12656378c1ee87c0801b1b0c7bd8e310ce62da41a4800d0e7d19e6107902c84db09b47c14673885a19c2334c6c713191996abb90d48caf16ec32b465d85da0bacaec865288af478422b46598bb609fa32bc5b9004d194e1a68d050865192e01884330acd17f63b78bc28bcf17f42f380368c7325cc7af462f904a18b640288030b722e6a05ec6e5017a42d2314ca71194a29ba30ac6151525172e35d85ca8c2b2a443868a968c272a443858a8c893f3844541413f893e04fc30a861315ee15bc4908c468c4f0da458746258b2a2ee448391f08c1746fc3e946099b7627fc296460785ea3fec6dd460595b60cea047cbfd011d047e35a8f9e8003047c00042a38be626bc2a140018d0655948d680011b7105ee0bd82a28b4b0b0477141458b4a0512027c6cb009d02562ef809480a71b1c02942918d760a420d9d22f0365074e38681d28a971eec2a54603804226222b4c5690c1517462b485d08b9b15a42e640098ad20022248c56909211806a9f8a3c819b033451e45bb8b7628f22bfc57f147903260648a3c819f033c51e40d581aa28f22c2c585147916de2db8a3c8b7316e451e45fd8c0628f22fdc5fb147917e62fc8a3c8bef17dc51e45b58b6a28f22d9c5b3147916c62d88a3c891b123451e45e78c0228f2247c48f1479121e2438a3c8bc32c6c51e4451801611444cc402b8b2a00aa2eec4b50cf9013e187804e87cb0f944b340038b2a000a0f0c03503c1175e3f7939c8ba70d7cace45c98d4a2a0a17cc2f916e1168617d879e87c314b41f04587a276122a25fce69097d160e9e0833a8b031b4479c421b8d82086a2bcc30918c915b63608b6e861b0bec18645678eb202fa2b2c827252d158e18a91aa830f061c24c412f862204ba2b0c50d0cf102be2ad80ae8abf1cec931455da652122a2accd1f0905132673584c8881310249c045579d4a132a2a9cea91a562fe44e089c90b4a168c5dc89652136475c08a902e89df161c51e404d89f6052444e889f10b6004c277846b203a354c3b2804c8aa307c42228f128a9b1a8c34042858f8a1f04156849c835f292ca8d87f281230a144d1406d804e01b45a4942d035d001e00380908a67001ca36452d800e282a295c0070acd147e00390788a37001c9ef4519800e3dfa28ac00710a9143e00393d28a17001c66544f9800e4e6226ec0070ac10ca60038328899f)) (q (ReplayFast.packedGroup 6 0xad417a808907de0e7c3ed80b081f714cc19d8dbb0002010c52381b10ea2055c29682b505ea33a45ee80891abd0166384860d149601640d740b1943651dc51a927b03061b9a044c2f50a6614b419d8dbb0086291c00086d1009a06c430687510e861d6c0ef872f148a1dac52187710ede055c06f87091496286c18083b906a20f4c08280fb06ee1fd451a89d713b6310c5f189650fa638dc80e81e518a2152c3dd8089006e02c42a4813683cb06c43068a3b29a2186c22f853c83bf0ad41cd81ed1d660ddc9eb41b186760134525852d0002010c5238533056a286c6dd82f5147e0c34417953d039e0e7c97e9477146a204c3ad84db0e121cbc93d86e7148a060e4eb86ed1145013629680010086291c3688533056a0cec50d8dbb07720bd479f87410f8618b43ad8d73147e0c340ae81832a79010e02180010a5a204c40a875b0ec2290c363804d147617a40a4cc970bc1013677281c315d9010e00085330086252c000804306761aec50d83010a5a074429983b9147e3aa427d89c71392360c48c8965036234ac61380ed02260524026889f1486216c3638cf1002629142358737236106c651f83b90245010e19d86bb14360c0429681d10a660ee45258043147e3aa427d89c71b06048c2a9833a80870cec525839f0d76286c29983b900861f4c4e089bf177200a461f8a35036233c440891d7148a1d6c3b38e01186e04742f0862522224d4a0d8ca4b0f220004296853306a24bf43fa8709289a06c451c90f5090e34b20d8d2fd085e13a40ce867680870cec35d87d31496286c4e08bb9213600a4090852d03a214cc1dc804317a205ec1d588f11195010e4078a4b143627040148a35138e360c5dc81210baa0cec6dd853302ba0e7c35d879107720bd43ce87a10e1251342788c3704c209c402183ef06a24bf40f28a3921ea04662438067a33e1782021c4ed1496286c4e08029146a271c4c28bb9067636ec299815d0d76019c700804314861a142228aed1475019e1a883e91a0e1fda021ce01008600dc3c181b30691010e2c985171dda1a6a000c33b143636ec29982f514821ad40008067148e077c0ae81f5073e0fcc1f78827051a292c38e81f71d52010c4e3880f1fa5010e525871d06761ad47548c3b1382272427b8975177206c48eb82d705aa0b341b7916f0cc232f408c811d00863fd20fac33b1b7614cc0ef815d00ce291c0008a410d6a14b40fa88272afe0a341578ddf101a1c2461d84ed0dd107d640a81f50be617bc44141f58676019c5238a1b1482292c0fb86b50a5a074429983b91c5a07d20fbc33b0d6a212c4bf41f590261da45f0886911962bdc38e86b502f61e8c27b8b0f06de404a0efc33b00ce291c0008a4114360c0429681d10a660bd451f81df038b0e7c0e241df8676019c5238a1b147e3aa44e3891909f6290435a83010a5a074460b881529a217942868a39084a11ac40980130ed2183a0e2cea9139225944e38d8309f61ad41dc81231a56309c09c80ed02260fbc1468c3b0f421c8438f87690631048e2f285e3101e1e841208bd11bdd019e29983b90676286c1808dbb05ea000429682b52a7a28fc520922300ce3f0c525812302a3176c2c780788247286c520833b1b7614b429982b505ea00040338fc32a7a488c4e08bb9149625fc5c3899f112e28e482089c480cf290419d8dbb05ea0004299852d056a54f451f9223139225944e3898513822ee450d858900ce04e40a88bf30c3218742f284ed02463164525897f0fe638f458f87090f564b9c6268a42824714cc19d8dbb02ae162429682b5073e0f7c0918c1316be4fd2091ca4b1a9e204a033ca41067636ec17a80010a6614b415a953d147e488c4e48965138e26144e08bb914360c041dc83ef07f20e7c4128a4b17ba2f840f388130052471c4bf8e3d147640bc3ad8a350f5609841d78a43266e1b2c34740018676290435a8a1b1b7614b429983510002019c52386cb148618f40918a3f061a05740c18a4b2ada0cec417815d17b6175431b85030fb651dc8ab4183905e2e6c1c683791826430428293d7267e46440ef4123948614cc0e28379146a0cec9118a43143614cc5e28e371b3221a442b83170731019e00083510676290435a8a1b060214b40e885330f2211d433d8067147e3aa427d89c1138e2ee448c81b106f251dc51a81230a72408471b8ef110d221b442b890f002611ac2348fcb0895048e51a833b143628fc75489c912ca0c0429983b929a2309c83990211c6e1472033c79106a20cec5208dbb0a66019c1bc8827218251dc51a812318c251f462541238676286c35a87d3137e28e408f8c1d05b20b8a033c33b06a21afc52040019482060c0338a472646290c50d833b0a662e6c1bc9477000243042e38a3f062628e2000ca430c7a0cec35a8a1b000228ec0918a3f06263212091c533104e048a000ca430676286c180852d03a211144a195931a3645144c087630001048e19d8dbb0a6605742aa86350baa3002033ca410306290c31e833b0d6a36ec29983b90a5a0bd43c882b500ce3cfc0918b9b071613b471292090eb6003c61184451476143451c842508d62454489897516a22d34703868080cf14b429982b506761ad450d8dbb1496071451f830d02ba20bc03387db146a00a462a41c594960d4419d860d19c227045dc93cd0fed060e520833b1b76) (ReplayFast.packedGroup 6 0x6ac82b40dd80e60dfc346874d1796033c86d865326b6477c051c2eb00e20ca204cc32b0c1a01cc3f7833b01320cec28c87d3138225d40fd8533137e2fac5c3821f01ba028c12a87cd1f5218fc7a285e923c229bc2a383711f1e2c3a12ac51922ae340c169811e81bb14643e989c112ea07ec29980dd0c7e29bc5628a810522007210fc33b0a321f4c4e0897503f626fc4e38d8314d62ad45468ab714fa3eac837879723c205f63c5829105322c4206ec5190fa6271c6c189c110d62fac4ba80dd0c52127c6818425048a142c254825512a5037628c86610326062c06e8163195e2a020b1ccf11cce1d7c263812108f1037625f8a828153291c52291871471026628c80730fa627045c380991bbe16cc051826b00a20e5c1cf93d917a626aa051ca81150635fc53b40999482469c03985190fa629041bf880b0e1227044ba8661030a0b9c17590f9013251f4244837f101601cc05480a30c6612dc2848753006a178410f83b4815310e42f040998152125a039c33b013201cc06e8a691fee267a06ec09900e6058c19a84c101ba29b43a08a6902fa267c6b98bab1c061d6c1cf8a6f1d3a0c8c97b842f06a902661a784ed05b2145c4cf817d00e6058c7fb85330eee2954264835301321f5436889c117d60b741f381851fd90d3e0be816305b2267c29587410bb62054408853d073e1d6c1a79003068a4bdc1c1852e8a7b14f4295899f1c06291229ec517148514be7468e510da22da2190c2c1064114ae0398a3e8a3b449c545451782fa01cc299816305b241ec0c284ed01ba267c2788ba1197d13c67fb8a5481bb058c36187410ce641ec201817d25ee202c6f080dd0cd2094c1268aed16d2159c6f18341159913b60be8a1a85b301cc0b184c110fe0cd427683a105b22062276ca5514b629743af8d73133d137e26f8490869f20541cf832282c701cc0b1833b133e0cac039850d208605f429983ff0fae26fc61f91e107b6475c54f886311ea0eac039850d09d2410c4cf817d20060ffc51f85330fae26fc8f08c3f153e475c57b8469139225944e08beb12ea286c5228a41069e18fc16189b089c31ad455344dba08e225c0414485890a1bfa104c20901aa4b9a07fd34f0bd2299407f8a50895717a45288fa9241d0f4e34c8dcd0b95075e0678bca8277146462940859916288a039c33b0a1a02148bf94e9027616fc47c817d133e156c2df862100e614dc1e9888680e745fc0be9477104600040288073182633641a88dc703ae1a64a7f87c2810b143404284ab133e0ffc26cc5e9196d04ee09d917f0a1a12aea74845b133d04ee19d850d02fa12ac4cf84d900021f5c4e58853137e30fc4e0890704320d4497b8b15092a04ec523930d1476125419586df228e17a454f875b04ea06bc8018921230220c437f44d98956267c22d94e908b60e7c262ce0109d112ae4cf847f8a1a0b9a23cc26d16790506163883e82774f6431d930d02762f4c532413b87860f1409d814082fb05f44cf837f0a1a086223acb770ccd11a68a388110bb62a2a211c3db0bd241c21ccc39924650f961f28a3e87a33c5c73e417d8a5e05f4124880b11ba1cc4260842307a213a222fc75b1dd9114e68e8fb2885b10b45378a651afe29c2216c42d15222a4c225ccf514a110b62f48bd31a3a51846bf8a5c82fb05f42868c830109108e03a855b07a614da042ca3b010a267a1edcbab17a62a2a0bec50d102e202c40384c1182601dc1ed87b10e120cec27492ff074e06140be8b7320ba36fc67e8a4087df3a8ca7243eb9fee28fa1f3d4e91756352a1f2c5db29c90f7e5538b4115510f6e29583d3881a45621e8cf3b00ee0bc4176819b06510e6e5d58a688733201c60984c0871b29c48e88a6a86df13149118a6a8667181456e84c4863305742ad85bc862f04848fc414182824572186cd690cd210bc6f093d085fb29ac314865e85c70ccc2b842d99756267a07bc5031d0a2cfc11580f706ee13846e7863685af002c7428b3f0046124216ac6d1216d050e03b924f0d8e35c4217842d004e491c0e18142859b056c1ed8e22855316c429d8b4705661cd431583f8851b1bd4378876f08f1098698992468483121c382422d83662bfa10ec373016244cc3ed869b006d082606782091d0a1802105ca530dfd082624786fe840b20941e893d7076e2034229933e83ef4e940fac22328ae1f6c2bf953a83db48bc576419d833a070c10e41e580ce121c97e81df820a009a0d8c48d00cd06be3b488ea81631e0c05841958dfe121c0134183902230e430b417b8cbe199c32182432961010e15a8c13104a010a082c0cf01f73de42f040c9847e38540bd8cdd0846233432181950ccd02267548b750f9d013623f85e080870e340f640018a5a00040218a470da214cc15a81b10c1a0134044875b0f8a03ec52180c91e5103ee0d8860d009a14b40008043148e1b4429982b501121d6c3e286110ed61bfc52240c9809a14b40008043148e1b4429982b501121d6c3e284d90a95022604481b08163123437f408990221834a6880598bb602ca026c1b10676013429680010086291c3688dbb0a661d440ab805913ae2f8c0f88a4301f628ec6289175006e022c04488131ae60e7c2f380c88113010c52380010676013452581b10a6636ec02c89d717c607c4521852d0da203ec51d8c510e5e29143a881570e12))))) (q (q (q (ReplayFast.packedGroup 6 0x259452080dd9476388428c80dd1d7241f46bd85df08810bee00e837f07310afe00e80731659076e15f835303b632fa167c1910c7e1f642c889c105820b0c4ba8b870f0e198c79e859720150a465119281228d085e27e88c481ff1094898401d8676007407f829101660b3c6418731104645fc5b18803042e376c17d8dde859f00741678c8322fe51dc19a95e314810cd60008b6a859f007414887310ef21c0410bc823240a085c3f0429185220b3c9c74291859e007419a829120f6320c0c28a370fae27045f58a1b197e28d219acc83000251dc5208323948a18fc9a442d3970e25d40008a411472291450d84250c7e1ad4293866305a62bc217dc259274a1c14205849081ff03fc167801d29d2116c41185b324090bde365819e81ff007407f82919906000207fc291003a45fca7480730fae27045f588e5287a2054a679405279e320c07f82f725010a4600e82910e82208c3618e491ac50b6617a8001259a0cca153ca810c7e29f20c3c18715190a46039829100021f5c4e38985138223945f582d9146e5394153943d10260b3c94093cf01fe0bde1a9866a854f36fc521880f0d520a9a16cc29100021f5c4df801d059e51dc74082f705b216cc4e08beb1046201c1a883e085b30a4400087d7137e0b3c00e8e8105ee533c3ad86cb05b10bde2558a1a85b3363c2f042cfa2fe0072148cc83003909ae35a8a408463052c90c421f879248541e241bd90262a7c17b417582ea06f20fdc41f15f1077e44b816283af0dfc1cf91a3041e290c140898f12ee2f8c5a58ae9030a2b5a0bec613152505e68f087a481b7087c54040ab8d5e1f4c4e0897517d616845c387690ece225c3cb81af10da21a4118806300b6107204ccd690e9500ee1bf80b915da08ac86c401d8676007451b4039987e411c29f811f183a00ea00ec01d29d200e404c80ab0e6e00741cf8a4702fa075c1d183a50c1a01cc51c8ea913822e1c40885ed10c62bdc43488a101b607ec91940db9d52272c42989c71b061aec0b0800114360a4465e915d01b60d8c0bc41d78eb6547a01cc099015600745238ea9138226fc4838c3f29d201cc1d183a1074a05f401c8eec82f30f2cacf8900807305f439b839f0dbe1d6c3b08767035e3a7437f81b31e822484a098bd51bbe41a43388249035a4bdc3638495090a2a3c01c918081570074523809903ae53a40bc82550a3250fc4e089c7170e360c4c2853907460e943068a41084a077c2fb80ab1022290c439863d0ee5075e00e94e90132291c00e88a702f314641d183a500e650fc0bc8255138e360c4e08b8703ad077e7a28811295e17b46ec41d7948228ec2128bd9295e21a4905908282ff17ec01b4179a87e26fc61f89c112ea14643b3880f035e21a451c8a411476109408f94af206a482c0ef401d948e0264039801d10261cdc3ad86ff0e02504c834817f15da1cdc3ad87010dfe504c834824d1bbe09241a886710d3205fc3b087d31396214c79385e117a62a3c6b48a08803b007440940ab8b66075c3c28783006e035427784870df24be200eca4700e628e400e8a41015628a405940ab8ece1da4436890f10b606bc43c88690a721d8428c860d02f20c1418382fb00264d5475489c1138e2e1c48c84671e3202aa0bcc5390a322b9c4e58853138225d421290c702c252bc587920b21ce3f2200ec0730132291c51c85190dbe007452087d3138223944ba8a3b02f228d200eca410eb6007451481d79e82075a00ec7d31396214c4e08b8712ea1da43b3860d035e007417a800106fe0bb4074c051023d0076212894510d21fbc13580e910a22f4c08f801d241616b450d80511f9212546eb426b884a21a48638161295e457458782cf24160f0c41e817a83bf3f8c6574195960206520ebc1d7090e4bdc0ef41d98456164a0ebcb3f0bc105f639b817d00ce121c97b4099813229120bcc42517c21e2c35d8797295e24dc0178af710d2482c4638fc9195e05e43e6833f1fc505f62d9880a8147165c3ee409989ce0cec04c860d00e6291c0be8a6f15021aec75489c1138e272c5c38d8310a6075c55a80b302c228a43c580a3145a14cc148930d10c621b48ae8b1111420d8c1e5814b296e076420b8320814702cc51481fb2466028c3848bcb28b2430c06f879d0bda45720ebc07302fa2a045238ea913822fac4ba86bb14de18343f781d7145a0a442d0801d02c228a49868bf083af01cc0be8a81148e3aa44e089750d7610fc08f858900a248cc87c8709030a3f220beca470d76291c0eb809900e628e40598ea919e217b43af89c71b0641bc0be421f9c2229f4510863f0a661f5467d818b9382271c0c9818b10d6360c0b141d7948e0264039821f04d617140eb82550ebe3aa40b089c1138e2e1c4358d8303f633c47339233014617bc2f6839f0e122f2c8d1879d01be083c8ae828114d909ae52382551d5227044ba92bc84ab01cc51c421f8166026206eca83158a2adc31f8254814748cc5e5837f00e62bb49ad91df0346028a04cc33b01321aec523409985ce291451d80730fa6291c2d980990b8a399c1cf81e910164bdc24a80dd1472271c6c18bd902fb286c51b8cf11cce04843af817c83d32f2c3ff80cf0691075e1bf86990b9638e4a1d85630352493c0f48d3481bb026406e837f28ba0e7c1a482e703ae1a3206ec09905ce03720fdcddf04d6) (q (ReplayFast.packedGroup 6 0x2640558173027e007451a908b0da258520bcc779254504fe3989279052a398424394132b42342409f4173810a0264398811901320214398820925ee03ea055c0ab067504fe2dd80268157026436f801d015605cc09f94e9146e14cc51f87d7138223945f594cf24262f84521877515ee28d446081db143504fe09f8a3682c716245cf413f813202140b98073003a02ac29987d713822e1c51f92131472058c52183a314362f144368a4120fa1a7431e88971f5a250c0c9813f0641058e39888130eb6058a0b9c01d015614cc3eb89cb10a62704472808501321cc436f87910cf61de4380820f02e653a451b9477299e05e490992ef04d228d44778a1a82f329545d28a2682e7026404287310ef2058e91785e08157021404c816301563a020b1c73104120dfc919834d0b7616e4ac341098b3a44f204cc099067502e62c585db17560e145148891007a257c4e08619077e1f5a01ecb870079026604c801d07d6026405c80dd13822e1c00e807314720f9404280b90e8200746b1841528be148a06ec0850e821f5c4d182f50a660ccc1de8ef709720b5204cca45003a026405994ec8133095404280b90e82007483d8d63030a105404c80dd0a661f5c4e089bf187e02cc51b8beb170e14cc90994d11022475c51d8a1b0ede3f8466187151b71037604287411ac6105492780b3003a0ccca688e81178248ca05cc0b90675036e31f8717021102e605c836f0172037406d801d00e605cc5538a7d02c62ad20b9c0b92445058e3eb858b102220545148d1d0ede0efc2a38619112225844af8933007b241c292803d0ae102e606e801d00e627045c380b914c629a47aa8a6a8173037400e80db102227044838b8700e628a468e8163154e29f455a858b0ede02e4292416381ba095404c8ebd138104fe20f8c3081bb28dc52082550132036c06e4109831e198206ec0b3244629144e4896522c227045c389bf12ea18fc51d8eb9069e32ba06dc0ab0bb60262055c0b3003a5342042c33b003a130404280ab01b61d6c03992790e6e200c5b18109147e35cc19f839304b22a9206dc73710062d8c08487010dfe093c1d940c58e6e1c0437f896b282641a2055ca37148202ac04c8255148e021400e84c11ae6022435787d30a6603144e040b98ae209e42a340ab948e0954a1f89c1015629043ad8099017214cc062c235143502e6042801d098202e40448cef146902ae5238255148227244b287690ece026405587210e3e1e5449c81af19923dac30e40ab9382241c00e8099010a130451d8c45146a031429980ab143503168bd808906fe16242114089a2f616ec2dc92b4810b0cec044801d010a516426080992a0e0cfca674099803a28fa044c085011211743e94089810a36fc22e94591382271c4ba886b130a02245378a7114d618a453682fd013253ec59e91a1071a31fc2a6832b02e608dc10a4089810a51646798a4712460074042945908ba291c0448cf3018a29144e38d8310260a64909878b20422bdc7b584fb20450316042845d28b201cc5408a7d1c2250f40eb80da8113516467989c7130a360c4e0886b12ea11745558aa7132a52ec14c922702c5021651b8089148e021400e8819264e0214a3080c48113021400e8088818b2eac05940999f4e29bc5388a6b149a1abc3e989c110d62cf440983312189022640c946f011233b42254089a762114c52e4085803a1304039808525ea4d342c4853301120a14402835125ee12e404c867702d20f4c0c287d7148e4c344e08beb018a0b741618a391aee109c514878b15ee105c41f4089803a1304042934d25ea16240398709179616ec04484270a661f5c4e08b870a4627244b28907148e1e2c51f85db1f7233c430c813f0c2d03165168d81144d022653d8a83163a0222042c32b003a1304039808506a614cc06d80dd132a18a46c987d717c605e42c48fd502fa2adc55a871119e21c3c3c592132042176c4318cc9162222541b28063018a219a0bec6290fae270411a8a4682f3007427c8085810a007403987091bce037417d84bd0b9a02ca06ec32b01b614cc19587d71482271c6c189c110d614cc06e817914de29c41c686af031505e64e08beb12ea05e42d086af02fa08d64ba8beb0b422e1c3c592132042225c83e8fac83bf271c6c189c110d6077a0bec9c71b06270443581df155505e64e08975158a18fc25f40dd8ab235b45178a2d143e289c7f78cfd0de240847339213053205b413640db9506157406d40858656007426082bf066a037497a934d0b1214cc3eb8b9f13822724483896508d202141ed82351fbe203c7ea8063074a3ee433a40dd857e0cd400e832b098201cc0bc858904b60d4c29987d7071e3f545cf89bf08d20f6c11a80631f560e94344817d01b90d4e1bf880484b705e46f384bd04b50cd600e84c1066a0cfe97a82850b762f2a19ac01d098205e42dd85b925ee201412dc1790b120afc00e80730e12096c19a40dd81ba08d212dc02704b64bdc178919700a20bd45cf4179857e00742608073067e48cc40692f7092a1ef429987d7137e08d41c789c117d62e1c4ba80dd132a05f483e834f158a16840bc434f8bbe1c5c22b8cbc867f0afc00e80730e12379c17d833481bb14cc1c787d7139225944e389191b0627045c3897501b90cd650d8001146e1f5c4e089c7139225d45c38d831232) (ReplayFast.packedGroup 6 0x8045f4846a81d3232451340e3933e018652380010112176c01e8093003a0ee440887690ece2fe46ad8815022603b480e4057803a2e6c1c583e90482121c7d2901b040500f652380ab007a01561e880b329b500f600e803d071202ac009824900aa195c0d5853480ab004c00e803d071209242c48d85011100f605580551cf653440598055015600f451f405580aa02ac845801d00261cdc02b80610cae16e451a80c583ea12343014061829a28d202bc0130e6e015c02a80ab21163a4c03085db10221d6c0624061815627c45138a7b14aa01840b184f880af14340848055003a143402b80130156267c39b84690eb6034e38086ff0686434c34b40558026035c01cc0550072042202ac0ab0072000400980890fae270448380e300aa1b1c069813f2c29034e39b801d0bb611a43ad86ff1ca211b45cd856f0b12092202ac737003a0c3402b4039811200e42e180b2807b176c73d40398112004c01e8a1b007206140d3800100aa51dc620813e80ab1f5c4e08beb00260b741a882491882195a01cc01300721cdc83494130dfe1d6c6b980b2807b1cdc3638dcd15d900e602b801c8027291c520803900aa1abc01e80930112034ca1f89c1138e25d45c38919204228d451c8ef11c6e109427d8af710d211ac42b8013107a3dac68540d3803a0e249e14089815628fa02ac0ab007a000457389c117d628fc02a8a35143628e47c88ef11c6e408444b8fad06b2064c6db4055815600f401c8a3f003a0ee4049899f00022b9c81089c1120e176c8eb8a351c6e413480e8bf8807b291c01e8a40809313ec091403d807a00e400e804900aa0c4421e82c918ba061402891d1023e2a0202ac6af278a27044ba8088809300e400e831b00920b2462e80e914710126357803d065600045738a4501ea286a01eca41007200f402480d30001012601e832b007202ac51f80d3143604f40c5804900aa28e41898a42827b2b9c4df8c3f003a0ee498685db1756475c61b811d221e28ec2868a39020b162c03e40d3803a4b1421e8b01246a40b49d287da80ab2c0400e84f9016216e40fa8026809300741bc8104807b02ac09f801d00720c6c0e88379012628fc0e28baa8073291c52080ab009200f47498ae7137e28d451f8ef11c6e408457b80d314720154a688039147501567498ae7137e408471b8ef110da27944e08059120e2e1c63188150166162c1ae8c1d05c6148c02a8fcb1085034e0558a3f00923a4c57389bf007a28d48108e371de22bdc43489e5139225944e0897518c61434a688a3b133e30fc1e0910f24163074040808322b604f201eca4701a600f40248e93003a29045228ae7138221ac0cace670ebe0e7c33c8b3c81a7291c0248c63278a27044ba803d1482022652280d3143500f6055803d032a076c78b808883b7291c024819518c61f4c4e08b87148228e450d89e5140201845cc85250f9a32ac67c4195807a02ac78b818a807b32dc01e8089032a291a044c01d06f202240a685bb0b72009c1118e47069a0f64a854195815632dc0248c630fa627244b289c117d625d451f8e93148228e450d89e5140201840c88577173244e466791af0f9a2c1479e403d815632dc36f832b200620541cf803d003a2bfc72395d9056d00f601e8a38831716dc0a6417d8bd630da07ac9c112ea1c2c3c381de807b00043eb89c1147e162c2ed81e7007600f44088891035d012607a8049147250fc4e0897507610126055817d0316076c52394eb0eb61d8402493b32945012600e830f071201242dd94970329076e0c580b283af295c6578a4e831700740be83890dbe02ac07a943f03161624024880b29461c242ed8f6107bd062e4e08b871392259467385db147200ec6928a3e82fb03d4a1f817393822e1c51c8a4114363e744f2413f827e053600e8379020a3cea09fc01d0b7616e45808027044607da084c0ab29b503d607a850d021104f67f1865e821302ac00087d7137e30fc4e08a47133e11a41ed930d04ea203c51f8a411436279451d84db221d03d600e80f500ae0e241878049292e378207ac0ab0a1a03d400087d7148e26fc61f899f09d2410c1ff853f16ce11a40b4904723ae020c31140f5803a0e249c540dd9fd2155a06bc01d071248f205ccbd104e2086a055c01d129602e452080ab148e36444e08a3912ea4ce2061ca930bd2030c5e9845901ea09d4269811d191902e677f801c815314643ec89c112ea02a4520409b802215e404d814d0102035a055c50d133e007463082e6813304f41708655065d0216194865c80e7162c01dc5db138226fc4e481e7170e241c93e89650212148c2b791d70b1a0ff4653401d867628dc01d80990156021436f8791003a01cc00087d7137e28e45148a3f0bb6162c93e8cef017100ee19d803b015600740398173027e29a42028a4d01ba0dfc9e389c082e702ac00e8172827f021404c803b185a0ccc05586df0f22007403987d7137e28e45148a3f0bb6162c05c927c807702ac0428099003a01cc09f803b02e737a41cd8cef147d04fe19d80010dbe1e4478b87d7137e28e45208a3f2556162c0f3927c80770cec055801d09e2021404c8731246602ac00e807300760bd41c885cd095e15f40b9403b810a026439892330b120dfc055801d007604fa0b9ca39148228fc9558a42827f1f5c4e08a3b120e108a055c073010a))) (q (q (ReplayFast.packedGroup 6 0x1dcc148805d0be22a42074c04302ae28ac55e80e9024e2702074c15701d1049e60885f081d330443ea404782ae010c50d804701b3004c991404782ae383c4e08bb912fe4b944e58853137e30fc4e389850132049c521804701b2281407483671632041a06cc54f17722fac4ba8191171628da023c63d0ee648943c88bb912fe03640c8821b0ab63914083804714ca0be44f640d9977225fc5048a050f2e32643d5886901b2099a10dcbeb177225d40c88b8b14ca01744cf413d905e4b9c3e087c30a064eb2093d2e5024e0ffc023c63d008d017631e894305860172093c3b90f221484508899f027a049a10ac10f197a083e1b58c7282fb05f45e942099c32009a102c2c7153e3b6c4248af71c5e249c41f847d080d055e04c8157133d08062c78a3e82af29040ab87910a32010c50d87d5138200a44df8c3f261a02643be820107fd080e39185991a8508062f481f797a60c5c09240b1816231a20cfc7091d221de438086ff0c223a7c0cf41f5987e2a7c9d141578132055c4cf41e98f82184437f41e3a4ae28fa0dfc1091475055e0df815683bf382451f41db82122a2a0c1c9c912ca27045dc8e090b1e1c240c141bf837e291a0e2c109152506fe04c81938d9615820c5c9bf0bd2470493e415782ae29020b9cc3f02260c5c5e941638fe242ba0abca1b0132010c5b98156827f28a409f41578faa27044df85f10cf604241ff414d905e565c27a41279a86166c3ea89c10b322ee44bf8865119e22c457d8126827f42d43c08b24827b1ca43ea89c117722bcc3938865119e22c4093c9c7109e2fac0c88fd90542078c0df8e8f0b49048e0ad805680d30044034411f9a9a1c7457389c117721fd4079930d2162166408f9051197a1e2c5148868823f2b9c4e3884f1b0627044ba86af04860a5c33387a308c607aa089c109216a451a088c0f30cc25604a4a40699392222c5878861113a21ec5338068821330fc5e99147153e2d9c13a8c8c820b2bdc0d78bef2001035e30f89c0805b0eac4098121005a2f4413887a10d0a111476885950be9026619d8a390002290450d80430d6a1f5c4e08b8717d62ee44bf80d70f9a026206bc0d70fad026632186411186026207acb81198243541388eda81d32bcc059405d912e445c5dc897f216600a448385e915e62f4c65e87ab0aea20ec2008544808f1a743e989c7130a26fc88b877313822ee44bf8c3f17d6455c44b8a9f05863b6c3d58541008e36e40c882ff00b9038e0678e4b0411020e3e989c1170e09cc4df8c3f1ace11144e3898517d62ee45308301296e020420b883b010632f4594956481c3455c16182c10fa627041ad8db92131035e4e088970fa627045dc897f14c2455c1618f3d133630c203ec07d0fa502ee82a881481571f5c4df8c3f153e029204eca3b0fa24784ad68a3681131f5c03ec03f1381015e1bb80568087004c525403b8f2e47843d9401d81aa1a846c6853a80270074021894b0676010c01d8c83002500ee19d801d00fa00ea01ec4a50ad900ee01d801d00863bfc01e40618c560fd201ec06108e6147c2458483007a132c02186b30322483c31c406180c200f45008a41148a000435b8a1b059e28e2021c33b0086007403ecbbf0025010e19d803d140201f4021801d002620941c48741101a162414f8061147e291451c86c11ae635dc3b584151ac6290a03ec01300c200f45008a3f148228e435b92a880870cec00e8013177e004c021806080ab1dbc4084043947e00f48458001003a0ee451c85db0fae475c0828baa807b00f403e801d007600f43a086d122d60ad4044403d8076010c8bf803b0086320c01e4043867600ec021801d07720274000805501560cac5df8a39147e28ec2f4858b0fae0b145e940ab8076027401ec00106762904a3b803d0645027600e82b5104a0e241878ba702ca45244a781271826081201ec01d1dfe007401d8bbf007a0a7c36f833b0f2202ac02ac0610075010e00e803b056a015402187410da245ac03e8089803a20943a08feb096a2f7a03ec94b0039015600e882507122f945d34043803a00ec5df809d003a00ec044804300aa02ec00e882529c601f431640bb8076015404e808901ae007405d86df0f2202ae0558a3881af0074021862e8157304400087d900e628fa04ec01d007602745df8088813b00740ae8043063615542b2893f0139022602a833b182200040b987d880fb35cc51f4061803a209431687491826195c63540558a1a290419d803b007a015202bc7db07e9015600087a905a6270201ec01d104a1de43988c7a8077004c19d40398622055c03880b6802702ac02a803d003a00e41c48093002602ac1dc86df0492205c2c480d70076195c684840d18f100ee2e587d3139225944e08907147e176c0f38f5323ae18642b880e1007613cc80e4039948e02ac01c908b146a00741dc80ab007202242e580010fae271c6c180571392259403085891a4a29147338049211613ec4e38d831dbe01f2062c6c700990186055805700c2004c27c8a45067e399c1cf81e880af291c0098061018a0004071803d0156015c845943501d2280c4db89c912ca0314049801d077204440598a50818b1cdc00e814d0cae16e40624057803a0c6c09f801d0e6e18b4b0a87d70d8e271c48c8a3f09f603d402b82490cae069c15795d7054a470a07ac699001e) (ReplayFast.packedGroup 6 0x13f44e984650476105c0a0833c8053267c06886510f2200a4021926900b628845158a1f143a0e8435487d72402313c4e589d30b4e214c031d1cd066d016e18d8042805314e4009860d00c600a45158a1d250228b432286a916f6110c02d40298052010a02dc81110263664a47402980c60ee44cf805b0fae27044e38029130a296450181b514b5016e009882f01a20ad403987090ea2056c02d87d680e70ad406886d1002620bc8d2878f05120a1c4ff80150fae081c4e0818517d60a5401494771a4e279a031ca1b133e010c06880630d32051c3ea40638e5e584c0c6405d8bf64b9a02bc2b5039e20bc97e82830ea2056c34f805680b7405c9e7889280270cec51f801300e61e440db81e10bb6017412a825904921f5c4da858b138227240f3806300b6241c4b2857119de3ee406088910a8d01762ed867b0b1e1f5c02e8cb51382345c01f8a2083c3010c0688073036e004c13386c30cf61e4418e8c5103c2059c20d86e2863b163c3eb81e7138209fc5dc83e31932062c51141f5812a29920dbc013133e010c05981b71442287c1dd8a22836f1f5c4e08bb917c626fc51c859f2ad2027206bc719238a32f2063c5950fae035c5cf4013947e010c1dc80730cf61e44009805d84fe1f5a009c0d100e601740fa801301661f5c1dc80c7036e2882063c3b90fae0c74a8d81e7018d0c7654080951521031ea5f831c8027017406880730d86100c3eb89c1177207d418f92fd133e3824384800d0ce63dec62887db1e52031c009427f8b1e27244b28be30bb620448eb81e71f72323418e827e863f01743eb8147251d07d614e896b1f01017603981f501a21f5c15a83b90d86017451c8095110507d6068807302cf1b0c2b04147938200a451a4073867628fc3c880d10ca2059c0398a3f0086059c51c87d717c60ee4068859f249202540a3827f00b2288a0a3c9c11772167c3fb8247170e194471e81f50f221b7c18f4073828e010c3eb89c912ca27045dc8b8701a219443c8859f2492079c3fb8fb9048e01cc50f91f70f660c7e8b384a70a4501ce4e08bb90b3e1fdc5c390e30bb229b404a8a6500e626ccaa440738f221b7c03980b2828f1f5c4e5885313822fac5dc8a21049229fc5318007270e38f45e28367063e301c90985a310d2459c43b8cd1048a051c92a4295849200a4527421f970e1654658803e83eb27045dc859f0fee2e1c2ec8a43136629120dbc0951445059e0b3833a835b1cbc40881ad1029059e0b383212116148406886510f2228d428687d71382271c4df898503ea2aa4513821f151629a45068c070f2e006435586450ed62e040db835a83eb331c7b38295064607d461f945315210c8e515831f157907d66d9831f1445059e28683b90642422c068833102ce087c191829482cf0c84845850d147e03441dc83310646059c511928119d1059e3eb89c7130a059c4e08bb91c7a27244b289bf27662a3c55e91d71e6255bc0fa416782ce06d454885df0aa10c8e191899e8663532452c8a51102a475c60d82a3186d0cbe52281b514010c8e2ed872f175620440d6d003073e1d6c1a281b3035a3a341bb83488643034419082670a1a0c8c5138a2319d21d6c1b692808647010c286832101a228fc0738f67063e291214ac237052a3574134432180860ad406886d10a1a0c84073c6d10e5e039a190c99f0fae01741f7431b82d628d218bc34507390c4e95d815d06324bf401380af26ea2692030c82f25760acc1ba806085ef1c240f4c77922661bfc0f4861105ed0c361f886971cca4d1499b87db0b250346023833a8027004c06843018026174217fc0130c290bf600989ce800f004c00342fb80262baa171c01318e90b56009904085a7004c2c342cf802638fa162c01312ad0afe0099038855f004c96442a58026522a150c01325290a7e00994628533004c9c4429580264ed2148c01329850a1600993fc84f3004ca6f427580263baa136c013099d09a60098ac884cf004c24e425b8026126a12cc01314e909560098a32849f004c4fe424980262a1a11bc0131585087e0098ab08307004c54b414d80262862093cbd109ad00665dc8c9915f612a4014890717d626fc4e58be3187e214c88690070f2e301c57b8869124225144a3889b0e56006490c82450b56052c6679180823b1f544df8c3f224d04563ea88111a8627042b58b58813320bc11b405d8bb6060a023ca410086053450d80470d3a1f544e089750c7a2ee411a89c7130a28fc71e81070bca205408e805d0a1a026202ec5431475011e0ab80d900860264023814d00ba267a074c69d0faa271c4c29225138242cc31e8975177208d44e5885301d204541d29201161a087a074c69d0c7a1dcc9128107005e0dac467886f1779017634e87d5138e261431e9225138242cc4ba8bb9046a085451b4047829a03a402380430132267c34e863d0faa27044ba8bb9046a26fc4e389850ee630fc15a882f0436286c579805d0f5604342f792e7102a0e7c51d8a35024e08de9f08b030a0a08a427542358e521fd4121866084371a743ea89c7130a27040c8836118e506465dc88e90d3a18f43b990b30f563bbc890414d82ae290a093c54f1c9617040ad8377029a1eda074c0990a1a010c74881571b7e183404c852101d21a746a187d51382271c4df89751772261461f8b4b2b021fd41218c7d0d3a)) (q (ReplayFast.packedGroup 6 0xa409980ae801b004c41780d1000e100c02d86c30032020c047809725fa00343a885c102b6496403980370f720f3c4ce4097811e0344003805b002600640418327000e004c06880970fae0cea04bc82f0d8627045dc804315761c243a887f502b60d441f988d507f1023e0688167000d020e59c86c30d1e020c27285688107156c0ae882f25362b640148503011e566202dc33b0032143450d87910fae2704073804280af120c0608a3480531b0c7bd80830f6d001e19d80190026183406886510f2200a4003805b01c2015c06387d7196a27042ca8097036103860708a2a80af1e4402b836701fa2a3c3eb8cb513a626fc2cd810902e61c6207ec0570a4218343288791012f0d9c3eb8cb513a627044e389cb01fa16642cd8beb1232214c2c68c07021e24244948cbd09fa091490c82e5012e084a07ec9c113962ee44298af319322bec5148c07021e166444d82311979015e536805714c9031e0638a6281cf087c51c4099894e0da48b34007800e286a030cc070429001e52180290032004c021860d01a219443c880610a1a1f5c4e089c713962ee45f5891910a6163410f89eb14c6001c17c836715f6301c354859910d20854484892919a2091427e82e5012e10a2030c791012614340734029805200640308a2b0132038602b8a228133095451583b90656004c35487d513822ee407083af027203f404c40e184aa28ac06880130d521f544e08bb907720cac974811d013328844f190f5237a05843fc92e080c300a400c80130f22048c02d80990fae27044df8c3f00c206c4893821f14ed018602d80d10d061f5c4e08bb915e626fc61f89c7130a005c1dc832b0f2203840308174829705cc06b4061875e1a0c0aa882f0e5e06b4030814b197503860aa882f063207cc18940998032048c02d809901c106c610f8a7e834f1e44073c0891471026600c812300b600a400980d101ce03441dc832b0f221f5c4e089c7137e2ee44c28c3f15e602640bac175151e2af40b9956f01ad05d60a081b5152217a488040998e5e4b9c0d68099068a1bfc2ea92bb0902138a073c82f039e039c15a92fd034e17040ad878902e9069e0e78751004e069c0e64175856a1b440e7882f006e16042818e5b1339052e1d78155105e141409bd2fd0d2903f62ff8155105e155404593bd0c6a04dc28280fd060104e62ff8155105e153c2de8635158e511a091c04300324ba40704099a5ce20bc01b87db055a048c3a88098823b20bc2aa815d00f60ab492c878906a2305449f869915c903863c880c7147100a6014833a8183122c12d904b08ed020e2e08b4480e70c9c1fc40638faa350c5de89c706c226146cc852880b708dc0c180578d520472020ca5914a2449c68881f0806b2ee4429806323b10066068801901661b0c4cf8035006201342074035933e1b0c0208035079a178201ac0b30d8600d420740418d860132017c82f0d862ce4017815b008100be41786c3167200bc020c7510f821f0c28284a0805f20bc2da83770d3e1a2a014c05b1435006619d8a1b00520cac4cf801301a2010400c8057005e08dc55e8a6d14fe2a3c1b387d10fae274c4e089bf17c61c6c5dc91e12aee4432017c07304b2060c13487d7200e19144e3903b130a0b041618c070f2e03d476d802f0d561a1c458817480e71834328879100e603043eb83671382271c4df89cb17c62ee45f5886b130a214c8fa8afb1932301c58c84a901061dacab78d5d0a5247ac38c866510ca211c35588af117e233c45081d5029648a2041ca9122ce020c8f08cd101263f9a060ca6514de1f443eb86450ed6401c4e089c7137e40ec5dc8985187e0b0416191f52ade06f465e83030d0d01ce306879114c629dc54087d706ce27044e389cb17722fac4c2885315f63264ab79007180e1e5c254802f12a2233c07880ed05be48a416082c30d5603d202bca430a72006402080130c1a015c12c828504d21914354881116f6110c603825121a9015e0098019008200a4195899f00ae1f5c29c860d00e5020e4fb9167048a16ba039c9c1177247d44e58853138e261443594e5146e0d9c57d8c071632431c4398a45101e133426886452ade1c6413786f680af14e43068a6328ca4f541b386a90faa20444e389cb130a214c3b98c07163221ca00cc0410052038c00c823714da1f5c5f180728033004c0688029008202cc4cf80430e5e06c480680370bf61b7c30686510f2200643eb89c1138e26fc4e58bb9130a214c8fa81b70182125c07080570d56020c65a8afb0b12169c8b3930502723342041ca6513d211148f08649010506de368804c803318343c88a6314ee00643eb40e18fae27045dc91f5137e2fac5048a0513c247843cb836715f632646038869129903063eb86df012627044df89cb17722fac42991f5146e0d9c57d8c99180e2c645008a3b0952459c35591e11652038202bc0e313822f8c5c3805700e744341cf807280af27a433f8cc2803300644e040419486034400980290182010419583b900ad0506354841081831cbc07181b10fb601ce70285e080af1f5c4e38985065d01060e786d100ae4bf42da87510d4900a619d899f002600a4021860d0f221f5c4e089c7137e2e1c5dc88e51232261461f831b144228ac50e8a232ae236643e88445200e2a7c6b386a910c62bdc42480ab0c922254496835f0082) (ReplayFast.packedGroup 6 0x1d848f1409f96fe1f5462789c1139600d45dc885323b243548e684a922cd00d61d092008027004c021401b92ea250c61f8c1d0d3a18f44c28449058e2a7c4468d9901ea07ec10240139482290c00d80130c7a1a743ea89c1138e25d45dc8985046a1dcc51a8a3b01061eac8518a388037290c4cf821b1469004e0658043002653a400d8ab314d600d452b401b8086004ca7480cb146a006c0738a6c8037010c0098a3529d2032c34e8a39013e28da009ca411486004c0658841146a28e4523860d0d3a1f544e090b30436037474885f7137e271c48c8841003600544f280f10d3a18f42128d031402062462b8435226103c6000882f1d220c3c15a81a505521b6407040ed80ae43d408090f0803700042fb882f02ba0c442aa82a90c69004e1dc8a4114861f5c4e3898513822ee44ba80cb0c7a1a7411a8013003500d653e8c1116fe1f5462789c1139648042d3803481cf29fc608809f86ae1f5462789c1139648042d38bb910a623a468e8cf31632027c1e140e18e123a4497387c681bb1a743ea89c112ea18f45dc8235137e350c3fa92db06c231f420f86b11979006e02b87d5138e26144e08bb9170e0bf452c8a4f14aa09e452b8791222e336c5e28bbd1b62006c0f388688197010c4cf80cb146903465dc88e90025032e520821b1485004e0098a3e8183015c553809d8b1e196202bc2cb0003000419d4007a3ee1e2c05540019436010c0008533173a015c065800700022ee4299909b0fae26fc5f1809d1471015e02b86bb00ae030405940cb80ae1aec02b899f018303041b380010a661f545de89c11396166c5dc885321362c6405dc78b0091001e0608367000214cc0038a8315261f5c06583bb196a274c4e089bf13962f8c2d48beb23c2214c8358b192b5a0e8c05d40c79c721f52060c001146d02ee668824510d216bc8ea40b98f1628da04ac7390231009618682291615000619d804300020092039c3a9224100b63eb89c91116271c42789c117721af405f8011005a03ac3fb80ed01e215e201ecc3f152627e49ec85e90bd64784092402d97b2004401e802d161e271c42781af15ee02e4409402d8fae272444585f30175009650d802501a201cc02b80070b96031a012ca1b01a201cc02b80070b961f544e08bb9213626fc61f89c71b062e1c0ee802d147628d4500899f147209cc54f809514c202ac0d78cbd17a2204c0b880c1073e1c2405881e501aa00945e640d1943601cc00380dd01a2291a06ec02d02ae1b1c4cf804c81a31aec063c7d5040627044df8a3b177230fc84d8af31dda2a7c58781ae818351348818a4480e7000403940bf8e4a0a5c3fa82431d1d00f639184f7007a350a039c057077202cc03986bb0faa080c4e090b1177214345108595237a43d415c92e080e702cc0398056805733340154073800e00b40ab850d11fa07742e587d504064c344e08bb915e6426c4238895003e249c4838b871472165487a8b9f0a46356485782d100e5023e70491bd14f502268108af7214e2c3a024d30d04062c42016c02d0085011e3518ea905463664113402d8002286c52180890656011c3288057077200b457489c117722bcc35182032136271c4c2884f1b06241c5f581d30ec22dfc986881102422c3c65e886511e62bdc4478437115631fc0dd8271011e15340cb87cd0c8e0b74170847b02c500b602b808900922ba45bf8761102204844e08bb9138e26146c18b870d460cac30683b9133e28e404a88f312aa00b204ad09b20da47d458740898112286a047c6a30ec22dfc40885ef0756480c0dc8f8708c21a12044c0571486051c57440838be63d1a024ca3f0092020c1dc80572116290c06e800703fa1d845bf89c71022360c2f285e3024e30da041c0430092024c1dc8a3f1436015c521852d000e111c0fe87611382271c4e488111772360c4b285e51c7a426c15e8127205d01ce7e5847a8093012451f405b9472025451d4049800207441dc80071c72015c52187d7138e360c5bf80491801015e52380078002001a022ca5129921542014c19100330d8489140139772429471b8106801b163c53d40078676001c195800d00b600640218a39002616540148cb5143500a619d80290fae17a44df8c3f23c207da009c093034d001e006805b000e19ec00c8791008a015ca3b87d7005227044df85e902122ee400982b1237a010a022c019001a024c3c8833b0fae27040098089008500a624c8183144627b453b85951a41004e14a8a20801b016c06880070d8619ec00c80130f22100c0068073011e0c94014804501be2d1401382990106093405f40839672100c3618751168a009c33981a104a61d146f18503159a2da2014c0170051011619d89a3138226fc5dc8a1b008606fcab780d7027e05cc5324029808a054c014404588061b0c2ad804502b21d4401381a109d101ce00694e900b6006440a85e90932060c528816b1445003600380d10806016c009882f001a055403980830d060ebc09b4083867603440098019000e016c006807301060c9c021845f02aa00c4019882f08061b0c04b85c101821c244e9835107f20fcc3dc81351339030636186731ef611541ee40978ea20822041c33b00b61f5c02189c11772004c003882f00323bb43ad8c7b0e1249ea039c1550d861584014c0310d86005c0149307267900a62ad86c3168a)))) (q (q (q (ReplayFast.packedGroup 6 0x18fc657414794ae18fc0eb41318226034c74881470a1a04c4089879101a63a44005867b0faa350c4e089bf0b362ee43fa8dd502be47641af814b14c9057e526813f06d2035a098c11301a63a44098814782be4c0c1ab89d28263148408980d31d221f546a189c112ea2ee43fa8dd5028e295c098863f0c1a04420a3c0d31d221f544e08bb9039e1fd2098ca4d14ae2954a678e81225e168c3b8958c8227065c1dc879101a63a44005867b03022dcc5b687d5138226fc4ba8bb900261fd41b0835f033e051c2ca859900e629dc0898cbc815b00044178311022e057415682b30d3e0fcc01b81310bf602b428780710f25067e06983b903022dcc3ea819716da1e4410381470b1e067c01a414781a606041dc8b730faa27045dc897500262db40698e910faa27045dc87f512ea051c520842528d5082e417845109261414258863702aa2aea103cb73024a02ca0c0c00100161b2c187819701a63a4410387d713a627041a88bb9163e0604104c6b52725081e000800b0d960c3c0cb80d31d221f544e08bb90fea0d441038181905e040c1ca8165002a05549eb8180840f3a4416a8d42832f081c5b9899f0772034c74887d51a8627042cd859912ea2ee400987f506be32f42868073032e2912103c193001508160698e91039f350c0a3c0d31d222914520835f0faa27044ba80f30c7e0444ac08e370bfa32f485a814680273a4458f87f501e6296c52b863f2b02004a0afc6b514ad034e0e780d302be08620fdca4f15a2295a0afc50d039e034c3eb89c11772057c51c41cf839e034c28c81b90fa9073e00080d30dbe002c33d8791039e081438487331c962d1c0fd820716e61f644e089bf177246f40fe420780023eec0ba4205839e002c3c880d30dbe19ec0fd81dd16e61f644df810903fa2b4454641fd821229da0fdc00b03aa2dcc0e7879101a61b7c3ea89bf03ef002c33d81be839f002c069850d039e1c240fb8b73078e350a0fbc7790d9607c66c78aec839f034c005850d039e2dcc51c85950faa27045c38f24833f015c4e08bb90b2a166c2cc8a4f14fa067c50341e584fe29ea006c5950019073e3bc86cb056a314494e945510b1067e4748068829310940bd40d38166034c28c87d513822ee44cf81b71469017602d87d480970004188855502ba012c02e40d380021b7c0058791039e05245b987d513822ee44cf819f0166034c3848e4b0fea16d41a881f10652125c0f290fd03e717543db41f1800216d40ac807102160bc42c29235166d034e059800b0292034a0cfc267033e04a20a4c00b0d9602cc0a441e18d9605220e7c6df0166267c0f081f10e12392c0e78b730fb227045dc87f30b12125c3ec83b90f2207942ea805b105e10ca0f8c0b300160784069c77901a507963ec8a35138e2464005867b102a20448eb8a0113ca0ea47ba8c8c83c30004059800b133e0c3c36582b528aa2d1c0ee873503c200549b592831f4a2cdc247806c83c300043eb82b50772045c02d41dd8ef2082a0eac0010ef21bec10541cfa58a00020e6c2e30b0506f638e8290836306c452741998ebe33c4733832d033106ee6318d42837303f451a41b79476020c52381b597b2046c51c419b800217840cd915e836342c454141ada0b200020d5c7d713822e1c5dc85232881069e17d85951d89068629d85fb0cf9065e85a8eec831f20bc0aa85fb0a35060e0c7905082eb1f5c0b8cbbb011d016e02d8a3e82d727c466d89ea82cf015c87a85950fe6091c52691f7173e211c00f887d124e000c0324163807e2a0a0b0c7d51776277a0abca5d189e29c20a9c07d150504de52e8a4f023341b407640e791c22ab204fd363000100d603e89ea8027015c52b823520a1002e0218a430026002c01a8a348017002c51b40358fae0e844e089cb006a2ee442991d9117216340398d99239a12a458840139486039c00594e90b9e004c3288b7f14ba38e404f40e79486002ca74955f133e002c00994ff018f000439786ff0bc2504c8fe406390c64bec668400b8016010a02ec00102ba0c442aa80b4801728d4005805d01fa031a02eca3500c6002c4cf87d7004727044df8bb9147628e404191e10236291a005c063146a004c32887910016008c02e87d713822e1c5dc80731dda28e42ca90a3237a43d4291835f094e459c3b7812680bb00040098eed0eb601741c3809780ee07fa02ec001105e017421780970cda14c45a4405d80021d44649402387721f5c010cbe301cd002e0008013014203d4000801300c628d43ea89c1137e2ee409b8a3b133e28e485191e102a6002c3978023004204648fe85e0801700043a885e1001647f4a098431096612e437f805d0a1d054e3e88083148a051c15587710149051e4098eef0556291209bc00100c6004ca75875b14861dac522872f0dfe1c0424385e1133e47f4110811880c7018c09b8e3882732cac50a41378002018c00980a101e9049e1af8cbd22ce174c3d740f58d521b045084063946a1f5405980fd000202cc28687d5138e24644e08bb90a7228d400986510f22028407a860d1472428c2ca90f5237a0d7c6bb807d094e459c5878063238224344958a110bda085a092c7910247024c08ec07d14710466a0989cd0861043e0008b47004e06ac175800082031f5407ed0b1148d03d65f183b901cf28fc04ec0570139037626a80008197) (ReplayFast.packedGroup 6 0x29fa050c001005201e4022882f00160bd4749815d002e0246020953d0e260fda020c001025e0ab415980410a7602b4a3f850e808317e40bf4029800201e405080911486290434e80410fa627044e38bb9130a00a205ac81500fa17a453b40a980022d1c66f839527ae0a2494940918002011405080910152002c15a8079105e0bd460880150fa606944e089c712ea2ee44c287f506a20e540b2815527ae0edc5fe828925ae0b340c28dbf0cc24f2a054c001056a20bc00a81a501e217ec0704091800201e4022800b05ea04bc4ff8103073e2d1c2d885051752143a03cc001008a20bc00582f500f23a4c2aa815d002e022e05a808b00f60ab41fc83f7168e0e7c2ee893e80f3000405080b30a1a30440fd87d31382271c5dc89850032290c0c88a40808b0ee4054804501a61e440548045012219440058e9301ea1f4c4e08bb9147e27244b28093077228d471b90a5148636645e2901d067253ac3ad899f018e01e2048c0f50fa6290c4e38985138228d40688a40808b000405481d1014202440228a3e8123024451a404580ae290c5e283b90016024c0228d991c6e21a446f830a81a703d43e989bf187e02f4062c51d155102f65f1809c80f327045dc90a51c6e01e42ef85e3296a02f203cc0791022167ca3240a98772002c0548e93012603d43e98a3f02a202ca05ec7f3024e1fda054c001146a1e440508091012602cc608807d1909024600080911382271c4c28a3f1772429471b8a4314822f14149407385aa01e2018c001249e1bec069400b8016010a009c1370001002e000800b002601cc05487d713822ee406281b10b2a1fcc0188709249e172c0ab87231d761b7c87a8247120e42c405e8166818b004c03980a90fae271c6c189c1177200c413680c52ace04043f987f50c1a1624079835102523754209875f1cce33c435d92a523c604842638bd1015621ca094c0010166533c740875b0baa04a437f84ef1dea03e48ef85e0825300042438f35282618dc3188d092ad6125a062c0010026002c384924f01521f5c4e5885300620312054c073006202a43eb89c1177204a40d387f28253002c0098073015200c43848d63082a0f1c0d541018062327409440a98002004c039815f001501ce018899f015201cc286842c81a700049278d7105de0afc25d8015004e050c12e834a80e7000405480130016034c08085cb0faa27045dc87f506a201cc09bc07503fd01ce01880d30152002c00981010b961f544e08bb92ace267c28680728203000436381a90dfa01dc81940d3800202a4018801300161c2492785cb0faa272c42980c5a9d2073205ec7d51396214c01890b1149a280c3c5829b181a0126514804880e742c403940a98002004c00586c3035a100c01380770152327400087f506a207fa054c0010016004c20186c3035a009c03b80df133e1e4401887091ef6068c57694e90fae27044df88e503fe07dc51a83511dda1c6c05e8bb901ad025e0168a12806300c404b87d713822ee408087090fe602a401880970026002c06285cb0faa040438487f3026e1fd40ad80d306be052a025c15d0bee155402586331e6a13ba0adc031148d034e0808709012e00c41dc8a5d14b61f5c4e986bb1aca27044e380f31772360c06941378202025c018801300161cec39c80b30fae27045dc807f026e06dc0394137a1ae000203fc0010d8e01fa080c001012e00c41dc80130016493c2e587d513822e1c5dc815b0362165487a8d43048e04dc00080130016493c2e581008297052c5224179815628ea0adc0010062004c005924f0b961f5452389c11772025c0598a351476020c0da414b81e62704435819881a7015c52e8a4f14b648e43af91e320a1025e0008013001600c428985cb0fb206e44cf407394ba280c4f3802d14a100c6009800b01a6051c039809702f2033401887090fae27045dc91bd00671b0450340318002002c00986c3012e50ec0698179028e033433886ad006600c457693ff0392117c34940cd8002052c3a8815b105e0e1c36181ad0a7650ec0668147002e02b40c7869f006e0ab41fa839f1752146a0bcc00b00261b0c04b8791077219ec3eb89c1170e05e4006817503ca1c24174414b8d8619c4a09814a80e7015c00087d513822ee404b800b0026051c06983b902f206040478d430fea3824417859b0b2a16641a88a81149e281c039835f00d2035c4f590b50622057413e881283030004005801302f21f54361809728761e441dc867b0e1219c420a81810d5a04341e38aed1aee062c53b41818faa00346bb81e4819b051c36185f708a2082c0a584ef019a1d420bcc0970016004c000815f8d8650ec2f0414b8d8619c40d6882f0d5a17ec0aa81a118e2009a0a3c0010d8601fa04bc0010016025c00941138002025e2018b470d8606b404b802681a71b0c0d6829d1f4a05e204dcb730fb227044ba89c9111626fc61f946b140227945208a3b083215cc2f581890135004e0698e91022614640b087d51a8603cc4e089c71772360c0098dd5028e559c3af8cf10a420b148f18ce50f3615ac9bf40a98b2a06c2009c11301a6004c054413180ae14647488fab163a09cc0a440138026143408980d305cd004e06981130a3214843ea89c112ea2ee41dc8013040a0582089c0d3022604c45ce81479d2225d45dc87f51baa051c1ab8a6b14c6)) (q (ReplayFast.packedGroup 6 0xed486c834104f502a62c792e90189024603c8017133e2b74035951b16d9022e1b58106810707d45344079808601e41358001074e0492039c03f1471016e00c807300fa1c240f4805a80f3010c03c826b0002002c0208e91074e18340e8801720261f4c4e089bf12ea2ee461f8b1f016601ec0418a6b156a2a343cb836916ce1eca041c0570b4e404c079814880f729f4153811080f3031c035826b00e71f4c4e08bb92a362c7a035c00b0083178400080e30081016e60887d31382271c4c28bb914c629f453d88b314fe44bc8e38773242648943d5958d028901061158f7923361ccc120401780860004188800b06e6005c1768051211e0b2402d80410b961f4c4e08b8721e228e202dc001002e0c440058ef706e60bb44ea93f90856423c16483b901261e443a18d6301ea010402d815d105e49641f983af00f602b202dc7d313822f8c06940418002005c00589d50bc1005e0218a410002005c020800b059228e4a1f89c118c6016c2d48057170e25d413984250772002c1958a470e3a404c7e4818302f50106020804280a72e1c5dc80ec8083000400b851900160b2451c83b9012601040a985950a32002c195943f1aee27042108b87177203b439291bc8083000402b80170a32002c1648a3903a20ee4195943f1382271c4ba8b871772360c0208e91163e277c2d485a720a204c412191e31f922ada020c01700160364000837300d6087200bc0430002002c039879106220b241b98093002e2dcc020805280e7010c000800b06e60c4408182c91472024c029820909c230440398079163e50944e840798002002c1b981dd284a1c244e891bc80e70004005837301260b24188810300a6304407285e080a71f4c4e08be300a501060ae882f022e49641f9839f075e01ec05a804080a72ee44ba87910772002c195805901a6014a02cc057163e175c9c980f3298e18fc11a8cdd20a1014e000800b06e6038c07d401b8b2a52ca00cc1710fa5002e005801b00322b72025c07914c500e6538830514290066000800b05ea00e40fc801b00860064523851914821c7417190128073006c00c960480471a8c99a4021940e0c244f5401b8016006c74980230042006c00c800b05ea024c51a80430b96291c0298a391d5227044df8073177200e451d91e100b100e600080170aaa012c01c85b1021d01ce07e804280a7010c1dc8a3f0fa6270426180728047006400d8c63004228d4021805300461f4a02cc0830235014e00c801b008628d463180b301fa1f4a010c01b001600847494029805232e418482648043002c17a801b002e0084000815d23fd008602180190036172c3e989c117720fb451a401b80320744010801b00fe011e02b8a471472010c28c8a41287e1c744e189c1202616a42d389750291006e00080570042006c30681d107720064005852100a6010c5208a35148e1c7435787d31382271c4e1901312ea360c1b0835f1de242c49bf80c90f4500860e883b90032008471c8043148628e43e989c1138e2ee46c194a3146a428c6cc8a470ec2032c8368813161e385410887a08043074400c8a4301b21aa406e94590a1a1f4c28a89c7130a516c0238a3a8037016403f80190772022c28c80430fa6006c010899e8037006428c801a811700641dc851900861f4c01080b280b7270c5234059803228fca5185df1476006451f80592945006e02d87d28033000400582f50036022c56e81f90016022c00d809115ba10ec02180c7263609ac00c81e08123002c56e86cb299e1d6c0f8408b8002006c00582f5011602a474980b7025e057404886c3035a466405e877f167203c42828743047a358c287842b02664fe461940f18002057453c802711ce01c461940bd8d8620bc05e85050e861f0205ec0010d8606b486b40918002022c00580a91d2602dc097815d105e005c021809305ea2dcc00c8090816f0004054800b1d26005c021801b05ea022c1dc8a3f017a137401c805b0fa61a645b981ad23321d440138d63190e10ac9fc8afd016e1a9ca9c405b80b6010a05ec11307722dcc3e980bd133d02a6000808b0036002c17a86cb056a03c44178121002a06943e487cb167202a437d84bd02aa125c49f4121800220bc15a86cb025e27fc0818b470a0a3894afd8b39026a143a078c01b028e010c5208a3f032628e42cf80f1163e1fcc38481dc81e3395c4eb408b8002002c17a80f11d26005c090882f02ba155404541218002002c00d82f502421b0c8cc8aec824303c451f804307722dcc3e980bd016504063bf85010f8903c600d800b05ea2bb4072c0010386141a00cc01b0cf61e440fd87d3138226fc5dc8019007e29dc53e81fd02e623a406b40d3807e028604e8a7a80530534184824e80370004005802915ba53a405080d300361b440d48adf01c310345a1401b889a28d45218a3b148228e44e089c7137e18f400d40d3800210ec1d38adc81430004005843b15ba0bd4050855501a61b440d48d0f20b207bc1798b45055e05640f9881481a7002c56e843b0086031c98d8791089a28e44e0803f0165031e1d380008143010c97480a10002002c9748add0da250ec57640a185c6290c52082d50d3a52ca03cc305140d01164f9830714d500a602180010f22002c0228079005202840638e9281a3042454740c7812604bc07a80ad8fa626fc61f807d01ca) (ReplayFast.packedGroup 6 0x16c16782a5002e016c05d87d313822ee4836808920262e1c81289bf187e13fc8f08a9f02231e2c74340ef82de0492073c0bb0112006400b805b14e22afc54987d3202627044e3835106d20dac4c281670f2e041c55b40bb80b638e2044c0bb002e022412f8add011e1c94052c01913822e1c5dc801700b6528c51c8a3b2ae217cc05c80a48177022408f800b011e1c340548a44811f016c5234089823e1c2400c805b0016018c0aa809f0292044433b8051082a10aca0987d3028227044e3919f170e261429385c8803722848ca401980b6006400d869900cb04842e5401b8036143400b806515ba350c1e380b280cb006c00c80239a5e059a00dc01b00321c24286805b002e04c456e87d71382241c04985cb0166054c39287230e1a0f1c0328bbc8037016c00d8089004604e2044c093002e016c059850d02a61c8c386801b15ba1f544e08907078e2ef41238064810728a405d401b8016016c00c8709016614340498063013e059c0a4811106a238e40a986770e1a10aca098141233e006c54040198032016c28c8c9b016614341e340198166143402d851900b6024c5a98152800702240418163002e000c00c808f0d32275c16c884c8007016c07780890e1204c42e5801701de0224384813115ba1f544e089071772058c041800d177a091c51c812320da1c3400140898106058c006805b012614640a989c31481020e07780170106039c04487f313ae2f8c12f806302b502260778083002e058c38481310111020e02d808301ce1fcc09d89d68317005c02d8add0375039e0b1951a8107016c0b180e7031602cc0b1805b05a650fc00b8083077628ea0c5c1bd2725058e00b805b018e2b744cf85cb0faa27045dc81df002e016c0638add0b961f544e48965133e143423481e30f2a291a058c709016235f2077c01700b6024c0c8818f001a062c56e825f02ea27045dc890702c61fdc391870d0e4a019651c800381262e7c077801f10c2249c43d800300c9062e0ca81910315063e0c88017031e022656e808904bd063e0ca818f00b6002c031809f02ce05241a88e3920261784384867729da12b48cf419580b6005c0c8818f054a0a8416783bb09fd0646005805b031e031ca7680a9148e290c1508c25059d063e0c7850d002e2b740c8818f01e906463ea808993822ee400b805b146e28fc5238a3905aa079c8f3878b23ee02220c7c50d023e062e02d800b00c6059c04f814906a2044471c901329661c2414886770e1a504c21594c7233e050208fc05b01b1015e02b811e80d3015c0344001832a0002042c085000101be0378000831330d40004183843a00020c0c22d000105fe13080008287050c000417b86960002036c06d000105de916800082e7317c0004171985a00020b3d08f00010596117800082bf0adc000404f809e00020aec1ff0001056e0fc800082af2bd4000415585de00020a8d02d000105368ef80008297015c4dd41499dee00020a3cbf70001051637e800082834fe400041378e7e000209ad43b000104ce37d80008263493c000412f9d2a0002094c2db0001049e1eb8000824b015ca5841219666000208ecfb10001046e02b9050822f22a40004111a4820002087d4230001040e930800081fb015c97040fba3360002078cdff0001038e6b8800081bb256c000407780ee000203ac075000101c6038800081a70bc400040c985da0002032c05700c903161be8000817b0dcc000409f83520002039c30f0001018e18a800080b7010c000800b00b6027c00b87910126018c34c80f5018a2b74a1d87d7138201cc2f040638016016c3c8809300c602f408e80c5800201d4201919b03fd02f6031800b00b6027c3c881230a1a02a432694e4815300040e58fb109d1018e000800b00b6018c0548f7b03461782054c0010e5e1d441be80cf00e2477c69a40638016016c04f8017012602cc054860d133e28dc0208a4500c6435452140b7951e2a7c05b40638fa627044e38985177226fc1d280b702820c1403140b7951e29fc55e91e10495018e1d283a30fa627044e58853138e26145dc89bf016a47dc03195a9152220444dc8872816b29dcad293d5185d02a6059800b008253b204fc001062a027a03cc0010e5e40342af951280c7478403180aa80b7010c05a801700f22dcc56e87d5138e26144e08bb900b61e44049800b01520f1c5de8d43163e0d443848247016e1de40d98349073e2f4c0f6807d14ed02de04980b700fa29f205bc017012601f4531808b94fe28a404540a996e6005c56e87d513822ee400580a914822dcc00b8add0faa27044ba800b00823a443068bb90fea01ec4df8a37225e02cc05640b58002005c03c8b7315ba1f544e08bb912ea016c0058075016a00042c492bb163e0dec6f88223070102d6000855b00ea002c29b84e9082a42342069159233e51aa030d2e50b2a0bec2cc8a0714fa012c53f817700c102b6522803b1475024656e87d713822ee400580910153010458f409180ae4b9456e87d7138225d44e3898517722f8c005832b008229047488dbf1472560480982350b5241445218a450ee6199202dc079002e1e44049800b04ce2dcc048805b012201e45b9801704ce002c3e989c1177202a410087f305ee2c7a054c00100f211c400b809115ba2dcc3e989bf187e099c00580a919660d449169235068e))) (q (q (ReplayFast.packedGroup 6 0xc365812f056a04cc080804f0fb620bc0078348802f002c05e8791000e19ec00186df0ef20d140ea8e930faa27044df8bb90a1a005c38487331c96049c03b815f133e380416b8e0907b203dc0ed4017868a060491787db02be01dc18b4007800e002c19580171d2236fc00d804b005205845ff8e0f01e627044e38975177221ac6c18985046a197cac08b0f023632f421b945929f651740309183074a0e8c59a8105158900a60018028803700d400b8e91000e000c0298277008a006c3ec8bff13a627044e385990b360da44c28cbd00c3019409f8abc80a700d41dc80171b7e3a44005832b0fa6404c4e08975177221ac58f85990b36014a01ac035000e267c048401b800e000c13b801b14d500d600b800700060ee47498a4100371f644e08975177236fc748800700160cac5ff9013046a560400cc0f30235005e06c86df000e000c00c801b00d61f4c00f8017138226fc4f58a7d14fe281c53b83b92166018405340178006002c19587d3003e271c4df89eb14fa22cc53f8a77130a30fc22480168037006436f80070006006c13b8e0f1382271c4c280b300c22ffc5de8247003e298c0458a7c8037001c6148007003202cc00d89c1138e27245dc898511161fcc3fb8709048e001c36f8019077200ac3c8800308e2007c01a813d004229f453f8a07021a163400880eb0f5500ae3e9801f17c6028200dc0b30772000c2ca858f0b32166c4f5802114fa29fc5038e0f138225d4015401980361434003899f0dbe1e4400182771c1e26fc0688019138230fc4e38985123201c45ff8bbd048e0dac5dc800300da019425384a327dd01c600d850d000e267c36f8791000609dc70789bf01a200644e08c3f17721664036cc07042a44bc8938a8c80cb28a4083401b8006001c0058e930a220194973801b17fe1c2491784e88037002c00d851100ca00dc973899f0b1e28fc4178471027a03dca28873500d9019605e8147075e0762031c09d141900ae8248068803f1654005832b0fa6004ca598d7713820dac1b48b871772241c87887f3094e007c4238927112a42bc1fe802a800f01946df8e9100c6001c0e8800308764f6c6a189c112ea2e1c5dc87f5148228e407988c3046a33f4077915680cb036436f8063000e000c3c8806b27b627045c38bb91472165487a87f3048e004c29191f7094e10fc8b340638006001c51c80730772066c009c7d313822ee42ca80130fe5016e00180730335014e08d823504722acc55a939b0501006e1d6822902a1004e2ca800b06561f4ca598d771382091c2538052800f006c00981d1000e36fc001843b27b6350c4e0897517721fd40798a412b0208d4330812502d213a2003c0d90dbe006c28681d100061e444cf801908764f6c4df800701a1006e00580bd00e6055c00d851102fd012e55b8ab303a62ad2022cdbf00062ad49cd80450229004e009879101b1006e094815e8027291c001801b002610ea00cc7d3138e26fc4c28c3f0031006e4cf8e910dbe07443ea89c7137e261461f850d0026034400380198006002c19589e914d62994536858d002f48940be40139d22002c08b815702e6057a007cdfd01b9001e0748a408007010c001869900b60194001805b0a31000e003801b0006182c51c40038036001c00c8003002e016c0058075018e156c56e87d51a8627044e385891772213c29b87f509d210541a881770026061491a8475069a0d1c55b93f3141e4dd409681eb0012003c057403980ae281a011c16502b9006e04787250e12001c01180170072006c07385e9011204c456e825f1022270451c8769177247dc0244039800e006402d800b05ce136451d401b811e1c8c0038019002e002c19582fb14ca298ca5985e9175a052a003c05b00c6172c0058003002e016c0318add0036350c2c4899f04be27045dc87f506a201c4047860d138e360c01c906d01e6001c4e5885301260da45878a0123a60a6c3b3804b035d024e1958a05023608cc8148027012a3e9a038c0cf00e20564085403981e6298c503826306d2254200dc017133e018c56e825f011e28e439289c1170e2ee40739571017202aa003c08f003600644cf805b002e018c12f89c117722b74337871d0e4a29ac0038a8c803700e400d806301261f4c80989c1137e2e1c5dc8c3f23c240948368a9f0222005c3e989c1177241b48098b87204a25d4005832b14d6281441e811a8127006400b8a8d14ca061c9788a091a9a0a6c4e089c71396169c2d48bb91b06214c89791d31b5e1e2c3b38225009755dc14540398036018c001899f0c1a005c531804b140e29f43eb8d431382271c5dc8d830fea44bc1318c7c8037018c001899f0032183400b805b012629c45418a1500722a4c3e98d430fa2404c4e089bf139616a41b48bb923c2214c05588472aee1e5c147801a80c7008c02d806302b61464052808f0176039c3e99013138226fc5c38bb9187e4784812906d153e044400b8a3681cf006451d40bb933e28e2052c02300c6056c044cb53011d008e02d8089002e008c12f808f14022b744e38d83017602948f38fbd2051022601180bb0112000c00b800b00ea156c0738add1a8616240098537085e03ea073c0030ab601d401180bb0112005c0c58add0b12383c29b89c1082a2ee43fa835102ee061423a8a408047039c05d80890045039e07380c70032) (ReplayFast.packedGroup 6 0xb450640138006004c676809713ed004e17f8a9116422822008c0a301f90026000800700121b7c33d800b0022004c011802901860a7436181710ef20d0c0c6807908121a4a014c7d513822ee45c3800b0656080c012802914c500961078024804700040038011002628dc1078023148e00968f380828047002c361872f028a01dc01140138006002c4cf80130652040c2f04013833a1782008c001000e002c3ea89c117722e1c19583b90026009452382030056001c012800100121f5400583b900062f8c04e8013148e4c34101807f138e246442789c1177219442908035073e18ec409881517a61da42f78a091092004405f8069121610a42cd87951a8500d605e84c4804b0094005401380fe0a74361872f0ef20d0c0c681830dfe1a4c7288aef09bd0026005800315da14340ce8103023a08ac0e38329028e00dc05e82bb1ef203e40a64007800e00245218a4503a6291a004c0070002002c009864f001100ae51c8029a1ea46f412380ec8013178408e822b0396070400480f101f60ed2010c59521ea46f404c8522802702cc00387d50026271c6c189c11772291c51b820f0f16290c0658048802702cc3ea89c117722e1c005832b0772143451c90f5237a091c08c801680131ce41204007800e002400980210faa270429089bf187e2ee451b80b7148a1f5459389c1177247dc4e389850c8a43543b983a5003d00860048003000e1f544e08bb9170e0004005801d0081004e0098008803f21a457b87191a86274c2d3862680271e4405987d513822ee45c380010ca2165487a91bd048e005c8fb8523094e004c8b3401da1ea0d44095817a80131f544e389850012321400e80b514fd00766428009147611bca72401b813e1b440c482570ea201dc0874009800e1f544df8c3f1382241c000800b02e23214054872f0006002c53f89eb14c629dc60390070082002c195914717a644442f4875b01023d8c2ba40078012001c00583b90f22010400bc7d513822ee45c3800b0656165487a807d1a86148c3fc800f894e03f2003c0070013290c005800101e20ee43ea89c7130a0cac19740079472000400580f1015100060008042800b0ebc00e4001800600243e989c11772001c00289df06a2003c00580850016001c00487d3138221ac00283b9002e29f454080011505005e00287d31382271c6c1800717722c7c4ef80f300160cac2d3811b047e005c00d4007801e001400180090dbe001c00f802114fa00e45414007801e000c004800b00520ca4003901306a217841fd80c8800f0014003800b0162035438480670bc2121c07d8f788053002c0038025817a17841158f791c02161438387da80372ad47d592a5156d005e3e989c11772277c1218e9112ea3f22007c00903a200140234009933e0024002847e8013267c0048005148e29040018e9300ae2802004c99f0016143436f80050006002400789a3087627046a18bb90b361fd45238a3706d2020a007c0bd00e601ba004c005000e19ec3e989bf16a60712002c009001e3a4400b87d3202627045dc8b1f01e600142cc82fb0b2a0da45408013827e32f2002c00f1d22005c80987d313822ee458f80f312ea26fc4e3891910d600243c8800b0656004c002860d00f6169c00d8369161e32f449588bf086e02cc0158003004a00a4737906323060152015cab500762a32014c00300160cac7e480250c7e1bd459a816d195100964fb80ff14250016001800f1d22005c80987d313822ee458f80f312ea272444589bf10d6002c195829f2726001431f8e6f02d6036cac0811b161e32f44408437004a52d43cb90b523c2418c37740258a723d840089213010d004e0078e91002e404c3e989c117722c7c4ba886b137e0744002860d00f602cc0098369015900160798e91053e4e4c8e4863f0486560465e8125086e00140b6828c802f003c74880090f22001c33d800300160cac01282770faa350c4e089bf12ea2ee43fa80f3133e1664286801700372814535801b14dd00960c98006802f0da465e813f02122a42009c009146d003e00786df00d6007c51c400f8012267c003850d0dbe1e4433d800327b606fc4df400980160cac1dc80090fa627044ba8bb9001e3a4458f901301e6005c01280130b3229f4540801b140d00960018009001e005c74890130fa627045dc8b1f01e625d44e3884f0772002c19580250c1a01ec2d3811b047e090c7e489f31d1e283a012c009001e1f4c4e08bb912ea0ee4005832b00b1005e0038e9120261f4c4e08bb9163e03cc00580bd07720cac36580731472039400985a7023608cc86d80d50c022ce4347808d0d22113c5fe8150801f001c00487d3137e1e4433d800b0dbe003c020801f03f9003e00780070ef21b7c00180090fa6271c42789c117720ee400580b30056007c306802113d6281c00b87091c96404c3f980df0b32053c0344017817a06cc9178024801f1b7c0048a39003e016a004c00b017a0ee4003832b002e3a4400780290c1a14343e9901313822ee458f80f3133e166408d8233006a014406980c902be48d441780bd0ca6192c0a88b3900120eb41ea8275160500d6748800320261f4c4e08bb9163e03cc749809b148900a60038017001e3a441dc800b06561f4c80989c117c625d45dc8b1f01e6267c704859900c60304555801b81b6046a007c00b017a)) (q (ReplayFast.packedGroup 5 0x243eb89c11772004c00580b3010a28dc1a88a4523ee1fd4593871b02f1001600b8003002a3a4c3c88013000e0044005832b07721f5c4e08b87177200340028595007e43c48de852321ea017c0074017802600540198000801b00441dc801300021a6409a85e10006005474987910026001c008867b02ea00343eb8709138207946b18b8720cd004e0088015000e000434c80030016172c201801301f6032400f8328802b001c0008699002e027c07180e10016027c003813101c612ec0878003002a050a00bc0170a32000200bc011000e000434c809f168a002c0988743021e006c00195d9018a05c40d6935b21b500461358000800f000400386a9046d001e00080f50022005c0038003003200842ca843b13462e7c4e080511772334c0bd4021983e000200cc007002e000434c804c802f000471c80070002002c00d80f4802701dc3a881368023001c000800b01e203d2004c7d713822ee45c3800100161b7c0208595007e148c87a91bd0146129c32d820c800f3044000c00100850016001800b000a00ba000c00700020024001843a8013002c00180f11d25001e0048013000e005c0128010802f001c013801300121f5400089c117722e1c3288791002e083c01480211501005e00b8a62800f009c00980090002001c01180310032009610787d513822ee40128029158900663ea89c7109e27045dc800300160cac53789e9140a00645384029827e035c38c912c804f004c00483b9004e00ac008c02d04061f544e38d8313822ee4005832b002238ac6ac875f01e600a2016c017150500463ea89c11772000c005832b158a27dc540820321ea00448de402b804e0ee40098791002e28e200cc2031c56356405f8018804f00040038521001601fc1dc80130012000c3ea89bf138e360c4e08bb917c60cac04e801f0a1a00f410180271afe38ac6ac875f13da282407991e300d1009e00189f7012e2a4200fc00b017a1b0c20181ad004e01dc0ae4013802600244cf80b30faa26fc4e08bb9146e29145938a3b0f2e28e48fb91e1003d008e001800b0d86006c20181ad065203ec01380770191004e00583b900121f544e38d8313822ee45c3832b0026008c5238a3920da55c45228e2b0ebe00a68f1811a8047004c00480070002033400980b307720172009c007000202cc03f80090faa271c6c189c11772148408980130c1a291c0118029012e38ac6ac870d0ebe03cc8f1937f1aa900a600480030faa271c6c189c1177253e44fb86231a861fd483791e318f9008e3ea89c7109e360c4e08bb9000627b417f8a911412350c3fa875f20de02fc63e40138006291c0098a8b13e2) (ReplayFast.packedGroup 1 0x33b0086000400a85cb000a005c00180151d2600443eb89c1170e2ee400e801500063a4c00b80050f22)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  intro h27 h44 h58 h59 h61 h63 h64 h91 h100 h105 h122 h125 h127 h191
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3204,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z993,(R (R Z4033 u27 27) u91 91),Z993,Z993⟩,(R u1 Z1653 1),Z2419⟩,⟨⟨Z478,Z3424,Z478,Z478⟩,⟨(R u71 Z1150 71),Z4118,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1881,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3619,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,Z2040,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3786,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R u105 Z2313 105),Z2839⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3303,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4052,Z1037,Z1037⟩,(R u36 Z1704 36),Z2467⟩,⟨⟨Z564,Z3472,Z564,Z564⟩,⟨(R Z1187 u8 8),Z4136,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u6 Z1920 6),Z2651⟩,⟨⟨(R u7 Z706 7),Z3663,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,Z2117,Z2766⟩,⟨⟨Z878,Z3825,Z878,Z878⟩,(R u63 Z1538 63),Z2342,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3320,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),(R (R Z4070 u27 27) u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u36 Z1751 36),(R u57 Z2496 57)⟩,⟨⟨(R Z601 u5 5),Z3519,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1225 57),Z4155,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1958,(R u36 Z2667 36)⟩,⟨⟨Z751,Z3721,Z751,Z751⟩,Z1457,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2790⟩,⟨⟨Z925,Z3859,Z925,Z925⟩,Z1595,Z2368,Z2906⟩⟩,⟨⟨⟨Z437,Z3375,Z437,Z437⟩,⟨Z1110,Z4088,Z1110,Z1110⟩,(R u36 Z1806 36),(R Z2563 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3583,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1293 u58 58),(R u71 Z1999 71),Z2701⟩,⟨⟨(R Z787 u72 72),Z3760,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1491,(R Z2270 u100 100),(R u63 Z2811 63)⟩,⟨⟨Z969,Z4015,Z969,Z969⟩,Z1624,Z2389,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3208 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,Z4038,Z1001,Z1001⟩,(R u65 Z1670 65),(R Z2433 u127 127)⟩,⟨⟨Z504,Z3436,Z504,Z504⟩,⟨(R u71 Z1156 71),Z4123,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1889,Z2626⟩,⟨⟨(R u70 Z679 70),Z3632,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1395,(R (R Z2060 u72 72) u100 100),Z2753⟩,⟨⟨Z849,Z3792,Z849,Z849⟩,Z1520,Z2329,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3307,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1045,Z4056,Z1045,Z1045⟩,(R Z1718 u2 2),Z2474⟩,⟨⟨Z569,Z3491,Z569,Z569⟩,⟨Z1194,Z4141,Z1194,Z1194⟩,(R u6 Z1925 6),(R u36 Z2655 36)⟩,⟨⟨(R u71 Z721 71),Z3689,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1426 u91 91),(R (R Z2142 u41 41) u58 58),Z2771⟩,⟨⟨Z886,Z3829,Z886,Z886⟩,(R u63 Z1550 63),Z2348,Z2888⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3328,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1079,(R (R Z4074 u27 27) u91 91),Z1079,Z1079⟩,Z1763,(R u57 Z2503 57)⟩,⟨⟨Z610,Z3531,Z610,Z610⟩,⟨(R Z1237 u27 27),Z4160,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u7 Z1968 7),Z2678⟩,⟨⟨(R Z760 u8 8),Z3737,(R Z760 u8 8),(R Z760 u8 8)⟩,(R (R Z1477 u89 89) u125 125),Z2201,Z2794⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3863,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1612 u64 64),Z2374,Z2910⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3382,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u7 Z1120 7),Z4094,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R u36 Z1824 36) u44 44),Z2579⟩,⟨⟨(R u6 Z644 6),Z3595,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1309,(R u71 Z2004 71),Z2707⟩,⟨⟨Z792,Z3764,Z792,Z792⟩,Z1496,Z2276,(R u63 Z2815 63)⟩,⟨⟨Z976,Z4019,Z976,Z976⟩,Z1628,(R u63 Z2394 63),(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1009,Z4042,Z1009,Z1009⟩,(R u105 (R u65 Z1681 65) 105),Z2439⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3443,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1170,Z4127,Z1170,Z1170⟩,(R Z1900 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3651,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1413,(R u121 (R u105 Z2098 105) 121),Z2757⟩,⟨⟨Z860,Z3806,Z860,Z860⟩,Z1526,Z2333,Z2859⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3311 u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),Z4060,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1741 u66 66) u100 100),Z2482⟩,⟨⟨Z576,Z3505,Z576,Z576⟩,⟨Z1202,Z4145,Z1202,Z1202⟩,(R u70 Z1941 70),(R u36 Z2659 36)⟩,⟨⟨(R u71 Z729 71),Z3708,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1439,(R u105 Z2152 105),Z2781⟩,⟨⟨(R Z896 u66 66),Z3833,(R Z896 u66 66),(R Z896 u66 66)⟩,(R (R Z1582 u91 91) u127 127),Z2357,Z2896⟩⟩,⟨⟨⟨Z421,Z3337,Z421,Z421⟩,⟨(R u70 Z1093 70),Z4080,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1786,Z2541⟩,⟨⟨Z618,Z3555,Z618,Z618⟩,Z1275,(R u7 Z1976 7),Z2686⟩,⟨⟨Z771,Z3746,Z771,Z771⟩,Z1481,Z2252,Z2801⟩,⟨⟨Z951,Z3873,Z951,Z951⟩,Z1616,Z2380,Z3052⟩⟩,⟨⟨⟨Z459,Z3388,Z459,Z459⟩,⟨(R u7 Z1127 7),Z4098,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1858,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3606,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1320 u89 89) u122 122),(R u36 Z2017 36),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3773,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1502,(R (R Z2299 u41 41) u61 61),(R u63 Z2821 63)⟩,⟨⟨Z981,Z4024,Z981,Z981⟩,Z1635,(R u63 Z2399 63),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1031,Z4046,Z1031,Z1031⟩,(R u36 Z1696 36),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3456,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1178,Z4132,Z1178,Z1178⟩,(R u6 Z1912 6),Z2647⟩,⟨⟨(R u7 Z700 7),Z3656,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,(R u121 (R u105 Z2106 105) 121),Z2761⟩,⟨⟨Z872,Z3817,Z872,Z872⟩,Z1531,Z2337,Z2869⟩⟩,⟨⟨⟨Z368,(R Z3315 u127 127),Z368,Z368⟩,⟨(R u6 Z1065 6),(R (R Z4066 u27 27) u91 91),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1745 u66 66) u100 100),Z2486⟩,⟨⟨Z580,Z3512,Z580,Z580⟩,⟨(R Z1212 u72 72),Z4150,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u70 Z1949 70),(R u36 Z2663 36)⟩,⟨⟨Z739,Z3715,Z739,Z739⟩,(R Z1451 u61 61),Z2170,Z2785⟩,⟨⟨Z905,Z3840,Z905,Z905⟩,Z1587,Z2363,Z2901⟩⟩,⟨⟨⟨Z428,Z3352,Z428,Z428⟩,⟨(R u70 Z1100 70),Z4084,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1796 u67 67) u100 100),Z2551⟩,⟨⟨(R Z627 u69 69),Z3568,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1283,(R u71 Z1991 71),(R Z2696 u100 100)⟩,⟨⟨Z778,Z3756,Z778,Z778⟩,Z1486,Z2261,Z2805⟩,⟨⟨Z963,Z3877,Z963,Z963⟩,Z1620,Z2384,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3413,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1142 71),Z4114,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1874 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3614,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1387,Z2025,Z2729⟩,⟨⟨(R u1 Z811 1),Z3780,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1511,Z2306,Z2833⟩,⟨⟨Z987,Z4028,Z987,Z987⟩,Z1639,Z2410,(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3205 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z998,Z4034,Z998,Z998⟩,(R u1 Z1656 1),Z2421⟩,⟨⟨Z481,Z3427,Z481,Z481⟩,⟨(R u71 Z1152 71),Z4119,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3620,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1392,Z2045,(R Z2750 u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3787,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1517,(R u105 Z2315 105),Z2844⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3304,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4053,Z1039,Z1039⟩,(R u36 Z1705 36),Z2470⟩,⟨⟨Z565,Z3481,Z565,Z565⟩,⟨(R Z1189 u8 8),Z4137,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R u6 Z1921 6),Z2652⟩,⟨⟨(R u71 Z714 71),Z3666,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1422 u91 91),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2767⟩,⟨⟨Z880,Z3826,Z880,Z880⟩,(R u63 Z1543 63),Z2343,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3321,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u6 Z1074 6),(R (R Z4071 u27 27) u91 91),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u36 Z1752 36),(R u57 Z2497 57)⟩,⟨⟨(R Z602 u5 5),Z3521,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1226 57),Z4156,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1962 7),Z2674⟩,⟨⟨Z752,Z3722,Z752,Z752⟩,Z1462,(R (R Z2195 u44 44) u59 59),Z2791⟩,⟨⟨Z928,Z3860,Z928,Z928⟩,(R Z1609 u64 64),Z2369,Z2907⟩⟩,⟨⟨⟨Z440,Z3376,Z440,Z440⟩,⟨(R u7 Z1113 7),Z4091,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u36 Z1812 36),(R Z2565 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3589,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1294 u58 58),(R u71 Z2000 71),Z2703⟩,⟨⟨(R Z789 u72 72),Z3761,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1492,(R Z2271 u100 100),Z2812⟩,⟨⟨Z973,Z4016,Z973,Z973⟩,Z1625,(R u63 Z2390 63),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3209 u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1002,Z4039,Z1002,Z1002⟩,(R u65 Z1673 65),(R Z2434 u127 127)⟩,⟨⟨Z507,Z3437,Z507,Z507⟩,⟨Z1158,Z4124,Z1158,Z1158⟩,Z1890,Z2627⟩,⟨⟨Z682,Z3641,Z682,Z682⟩,(R Z1396 u27 27),(R (R Z2062 u72 72) u100 100),Z2754⟩,⟨⟨Z854,Z3801,Z854,Z854⟩,Z1522,Z2330,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3308,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1048,Z4057,Z1048,Z1048⟩,Z1725,Z2476⟩,⟨⟨Z572,Z3495,Z572,Z572⟩,⟨Z1196,Z4142,Z1196,Z1196⟩,(R u70 Z1935 70),Z2656⟩,⟨⟨(R u71 Z723 71),Z3690,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R (R Z2143 u44 44) u58 58),Z2776⟩,⟨⟨Z889,Z3830,Z889,Z889⟩,(R Z1555 u27 27),Z2351,Z2890⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3331,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),(R (R Z4075 u27 27) u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1772 u3 3),(R u57 Z2505 57)⟩,⟨⟨Z612,Z3545,Z612,Z612⟩,⟨Z1269,Z4162,Z1269,Z1269⟩,(R u7 Z1971 7),Z2680⟩,⟨⟨(R Z761 u8 8),Z3739,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1478 u125 125),(R u105 Z2207 105),Z2796⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3864,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1613 u64 64),Z2376,Z2911⟩⟩,⟨⟨⟨Z450,Z3384,Z450,Z450⟩,⟨(R u7 Z1122 7),Z4095,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R u36 Z1825 36) u44 44),Z2580⟩,⟨⟨(R u6 Z647 6),Z3596,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1317 u89 89) u122 122),Z2005,Z2712⟩,⟨⟨(R u1 Z795 1),Z3767,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1497,Z2278,(R u63 Z2817 63)⟩,⟨⟨Z977,Z4021,Z977,Z977⟩,Z1629,Z2395,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1013,Z4043,Z1013,Z1013⟩,(R u105 (R u65 Z1684 65) 105),Z2444⟩,⟨⟨Z527,Z3445,Z527,Z527⟩,⟨Z1172,Z4128,Z1172,Z1172⟩,(R Z1901 u69 69),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z694 7),Z3652,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1414,(R u121 (R u105 Z2100 105) 121),Z2758⟩,⟨⟨Z863,Z3810,Z863,Z863⟩,Z1528,Z2334,Z2860⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3312 u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4061,Z1057,Z1057⟩,(R (R Z1742 u66 66) u100 100),Z2483⟩,⟨⟨Z577,Z3508,Z577,Z577⟩,⟨Z1204,Z4147,Z1204,Z1204⟩,(R u70 Z1944 70),Z2660⟩,⟨⟨(R u71 Z730 71),Z3710,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1440,Z2154,Z2782⟩,⟨⟨(R Z897 u66 66),Z3835,(R Z897 u66 66),(R Z897 u66 66)⟩,(R (R Z1583 u91 91) u127 127),Z2358,Z2897⟩⟩,⟨⟨⟨Z424,Z3339,Z424,Z424⟩,⟨(R u70 Z1095 70),Z4081,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1789,Z2544⟩,⟨⟨Z619,Z3563,Z619,Z619⟩,Z1277,(R u7 Z1977 7),Z2688⟩,⟨⟨Z772,Z3749,Z772,Z772⟩,Z1482,Z2255,Z2802⟩,⟨⟨Z956,Z3874,Z956,Z956⟩,Z1617,Z2381,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z460,Z3390,Z460,Z460⟩,⟨(R u7 Z1129 7),Z4099,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1860,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3608,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1321 u122 122),Z2019,(R Z2724 u61 61)⟩,⟨⟨(R u1 Z804 1),Z3775,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1508,(R (R Z2301 u41 41) u61 61),(R u63 Z2823 63)⟩,⟨⟨Z982,Z4025,Z982,Z982⟩,Z1636,(R u63 Z2401 63),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1032,(R (R Z4048 u27 27) u91 91),Z1032,Z1032⟩,Z1698,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3469,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1181,Z4133,Z1181,Z1181⟩,(R u6 Z1914 6),Z2648⟩,⟨⟨(R u7 Z701 7),Z3658,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1418,(R u121 (R u105 Z2107 105) 121),Z2762⟩,⟨⟨Z873,Z3818,Z873,Z873⟩,Z1532,Z2339,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3317,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),(R (R Z4067 u27 27) u91 91),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,Z2487⟩,⟨⟨Z590,Z3514,Z590,Z590⟩,⟨(R Z1213 u72 72),Z4151,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u70 Z1950 70),(R u36 Z2664 36)⟩,⟨⟨Z745,Z3716,Z745,Z745⟩,(R Z1452 u61 61),Z2188,Z2786⟩,⟨⟨Z911,Z3841,Z911,Z911⟩,Z1588,Z2365,Z2902⟩⟩,⟨⟨⟨Z431,Z3353,Z431,Z431⟩,⟨(R u70 Z1102 70),Z4085,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u36 Z1800 36),Z2553⟩,⟨⟨(R Z628 u69 69),Z3569,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1286,(R u71 Z1993 71),(R Z2697 u100 100)⟩,⟨⟨Z781,Z3757,Z781,Z781⟩,Z1487,Z2262,Z2806⟩,⟨⟨Z964,Z3878,Z964,Z964⟩,Z1621,(R u63 Z2385 63),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3415,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1144 71),Z4115,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1875 u5 5),Z2594⟩,⟨⟨(R u70 Z667 70),Z3615,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1388,(R u36 Z2028 36),Z2730⟩,⟨⟨Z814,Z3782,Z814,Z814⟩,Z1512,(R u105 Z2307 105),Z2835⟩,⟨⟨Z988,Z4029,Z988,Z988⟩,(R u1 Z1644 1),Z2412,(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3206 u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z999,Z4035,Z999,Z999⟩,(R u1 Z1659 1),(R Z2429 u127 127)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3433,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1153 71),Z4120,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1884,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3623,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1393,Z2051,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z845,Z3789,Z845,Z845⟩,Z1518,(R u105 Z2320 105),Z2845⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3305,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4054,Z1041,Z1041⟩,(R u36 Z1707 36),Z2471⟩,⟨⟨Z566,Z3488,Z566,Z566⟩,⟨Z1191,Z4138,Z1191,Z1191⟩,(R u6 Z1923 6),(R u36 Z2653 36)⟩,⟨⟨(R u71 Z717 71),Z3668,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1423 u91 91),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2768⟩,⟨⟨Z882,Z3827,Z882,Z882⟩,(R u63 Z1544 63),Z2345,Z2886⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3323,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),(R (R Z4072 u27 27) u91 91),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u36 Z1754 36),(R u57 Z2499 57)⟩,⟨⟨(R Z606 u5 5),Z3522,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R u57 Z1234 57),Z4158,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1965 7),Z2675⟩,⟨⟨Z755,Z3733,Z755,Z755⟩,Z1468,(R (R Z2196 u41 41) u59 59),Z2792⟩,⟨⟨Z931,Z3861,Z931,Z931⟩,(R Z1610 u64 64),Z2371,Z2908⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3378,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1116 7),Z4092,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R u36 Z1820 36) u44 44),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z641 6),Z3591,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1295 u58 58),(R u71 Z2002 71),Z2704⟩,⟨⟨(R Z790 u72 72),Z3762,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1493,(R Z2273 u100 100),Z2813⟩,⟨⟨Z974,(R (R Z4017 u27 27) u91 91),Z974,Z974⟩,Z1626,(R u63 Z2392 63),(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3210 u122 122),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1003,Z4040,Z1003,Z1003⟩,(R u105 (R u65 Z1675 65) 105),Z2435⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3439,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1163,Z4125,Z1163,Z1163⟩,Z1892,Z2630⟩,⟨⟨Z686,Z3644,Z686,Z686⟩,(R Z1400 u27 27),(R u121 (R u105 Z2093 105) 121),Z2755⟩,⟨⟨Z856,Z3803,Z856,Z856⟩,Z1523,Z2331,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3309,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z4058,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1727,Z2479⟩,⟨⟨Z574,Z3500,Z574,Z574⟩,⟨Z1198,Z4143,Z1198,Z1198⟩,(R u70 Z1938 70),(R u36 Z2657 36)⟩,⟨⟨(R u71 Z726 71),Z3696,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1430,(R u105 Z2145 105),Z2777⟩,⟨⟨(R Z892 u66 66),Z3831,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1562,Z2353,Z2891⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3333,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1089 70),Z4077,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1783,(R u57 Z2506 57)⟩,⟨⟨Z613,Z3546,Z613,Z613⟩,⟨Z1270,Z4163,Z1270,Z1270⟩,(R u7 Z1973 7),Z2682⟩,⟨⟨(R Z763 u8 8),Z3742,(R Z763 u8 8),(R Z763 u8 8)⟩,(R (R Z1479 u89 89) u125 125),(R Z2221 u123 123),Z2797⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3866,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1614,Z2377,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z453,Z3385,Z453,Z453⟩,⟨(R u7 Z1124 7),Z4096,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1852,Z2583⟩,⟨⟨(R u6 Z648 6),Z3598,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1318 u89 89) u122 122),Z2011,Z2713⟩,⟨⟨(R u1 Z798 1),Z3769,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2280,Z2819⟩,⟨⟨Z978,Z4022,Z978,Z978⟩,Z1630,(R u63 Z2396 63),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R Z1025 u5 5),Z4044,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,Z2450⟩,⟨⟨Z528,Z3446,Z528,Z528⟩,⟨Z1174,Z4129,Z1174,Z1174⟩,Z1905,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3653,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R u121 (R u105 Z2102 105) 121),Z2759⟩,⟨⟨(R Z866 u2 2),Z3811,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1529,Z2335,Z2862⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3313 u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),(R (R Z4063 u27 27) u91 91),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1743 u66 66) u100 100),Z2484⟩,⟨⟨Z578,Z3509,Z578,Z578⟩,⟨Z1207,Z4148,Z1207,Z1207⟩,(R u70 Z1946 70),(R u36 Z2661 36)⟩,⟨⟨(R u71 Z732 71),Z3712,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1442,Z2161,Z2783⟩,⟨⟨Z898,Z3837,Z898,Z898⟩,(R (R Z1585 u91 91) u127 127),Z2359,Z2898⟩⟩,⟨⟨⟨Z425,Z3341,Z425,Z425⟩,⟨(R u70 Z1097 70),Z4082,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1794 u67 67) u100 100),Z2545⟩,⟨⟨Z622,Z3564,Z622,Z622⟩,Z1280,(R u7 Z1978 7),Z2691⟩,⟨⟨Z775,Z3752,Z775,Z775⟩,Z1483,Z2256,Z2803⟩,⟨⟨Z958,Z3875,Z958,Z958⟩,Z1618,Z2382,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z463,Z3408,Z463,Z463⟩,⟨(R u7 Z1130 7),Z4100,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1866,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z656,Z3610,Z656,Z656⟩,Z1375,(R u36 Z2022 36),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3776,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1509,(R (R Z2302 u41 41) u61 61),(R u63 Z2824 63)⟩,⟨⟨Z983,Z4026,Z983,Z983⟩,Z1637,Z2404,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3301,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1034,Z4049,Z1034,Z1034⟩,Z1699,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3470,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1184 u8 8),Z4134,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u6 Z1915 6),Z2649⟩,⟨⟨(R u7 Z703 7),Z3660,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1419,(R u121 (R u105 Z2109 105) 121),Z2764⟩,⟨⟨Z875,Z3823,Z875,Z875⟩,Z1533,Z2340,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3318,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),(R (R Z4068 u27 27) u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u36 Z1748 36),(R u57 Z2490 57)⟩,⟨⟨Z596,Z3515,Z596,Z596⟩,⟨(R Z1215 u72 72),Z4153,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R u70 Z1951 70),Z2665⟩,⟨⟨Z746,Z3718,Z746,Z746⟩,(R Z1453 u61 61),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2787⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3854,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1590,Z2366,Z2903⟩⟩,⟨⟨⟨Z433,Z3372,Z433,Z433⟩,⟨(R u70 Z1103 70),Z4086,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u36 Z1802 36),Z2560⟩,⟨⟨(R Z631 u69 69),Z3570,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1291 u58 58),(R u71 Z1994 71),(R Z2698 u100 100)⟩,⟨⟨Z784,Z3758,Z784,Z784⟩,Z1488,Z2265,Z2807⟩,⟨⟨Z966,Z3879,Z966,Z966⟩,Z1622,Z2387,Z3095⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3417,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1146 71),Z4116,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1876 u5 5),Z2606⟩,⟨⟨(R u70 Z668 70),Z3616,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,(R Z2035 u8 8),Z2736⟩,⟨⟨(R u65 Z821 65),Z3783,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,(R u105 Z2309 105),Z2836⟩,⟨⟨Z990,Z4030,Z990,Z990⟩,(R u1 Z1647 1),Z2413,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3207 u122 122) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1000,Z4037,Z1000,Z1000⟩,(R Z1661 u41 41),(R Z2431 u127 127)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3434,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1155 71),Z4121,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1886,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3627,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1394,(R (R Z2059 u72 72) u100 100),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z847,Z3791,Z847,Z847⟩,Z1519,(R Z2326 u125 125),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3306,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1043,Z4055,Z1043,Z1043⟩,Z1710,Z2472⟩,⟨⟨Z568,Z3489,Z568,Z568⟩,⟨Z1193,Z4140,Z1193,Z1193⟩,(R u6 Z1924 6),Z2654⟩,⟨⟨(R u71 Z720 71),Z3670,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1425 u91 91),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2770⟩,⟨⟨Z884,Z3828,Z884,Z884⟩,(R u63 Z1549 63),Z2346,Z2887⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3327,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),(R (R Z4073 u27 27) u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1760,(R u57 Z2502 57)⟩,⟨⟨Z609,Z3524,Z609,Z609⟩,⟨(R u57 Z1235 57),Z4159,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1967 7),Z2677⟩,⟨⟨Z758,Z3735,Z758,Z758⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2198 105),Z2793⟩,⟨⟨Z937,Z3862,Z937,Z937⟩,(R Z1611 u64 64),Z2372,Z2909⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3380,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1118 7),Z4093,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R u36 Z1823 36) u44 44),(R Z2567 u58 58)⟩,⟨⟨(R u6 Z642 6),Z3593,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1306,(R u71 Z2003 71),Z2706⟩,⟨⟨(R Z791 u72 72),Z3763,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1494,(R Z2274 u100 100),(R u63 Z2814 63)⟩,⟨⟨Z975,Z4018,Z975,Z975⟩,Z1627,Z2393,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u63 Z3231 63),Z141,Z141⟩,⟨Z1004,Z4041,Z1004,Z1004⟩,(R u65 Z1679 65),Z2437⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3441,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1168,Z4126,Z1168,Z1168⟩,Z1895,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3645,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1412,(R u121 (R u105 Z2096 105) 121),Z2756⟩,⟨⟨Z858,Z3805,Z858,Z858⟩,Z1525,Z2332,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3310,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1053 u69 69),Z4059,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,Z2480⟩,⟨⟨Z575,Z3501,Z575,Z575⟩,⟨Z1200,Z4144,Z1200,Z1200⟩,(R u70 Z1940 70),Z2658⟩,⟨⟨(R u71 Z727 71),Z3707,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1431,(R u105 Z2150 105),Z2780⟩,⟨⟨(R Z894 u66 66),Z3832,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1563,Z2356,Z2892⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3335,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u70 Z1091 70),Z4079,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1784,Z2511⟩,⟨⟨Z616,Z3550,Z616,Z616⟩,⟨Z1274,Z4165,Z1274,Z1274⟩,(R u7 Z1974 7),Z2684⟩,⟨⟨Z769,Z3743,Z769,Z769⟩,(R (R Z1480 u89 89) u125 125),Z2250,Z2800⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3868,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1615,Z2378,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z457,Z3386,Z457,Z457⟩,⟨(R u7 Z1126 7),Z4097,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1857,Z2586⟩,⟨⟨(R u6 Z650 6),Z3602,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1319 u89 89) u122 122),(R u36 Z2016 36),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z800 1),Z3771,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1500,(R (R Z2297 u41 41) u61 61),(R u63 Z2820 63)⟩,⟨⟨Z979,Z4023,Z979,Z979⟩,Z1634,(R u63 Z2398 63),Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R Z1027 u5 5),Z4045,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u36 Z1695 36),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z538,Z3454,Z538,Z538⟩,⟨Z1176,Z4130,Z1176,Z1176⟩,(R u6 Z1909 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3654,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R u121 (R u105 Z2104 105) 121),Z2760⟩,⟨⟨(R Z868 u2 2),Z3816,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1530,Z2336,Z2863⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z3314 u127 127),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1063 6),(R (R Z4064 u27 27) u91 91),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1744 u66 66),Z2485⟩,⟨⟨Z579,Z3510,Z579,Z579⟩,⟨(R Z1210 u72 72),Z4149,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u70 Z1947 70),Z2662⟩,⟨⟨Z735,Z3713,Z735,Z735⟩,(R Z1450 u61 61),(R Z2169 u122 122),Z2784⟩,⟨⟨Z902,Z3839,Z902,Z902⟩,(R (R Z1586 u91 91) u127 127),Z2361,Z2899⟩⟩,⟨⟨⟨Z427,Z3351,Z427,Z427⟩,⟨(R u70 Z1099 70),Z4083,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1795 u67 67) u100 100),Z2548⟩,⟨⟨Z625,Z3566,Z625,Z625⟩,Z1281,(R u71 Z1988 71),(R Z2694 u100 100)⟩,⟨⟨Z777,Z3754,Z777,Z777⟩,Z1485,Z2259,Z2804⟩,⟨⟨Z962,Z3876,Z962,Z962⟩,Z1619,Z2383,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z466,Z3412,Z466,Z466⟩,⟨(R u71 Z1139 71),Z4113,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1869,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3613,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1386,(R u36 Z2023 36),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z809 1),Z3778,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1510,Z2304,Z2829⟩,⟨⟨Z984,Z4027,Z984,Z984⟩,Z1638,Z2409,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3302,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1035,Z4050,Z1035,Z1035⟩,Z1701,Z2466⟩,⟨⟨(R Z553 u44 44),Z3471,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1186 u8 8),Z4135,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u6 Z1918 6),(R u36 Z2650 36)⟩,⟨⟨(R u7 Z704 7),Z3661,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1420,(R u105 Z2112 105),Z2765⟩,⟨⟨Z876,Z3824,Z876,Z876⟩,Z1534,Z2341,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3319,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),(R (R Z4069 u27 27) u91 91),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u36 Z1749 36),(R u57 Z2493 57)⟩,⟨⟨Z599,Z3517,Z599,Z599⟩,⟨(R u57 Z1223 57),Z4154,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1952,(R u36 Z2666 36)⟩,⟨⟨Z749,Z3719,Z749,Z749⟩,(R Z1454 u61 61),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2788⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3858,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1593,Z2367,Z2904⟩⟩,⟨⟨⟨Z434,Z3373,Z434,Z434⟩,⟨Z1105,Z4087,Z1105,Z1105⟩,(R u36 Z1805 36),(R Z2562 u58 58)⟩,⟨⟨Z633,Z3581,Z633,Z633⟩,(R Z1292 u58 58),(R u71 Z1997 71),Z2700⟩,⟨⟨(R Z786 u72 72),Z3759,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1490,Z2268,(R u63 Z2808 63)⟩,⟨⟨Z967,Z3881,Z967,Z967⟩,Z1623,(R u63 Z2388 63),Z3096⟩⟩,⟨⟨⟨Z474,Z3422,Z474,Z474⟩,⟨(R u71 Z1148 71),Z4117,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1880,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3617,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,Z2039,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3784,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,Z2311,Z2838⟩,⟨⟨Z992,Z4032,Z992,Z992⟩,(R u1 Z1650 1),Z2415,Z3199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
