import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 7449927759) (lf 286739) (lf 286739)) (node (lf 31339370061863) (lf 3375457) (lf 31339370061863) (lf 31339370061863)) (lf 106115557138605) (lf 122610245066907)) (node (node (lf 99516339658901) (lf 25233924152) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992677) (lf 116558433779736) (lf 12684992677) (lf 12684992677)) (lf 6644342851) (lf 53332690051153)) (node (node (lf 1946378261) (lf 3350935) (lf 1946378261) (lf 1946378261)) (node (lf 1466531) (lf 138552693194836) (lf 1466531) (lf 1466531)) (lf 120410416439491) (lf 128108474425509)) (node (node (lf 1008911880453079196) (lf 3195187) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 12416524441) (lf 131956429430990) (lf 131407546245291))) (node (node (node (lf 1417373) (lf 62129856946257) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 3457383) (lf 128105521160357) (lf 128105521160357)) (lf 4362592303) (lf 51133398294557)) (node (node (lf 1253401) (lf 1121531562716496056) (lf 1253401) (lf 1253401)) (node (lf 12819243183) (lf 123156577386536) (lf 12819243183) (lf 12819243183)) (lf 5704818755) (lf 141302345490593)) (node (node (lf 12684861589) (lf 3326221) (lf 12684861589) (lf 12684861589)) (node (lf 11363464596172608667668) (lf 125359358771296) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497029) (lf 1612349146651181094)) (node (node (lf 12013854883) (lf 3522875) (lf 12013854883) (lf 12013854883)) (lf 34638710399019) (lf 51132995625029) (lf 59930565189709))) (node (node (node (lf 5570207763) (lf 141303419347177) (lf 5570207763) (lf 5570207763)) (node (lf 102816082665643) (lf 3441009) (lf 102816082665643) (lf 102816082665643)) (lf 35738356162593) (lf 123709890977949)) (node (node (lf 119307280490633) (lf 1153060608667254972) (lf 119307280490633) (lf 119307280490633)) (node (lf 62126769446953) (lf 131953475846196) (lf 62126769446953) (lf 62126769446953)) (lf 125358554259650) (lf 6913040483)) (node (node (lf 12819112095) (lf 3424537) (lf 12819112095) (lf 12819112095)) (node (lf 12416508055) (lf 136355146301546) (lf 12416508055) (lf 12416508055)) (lf 7449747535) (lf 9076843046387410583718)) (node (node (lf 99517145063587) (lf 3375433) (lf 99517145063587) (lf 99517145063587)) (lf 855787295844221082) (lf 121510330671253) (lf 132507057873101))) (node (node (node (lf 46730922074131) (lf 811059) (lf 46730922074131) (lf 46730922074131)) (node (lf 3020251173) (lf 3506553) (lf 3020251173) (lf 3020251173)) (lf 106115557105825) (lf 9298167940976811278492)) (node (node (lf 102815008792731) (lf 141303956250849) (lf 102815008792731) (lf 102815008792731)) (node (lf 1080961229026328744) (lf 119859653066816) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 180324605132808) (lf 15504007331)) (node (node (lf 53330676293657) (lf 3211559) (lf 53330676293657) (lf 53330676293657)) (lf 31339638497305) (lf 16040845519) (lf 1117020816129425576)) (node (node (lf 56628003282983) (lf 3391829) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311925) (lf 52233044189211) (lf 8855504637150434525356)))) (node (node (node (node (lf 1335443) (lf 132507192090831) (lf 1335443) (lf 1335443)) (node (lf 10920688686960707141640) (lf 3490145) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 139101174472861) (lf 8191345281055680184474)) (node (node (lf 810733705035423890) (lf 141303956299993) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288719403) (lf 125354526933016) (lf 3288719403) (lf 3288719403)) (lf 13356277955) (lf 1585320401457348640)) (node (node (lf 4093911069) (lf 3514795) (lf 4093911069) (lf 4093911069)) (node (lf 1482805) (lf 1884262) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 130307766132901)) (node (node (lf 2617548835) (lf 3473717) (lf 2617548835) (lf 2617548835)) (lf 106115288703129) (lf 5704933443) (lf 129207851638955))) (node (node (node (lf 385055) (lf 13577312605488510795824) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 3457387) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11732417495893935505438) (lf 68725987057749)) (node (node (lf 10330428896601853558792) (lf 208915598770268) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16040452267) (lf 131952670539816) (lf 16040452267) (lf 16040452267)) (lf 55531042021443) (lf 141302345474257)) (node (node (lf 1302559) (lf 3260687) (lf 1302559) (lf 1302559)) (node (lf 103916265447573) (lf 136354475212896) (lf 103916265447573) (lf 103916265447573)) (lf 14832738507) (lf 135805726957799)) (node (node (lf 8338730055520019054755) (lf 3309887) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11584834534455804051482) (lf 1531274456545771588) (lf 68727060930661))) (node (node (node (lf 82814444134824463330082835) (lf 141303419347121) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167038635) (lf 3539313) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238511067168) (lf 139103053766861)) (node (node (lf 7969714099905612644488) (lf 901214) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11216124835161333661736) (lf 116560715481146) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 6912794691) (lf 7181492323)) (node (node (lf 14966579355) (lf 3195163) (lf 14966579355) (lf 14966579355)) (node (lf 12819161239) (lf 138555109113976) (lf 12819161239) (lf 12819161239)) (lf 7449731143) (lf 136904835916005)) (node (node (lf 125906229436579) (lf 3490121) (lf 125906229436579) (lf 125906229436579)) (lf 1548349) (lf 990909030104334484) (lf 130307900350637))) (node (node (node (lf 46731190542357) (lf 2023635) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094042157) (lf 3375485) (lf 4094042157) (lf 4094042157)) (lf 141300197695665) (lf 6510338127)) (node (node (lf 120409073885339) (lf 1157563659344281824) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466419) (lf 128655746220096) (lf 1466419) (lf 1466419)) (lf 50032947060803) (lf 1876069)) (node (node (lf 88521357631641) (lf 3424553) (lf 88521357631641) (lf 88521357631641)) (lf 66524816023593) (lf 62128917192783) (lf 61030211084363)) (node (node (lf 96218610196643) (lf 3539285) (lf 96218610196643) (lf 96218610196643)) (lf 68723570810909) (lf 12765570287955625001034) (lf 1957999)))) (node (node (node (node (lf 2751668233) (lf 131407411994831) (lf 2751668233) (lf 2751668233)) (node (lf 97318121824421) (lf 3309923) (lf 97318121824421) (lf 97318121824421)) (lf 9298023808194401697964) (lf 999919527894007962)) (node (node (lf 1237015) (lf 136905775325369) (lf 1237015) (lf 1237015)) (node (lf 3154468903) (lf 136349643374616) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 123710025212121)) (node (node (lf 6241624093) (lf 3211529) (lf 6241624093) (lf 6241624093)) (node (lf 33538930286629) (lf 2064508) (lf 33538930286629) (lf 33538930286629)) (lf 5436448843) (lf 1062977070778040484)) (node (node (lf 2886000675) (lf 3211577) (lf 2886000675) (lf 2886000675)) (lf 136901614280857) (lf 12470404363979179180050) (lf 1062978719843958954))) (node (node (node (lf 1433759) (lf 141303419363565) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 3309933) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12953575599) (lf 68725718556749)) (node (node (lf 101715094462613) (lf 1711436585126035516) (lf 101715094462613) (lf 101715094462613)) (node (lf 8781505959783715651750) (lf 105565196386356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55531042086981) (lf 141302345441441)) (node (node (lf 6375612447) (lf 3178773) (lf 6375612447) (lf 6375612447)) (node (lf 846777897163571348) (lf 131956697071716) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906513101) (lf 128108608413863)) (node (node (lf 55528894275619) (lf 3440961) (lf 55528894275619) (lf 55528894275619)) (lf 105016045559979) (lf 1531274456545656852) (lf 68727060930605))) (node (node (node (lf 14161191059) (lf 132506789224625) (lf 14161191059) (lf 14161191059)) (node (lf 129205167022243) (lf 3473779) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744829) (lf 123709890928797)) (node (node (lf 7969822190145161560200) (lf 7382745150) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106114751783081) (lf 125356808634426) (lf 106114751783081) (lf 106114751783081)) (lf 13826056386) (lf 7181459491)) (node (node (lf 8191210140627843104918) (lf 3211553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1107989974287270038) (lf 14027448519) (lf 136904835915945)) (node (node (lf 125906229502117) (lf 3293515) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311931) (lf 136903762026649) (lf 132507057823949))) (node (node (node (lf 10182981046451145187346) (lf 1728691) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315365933) (lf 3473789) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595545760) (lf 12913153249393756454942)) (node (node (lf 120409073868947) (lf 1157561459784024256) (lf 120409073868947) (lf 120409073868947)) (node (lf 3959840803) (lf 1736788) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 59930162274341)) (node (node (lf 123705863954585) (lf 3195179) (lf 123705863954585) (lf 123705863954585)) (lf 11511308769138242289688) (lf 7584096337) (lf 61030076801099)) (node (node (lf 127005338443943) (lf 3178845) (lf 127005338443943) (lf 127005338443943)) (lf 106115557187757) (lf 12765570287405265141786) (lf 62129856897103)))) (node (node (node (node (lf 368669) (lf 1080995317913600174) (lf 368669) (lf 368669)) (node (lf 128104984289447) (lf 3457381) (lf 128104984289447) (lf 128104984289447)) (lf 9298023808193998979228) (lf 68725987057755)) (node (node (lf 10268893331) (lf 136904835801273) (lf 10268893331) (lf 10268893331)) (node (lf 7449468967) (lf 105564391079976) (lf 7449468967) (lf 7449468967)) (lf 15235375299) (lf 141302345490649)) (node (node (lf 14832345243) (lf 3195149) (lf 14832345243) (lf 14832345243)) (node (lf 11363464596172608782372) (lf 128657491050586) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448837) (lf 1892455)) (node (node (lf 11208532131) (lf 3359035) (lf 11208532131) (lf 11208532131)) (lf 136901614182553) (lf 14698569923) (lf 68727060930667))) (node (node (node (lf 1204243) (lf 132507192074449) (lf 1204243) (lf 1204243)) (node (lf 58827831894059) (lf 3309935) (lf 58827831894059) (lf 58827831894059)) (lf 864796144299262110) (lf 105181121531399715324264476)) (node (node (lf 119307280507017) (lf 139104127525053) (lf 119307280507017) (lf 119307280507017)) (node (lf 62126769446959) (lf 123157382692916) (lf 62126769446959) (lf 62126769446959)) (lf 125908377182403) (lf 9445746397716005126304)) (node (node (lf 6375596055) (lf 3211543) (lf 6375596055) (lf 6375596055)) (node (lf 12416606375) (lf 131956831289446) (lf 12416606375) (lf 12416606375)) (lf 8707854109071898132676) (lf 135805726941383)) (node (node (lf 55528894341157) (lf 3547567) (lf 55528894341157) (lf 55528894341157)) (lf 103916399583387) (lf 121510330785941) (lf 110016824881924623630434348))) (node (node (node (lf 14161240211) (lf 9445818464107209818288) (lf 14161240211) (lf 14161240211)) (node (lf 1053944578930204834) (lf 3408249) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197744801) (lf 139103053717661)) (node (node (lf 50031738707987) (lf 141304224751809) (lf 50031738707987) (lf 50031738707987)) (node (lf 132503030833321) (lf 136351925076026) (lf 132503030833321) (lf 132503030833321)) (lf 5436399625) (lf 15369789635)) (node (node (lf 53330676293663) (lf 3457315) (lf 53330676293663) (lf 53330676293663)) (lf 1515577) (lf 14966972619) (lf 136905372803241)) (node (node (lf 1026919682631049378) (lf 3211601) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 68723570860077) (lf 136354006204568) (lf 139104127590605))) (node (node (node (lf 117108257235091) (lf 2023655) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218155) (lf 92369177608216) (lf 15906218155) (lf 15906218155)) (lf 1597507) (lf 123160269373598)) (node (node (lf 981886983818403986) (lf 3219847) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12550840499) (lf 126458065109076) (lf 12550840499) (lf 12550840499)) (lf 129206509478091) (lf 13134568224772871192612)) (node (node (lf 123708011454621) (lf 3178801) (lf 123708011454621) (lf 123708011454621)) (lf 16711622837) (lf 132506252353743) (lf 13355938164705535279146)) (node (node (lf 15503515811) (lf 3211615) (lf 15503515811) (lf 15503515811)) (lf 103916399665309) (lf 121510733439179) (lf 7449960551))))) (node (node (node (node (node (lf 548883) (lf 7449927727) (lf 548883) (lf 548883)) (node (lf 31339370061861) (lf 3408225) (lf 31339370061861) (lf 31339370061861)) (lf 106115557138589) (lf 122610245001371)) (node (node (lf 117108525703317) (lf 25233924152) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218149) (lf 1245208) (lf 15906218149) (lf 15906218149)) (lf 5033746499) (lf 53332690051105)) (node (node (lf 4093878299) (lf 3416479) (lf 4093878299) (lf 4093878299)) (node (lf 1466515) (lf 1785946) (lf 1466515) (lf 1466515)) (lf 129206509461699) (lf 130307497681093)) (node (node (lf 1008911880453079192) (lf 3375413) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 16711622825) (lf 131956429430988) (lf 130307900334251))) (node (node (node (lf 1679517) (lf 62129856946225) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 3359083) (lf 128104447385737) (lf 128104447385737)) (lf 4362592287) (lf 68725718605901)) (node (node (lf 18143619751945) (lf 1153058409375531192) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040468655) (lf 125355600674856) (lf 16040468655) (lf 16040468655)) (lf 6778560579) (lf 123709890961617)) (node (node (lf 14832345237) (lf 3162383) (lf 14832345237) (lf 14832345237)) (node (lf 103915996995733) (lf 126458870415456) (lf 103915996995733) (lf 103915996995733)) (lf 7315628109) (lf 1612345298024710182)) (node (node (lf 15235080355) (lf 3277117) (lf 15235080355) (lf 15235080355)) (lf 34638710399003) (lf 51132995624981) (lf 59930565189677))) (node (node (node (lf 1812127763) (lf 132507057856721) (lf 1812127763) (lf 1812127763)) (node (lf 129204361732267) (lf 3457393) (lf 129204361732267) (lf 129204361732267)) (lf 35738221944865) (lf 121510733455565)) (node (node (lf 119309428007061) (lf 139104060407996) (lf 119309428007061) (lf 119309428007061)) (node (lf 11215908654132681343016) (lf 136351522422836) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1026937276964839618) (lf 7181475939)) (node (node (lf 14966595743) (lf 3490073) (lf 14966595743) (lf 14966595743)) (node (lf 16577405095) (lf 138554169589866) (lf 16577405095) (lf 16577405095)) (lf 6375989323) (lf 9076870068535266164902)) (node (node (lf 125905424130211) (lf 3408201) (lf 125905424130211) (lf 125905424130211)) (lf 855787295844155546) (lf 990910679573217476) (lf 132507057873069))) (node (node (node (lf 29139004465171) (lf 679987) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009387) (lf 3539321) (lf 4094009387) (lf 4094009387)) (lf 141300197728433) (lf 9298167940976408625308)) (node (node (lf 120407194837147) (lf 141303956250817) (lf 120407194837147) (lf 120407194837147)) (node (lf 1080969475564880044) (lf 123158187999296) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 180325276237832) (lf 15772442819)) (node (node (lf 10625612834976808796184) (lf 3227943) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 66524279119913) (lf 8781650092566125297862) (lf 1117024664621465768)) (node (node (lf 56628003266595) (lf 3424597) (lf 56628003266595) (lf 56628003266595)) (lf 68723839311917) (lf 51133398278171) (lf 9298240007368015970476)))) (node (node (node (node (lf 1597587) (lf 132507192090799) (lf 1597587) (lf 1597587)) (node (lf 10920724715757726105608) (lf 3514795) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 139100905971885) (lf 999920078253867162)) (node (node (lf 954848893111279762) (lf 141303956299961) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3288719399) (lf 126454038577176) (lf 3288719399) (lf 3288719399)) (lf 13624713411) (lf 12986944728738600452128)) (node (node (lf 6241394717) (lf 3547567) (lf 6241394717) (lf 6241394717)) (node (lf 31339638579221) (lf 1917034) (lf 31339638579221) (lf 31339638579221)) (lf 1053955576194228418) (lf 128108474179749)) (node (node (lf 2885984291) (lf 3506485) (lf 2885984291) (lf 2885984291)) (lf 136902151184565) (lf 5704933395) (lf 1071986469458690250))) (node (node (node (lf 647199) (lf 1657386792661942320) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 3178861) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12953575611) (lf 53332555767837)) (node (node (lf 10330428900450345598984) (lf 208915598770236) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819226791) (lf 136350717116456) (lf 12819226791) (lf 12819226791)) (lf 5704884293) (lf 123709890896033)) (node (node (lf 2214846491) (lf 3293455) (lf 2214846491) (lf 2214846491)) (node (lf 101716973625493) (lf 138553498501216) (lf 101716973625493) (lf 101716973625493)) (lf 15906480331) (lf 131407277777095)) (node (node (lf 1351717) (lf 3350935) (lf 1351717) (lf 1351717)) (lf 11584834534455803985946) (lf 1531274456545771540) (lf 62129722662989))) (node (node (node (lf 10134659219) (lf 132507057660081) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 3359091) (lf 102816082649251) (lf 102816082649251)) (lf 11806208974138999439392) (lf 139103053766813)) (node (node (lf 7969822190145161576596) (lf 901182) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97318524526761) (lf 1523770) (lf 97318524526761) (lf 97318524526761)) (lf 6912860231) (lf 6913024067)) (node (node (lf 12819095703) (lf 3244315) (lf 12819095703) (lf 12819095703)) (lf 16577454247) (lf 7449862223) (lf 128108608659625)) (node (node (lf 99517413531813) (lf 3162443) (lf 99517413531813) (lf 99517413531813)) (lf 35738222026805) (lf 990910679573102740) (lf 139104127639757))) (node (node (node (lf 46732801155093) (lf 2023603) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315267629) (lf 3391869) (lf 7315267629) (lf 7315267629)) (lf 141300197695649) (lf 6510338079)) (node (node (lf 102815008776339) (lf 1157563659344281792) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959857203) (lf 131954281152576) (lf 3959857203) (lf 3959857203)) (lf 58829040083011) (lf 59930162520133)) (node (node (lf 106113677910173) (lf 3457321) (lf 106113677910173) (lf 106113677910173)) (lf 66524816023577) (lf 6510223437) (lf 61030211084331)) (node (node (lf 11342766243) (lf 3359067) (lf 11342766243) (lf 11342766243)) (lf 95507501207548606221221916) (lf 12765570287955625000986) (lf 62129856929895)))) (node (node (node (node (lf 145138219417609) (lf 131407411994799) (lf 145138219417609) (lf 145138219417609)) (node (lf 92919941079177) (lf 3375461) (lf 92919941079177) (lf 92919941079177)) (lf 9298023808194401697948) (lf 1810525)) (node (node (lf 17044108140563) (lf 141303956185305) (lf 17044108140563) (lf 17044108140563)) (node (lf 4228243499) (lf 138548666662936) (lf 4228243499) (lf 4228243499)) (lf 14161600707) (lf 123710025212113)) (node (node (lf 10805813403) (lf 3227913) (lf 10805813403) (lf 10805813403)) (node (lf 33538930286613) (lf 123159932829786) (lf 33538930286613) (lf 33538930286613)) (lf 5167996997) (lf 1044961022799544484)) (node (node (lf 3422871587) (lf 3227961) (lf 3422871587) (lf 3422871587)) (lf 106115288604825) (lf 14698586323) (lf 1071985919098699946))) (node (node (node (lf 1695903) (lf 132507192107217) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 3342701) (lf 1400875) (lf 1400875)) (lf 12953575583) (lf 68725718556701)) (node (node (lf 119307280507029) (lf 141304224653533) (lf 119307280507029) (lf 119307280507029)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (lf 11953940565911115702338) (lf 9445746397716005191888)) (node (node (lf 4228112411) (lf 3195157) (lf 4228112411) (lf 4228112411)) (node (lf 828761849185206420) (lf 136354743648356) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832738501) (lf 131407143526599)) (node (node (lf 29140078370853) (lf 3473729) (lf 29140078370853) (lf 29140078370853)) (lf 105016045559963) (lf 119311307530437) (lf 68726792429645))) (node (node (node (lf 10403111059) (lf 9445818464107210014928) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 3506547) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691389105) (lf 139103322218701)) (node (node (lf 1269787) (lf 7382745150) (lf 1269787) (lf 1269787)) (node (lf 132503030849705) (lf 126456320278586) (lf 132503030849705) (lf 132503030849705)) (lf 15436669122) (lf 106993846205060452603936802)) (node (node (lf 1318945) (lf 3277089) (lf 1318945) (lf 1318945)) (lf 1107986675349635222) (lf 14966989007) (lf 136905372803301)) (node (node (lf 810742502202319010) (lf 3342667) (lf 810742502202319010) (lf 810742502202319010)) (lf 33539064504365) (lf 136904298930329) (lf 132507057823917))) (node (node (node (lf 10182981059645553156114) (lf 135255098540210) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11879686315) (lf 3506557) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595480224) (lf 123710025195727)) (node (node (lf 837756402579759250) (lf 3162371) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959840787) (lf 119860995244116) (lf 3959840787) (lf 3959840787)) (lf 12175328513094859710530) (lf 1603340847750594628)) (node (node (lf 123708011454623) (lf 3244331) (lf 123708011454623) (lf 123708011454623)) (lf 12953526453) (lf 12396716473473078771788) (lf 61030076801067)) (node (node (lf 15503532199) (lf 3277149) (lf 15503532199) (lf 15503532199)) (lf 106115557187741) (lf 122610379350227) (lf 62129856897071)))) (node (node (node (node (lf 630813) (lf 1080995317645164718) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 3359079) (lf 128105521160359) (lf 128105521160359)) (lf 1564735) (lf 53332555816989)) (node (node (lf 10671562903) (lf 1153058410315186392) (lf 10671562903) (lf 10671562903)) (node (lf 7449600047) (lf 116559507521576) (lf 7449600047) (lf 7449600047)) (lf 8338874188302428700867) (lf 123710025179297)) (node (node (lf 10805813397) (lf 3244301) (lf 10805813397) (lf 10805813397)) (node (lf 11363464596172608782356) (lf 131956025983066) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241787981) (lf 61029808365607)) (node (node (lf 11476967587) (lf 3391803) (lf 11476967587) (lf 11476967587)) (lf 9150449853405299277976) (lf 14698569875) (lf 62129722712141))) (node (node (node (lf 1543675923) (lf 132507192074417) (lf 1543675923) (lf 1543675923)) (node (lf 58827831861283) (lf 3342703) (lf 58827831861283) (lf 58827831861283)) (lf 1581121) (lf 123709890978005)) (node (node (lf 119309428007063) (lf 140754468831452) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737416605737) (lf 125356405981236) (lf 35737416605737) (lf 35737416605737)) (lf 125908377247941) (lf 9445746397715736690848)) (node (node (lf 6375858207) (lf 3227927) (lf 6375858207) (lf 6375858207)) (node (lf 12819308711) (lf 136354877866086) (lf 12819308711) (lf 12819308711)) (lf 1695823) (lf 9076870068535266394310)) (node (node (lf 10773132750418941878306) (lf 3178821) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 105015911211163) (lf 121510599237829) (lf 110016824868412175078228012))) (node (node (node (lf 7748434236364146507923) (lf 9445818464106941382832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053944579064422562) (lf 3424633) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115557171377) (lf 9298167940976811344076)) (node (node (lf 10404224882845128286226) (lf 141304224686305) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607917) (lf 138550948364346) (lf 132504104607917) (lf 132504104607917)) (lf 5436383241) (lf 15369789603)) (node (node (lf 35736342732825) (lf 3178789) (lf 35736342732825) (lf 35736342732825)) (lf 35737953542185) (lf 16040714443) (lf 1117024664621465828)) (node (node (lf 1026919682631073957) (lf 3342673) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 68723570860061) (lf 136354476007576) (lf 139104127590573))) (node (node (node (lf 99516339626131) (lf 2039929) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686309) (lf 98966247473176) (lf 11879686309) (lf 11879686309)) (lf 4765294659) (lf 123160269275294)) (node (node (lf 981886983952621714) (lf 3227907) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12148170915) (lf 128657088397396) (lf 12148170915) (lf 12148170915)) (lf 120410282221763) (lf 1603340847750348836)) (node (node (lf 123708011454617) (lf 3211569) (lf 123708011454617) (lf 123708011454617)) (lf 12953526441) (lf 132506252353741) (lf 13355929156955920744490)) (node (node (lf 15503581351) (lf 3277151) (lf 15503581351) (lf 15503581351)) (lf 139100906021045) (lf 121510733439131) (lf 61030076833839))))) (node (node (node (node (node (lf 548899) (lf 110620845065368920025317422) (lf 548899) (lf 548899)) (node (lf 31338833158153) (lf 3440993) (lf 31338833158153) (lf 31338833158153)) (lf 139101174472885) (lf 120410684874907)) (node (node (lf 117110136316053) (lf 25233924152) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906349229) (lf 119856968712216) (lf 15906349229) (lf 15906349229)) (lf 5570617411) (lf 53332689952801)) (node (node (lf 6241361947) (lf 3449251) (lf 6241361947) (lf 6241361947)) (node (lf 12550824099) (lf 1835104) (lf 12550824099) (lf 12550824099)) (lf 129207314800843) (lf 125909316706469)) (node (node (lf 1008911880453062808) (lf 3391797) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 16711622809) (lf 1728595) (lf 130307900137643))) (node (node (node (lf 1679533) (lf 1657386792662171728) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 3391851) (lf 128105521225897) (lf 128105521225897)) (lf 4228341807) (lf 68725718605853)) (node (node (lf 10330320810210796666888) (lf 2072701) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11745452199) (lf 126455112319016) (lf 11745452199) (lf 11745452199)) (lf 46734412128323) (lf 141302345474265)) (node (node (lf 14832607389) (lf 3211535) (lf 14832607389) (lf 14832607389)) (node (lf 99517816152213) (lf 128657893703776) (lf 99517816152213) (lf 99517816152213)) (lf 14027432139) (lf 1612349146650951718)) (node (node (lf 12013887651) (lf 3211583) (lf 12013887651) (lf 12013887651)) (lf 34638576115739) (lf 46734814781461) (lf 68726792478797))) (node (node (node (lf 3422773267) (lf 132507057856689) (lf 3422773267) (lf 3422773267)) (node (lf 102815948431523) (lf 3482023) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779568176) (lf 139103053766869)) (node (node (lf 119309428072601) (lf 1153060608667254972) (lf 119309428072601) (lf 119309428072601)) (node (lf 11216124826914795126824) (lf 138550545711156) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 125358554316997) (lf 6778806339)) (node (node (lf 10671579287) (lf 3522841) (lf 10671579287) (lf 10671579287)) (node (lf 16577405079) (lf 136355548954736) (lf 16577405079) (lf 16577405079)) (lf 7449731147) (lf 9076870067985174806694)) (node (node (lf 99517413499043) (lf 3424585) (lf 99517413499043) (lf 99517413499043)) (lf 846779546229620890) (lf 990910679573217428) (lf 139104127639781))) (node (node (node (lf 46732801122323) (lf 203416228479026) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234859) (lf 3187075) (lf 7315234859) (lf 7315234859)) (lf 141300197728417) (lf 1826911)) (node (node (lf 102814874558611) (lf 141303956119745) (lf 102814874558611) (lf 102814874558611)) (node (lf 1080969475564880040) (lf 125357211287616) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 180325276221448) (lf 15772442787)) (node (node (lf 10625756950164884652056) (lf 3309863) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 66524279119897) (lf 1712209) (lf 1117024664621449384)) (node (node (lf 1324083581899038754) (lf 3473749) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 68723839311901) (lf 52232909905995) (lf 9298226494919463764140)))) (node (node (node (node (lf 1597603) (lf 132507192058063) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145800) (lf 3539297) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 139100905971869) (lf 999920078253801626)) (node (node (lf 954862087519248530) (lf 136905775456473) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228259887) (lf 128653061865496) (lf 4228259887) (lf 4228259887)) (lf 14161584323) (lf 1585320401457250336)) (node (node (lf 4093878293) (lf 3383707) (lf 4093878293) (lf 4093878293)) (node (lf 33538661834789) (lf 1966192) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173398212802) (lf 130307497435301)) (node (node (lf 3422855203) (lf 3522869) (lf 3422855203) (lf 3422855203)) (lf 101716973658265) (lf 6107586627) (lf 1071986469458690218))) (node (node (node (lf 647215) (lf 1657386792527724592) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 3195245) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691405487) (lf 68725987057741)) (node (node (lf 10330428900450345582600) (lf 208915598639164) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16040452263) (lf 138549740404776) (lf 16040452263) (lf 16040452263)) (lf 6778626117) (lf 141302345441489)) (node (node (lf 2214846487) (lf 3326223) (lf 2214846487) (lf 2214846487)) (node (lf 103915996881045) (lf 126459138850916) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 131407277777063)) (node (node (lf 29139809902627) (lf 3375425) (lf 29139809902627) (lf 29139809902627)) (lf 11584825526706189451290) (lf 1531270608053633044) (lf 62129722662957))) (node (node (node (lf 10403094675) (lf 141303419314385) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 3391859) (lf 129204361715875) (lf 129204361715875)) (lf 106115691421881) (lf 123709890928845)) (node (node (lf 7969822186296669536392) (lf 770110) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751783085) (lf 119859250413626) (lf 106114751783085) (lf 106114751783085)) (lf 1468229558850871362) (lf 6913024035)) (node (node (lf 14966579351) (lf 3277083) (lf 14966579351) (lf 14966579351)) (lf 855785096216887446) (lf 100949364644900102929465414) (lf 136905372803303)) (node (node (lf 125905692598437) (lf 3195211) (lf 125905692598437) (lf 125905692598437)) (lf 35738222026797) (lf 136904298930389) (lf 139104127639725))) (node (node (node (lf 46732801187861) (lf 1859795) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009381) (lf 3416479) (lf 4094009381) (lf 4094009381)) (lf 7121298999747529801888) (lf 6376087631)) (node (node (lf 120407194820755) (lf 1157563659344150720) (lf 120407194820755) (lf 120407194820755)) (node (lf 3557187619) (lf 136352327729216) (lf 3557187619) (lf 3557187619)) (lf 58829979623499) (lf 59930162520101)) (node (node (lf 123705863954589) (lf 3506473) (lf 123705863954589) (lf 123705863954589)) (lf 66524279021593) (lf 7583965261) (lf 59930565173323)) (node (node (lf 127004935774371) (lf 3391835) (lf 127004935774371) (lf 127004935774371)) (lf 95509714830349899919622172) (lf 12765570287955624935450) (lf 7584211051)))) (node (node (node (node (lf 1245321) (lf 1080995317913796814) (lf 1245321) (lf 1245321)) (node (lf 128104447402149) (lf 3391845) (lf 128104447402149) (lf 128104447402149)) (lf 9298023808194401632412) (lf 53332555817045)) (node (node (lf 152834129715218) (lf 141303956185273) (lf 152834129715218) (lf 152834129715218)) (node (lf 7449468971) (lf 98967321215016) (lf 7449468971) (lf 7449468971)) (lf 15235342531) (lf 141302345490653)) (node (node (lf 10537361557) (lf 3293449) (lf 10537361557) (lf 10537361557)) (node (lf 31339638464533) (lf 125358956118106) (lf 31339638464533) (lf 31339638464533)) (lf 6241755211) (lf 1062975421309026468)) (node (node (lf 6644129827) (lf 3277113) (lf 6644129827) (lf 6644129827)) (lf 136902151184553) (lf 14295916739) (lf 1941613))) (node (node (node (lf 1695919) (lf 132507192107185) (lf 1695919) (lf 1695919)) (node (lf 32438613270563) (lf 3162479) (lf 32438613270563) (lf 32438613270563)) (lf 12819325103) (lf 105180088500219139439820828)) (node (node (lf 101715631349911) (lf 141304224653501) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737416622121) (lf 1474612) (lf 35737416622121) (lf 35737416622121)) (lf 117111747289283) (lf 8302034753247350751392)) (node (node (lf 6375596059) (lf 3227925) (lf 6375596059) (lf 6375596059)) (node (lf 846776247694688404) (lf 138553766936676) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906480325) (lf 131407143526567)) (node (node (lf 55528357437477) (lf 3506497) (lf 55528357437477) (lf 55528357437477)) (lf 103916399648939) (lf 119311307530389) (lf 68726792429613))) (node (node (node (lf 14161207443) (lf 9445818464107210014896) (lf 14161207443) (lf 14161207443)) (node (lf 1053937981860438178) (lf 3252619) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691323553) (lf 139103322218653)) (node (node (lf 50031738724379) (lf 141304224751857) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607919) (lf 128655343566906) (lf 132504104607919) (lf 132504104607919)) (lf 15436726471) (lf 15504023779)) (node (node (lf 35736342749209) (lf 3293473) (lf 35736342749209) (lf 35736342749209)) (lf 1107989974287171734) (lf 16040730831) (lf 132506789388457)) (node (node (lf 1026915284316102818) (lf 3359055) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 33539064504349) (lf 136354476007636) (lf 139104396091597))) (node (node (node (lf 86321931657363) (lf 16712130791) (lf 86321931657363) (lf 86321931657363)) (node (lf 11611234469) (lf 3539325) (lf 11611234469) (lf 11611234469)) (lf 9445602264933327044768) (lf 123710025195679)) (node (node (lf 981871590655615122) (lf 3187075) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11289668610479358230546) (lf 123159530176596) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 113813212455107) (lf 1603340847750594596)) (node (node (lf 106113677893785) (lf 3260715) (lf 106113677893785) (lf 106113677893785)) (lf 12416622761) (lf 123709085573325) (lf 13355938164705535475786)) (node (node (lf 11745419427) (lf 3342685) (lf 11745419427) (lf 11745419427)) (lf 139101174472891) (lf 122610379350219) (lf 7584211023)))) (node (node (node (node (lf 630829) (lf 1076488969238724782) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 3408231) (lf 101716705222821) (lf 101716705222821)) (lf 35738356244511) (lf 51133398294605)) (node (node (lf 10671546515) (lf 1153058410315186360) (lf 10671546515) (lf 10671546515)) (node (lf 11879702699) (lf 1376296) (lf 11879702699) (lf 11879702699)) (lf 1613893) (lf 141302345490641)) (node (node (lf 12684894365) (lf 3260685) (lf 12684894365) (lf 12684894365)) (node (lf 11363446580124630417428) (lf 136354072559706) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315529805) (lf 61029808136231)) (node (node (lf 15235063971) (lf 3440955) (lf 15235063971) (lf 15235063971)) (lf 1531963) (lf 981901281160872082) (lf 62129722712109))) (node (node (node (lf 1812111379) (lf 141303419363505) (lf 1812111379) (lf 1812111379)) (node (lf 10994520702001000833058) (lf 3375473) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356260897) (lf 123709890977997)) (node (node (lf 101715631349909) (lf 140754468831420) (lf 101715631349909) (lf 101715631349909)) (node (lf 62125695672361) (lf 126455917625396) (lf 62125695672361) (lf 62125695672361)) (lf 116561924366530) (lf 9445746396616225063072)) (node (node (lf 10805829787) (lf 3277079) (lf 10805829787) (lf 10805829787)) (node (lf 12819308695) (lf 138553901154406) (lf 12819308695) (lf 12819308695)) (lf 5436465223) (lf 9076870068535266394278)) (node (node (lf 10773348923201055662114) (lf 3227973) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 102816351084699) (lf 121510599237781) (lf 132507057873125))) (node (node (node (lf 1220629) (lf 9445818463007429755056) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 3449251) (lf 1417261) (lf 1417261)) (lf 106115557171361) (lf 8265136760400524181660)) (node (node (lf 10404368998033204142098) (lf 141304224686273) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132504104607913) (lf 116561118134336) (lf 132504104607913) (lf 132504104607913)) (lf 180325276237892) (lf 15772475619)) (node (node (lf 53328528777241) (lf 3227941) (lf 53328528777241) (lf 53328528777241)) (lf 35737953542169) (lf 14966972615) (lf 9150666052579048063144)) (node (node (lf 1368103) (lf 3277139) (lf 1368103) (lf 1368103)) (lf 35738221977645) (lf 1794139) (lf 9298240007368016167116))) (node (node (node (lf 117108525670547) (lf 3080313) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685025453) (lf 102264782405656) (lf 12685025453) (lf 12685025453)) (lf 5033730115) (lf 122610177917086)) (node (node (lf 1286173) (lf 3260675) (lf 1286173) (lf 1286173)) (node (lf 12148170899) (lf 131955623329876) (lf 12148170899) (lf 12148170899)) (lf 129206375243971) (lf 130307766132963)) (node (node (lf 864779649745649816) (lf 3244337) (lf 864779649745649816) (lf 864779649745649816)) (lf 12953526425) (lf 123159329751244) (lf 13355938164155175485482)) (node (node (lf 1035923583082487970) (lf 3318163) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 139100906021037) (lf 121510733373595) (lf 7449960527))))) (node (node (node (node (node (lf 141841429446674) (lf 132507192090855) (lf 141841429446674) (lf 141841429446674)) (node (lf 10920724719606218145828) (lf 3473761) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 139101174472877) (lf 999920078253867210)) (node (node (lf 117110136348821) (lf 141303956300009) (lf 117110136348821) (lf 117110136348821)) (node (lf 8707709976289488486564) (lf 123155503644696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6644392003) (lf 1585320401457348688)) (node (node (lf 2214830101) (lf 3482023) (lf 2214830101) (lf 2214830101)) (node (lf 12550824083) (lf 1867876) (lf 12550824083) (lf 12550824083)) (lf 129207314768067) (lf 130307766132933)) (node (node (lf 1335331) (lf 3424565) (lf 1335331) (lf 1335331)) (lf 106115288703145) (lf 6107603027) (lf 131407411962027))) (node (node (node (lf 13691617436) (lf 1657386792662171696) (lf 13691617436) (lf 13691617436)) (node (lf 6789194545579406164104) (lf 3441003) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4228341791) (lf 53332555767885)) (node (node (lf 10330428900450345598996) (lf 68726792364093) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819226795) (lf 128654135607336) (lf 12819226795) (lf 12819226795)) (lf 55530505150531) (lf 123709890961569)) (node (node (lf 8117414157133615939732) (lf 3244303) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916265447589) (lf 131956428636256) (lf 103916265447589) (lf 103916265447589)) (lf 13758980293) (lf 128108608643239)) (node (node (lf 15235113123) (lf 3277119) (lf 15235113123) (lf 15235113123)) (lf 11584834534455804051498) (lf 51132995510293) (lf 68726792478765))) (node (node (node (lf 5570256915) (lf 141303419347153) (lf 5570256915) (lf 5570256915)) (node (lf 129204227498147) (lf 3506545) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238779568160) (lf 121510733455517)) (node (node (lf 6789122479188201341064) (lf 7449862207) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11216124835161333678124) (lf 105565599039546) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1630279) (lf 6778806307)) (node (node (lf 12819095707) (lf 3162395) (lf 12819095707) (lf 12819095707)) (node (lf 12819259543) (lf 138554572243056) (lf 12819259543) (lf 12819259543)) (lf 6375989319) (lf 132506789404901)) (node (node (lf 125905692565667) (lf 3457353) (lf 125905692565667) (lf 125905692565667)) (lf 855786745484361882) (lf 972894631594852500) (lf 130307900350669))) (node (node (node (lf 29139004497941) (lf 2023651) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 3219847) (lf 3288703013) (lf 3288703013)) (lf 106115288670369) (lf 6510338139)) (node (node (lf 120407060603027) (lf 141303419248833) (lf 120407060603027) (lf 120407060603027)) (node (lf 1080969475564863656) (lf 126456722931776) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1663051) (lf 8634112179769926238370)) (node (node (lf 10625756967207516225564) (lf 3408169) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 35737953443865) (lf 6510223439) (lf 1925227)) (node (node (lf 1324114368627269666) (lf 3490133) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 68723570810925) (lf 52232909905947) (lf 9298240007367613317292)))) (node (node (node (node (lf 13020446866) (lf 132507192058031) (lf 13020446866) (lf 13020446866)) (node (lf 10920724719606218129416) (lf 3195235) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 7084401006900703232156) (lf 990912328639266970)) (node (node (lf 954862087519273109) (lf 136905775456441) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7449485359) (lf 131951596797976) (lf 7449485359) (lf 7449485359)) (lf 15235326147) (lf 1585320401323032608)) (node (node (lf 6241361941) (lf 3178761) (lf 6241361941) (lf 6241361941)) (node (lf 29140480991253) (lf 2031736) (lf 29140480991253) (lf 29140480991253)) (lf 1679437) (lf 1062977070778040516)) (node (node (lf 6644080675) (lf 3178809) (lf 6644080675) (lf 6644080675)) (lf 136901614280873) (lf 6107586579) (lf 1071986469458493610))) (node (node (node (lf 148439304618014) (lf 132507192107241) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034123400) (lf 3244397) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691405471) (lf 68725987057693)) (node (node (lf 88520954929301) (lf 1711436585126035516) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040583343) (lf 102266661453876) (lf 16040583343) (lf 16040583343)) (lf 6778691653) (lf 123709622460577)) (node (node (lf 4228128799) (lf 3490067) (lf 4228128799) (lf 4228128799)) (node (lf 846777897163571364) (lf 128658162139236) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832771277) (lf 135805324288167)) (node (node (lf 55528088969251) (lf 3408193) (lf 55528088969251) (lf 55528088969251)) (lf 11584834533905444192282) (lf 12544200348022960848916) (lf 68727060930637))) (node (node (node (lf 12013707411) (lf 141303419314353) (lf 12013707411) (lf 12013707411)) (node (lf 129205167055019) (lf 3424627) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421873) (lf 139103322218709)) (node (node (lf 7969822190145161576584) (lf 7382745150) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132503030849709) (lf 123157785346106) (lf 132503030849709) (lf 132503030849709)) (lf 127007486173379) (lf 7181459523)) (node (node (lf 14966841503) (lf 3178785) (lf 14966841503) (lf 14966841503)) (lf 1107989974287270054) (lf 14027448523) (lf 132506789404841)) (node (node (lf 125906229469349) (lf 3260747) (lf 125906229469349) (lf 125906229469349)) (lf 35738222026781) (lf 123709622493337) (lf 139104396091621))) (node (node (node (lf 10182836931263069331474) (lf 1859763) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7315234853) (lf 3441021) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595545776) (lf 6376087583)) (node (node (lf 120409073901723) (lf 1157563658807279808) (lf 120409073901723) (lf 120409073901723)) (node (lf 3557187603) (lf 138551351017536) (lf 3557187603) (lf 3557187603)) (lf 58829979607107) (lf 55531981545509)) (node (node (lf 106113677910169) (lf 3162411) (lf 106113677910169) (lf 106113677910169)) (lf 11511056563710483300376) (lf 62128917192781) (lf 59930565173291)) (node (node (lf 11745435815) (lf 3440987) (lf 11745435815) (lf 11745435815)) (lf 106115557187765) (lf 12765561280206010400794) (lf 7584211047)))) (node (node (node (node (lf 1376393) (lf 1080995317913796782) (lf 1376393) (lf 1376393)) (node (lf 101716705222823) (lf 3424613) (lf 101716705222823) (lf 101716705222823)) (lf 9298010295745849426076) (lf 53332555817037)) (node (node (lf 87421443301523) (lf 141303956054201) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243495) (lf 102265856147496) (lf 4228243495) (lf 4228243495)) (lf 14161633475) (lf 123710025179345)) (node (node (lf 12684861595) (lf 3178765) (lf 12684861595) (lf 12684861595)) (node (lf 33538661720085) (lf 126458467762266) (lf 33538661720085) (lf 33538661720085)) (lf 7315497035) (lf 1062977070777794724)) (node (node (lf 87650737709102135901454371) (lf 3309881) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 136902151184537) (lf 14295916691) (lf 62129722712165))) (node (node (node (lf 13825851550) (lf 141303419363561) (lf 13825851550) (lf 13825851550)) (node (lf 58827831877675) (lf 3285391) (lf 58827831877675) (lf 58827831877675)) (lf 12819325087) (lf 105181121531399715726917660)) (node (node (lf 119307817394327) (lf 141304224522429) (lf 119307817394327) (lf 119307817394327)) (node (lf 62125695688745) (lf 119858847760436) (lf 62125695688745) (lf 62125695688745)) (lf 125907840311491) (lf 9445746397716005191840)) (node (node (lf 4228112407) (lf 3277077) (lf 4228112407) (lf 4228112407)) (node (lf 846777897163456660) (lf 128658296356966) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 127008828350631)) (node (node (lf 55528894308389) (lf 3522881) (lf 55528894308389) (lf 55528894308389)) (lf 103916399648923) (lf 121510330785989) (lf 110016382146554406048989228))) (node (node (node (lf 12013756563) (lf 8892402629997261095088) (lf 12013756563) (lf 12013756563)) (node (lf 1053944579064430763) (lf 3375481) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744817) (lf 139103053717709)) (node (node (lf 50031738740763) (lf 141304224751841) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751766697) (lf 131953878499386) (lf 106114751766697) (lf 106114751766697)) (lf 5436399685) (lf 15772459235)) (node (node (lf 53328528793625) (lf 3359011) (lf 53328528793625) (lf 53328528793625)) (lf 1107989973884518550) (lf 13893198023) (lf 136904835899561)) (node (node (lf 1026919682362613922) (lf 3178833) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 68723570860085) (lf 123159866671256) (lf 139104396091565))) (node (node (node (lf 99516071190675) (lf 2040055) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992683) (lf 3383707) (lf 12684992683) (lf 12684992683)) (lf 9445602263833815416992) (lf 123160269373646)) (node (node (lf 981886983952629915) (lf 3195139) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1482931) (lf 125358553464916) (lf 1482931) (lf 1482931)) (lf 120410416455883) (lf 1603336999258325028)) (node (node (lf 123705863938201) (lf 3309867) (lf 123705863938201) (lf 123705863938201)) (lf 12416622745) (lf 132505178595533) (lf 13355938164705535475754)) (node (node (lf 127005338427555) (lf 3162463) (lf 127005338427555) (lf 127005338427555)) (lf 103916399665325) (lf 122610379350171) (lf 7584210991)))) (node (node (node (node (lf 147339658756124) (lf 1974385) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104984289445) (lf 3424615) (lf 128104984289445) (lf 128104984289445)) (lf 4362592315) (lf 68725718605909)) (node (node (lf 86871620378770) (lf 1153058410315055288) (lf 86871620378770) (lf 86871620378770)) (node (lf 11879702695) (lf 119858042454056) (lf 11879702695) (lf 11879702695)) (lf 5167947843) (lf 123710025113761)) (node (node (lf 14832378013) (lf 3293453) (lf 14832378013) (lf 14832378013)) (node (lf 11363464594523139899412) (lf 138553095848026) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755205) (lf 1612349146651181126)) (node (node (lf 11476983971) (lf 3506491) (lf 11476983971) (lf 11476983971)) (lf 34638710399027) (lf 1744981) (lf 68726792478821))) (node (node (node (lf 3422724115) (lf 132507191877809) (lf 3422724115) (lf 3422724115)) (node (lf 10994736874783114616866) (lf 3408241) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356228129) (lf 139103322218715)) (node (node (lf 119307817394325) (lf 140754468700348) (lf 119307817394325) (lf 119307817394325)) (node (lf 62126769446957) (lf 128654940913716) (lf 62126769446957) (lf 62126769446957)) (lf 125358017388738) (lf 1859683)) (node (node (lf 10805829783) (lf 3408153) (lf 10805829783) (lf 10805829783)) (node (lf 16577454265) (lf 131957099724906) (lf 16577454265) (lf 16577454265)) (lf 6376005711) (lf 8781695141208057757862)) (node (node (lf 95119098552483) (lf 3227975) (lf 95119098552483) (lf 95119098552483)) (lf 855787295844221098) (lf 119311307415701) (lf 139104396091627))) (node (node (node (lf 29138736029715) (lf 811091) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 3473785) (lf 3288703019) (lf 3288703019)) (lf 141300197728441) (lf 9298167940976811344028)) (node (node (lf 87421711769747) (lf 141304224555201) (lf 87421711769747) (lf 87421711769747)) (node (lf 864788446912544936) (lf 1572928) (lf 864788446912544936) (lf 864788446912544936)) (lf 1477224662940811272) (lf 15504007363)) (node (node (lf 53330676293661) (lf 3309861) (lf 53330676293661) (lf 53330676293661)) (lf 66524816023605) (lf 16040714439) (lf 1080992019110461608)) (node (node (lf 56627600613411) (lf 3375445) (lf 56627600613411) (lf 56627600613411)) (lf 35738221977629) (lf 52233044189259) (lf 9298240007368016167084))) (node (node (node (lf 117110136283283) (lf 25233924152) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906250925) (lf 105563317338136) (lf 15906250925) (lf 15906250925)) (lf 5570601027) (lf 1843297)) (node (node (lf 2214830107) (lf 3293443) (lf 2214830107) (lf 2214830107)) (node (lf 1532083) (lf 136353669906516) (lf 1532083) (lf 1532083)) (lf 129207314784459) (lf 128108474425541)) (node (node (lf 1008894837821505688) (lf 3309873) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 16711688377) (lf 131955422773452) (lf 131407546245323)) (node (node (lf 1384489) (lf 3342687) (lf 1384489) (lf 1384489)) (lf 139100906021021) (lf 122610245066955) (lf 7449960495))))))
set_option maxRecDepth 524288 in
private def p2438119 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x35563ca88c29aa716242c58b6c9aa301746644d4f85ee0cba6a6c6c30f4212c43794d4b8e9a235444e4d4980ba0cca6a3c79f1155351646487e90e75350e3618d418f2e1bca69fc15b00ce029a47bca6711ed2e1e2b887ed104923e647c84a9170d34f60af8b7996f200ba69dc77d0eee145c2784d3980ce0c6a69bc7f90e4134d60ee87209a670d7c17583cb0631245e48b801e9a63199435c4d2f836e2f32696c41b119534ae1f0835f1a53346c4564b5996b2296a693c06b0b55349625786f29a470d944404d21852a08f247ac41b077d23ce47a88f29a3f2d644f14d1d94c224242d54d1b98c229ba68cc8a919a333445354d1787c222b268ac06b0635344e2578d118de6343e5ac8a16981b12bc3798c0d0b5134360178805125627f451c4d0b98061bd2467c41f119d272e53289ca8827122c29384c28823104c0108410868306641a083329a13164c3054c3191ba341c60b87d51861341e45f88bd1a0b19646464c8f8af6323a681c37b1a0307cc1174c178812305a67fc5310a5a1c3a67ec80f03ee1cf267dc37b069d33d667a8cf98ca61f6445d4cf5987a33d267bc1790caa1ada67ac8bb117a195460b4cf397421422678c537004e19543f24cef8a6612f2676c533098533ae407885a99cb33843ec87db19c933a636a871299cf33843eb87d519cb2e0c0138ce3881222fa670c8bb117a101c5c14cdf86c200440564b838c962e0a65dc4050661261665d898499bb199466dc7e91191319608f853718c9336616e846e99af0d7c4404cd5973221f2669c2d310b533464818ccf94b221f2666cc5f10f9271e52289c69997072c664c2f70665331e6038a58998b0a040134cc38722227a660c391113932fe36e873a997b07741a94cbb94da259a65cc877113932de160820e996b2f4450949a7805e10a44948a37134d32ce0e787550e2132c62ba8538995f1b5c4394cad839e1d5436b87bd0e2131b629f8c6c983f0e1c60f49f794ca27da655c2f907de0cba496c38705ba11b2480c02f120224b2654c877113d329e1eb83a8994b15c43464ca390de1e324f0c9e114da280a650c8630b59327e2b884e4993b0de44504c9b81e20f1a64cc7d1004d325e20288be992b2004464496994ba25a2649c2ab0871324664588ac991f1f4442e4c8d8faa3192645cb57130d32265ab89e2990f1fbc360871e990b1b043914c838d821fbc3904c4b8856312a640c1f30e7931fe40188ca98fb157c42d4c7b8fde232263ccc69127d31de1558036920b24145024c758e9a226a639c379113d31c663489ae98df19a43468c6d8a822322635c38b113d31a6536898498cf29b450a4c658fae009a631ca611287282c4a14c6190fe317e4828a5a928f29944a34c5d94b629744d84c5b919a152c4654c59805e0374492894994ce252262bc2ff07ea0f0262ac41b1199314e3fa88c898a310141b98470989f0b7423a4c4d87f60f02625c2ff06a131263fb88ca988f12ec0134c4590ee0bdc1bc835098870f44456496b920e25aa620c865130629dc5254c3f896a170a61ec7db004d30ee3a88c39872a227261bc801186b19a44644c338cca2322618c657117530be4568c2d94b230ae5368a6a9853239444d4c2787162272612c6671199308e17b837306a12f765ee820a984319944664c1f85ba11da60dc593183530762838610983718ec305498d9216263260cca591101305e2038026982b220c52c8a6d130a0c724f3c5ad121324244f34c1391b2227a608c6f7181f16b4606ca19148a2792605c31d1813279c505898a980f29b44f04c05871e2282601cb891311300636487f90e3d2ffe3f788ca97fb1c7c5fdcbd114ad2fe652d8a5d14812fde30c88ac97eb132c38f4bf38d821bda5f8c9c7148a297a5f7c5cd1135258e52a896297db0dfc44e4999874e2436486899897bb2f744b54beb8e92226a4e4c90913912fa63e288bc97cf1fa44694be58fd2232a5f1c38b17c3238c44e49bf94aa26fa5efc6c910c92f764838a5f11052f6e4418b97972e26125ecc2f710ee0de41a94bd791c2226a5eac94d12eb28dc4ba4bd385d60f5c18c4bd194ee286a5e7c533004d2f3625786f697971b0437a4bc9897616fc5e3c335178b100c5e1c401004d2f062c38864974314a45d04bbf851208f25dec7130e2214d43e9802697771c4c388853509792ee62af8ba8976f09443c94bb58d861e5c3bb4bb383da1d443a04bb1900e1e4a5d7c87510e52eb6361879f0ee92eae5348a2394ee288a5d4c2af006d2e9e361877c974b14ac13c80269747092c1e34ba18a5622ea5cfc871076e182a5cec49d09352e6e36d8872973328545cbca6d14b12e56543806b157128865228a2096bb2d740034b9380ba16aa5c8c319171f06ac38a4b8d824a0f025c5c0f10c152e264838a18970f23dc0034b858e2a1c3c3ab81d2970719240134b8187fe2daa5bfc78d0f260a145bec52b004d2dee15581a896f324945bbc01f16eb23e448c4b738fd61c82479c8f3000d2dc637185070f212dbe0368b6d800e007c4798a65122d2dae3e687cb004d2da617c83ef07812d9e437886b16a12d963d48b6387c222aa5b0c55d0cf52d7e280849a96bb00bc47b8a6712492d6e492802e96b322a45abc90514dd2d565258a7714ad2d4e247848b0f152d460f98740969f07041994b4d810a171a5a5c115004d) (ReplayFast.packedGroup 6 0x1e47f800691fb23f400348fb91f6001a5dbc6e5176d2f063618bc09bbb1b7c6ee4cb58d8232d2395c6df0e553bde4408b289b7f015c6df4d718b3635c277ac3651b4537962cd8de499cf23746734ecd8dae3b3269fc35d1a7d0d06180834098731d5c61c4e6d860239b2776c8791dd939be43c8e6e9c9b0df47264c4d85f2313270bc8791c2d33f63708cfc99ef237c67b4bb18dba2ec25d9c6e117653a3646c8e8c9de70e2c6554e7f870e39fa5dfc25f177d38d62938e349de31d5c4504eef84e60b8a776c2ff1cdd3bae0b0835d088d3ba609286631dcf009420c4ee595f63b8e3f688ca9dc314143034bdf8d721acc0bd85d8949b29b45268bde9dbf1efc45e4c6598ca11da76ec5610aa6216a76dc8550aaa217276cc5050dba20443c54a29948a28a2765cecb11013b5e0e682309dab272c2784ed38f0a183a768c319130f29744c34ecf839a1c42759ca59144b29b45124c3b822611c2492c8751875246675b87fd005e249453389191d661e9c3d2801e9d9b1f1c3c585270e1d3b2e5358a589d9305241e04ec780be029a632c8bd18ca22fa762c7c10f86009a761c795104d3b065b588bc9d7f09241df4ebd821e22b2491c923005d3aee13c82549d7314cc38a44b389c6139423d84b29d6f18bc75ac3e911593ace45588a907d20f9c316801e9d6319ac4664eaf80ce0fa418d4ead821e0c6a755c19b077d247e00f89fd123d3aa642f86f29d4f33345204ea590e20f02751c7950e293a863cc88aa9d3f18645794e9d8d5e217274dc8550a62216a74cc14308e93a5e31688a89d2b1b0457b48f791ee001a749c2c316eb007c5ba897a9947328c1df49bd94aa26f2748c24f077d3a3e1e483be9d1b0fd445e4e8b8f2e2bea744c1a1033e0efa743c619115129ae5368a6b11553a1613a83be9d07199c6f54e8184a20efa73fc1cf1955383e1838e0e9cfb04f4089817e9cf71d6444e4e798eae227251ec3c91155286e51e8a1a9cef31ec57e4e75904e22ac739cc2b147d39c61e383bf022e2dfa64cc7c50f191f7e3e98c988fbb1f7401287de9b7f01646df4e6f83e60d3a736c1f906ad39ae01180210fc139a62c98645117e3424733c607050a399608b83559742009a1a6c35510d60d32640c8791901387e5378a050c5e387c4564d7b8dc221e46bd4d9185fe21cc1df83c5086e3642731c4d10aa2157c42b4e61886e2ee272fc2a904a9397632c8657004d396e3298655004d39663338a5a9caf117c228834e9cab008c012840e9ca7053c21c4e518ae21fac3cc88249c9f0ccc197812101153936219809b06a1392e56a83d115d130363608c0c9c931d646c04e47949a2192722c1c30e21390e2c38d8c9c831d4c38b4e3f84fa103a5e0c4af17821bcc5c48a509c7b14bc42c4e3b8c16183424b850a9c731b043618b369c6f045c307492394ca248a71ac48b0a1532d638f8cb50de538ce0908c8c946b299451a4e3185d60c62717c79f115138b63ca88a89c570b044164d9b9136366c44e4e298f523892713cc890b51278e52e89e29c4b12bc68fcd1f0b51380e4128e03147d285e52e8a16928329744a04e2391c631aa710c8630b5536e63608db8990f1ea46438dd71151271652e89c49c3f04243444e1d80fe0cc26b8c00b00a635c270dc789078d386618180f29c2f1b5470ac2f710e5384e1c9846c9c0729b47014e119a5a11b2707c053078138360b0868e98eb21d463a4e0b8f523462704c1ed0e7930be1e48c2e9c0f106c1a74e0585f232ba701ca6b115138063338dae9bff20ac521ca45148537f63338d749bf715c426e4df990fa331c2d44df789b6083a6fac667119137ce36a81cf0e961c4a6f8c7971ae51676004800d0b3937be3a5870e924f249c0174bfd97fa21f26f6c7470e1d37a66f48da89bd71fe44644de9920a2212504ca0b1411379e3cc88a89bcb002c0788d709bc72eac3bb4de1985a22c26efc8710a0e2dc41de86109bbb12e4395c70f0e56126a6edc3d71159376643f87a916b1375e5e88a68947b29dc51e4dd590361e2a6e9c08501a137465ac887e9b9f0f5c6944dcd8d1222b46e5cc2b140537263f586c90e3d371e17f83be9b13131c6c44dc180ba37026e2c07f0669370e0e787629b8312742e34dbf9b3221ca6dec1b7179536ee66d88589b7306dc37b4db78f0e0f1a6dacc55078136ce17f83c09b631e543794daf9b52241443e4dad82c21a226d5c06b063936a62b886869b4f1fbc4694a1f94ba287a6d2c1b70632300c5e64da380d6368668e88829b3f107c4664d9d85ee0f026cdc3850bad3666004800b0dcd296e1b5816111021a24482c90514b5365e1e488ac9b2b06dc1904d9386da220a639c87718e5364602c80f49b1f0b044134d8d895e16a26c5c3c9063136263f4871e9b0f0e0c6804a1987060d4a483c90714322f326c2ccd51799360e1e488c29b030e3c44e4d7f99aa1bd25aac86516aa220a6bec1f90e8935ee0fc87409af318fc45f4d77883e232a6bac7ed119128560b08ca49207220452c8903142a1bd26b9c6c30de935c628586109adf107c6124d6d97b60c824dbcd25095e303a485c90b136d35ae5ab8d469ad31fb46964c9f895e327a5abcb57142d359e1bc8d4e9acb15c44124d638ae220b26b0c4ad0de5357e33286069abb1e7c4574d5b8c5222a26acc2f70669355e309849d0b91)) (q (ReplayFast.packedGroup 6 0x58c347419794420bac36489b90b1e16347f287210ff6249c47d823b035a065a7f2c1e103be2d727f1cdeb16453f8630b8fdf8ad61a1a7eec49d1fb71c4c3878fd98506074a7ebccff0af93f565558fb716893f4e16084449fa30f4c7e7c1b3063128b61608a2c9edb1f147b68fcd9cba22ea7d1c58f0b1a035c5ae4f918ae22cfa7b6c7db0dae22f414082770e2a1e343c884b90ab633ca7a4cf491f462c447c88f4715e22c3c54e8b03156a2c142c3861506c6220452c8a61180e268450485ab0bd6233403580d71ed93f2e50486869f932bec6ba8afc9f233d1c7e38fbf161623347c88f4a9f8f1d4c3a48fc5961a3f0e63d8b089f83233420f8bed15c53efe36b87c5117622f438785331f7b049432e4fbb968e31ec59e4fb98ea61c427dbc2c106b611127dac39711453ece43b889a97db21dc5f64fb181ba01c449a894a9f5f1d2443a8bec9f5b06646bd873d1f57157c2684fa98daa1d2443a873a9f473d245888f47119a232420f87e915be3df45858d750ff22c347d18b089f4f26e46674fa58daa1c3a7d1c7cf0e8e1b5443c870f10a61cec25d8fa18aa215f27a4cf49160d3e4e15b882a9e930e747a48f9316223d1c5878a9d156a0d8c7cb81b71b3e0bac52c8adf18ce31a47be8319119a232458583d507a6109c21286c30ffa3e7e37a8b5b0f422dda7cec4271f3710945bc4f9990de0d427cbc36311013e567be8b409f273d1c5888d9f15be3df45858f91919235d43fc8f8f961a21dc1bf8b091f1b1d3444e4f8790ee3e1a7c5c877113e0dfc1c28a7e9f1321dc2e88f87870a227a7c2c0d916d93e0e6ba8aa89ea717447a94f81926a246a7bfc2b302a611d27becf6f0cb2195c7bdcb6b182e22f27a4cf491ef3106c7b94f7789ae16a27bac2eb13713dce7a388cc9ea70e5c44f4f499ea63d245654f5b9eb6036a7b8c38511393d2655a8f4915e13dbe45d88bf08122daa7a4cf49160d3db6212841f1eb93d265818f4915393dae18081fc9e933d1c7a44f6982c623fc4a949cf82c613cc4e789529e9306dc2c38b11160a367c30a8adf1ed2280c4668427084a0dfc7ae83611e913da66038d8c9ecf0bac6038c6913720c7471886c50d8e01b403283d311e6245c7b2c6271ec712c42d44f6193721b045844f53961e2b2c7a38f4d08763d4c1ac837d110229645308a09119a109c2128ab505d62a746348f6115e13d5e3628f569ec33d84035831d036e2c1a7b0ca871eba2a127a9cf53161d3d7e4a781629ebb161c30a86870d1231b448e895302c603fc08385eb0b56278c4f74f49919a3d745028a03130e26847a48e309ebb2334212842705d61a1c3448c6d02a62d6c23889cd0792305c718850f1306260449785e90d8a1b0c2794f539ea62b2a7adc94916b53d4e7a98f59953a0d8c55a4f539e9a2ad47a98a9c9eaf1b1c5ae4f5596b624cc0374f53960e220452c8c6905d62334212842714c228240db831907920f541e9847102a62bc45828f518d1231bc3138b789e9f3d3c1b4835f15293d3e54c836315613d364668f4b883e2b7a7a4c3a30bd5292e1e58a4a9e8f2c147a2c66716053d0e121878e9e832ca430c8b1c9e7f09447384f3d96522d1454886890d0e05740ab8f3b8ade15a45bc4f3996162c3458487eb0eed3cde043840306613cd60a480f49e670db4008820e9e63050c0bf4f2f8fbe009c796c4bb0e293cae15482ad03513ca60fb87449e4f0944762878c9e4b3b143c54f23806a1564790c793146e094a78fc55d0ab2126a69bc6c91a6d3c76592861916313c6e3f587749e3305240794f179c723c563cf86f29e271b0c3794efd9dfa2cfc3cf8b309e23158440d8f0f806219ea786c6e50cf30bec43946778cf200cc33b4f0b906e21043c54f098b2a1b8c4394f07829a027a782c6df0e753c0e17d8873033a0cba780c331066e0bec0ea4eff802e034277ec7990f522cba77dc0830b8a049c2cb80fa99eb2aac56c8ac314ee2cca507ca0f19ea22a277cce6d0cc2170a777c4b9001d39b62e381230b85391e17e859710e533d645583d71572186455b4c5784e61e32528c00905fa29425d9c7650e7929de1eb87a914aa29b664588aa94cf008c0794a658f1628dc3f34a5d8e2a28460cd8a1094ab06dc5e94a53870a2a22528c07f149f0ccc198828103a9283e50788a894970bac1ad81b706312916283849a946f1e2c13c8792945b05841b3844a942309d40e94a0f959e18645664a0b836a2f2a4fec8df19e927b643c8e6c93d710ac62b49dd90ea2eca4d5c29d1ddd007e4d5801e805f27f4017400793fa001a4e8c9fd13a125564fe8954922b27f448a491d946e247247fca3711fd23f651b88fc939f28dc4e748fb94aa23ea4c9ca551325257652a895c9277295449d493594aa24d2489ca5512251b4e53386d285eb299c17a49d594ce28b24e6ca67139925c653389709267299c499496f94ca25ba4abca5d12ad26e65368e46934329b44f6499b94da266a497ca77125d153653b854c924329dc490498194ee27aa4acc9b9134125164dc89448093282c0244197948a065a432ca5310c9255e5278864925f292c432492b94a22192369ca0f0da524a650886d28b2327742c8454d93aa153217ac98105e9065e4ac81969243255c0cb4049925e0122017c92b005d2476494802e803f248400f491b9236007a47fc91d003d) (ReplayFast.packedGroup 6 0x220452c899b19ca2a8c82781b1209a420a84ac295075d421e0d8888114b231a4825899b05d6423c84a8317210d42564408a59180e36842d890090962245a849c8c10c160f2406983a8a113248c5ad8917203212c42d8508391022964634904b180e2324465866b0cd21094833c923124e2d6c48b9019094a423c47d505da0ca1774833905d0cd619a48448aed1102296484988c7212e420c84a509798d2319c17581b7202a3d9a84ac88114b231a4825899b05d622f445d83c90c260ea41d3908f2055424e4408a5918d23f448258a611412301c17588cb084a248c4938b5b129e245c80c84a5211e23ec0d6831d00d642460b1856b0d1d423e2c580651b4112962c484a50b51423662f899ca1134194833905d0cd619a420f88cb2112422e4c68a6320f142261e5841f05d61774825831b00ca41ec4ce9087875240ac1d3507b98be41e64408b0ea0d3127438a505d85d623342138425083e2bb44408a5914c2319c6348a0920963f447a8907302c601ac834831b20ba41de1e488bea0e7253c4a88923203241c66368686a0d301ac18e81ad20e5419e17585dd15562a6420f83cb1102232c4668a590cd619a4634899b20960c6c1d483a700ca40aa832c2eb153a41a41ad8adf20be4194673907719c1419682f835919c223243329067036e421c50988cb08362dac58586c3125e161473388b920c941a6834907119c2417c673907796d64202838ca9d20d241c41758f4d0cca231c83c9077210626744d8907b117e0f2471883a91316034c484860b0b0a2b7c22386831b1941ee325907b079632348455079873a1fa417588bd11760f2472a864b1c62103c4c18c6904fa09dc48689af0752034c846907921122c1a846c7e921162bac3f687ef15d22b9c36e878ca11711141608b0ca113215442c874d0afa153c308878f0b0a38e449750878f2a421625786faa0f732345b5906aa0ef285c4c38e3107920f2c82e88bea0e306dc83b907119c141de0d981ad036e41dc335907b21072c1c3e287cf21032c3483fc7ed161541ee0db81ab0fd20e7445e88bb0c96103c13e907b15ca41d483c871115d61b5483ec7ef15cd41ee45e827d0792231c0db87e920f631a44d78445160e0b0483c8b0ca0f722f413e83c9036606b40db87e905d61774825831b00ca2c1c83c8b0d05821fb43fb8445135e266c1d483a717ab03745ea823ea0f31d4c42a507785d6233443b841f15ca41d444e838514fe41cc3e287cf15d235d45755073917a22ec1e4861320e541d657290050ea61fbc575507380d60c6c4c589091412349c2d886890d0e40240ae8519122d41c682f8ce519ce2dac836cb310fda2cba835cae90fda2baa834c8c90cca41a4465841b20c2419c1758ce120da260c670905f16d641ac7338585125e41be3618b0aa0d722e4835506d9c620f2445f906b86fe4192834ca9d036e4184833cce5160d4196237827f1705418e0ee8d36a0c33d2c465505f8c96338a82ec7950c962e0c5b587db15d22b9436181b70de9416e3a9889ca0b3290c4f2505796d6415637282470f1941366738aa90fda4132829c875113941461e58159088d413e1e982eb0372098455183a719ca107c54c504d9ef62a9a825c2eb07aa4126036831aa08f0c6c08083a8a08b004410650438eee145c3be4fd98e261c3c0cc8fd8a08325244b8823f075a00f406e503f92e22d6a814c6d50f7a40a281cc7e91aea1fe481c8b47167a01f436a874710f21cf438981f91ddd40f636b87c90e2940ee00884e4a07335d43fc8b47167a1f7c818c6d520531d1c3884f9594b2298c634899b12163e523d0c6c30f421dda7cfc6c30ffe3e7a7cac2eb083e0f2c8144f839f06191445f83c9073a233420f90311f2a40dc6728f7d19ce2cbc6ba8b30a06f06dc81acbdb1c613e567ca8ce7206735d45a250318c8a22fc45d82850f2a164c576840f1cce045c090860f0b92156424e8e3511021f1452c8ae518ce40be0db86fa9f0719142c98e670cca233420f8a991efa339c7c18aa69cd33d247348b10a05b2d1c3f78b3c9cd339a4578502b852a3162814c31b075211147758447007a03fc15a8071126a249a733c8bf1176399c30550279b3e2b727d8c03d1f613dee7b786490c963dea734c39d1c6f191445f88bb050a164c7348e370f8a1f6401381170242183c2e490258ab238d271bc645117e22ec14285931cd238dc09080271742183c0268f189c6f0a142c986450b9214d425f8027091638da80fc66f0cda3fac36888f7203e2d6a7cdc5871102296460389a10b5217ac2f488cd1192035c28985451f35408e30e8f62a043201c39d501f884a40763ff88ca9f832c847e088c90e921d4c80dcb230fde2c9a80cc62b0c4e2dda80bc3631fa30bac7e85015863a404e42f85a50ded404630b8b769fdf1e2c7f788c0a01f15ac272500d835a06cc6a9500b8c2a161c175836100d6349c4ef89e9130226342f583a30635302e1b0806b1816349a804c5890b1623ca803c6271fbd4016572874915cd400e2c386151b1940066d48afc9fff01ac53c4ffd9b3e2ac27fdc58f11f53fe66cf8ae49fdf139c7f74ff796b614845bb4ff595d23fce45e88bf0cb22daa7f8c7b9003e28ca23dc011124e138c27289bf08f613327f7c6130bd93fb66338c690dee370418e419794b2065c52f4feb8d9e3fa62c689b89fcf))) (q (q (ReplayFast.packedGroup 6 0x2bc41b0841f21cd443e5ab88aa9ed32ddc7b48b5aa21b1d4c5f65101923a440449b800100e1442e3fc8b3aa2131694052905d0e35441e02e85c4a20b06cc18f5103813600da38dc71b20f532a61bf8ca88e37177438d910521ff0f5c17589870636017c7578e31035a3f444b48425084e441c5388a6914e628a44868a0909d6232487f90ed122e0eb44b79103124543fe464841f084a109c17583d70c5a41c43448687005e2d6c0518f3b12ca25fc87f904089d7109421382eb07ae19a4463892716b623ec5bb904109d61e943678774a20f0f5c17589871d5e29547e88425084e376c455862d122e247c4918a310cd2232448c87f50f6d441620f8af121cf3e2c86ec5d115053da6334907118da18b47b4868c9f1f1dbc11f471b8bba2674537908b1312260c4c5896b12861c6c6ed862d07ae22ac75b85dd008623242ee86d3192a1fd420f8f8f15bd1b4e2128427123a2d6c4a686d29d8f14942be4043884a109c17586690d0624745ad894d127a2ddc13283ad01ba010c763471b8bba422c4c4896b130629bc6ed862d0c260f5c4558eb7133a107c212842721ce441486e88c90da7376c31683d711563adc212842705d62ddc48c81b304ca1ed413583ad01ba011c0008003125e1b4c38d8206a20b109421382eb07ae19943348b5b15e22ddc13283ad01a63422845ca6f21f541ee845907b14dd440e3fe823ea20324745ad8937208201c4020803d12ae1dcc1d650ff8ff20b1c0f3820ca11741ec84550fd95fe164c2e2508b8bba422c87dc99d1bb618b475b8425084e0bac1eb8e311fa243b40d68b77123e0eb45ad89770cd208fc48c88c8a1e7107c212842721e543e67188fd121ef06b45b650f5883e10942138b0f21e7220452c8c691fa22ddc5ad866921b943c625c85c2a1df079c10350ed85d63f4418d88ff007a43ae4a680dca1bb28144a890dd16b543a65ed9016a1cf28144a68947123a253c33490dd98da058c34640a58b4a029486e8b04a1cb0bac5378a69130e255c48683a9074e06543b9823f003206cc06e90e380ca0c7a870cc5b21bf0bac1eb891d1246253486f8ddb115618c4319891713333f4413289991305437e1758a6f14d2261c48690d9075142d655082eb07ae2ca41b1903716423bdc52c8c2b133622ac1d388cb0f2a1dac11987e9216a1e3459250dd8c52376c53488cd0cd219ac46583d705d624341d38295075229bc4c389e30bba433448e8b5b129a0374036831f0b56062c85450db80da0c7a86cc2eb20960c6c03280dca1a70c7c2d581ad215143362c580650b5502962d290d3014a2c127bfca211255029620f8425084e17741eb86291bb629bc5388a6914e6278c4a089871486243450490d91efe21ec175907112462d6c493898f129224ec1b8806b1a4e0c7c2d8858b215202540c583ad01ba057434784db01493dfe20f8a9906fe109421382eb1c62412c18d80651efe06c40dc90cca1b3107c56f90cf06b218a46ed8a73141229c45218a6f13c6285c7bf8fc7836e42627bfc41b17da2c1c7e38753118e2c342b8882b1efe1a3a869d0d315422aac3148cd11bb5434e21284270bba434c59483631102435e1b182eb07ae296452b8c2b18d2266c6ed88ab202e38c4825831b0a4606b403285a3122e246c47d892f128e25bc36780dd21ab08fc1d650d3a0ba433a868c68911921a1c0a9854108e211d4491827d129e105c07e8162a19f18a46ed8a73141229bc4c389e3084a109c17583d71c62412c7e8831b035a0194866c4a520e319a483844a5924612945ad45a58b4a2ad2865cf3b0d0d432643a8744a18f1b0c55f50c595821fbc55e50c3957e1fb456050c19db615f285fc8bf117a1f6c5c150bd895e138285dc6c1179942e64918b5b203242e48548da0a17301a403084a5922e129447b48f9a16e24bc37b82f111f142de36386c511ed16962d28b04a16b1b5436b90b396461fe45924f7190ee3dc2858c90113fe19c2857c51f0b5942b659387ed164916962d28b10a157406469390a98b12162c47b404380860252853c6d70e2142965a38bff1679428e0cf8252a10741346994f49895616a2734c88114b231a47e8904b14c228240d6904d2106109c21288c71ea1169673485a51e91427e18e86c3188141ce361892f14261bd22d2c5a51539419618a8bcc8b4b1694832905d86c62c3a7b3c4af0b59169683282eb20ba10ec2d28f67161e220452c8a6118d228248258fd1063a01ac8508427084a3d44334909e9ea341cc0b18f50a1430bac4408a5918d20c740358fd1209629845048a5f12d6232c466866b0cd2425c84fc92316b6253c48b90192121427649786c30d8e1b040f38805057a081a84dc0d30c15426625785a910be2f3284bc28f0532081a84ac29516f13d9e21d82eb0bba06dc0d681b31ece220452c8a61180e31a4504904b210641344638427084a3d44839816300d6419c6368c950ffa1a1c313900d123e24a64dc85ad090224a2833c88114b2301c833504d91022334334866b11962964634904b1336301c0d682eb209a266c60381b3035a06dc17586272032403448f8b5b13721ffc4018295125212041d383170b594136847904d0b1216a4827c4811371413647e88fb129a249c06e90949ecf339459945a585d62aac6728aa3110229646338c69209a0c747b3885f0b4a1be43ca8ce0a09b) (ReplayFast.packedGroup 6 0x6dc0d690b9123e32543fe900d12513d46466841f084a109c46482eb1ea22c0457f8add06c6237457e87f510fe247452c8a6112a631a45049017227e3ab61ea8eaca27f058c79d868c9ea318ac58788cd083e109421390e91ea1420e54e913f21054506463908b104a432e2918b76a107420c57850a196b6421e4b8823ea1072c3c33485dd21d240648458e68a09b19a433590b9084a4132734c3631f2e296463490831cd13cf62ee82eb014a428484388cd084e109420f8f3d155a2aac54d8a9906ca348c03588dd14b229845548c691412412c18d868721570f4c79d4f3d919a107c212842706c2302c5808aff15ba348c87488dd14b2298457e8c69141234e48654c0b86c2233420f8425084e2324175914116922bb446e8b450fea422c4a48f3d07a606cc7e88c0b1306162c854890d046a0eb400c80dc9e7b0d8403580a11e7a28144f18987215645160d6831ca283348c85c8a61141241c2843c5dd05d619ac334913f155a2aac54d83651a4601ac52c8a5f180e31a452185b120960c6c18e849d07960f4c0d58a9911ba2aa48a088cb17fe1fb48438aa5154e2a8c36e91438f8a1c528a0c6690cd61094463908b12463cec5bb89790a420b0c414513fa27e2bc269cc2eb07aa34e289fd13f0bba2c3c826c06b06c20bac6918a5918d2413418e513f8cd619a42128b0f217301ac1b082eb1a4643a452c8c0718d20c740d690b8a1432a7405290a1119a107c89f8b0115fe2b7446e8daf15f944fe86c8b0ea2770eb4873c2330f194366466841f084a109c87490f51ea33e5c5308a091ea1428657880a521ce44fc89d89b1133a19a433585dd05d642841e5835b088a0ea415a8b5b1292037486c8c09219942862ee8b0f1cd30d8c73490a0a1cf44fc89d90e6a27f317c89ecf97161d44ee58790f586c622045cb904aa1cf281487a90e6a1d30d8c87450f5940a107c21286690cd6248c4a781630d1e43d41b18b490ae22d1446e8aeca1eb007487a50e7883e1094334866b16222b7c46e892321ce2c327f3cf3b1fcd439e79d894f1fcd43461ec88ab04ca0e9a7c9c7f71f25422e213842516b53f06636854909c53d5e3da8a0a89d3107c27440a5814a2ad24e7c07d024d1dc64668425084e22b4454868720e20f6428e8b788b4b0e9c1d582f301b90e965378a69130217ac2f480d9074a15147ab895689d30f440b08446890f13a42f440a5953a02947b9908b06c20d8c05282eb0b4a109c212848716262ca45438f891e8e2bd430f85871bb629bc5348957130217a42f588c90a8a03645ad90b71f81121e845835906b60d8c1b085a5014a439c212842708360e744528e9f1bb629bc5348a731302282489d86671192121c8688adc890f199c4f1842705d6161c4ab85e90bd615143b8848701aa16a434486870a32273a89dcae11e8e434274fc6291d3d422e54e908b160944ae5898b291a360f5c1758ddb110243fe52c899b0752178446650f996522f6c5948d1b07ae38c40d682eb06363f44594903716261094213839d141e376c291862516ee247c5ad8977146219b460c90ff21f23fac62987b6a1ff266c895508b814a16948458c251605422e845898d14ea376c867c6191605422e867913b083e109421382eb07ae38c47e8831b035a422c30c86671bb629a45398981141244f46ed8a7314123d7e83886891246041c7af508ba1163e2487f8a84a277107c212842708360bac1eb88a5073a44e430c8ddb14de29a4539898718be26045048e311fa20c6c0d68881227644f688c805f0a23199c838868716b62ddc47b85110b1a17a289dcaed0cce2a441be90d0a2732c7468d8bdb18c243ea867c2eb07ae433c6128af30c52376c534890d074e232c4668c5b052a19ac86f50cf883e44cc8678af315ba18643338ddb14de261c52a88c915ee2fb43a48753226f2be43f78afca26b007c4e95133a19e2bcc57f91318c32373a897c137025e02aa896c13321d944ae01e8041075a26e41498f8e814b0294582499985d60f5c6ed88ab0a4626648938105021e0ea418d9129930e267263cc2eb07ae376c4558523130a449c085810f1d5e31e405651278c6a449647f89f2930b06cc7e8826b130a083a891cd1b07ae0bac6ed88ab0e364486087911b97b60c6a38dc5230c6a27d4874801e814b02942d2871b22362a7284ac2eb14b231a44cd8e31074e232c1379094a2372bc488d836306b60d84873d0e7161d446e2ee82eb07ae411c88d511f919a445688a904785d60f5c823511d8bba0bac1eb911ba23629bc5348987121a0c6c1d488cd007a19ac06e894b126a445c038511ba22a2332823ceb714de29a44c3890d208d446675b8c8b1d5d445e334866b05d60f5c88a8a6f14d2261c486831b07520e9c465805f20554456334866b07ae376c455862d13322ddc48f8b5b1462232c17583d70ffe0a543fb83a70f6e26744c38a5493330bac4cc51139f0201c2888caff06c6442644082eb07ae29646158c691336376c75b83a9119a18b433590ec8e371c6c54e4fdf8c5a3f7a021c41f084a109c17583d72212220452c8a61185631a44cd89431bb63adc4558e31063618b4137805f00862ddc47f8917123e23245ad894d12de28c448c87f501ba1edc1d681b1047d44261eb888114b229846158c691412376c75b88ab1c6218b41378f688e3702942d2871b2212)) (q (ReplayFast.packedGroup 6 0x185e54e8043014a185c58882eb11b2235488e90571ea2107c1e5835b058211144d889af130e266c18d8e311fa20ea446688cb18b604040d681350cce1fdc3f6904116b53d4656e8ae10c2a199c17588cd119235d4213842520161fd47a88b5aa23b17741758b0d1e9a19ac56f841f07960d6c16088cb088a1fdc3f689b1135e261c4cd8fd1063638c41d483a7007a04040d68bd4a22315c4346915302c542561818e688c2f185c84a8b10a2132604500510586c234e47e88b769f6f107c1e58fb6a12b425487cc41f1ee54256052804311b22b7a82bcb1b1ade2baa0abc15716f1185e58890951196010c1ce87e90c2e164c32288cd0cca43743038d090b8a170c293848b1dd6020c03c8b4b01e600cc00790571c69185e052804311b22b7c3228617119a034c3328d08a12b010c84a80a4a16b0bac1e99104a12b107c56f88d916213e7e0a4867a9def3e7c303447b8f7a1c3a021cb0f08f6010c550836321f2177484a8af51dee42d4213842521ad43e687c912aa12b167c1b185dd2245010e021907b86c62a72021c47b20f6010c8988a9e8087177402188cd18b619ac440904707ae29646158ddb115618b484a507b88f6373c884907b184a44426e7c6291b9d41ee83d9132a21311ec8af8667223a44e4884511da0f6411c2cf907b2239457e466907b226244e28aec71522b728443c851598b360c0c43951578e8e1b543e78710a28f186c8a3515596821b0c59951538ae236a4085868ca2a3317c7cb447b88f62c123cdc56d0f3620928a7c301229b1b94439514b8022337c055805f012945261808b9aa28f03542f551418bd614542f8447b88f62c3a89fc4f30be143ce283800e88f711ec5884f3d8ffa3cf281cc05d063a06ac0db9039166911ee23d8a9ca10719ec7cfc1490c1d39a6180800e88f711ec05290831cd2029423d8f9ea1df058c86cc91d12a542e6346851b0d11420e8418f9ea13b00447e0509183f61d127cfc8cd083e3e7a841c3631a4629645308a0914be271c87488c9119a1fd46348d39084a109c8458f3b16ee1a1c28f903a9cd30d8c43f8a5914c231a450490171cd14136273878aa02307d41a74f95965a3e545974fc996162c247cac879197d3d7605085da9dd7045402680889cd323243fa88cd083e10942138fc9123a3ab44a9913e88f711ec587461785d60f2c77583a9133626ba23dcb111cd20d944408a5918d234e452f8a43133619a433586670cca185c17580a508f62a7c3228d0901a63d7446583af0752098c14a83c907962d6c01788c315322ddc4bf879511ba15ac161882d15513d76334866b084a107c463802f153225fc46e8aa90ae22094415826b058511ee7348365110229646348d3914be271c334866b0cce185c2cf80a521d240444658f5d1f2a2b8446e8b1b0fde1fdc79d847a9ebb0d946348d391336199417586451a12034c1d783a907920f2c46182950cca19142c986071a12319c334866b16b63d744b88b0d0fda2c2c11f850716d6061c815c0e7001d40468748365110229646348a5f148602947a383651a721914463841f0cd22b7c84588dd16ee2c34287856f182e35544124e698c2e2c4473480a51e8e2a741b18f9714b231a47568a5f1486266c63390e90cca184c68480d30d0219a4335859f05d63e5480888cb07520ebc1e4829511862d6c49989711eba2c343f6823f000206b4038831ca02345047cfcb0d11ba2b7a756c2eb1d5939a60528f471622164c33286451a12181c0698a9d06c63e5c52c8c6914c22824512899b21d219a4335859f05d63e5473488cb07520ebc1ea829516b624745bb895321213d7646e87cf0f7e2b945748f3d836e3e7a734c6690cd61094463908b123a254c56f897109ce0bac46e8b0d1fce0f54718831b075a06b402e8063047e172447b85270d9e1dd460b8d548c2f185c5824c0b85d60c6c1d483a700ca04d48154a39884a24a621390b08c2f0bac0528a391cd223344648427084a107c30b8aad153e2aac54d8a990b0e185446e8aa91aea1fd484589cd1dea3cf230bc8cd083e109421388c91eba0d844948b0115fe2bcc56e8d2311ba43a452c8a6115fa31a450487f51a72422c5bb8f3b0c2e1a1a494c8cd2016302c58e862b0c4e24a27aec8cd083e23247ae8b0115fe2bcc56e836311ba2bf43fa887f211629646349017209a186c808504d9b5e2bfa7e4c8cd084a109c46487f5123a254c20f82eb227e3d7c1ea831a9ebb23347ae86150c56189c58e83631f2e317c8794f5d919a107c212842711920bac86c8b49163a2bb446e8b451aea1fd48458f51939a3cf62c38f5d140a280c4f18957134216a42f484810a2613ca734c6670cd619a454f8b1f15e62c7482690e91f2e43d47348a61084a107c8458a09123a2b8480c895311ba058c58d8f3b0d1d28e60528f3d21062a74466841f084a109c46486131ea20d8451c8b0115fe2b7469190e911ba296457e8fc918ce31a43fa8d3916b62ddc28785230a3e305c806902f15ed40363e288c294730d84466841f084a109c46485dd05d618ac313892916922bb446e8b451aea1fd43f78b4116b6249c0178b3b129240644b18a390dba0f4c0d982bd1fa226244c1896b121a40341d680dd000243ba806c7e9046608d43c690a90f8a4274599492980d60d844668425084e23241758d2321d229646038c69063a) (q (ReplayFast.packedGroup 6 0x1af28c1c36310fe296452f8c6718d2271c46688c91aea1fa43f787f5232246043b28f7d202e0d8c578904b2326460c7ce51939f2a3e74263856d095613728c8cd751615463e7b78ec1231b101c72d40498b0e0bac03280d90091462e6728b02a313193c45f5187841e082c14582c6a30b007c4ed50db85d60f5486d518389621eac817518197d245fe20489fca2f73df4597517985d644548bc91731fab3d348bd917f15da107c7ea517f90fe298c485917d9e9645f24fdc91d16b627ec338858716ee12ac30e85a8840b04d4102517da2e22b7a8bdd17305d62d14575841f079621fc52c8c6913363f44699831b07520e9c62d88cb035a04d401e8101052a00bc48e8b5b11ee25dc4a6823f1fd603728bcc8df162145de636854709c545d60b3914aa2e70d8c1ad8aec9fab3f541e5849f936226bc4c3899b1fa238c41d4849f074d45c61e58fd2a2df2b848b6ca4b162945ae0c8823e9fab2bb41e58fd4a2d321d43a688a0a2cf0d9c2745165a272458448b91638c5a1ebc45451618c5e457e1ed88aca0230c0480841578ae236a47ef868d0c5e055a8a9ca051c3e3f7c48b513987b244ce3d888aa9b971a1c6e588a8a2630a3c14c820ca25b0b1c13583d9115544ae3d388aa9b07184c6c1512386ce0584224511f8d9a077c390511d8916446629384bea22f3bac2e4511580862ad287dc68702621a3a75cc6d71d7243ea888c56f0a422092834c31d0b6206ac83450fb8dae1c54388883721cb2d4c25e50e38b0e16a285ac0d30759421e36a8762a0af0a3410650478b2619142e24f8fa1b205920cac1951f1d3f9e2ee8f469f63261c18d4f5f8c6218cc7a88f9c941f06dc87190b689d7247c4bb83d705d613aa30bc7af1049010e0218b04893f316c46581ad026a0a54102cb5b0fda421a021c043153902965398a091b51010e30b8043014a127c1028c2507ae2334335866915e218a46ed88cb05d629a448683a7052a0ea45378987005e24745ad8977129a43942c590a901ba06b486d4511897a1c52240cc8b1bb5081620f820515bd08d61b08d14840b238c1028511201e2bc43338b0d05d60f5c6ed8a6f130e29a448689e30cd21094213908b124e2524869806500da03741d68a0f046a42a447d8957090216a2507cddb084e01b43348425123a254c5398a09083e3f9a369cc8b0635144617583612232199c1eb85111bb629bc5388a69130e28a44868bd306363f44369451185d60d8488c88c70cd218b43148681141e2bf2102c511208e3ec45398a0914de261c20f8425084e081485a8f5f201f18a457842059f6229cc50488c905d60f5c5378987138a278c807900120ae01b418f8205035a3f042d590a92115415e20f8425084e3f7c7b4500f8c5e403a823cfb114e6282453789871fa20f5c17589870636411c317806d020e2bf42b8868aa08f232420f8425084e3d7c807c62d0c523e743fa8afc9f630f5c6ed8eb71f611446212842707ae0bac1b09119201e29bc5348a73130e24344c08a0917a60c6c7e888c9035a01ac02f8afd1aea1fd48458f9d2082188c288500f85d60d8488c83d71bb63ec6455862d0c522bf43d88c5398a63e72275cbd3225a403a24fc61707ae0bac2cf849f1e9a199c3358f4b09d6402c823911f14de29a44c3890d06363ec41d4500b86b62b7a4bac5931e8d13ae17583612232199c88b449f8086185c052849f1e8e238c2c984eb12ea2c34334866b0cce10ec1eb82eb2016376c5378a69130e24341d483a711961fdc3f6802f123a25dc4a6905701ba0064080823f035a0c7a82bc001007a42d411f500ba1ba19a433586130c5a18bc2e2805d11960f5c3fb8b5b201622ac5378a73130e282485a8f68a0171ec45bb4975a1ba164c4638b0d12ea376c5388a431aca1e543cc87a90b262c2c58388770dae21cc1818301001e3bbc52e8b709ea30af43d88826933f21dc45049758d0218bc31688c70cd2422c7ce899f1ea113ae335866711c60f5c175836122322c34275911514de29a44c3890d06362f4c7e883a9074e017c0d680dd129a25d446587f70fda08fa275c36105d644641eb900b1bb629bc5388a69130e28a4486831b17a63f4402f81ad0cce13aa805c8c705d60d8488c86690c5a1a04507d08b1f3a44144cfc2bd0f62262452188288da7017c0d684ea893f267c46487f5119a010c30b849f014a1b4c21d8a0f14e628242128427123a254c8884a0f873a376c75b8a0f0c5a1ec47ce499f814a010c4718b0c8da7238c36988cd119235d43fa8425084e0bac1b091192016261c7e88f3b133e18647e5cddb1b961a1a369c2eb06c244641eb8b1b0c3230946ed8427084a29bc5348a73130e2604504831b17a63f4402f81ad0a21127e02180a50c2e127c4668425084e23242c988e308762c346ba87f521ba1b4c5378a6914e6261c4868a09084a109c1eb908b12e23f2c317868900320bac08380ff063e403e1d681ad047d3f2e87786891ea3184c31685c500ba42d45bb46d387ae376c75b8f50893f185c2ee88c9119a0bac1b083d700221b4c4c389c517a60c6c7e081ad00be422c47b9105093e403a4cfc36117a606b47e883d705d60c6c21284272232422c79d9105208218b47e5899ea017109421382eb06c244641eb8a6f1bb63d4645589230c5a1ec448b46d3933a29bc87d8989130625ac4e38fc10da5) (ReplayFast.packedGroup 6 0x9841d3448780d6348c5cb831a84c3062c130823e874b33444554205831e06f2031c49f222a27ec0318b0d094a08142e985cd090e0bac1eb8af1133229bc4c383a493330f5c1758a7713060e92102c20506b63e8a102c99907ae0bac51c8205133229dc4d689831bfe283a53bcddb0c3e437a507c9991bb629dc1eb88ab0f2a187c175823517a60c6c0d585a322de04d41d4899d12ae1afc4658a0f15ca41d43884a39805600b433690e093330f5c175867f18b62664102ca6f14d2261c4868bd31fa20e9c1d4919f119606b41024999a1322662252cb0d00c60f5c175867f118e3d2c2e985cd094a0d8454090052276422c5378a7113c6261c5218f5f1ea228e486987af22e1129617583d715e24014252898d14ea44ea252c425084e0f5c175904b17a60c6c7e881ad00ca345489d8c89094940162a3853f1506004411a919509c528e61eb898713c6231c4128c6d21163d7c51c8587200a39d47a8820321b62dda802c5190b513d2e8c88f4a9f470d845078ade98a746445704a0f91ca3e2a3b5d19115b908264ce876a80c7018c2e985cd161a2334104848786c22a0a104c2eb07ae367c53b8c5314de261c46487ef04120e9611a8a8284132bdc56e8af901b323947d74063919a4354820806311921fd417583d714de261c50b8425084e2d6c80281b70f52283c37a406391921fd43f78d75090e0d8421284271b3e0f5c7d187a914de285c0db86f50d8a217c817898705d60c7c5348981121a29c45218b5b00c624cc4e683a501b2147c89f4063942e06dc37a86c7205e261c175831f12d22d6c49390b712c6018c0f39101057a20b426d8208a0830f5c45587a9200b121c6cf8c7b1f4721dc1b083591f1622844729004890f109421383d705d6314c5378a69130e24344c08bd306363f444648d75035a1fd45ad8971047e0eb4080803d16ee410447b86231f46121a629c3d711561e643d78ddb2272314c212842705d63ab40828989130625ac48683ad11921fd441190a1035a064410350d5919a107c8c88aea93f7127c88a90d513f545c60368f9ca13319bc3368ddb2272188c3128b77213145be8cf90e0a1bf0f5c175890d0752467c62d813521bd435e3d48824a1ab435c58783d705d60d8c43f8a59185631a44cd8ddb115644e418c919f1d5a1ebc3cc81ad21aa0ea487f813521d9435675682eb07ae245c275896f0bc2435286bc3d705d619fc5a28363206e3e5c8748a59185631a44cd8ddb11563ab4291891f14621edc82e876b874e1dac465505d94b230ac6ed83d71156148c63483631d5a109c2128f9d0cda435c38d49fb893e2c34466905d13f6232458787f51fa20f5c43f8a591856376c4558ead0f5e3e7289dcddb2272345631986311f3933d631186251f3931c64ac8a7493f70f5c175839d130626344868a7514c623344648d751bb622ac89c887f0fd21fd45a087950f5e33d436b8f9d020a44ea06cc0d901aa01c224fc49f15392426484886491830d7468a477391ae193c2e586bd0d6e154c296857e893f23041759115231e45e43b98b4715de107c1e5835b093d1dce1758b0d0ee6174c2e68adf15e22a0c1e5835b1bfe31c411a4773961a235c332839d235e27ec3b98c69135e45f26ffc41f22e127ee1ad83611f151dce46b916f0ee62b7c5258b068ee719bc3368fd111ae1994175867f17d637fc8d9858713f6107c1e591711c6226c44d781ad12ae266c1d3919f11961dcc85049fb97d62b9c7c587ef05d608d41e48be913f62ba28d9cadd15f246c620f8bfe9bff235c5f5864f0d66159456f8b09083e0b048b887ef1bfe26ca8b7cae122de107c5f58bff162d46be31f86b7117622fc08e91ad850a103a8bcd1791621462e2c9863b0b8945e647282eb161a46442e985cd22f22c1c5418af1036e0d840358f6f063a2c2c4c48b891be13d9e0358f66a2f346442e98a8306c245e48c885cd0ba62394175867f15062bc48c58b0b0b0e2fb4336866f0fda1d2458486c9125e260c4fdd19f13f546ae7b78d79163146a67b78b2e97d721d45f551a78ff2232a8c7d18f1e99468e248855709a1468632a88bea32f1adc35e85530afd463e4609115161a463c588519191ca32a28c7d18f232137c60db8df0a31f23947b75183981216b28bcc8e5230142364648d750fde2cda7eac3a7211a21fa460c8c115393dbe7b78655231d2306460917305d63f5224fc49f22e123068bc8b0d162244548c188c1161d42665ad908b189141665c4892a93f72d6c7e8904b220a27ec82c879aa0ef290c41248c1a34223043f688cb160e0d8c43f8a59144a40dc1d08bb491830d8c43f8a5f2342467c4e38a5918d2301c83b88c11196109c578901706c619fc82589fb18da151c26e84af160d23061b1887f14b231a483b919f202e301c633867f0a96230433791a306c621fc52c8c69202e319c57b903716b60f545bb87ab095a40ba460d07706c62bc44608b15036e40dc2579197213123061b1863f160e40dc25788c0a34b01ac66f507786c6193c8bd9077206d46861b1887f14b231a480b8a5f148646843f688cb0fda3394581879b0cda3e7407e89fca347412c4fd51a1a3022c2a8cfc425189130f63ec8c3ca33b12bc6a148c187922304817519b950246660bd837d08e1465e1e4902f0c2623063ca88c0a30744548c18b0ea32b27244c551938236))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0c0bd847310a21af23b5cbf30ed526161b0898b128600442918cdf0216059c4a8898516ed2fce4c68a6322791dae88a84a506c2032c1eb841b05d619fc5e98fd1063606ac0d6805d00be2fcc3b5899920620d846018a5720f1300e1b082eb125e2c3c584887f0d96417447b8c95211526663ef865113312fce1b08aff0022220452c8a5f20ba30ac4e388c91bb631e484e8cf48ed7161447383d705d6462c2e286130ca219346ed87df004e29bc53482db18be243423982870d5608cc42c83ad0fd221fc46485e71639032e252911501961dac58849ef8b9a32a23b5c41f0ed62b7c204840711c2396c64688ba91f312742e1476b883e1dac47c8adf083623845f989ef11892fce4708c8d02f20dfc23848f991c2107c1758c7511f22b9c43b8f8b11360d84035875315ca06dc25789ad863a300c5f948f991c232a23b5c76b0b9a2bc23b5c9ad0ed5032e2529115019623e45888eff161d3e0e5098bcc9e9712ec6f64eff87920d8c81b8b07083e2b7c3e788db080e396c45d4dff8f9e22ea51dc66d119123e65888b0f1476107c87490f506c60bac7cb8a5911b6106c4fd86130d4e18fc32a908f11f22b842c38f9b1d8226e480f8ae891f3236c47c4a3b91b6107c51d8d0715b928ee46d841b13f627be35388f988e60b6c72d40cb883e1094213841b094a0bac88a80cb11f22d2457688db13de305c329857b0faa28ea4f7c8db23322a44035836119ce3dbc58e8b410b0e27bc59981b7213d27be6738b1d0b0e236c7b78b410f9e37fc46287471cb62cec16d8deb0d9211bc239866d13720d641be8153123a24fc548893d229523e620f841b05d60e741b188f90792121c4f78aef1526239c68ac17b06fa11d413e841702423bfa4f7c2eb06c60f242439037083e27bc46d8ae51512101c60b817b1cb633ce2bd86bc93df236c17583630792107c1ce87cf1a2a194c31f8125182e2b84207858704ee0a0443f8a5913de26e457486bf207a1e443c6855b091633ca6ddc17b06fa034268ac7cf19ef236c45d4a3b8d661af433284611b7523e61b1841f08360bac47c9037090e28ec46d8f4b14732b948cc8a8893df31a44dc83190d9206ac49cd03115cd23e61b1841f084a109c20d881f05d619fc1ea83d311f227bc59a8a3b00d63e5c52c8a61180e31a44a1831d035a24e43098a38927301ac8478da1215224e251cc41b083e28ec03582eb063a06b40d58aef11ce26648188b3d1472232433286b702a6337a51cc2eb0ff220045a18f9d21161b5c85490af20d1266647389990fbd27be40f8425083e0f4c47c89ee933305e44cc48f986c60bac0db887f14b2297c52b8c6718d225ac18e8065202623e44dc896112f61b1c3608d1493df236c1d183d307aa107c51c86651e962b948d48ce719ee323458a88c50b0e19b43098f9d09da17bc8a889ee9ebf29647cb4f4b91b61f3c45e4f3d89da2de26ffc8db0f9e231472d82db08e61aac42e4a399f2e236c1d1841f083629644d088bf0c2618fc53b8b150f9e28e253bc5870bd528e651c8ae0924345047ce40cb883e12940658b4915fe30c4576419780960222065c41f094a44541b180cb0cca24845808add19ee32340cb903713fa2bda3d0c57b0d65065e580836307920f541e983a1032e2bdc43f8a59144a236c20f8add118e339c7b78af315f619b43d08f9c832f236c20f8add06c6109c20d918119ca2bec57988c50cda396c16d84730d5621743a3887f032e2be2490c363083e248481b8a771621248620f8425084e106c1ea83d307920d8c40f867f135a28ec008887f14be29844b589c7128645dc48e802f12a625fc0b382c7015a0c5c79940cb86c6107c20d84a5222a248481b80cb16022b7457b87cf22fe28e646d88c51cb60b6c23986ab1b75032e1b19037083e106c2529115073a28e453b8aef11ce37fc549817b06fa11d413e84170ca2020c35e86b72316032c2bc809b0cf937fe1b1841f084a109c33f801110fe296452f8a6118d2271c4a18d3911923f0448e893d12a645d253bc8db0c9e29da630c05d223529de45d8c310f9e2b9251dcaef1526239c8cc4a39935a2c42507c2db10b126b646d918892430d8c6308920933311cc42586bc92433e5c20d841f0792248451d88c913de0e8c1e983d506c60bac52c8c69135a26648458f9d126645042c7858d00e2451447b499986c61ff42a285f10bda16143098a0f036e2662507cb1111b63fd446287cf22f526b652c8c6918ce106c20f83c9124228ec46483d307aa0d8c21382eb135a28e479e8a0f1ebe40e251cc3c9147128ee5808a8115ba236c8cc4a39883e2bc453b8b1092433e5c4648a2713de0e841d183d307aa1094213881f05d6296452b8a6118d2250c51c8dff21163e744808a3b2282217c2c7858d11ee06b44908fe5100a13b43bd85230bd937fe46487e913de0e8c1e4841f084e20043fe85450be217b42c2858f0b1a184c6ff805d0b8a2c0457c8afb11b61efc36e8fee9bff0f541b182eb0cfe0c740d688f7127128e646483d50792107c21284270cfe2bc451c891d12a6059c6ff8f4a9ebf236c4628f830f9e2c527a5ca611286337a6ffc05d141d34560f382c7040d29de46d91ab1fe928e652f89c7213924e649c8951012a059c0534a0f935a462c58f89fb91b622fa4d6c64f0c762c7a4ccd107063912960318a9c893f) (ReplayFast.packedGroup 6 0x23944f7524d8eb22f5a240c48117a5492e36e881323514926008903b0a7a1382923c7b5248b0f8c455524390661ae2920c74f190148fe16f8e62a2f712bc607917aa47b0aec0da8206a477189445652398cde233291bc3e900ce0c8291acf47119147868f081fca4670a7c23a51e1855a4782918c61f1bf148be238846d109e23a2916c433013d45ee0db917b10c22f32915c41b234d48a625186c50ded32f60488cbca44f15e4429522582c2029a911cd1b1a2d48862118b78a43f199c344521d91b22272601c7511805486e0f98e6f242a089a90cc607242f15843c54131825e04c4466521585420b8a909c031013d484615581fca41f0e1404f520d85820f8473a520b86f20cca904c4451156481e61589aea40b0df40bd846ca407051404f52018fde209a8fec29723f947fe0c98189063147f61458444a2871b5c8a1453d8a7a15ca8fdc4a116d945ce25791731a4947e61fd8334a3ef187c45651f58b0e187c2d551f391c231d28f8c2c123df15c44154fcf87ba3f3a8f6c3dd0632099e1338444a3d70f241e051e98c52376a8f3c6291a2d479612783c6a3c725740de51e1854a1e328efc3e10889477612a83c4a1ef06cc87b504987be41228edc88118ba111a8ecc7511141475e4668c5b216147568548b5aa3a71fb45da51d18ffa248a843c717210e1c528e7c7b3205e473628f88a8a39700f406d51c9854a0952899c3e72265404e36b87149baf375c69b4317862e404a8e3c645238b164c2e449a38cce23342f5841b01a60f021f6c3ed11fe268a66cc8dd19b1470e31888a8a38311f427843eb91fe268c1f5505187de0efa20ec41d20a13ac62138eb0a37f0d9424351bd8b0e16aa8ddc449021211128dcc5871de946de3fa8c34a36b06c485451b387ae3b2a8d7c1ef08620d328d5c1b907ba0c628d4c24f0f191bae61586eb1151466e2d3831c8dd7301c4dc86eb0b5146661b181b7232b1b0c481518f836e240a8c1c14f02920f0a635c8e518d54606804895b037545fe1c288a0a2fb1b1436388f2a2f706dc2578bcd063a217c8c151798732227a8bbc2c1040d45d63f78e74a2e7217c2d651718d72224c35a4a6d94da0c6a8b7c0d1019a04fc0c0516b8f7e1e2a8a8c9e10d11452e2688744a28312c42548b6ca27f18a4456513d902213aa89dc5590c1d44b60a18180a21b06e46b951078f921f1c0135101872243d60428330a1db008c01087e4a1d3102c2068026979f22f445d840b081a2f3a870c8bd11761c440928cc4a1bf0ff41ff8e5d004e14d445d50d59c6e191445f88bb07fa0ffc29a8026a1a703a430750af94de22aa850c86b07820f1c13b8418a13f0f0413b83c6a13b20945fc887e85230a440c8823ca13336741e282a71d7541e60e78710a0eb0b04415506987c20d6c0db9038a0bb363c82ccc67147d41061f2815b089540e650b8987206f1bd43b9c8610631117632788bb117e0a143b980270a621acc35e845d2043050c0be4773823a04843b9501f86f221dc5ec834f009610dc04f5005a0b21bca7fac1cf1fdf1f243e3832f06663f0609080269f471b748104f9b87ce321e3da88aa94371b1c17689b889af1ea436087ef1196232409d8a1b09ae1c7c65a8c87143a287c28f8c67185629045e588ab104a0444136891718da248a641c379069d135e3f788c909ae1fbc36087a9148228fc50b8c2b17961bcc45488ab119609b42568111143615b65bb8d1489af1fbc36087a9104a209c2b684d70de62e2453888cb115222ac50d8d15022209a45bb4a1b8fde1ea414b828d1906286c4134c0987ae187c18d8c090b553e2e1c48caa9e431b7c77fc6e1001d34562a38c7982762d6a601c1f3070608b25f9c05f05de0c6a5e1c4a316d92dce471910c933317142e38125188d261679b8bc28ed71b245b9471b8e121c2c29c44eb90de3c82065c0cb222a1c6c587876b09d62a0c2e78af08e37129488a839d0196229438d841111ce106c4c289991a2a2a424ccc985222a032c38d801706c60e74452841117b60f5c1b182eb063601746dd8a82930b2614587498d8cda32524c2c76b01951c6e38d841f0836129488a8985131a2bb44738c02931b032c275c36307ae109421382eb1106296487490f5185631a44cd8ddb11560c6c30f86310b4626e487684eb0ede0eb24c2c71b01960f5c20f842705d6445433f806b046a263453a8ddb130a22aa38dc0cb094a44544cc871a94730d8c81b4999883e26645768add0b9e1dac53f49998836239c4cc919b0b9e2a0a4ccc76b161d24e6403873c8ed70d841eb8425084e3e5c8748a5914be30ac63489c71bb622ac69c852300221dac464917707ae3e5c52c8c2b1bb622ac29190e91f391dae84e8b788e37032c1eb841f094a445433f876b22e62bb481b8ae5110629646158c691bb622ac5e98fd11d5a1c6c67a87950356417464a89388ed7129488a88e701960f5c20f841b0ed6266451c8bf3206e300a4ccc4a50196107c212881f13320d841eb82eb1312260c4c6896b121a29d45318ddb1156148c4418b33002206dc6a387b50416083c896897912f625bc5bb810522d60eb24ccc36114aa2c1a3b5c4a5222a239c065841b0ed6466c5f98c03110629646158c691bb6184c4cc4c03a3322a425f9c35906c611c40bd8a9093330bac1eb841b1332239c5e9831b035601742e2886d0e22)) (q (ReplayFast.packedGroup 6 0x4f760108662a7b72b5c3d48ad0a7b3014c0794dfb895e37ea9ebc6c10de549fe560927f15793a7e74f8af50c3e2c4a9eac58903622dba9e9c4130c22181c9e8c1190a66198a7bfcf7f1b9145460b091511a4d4f3e0f7834ea44b01ac1ae9224a79b048420c53cb87064f261e3819f03f94f1e3ca878b1df94b3e0a58bb8a21b0ab401b4f1790be3dda065c3090195018e0ff80629813161c60440438612010a40bc6e3259d20563b38f168e871e8c886473f8e861cfa32fc815006a205a32dc65b0046197a065c1ff019530261758c08a5b70c242524eb98f7a3ae2967c4f5259d407e17f901ea31f0d8c8c752bf8d864afa7e7c35b1f9d3d2e3e88f4a9e4715847914ddd8b2a3772794c6e11e514ae637292b8a35f0dec8d7419584ca0652851c2a521451c0e38192daa4cf066c93353c580a6480a9e1caab03e62cea9e0c3f5117d4efe1e4805d06614ef600481c91c9d4eee4a08969015632f410553b993aa2d6a69ec30510e505660ac8d3ca76f236445d53b5a2c23e729d9c6670c321a1a9d8c31906420bbc038533998924ce29d7c01106ce083a9d6c4d10e814eae50883bea753002404453a785ee393c650800924214e9600580f2a7471d4c5f153a196ee31e29cfc379065d4e76744834ea73718a46e84a6d87ae29b29ccc87710e54e5e3328c54a72b02149c9c38d06654e461ba832ea71f02142ed538d87ae22aa9c5c387065d267e2e88399133d4e261368269040d4e1e3a9899ea70b1d2443a88a09a271b046895383892213aa9c0c19b03a94dfe1fd88c2a6fb017419b537b810a17229bcc2510f1942be1f09069215d3aa66038c671d514dde0f5834ea6eb319c6349036a6e7111c225828d05894dc600481a10332393a9b7c4af0c5234429b6c6c703121bd2981c6c326054dae2ed85caa6d3248c9b3c80311960a5c9a645698ad21fd484e4c8787b2321a617cc2f10f94d961c482f721e94d8e2e585c50b2a12fa9b0c00b01113aa675485a8940f00441b38161058215c43468a05140e25a44e28a43041e40ec3788d62a6bf027c908535d8ba245a29adc4b11bf14d66135827108954d5e291851d0d1d4d5613482c4a6a70ddc19753518cd64d3e21188cca69b1b04390534b83b606a29a4c2f719054d1e3cf86c31a8e1bd49a2c3c903560cba9a1c19903a94d061b4887ea67f1eb448b533d846208bc0cc81d8a6771efc45d53398fee20aa99bc6651b3d4cd60858446a667173c6e953318c4a4cbe3118b76a65b206c3c6532b801203ca994c79514794c9e1f293258c6622b27a4c6311e9149ee15c927a9ed70d447b5834ca6471d2444e532188362f9298fc59910e54c761f187b11d954c6e3d888ab04d2209a98cc37b1cdd2e2e2cd8b8aa62f072419a4c7f884231fa65bc01106ce32da98acd17191332248fa53138c3e3742975d2eb14b14c461e888aaa61f022c19a530d87c6111229fc53f0a962092985c5070c0d2d463a58b50a6130b042255307891a21ca982c9ed10354c0e3cb8d7e99430ccc0258e4e890f0d94243806b19414c06029860aa5ff237464b52fd84d61112411c7951046230c1e4844484370d5c10d8350a5f721f45cc86f6a5f303c41e252f78f3e1bd25fdcbfb11014bd63d988a8a5e7030c04752f18c4622a275ecc6918560fa475e8320a5df1a6433d52ed90de219c1bd835096b318a45ac4d118f52344268fc7991a3d4bae61592e98c3e22a2973c48f09854b963328d74a5c703c430752e19ca218a451f8c2b1bcd4b7e2b884af104a41643794d138c52344a96ec48f097d4b6e2479276a28b0bb48a252d98b2a43c23a1c8670e854b5e43c8872a5ab02142e252d38dee218418e52d189221e2a967c7c7096e1e2c2af849aa59b10ac965811516d14b2e1b98330a5930b7442a52c7836e342c52552c590ee1d64961c38311394b061fd82f9077d4afe3cb8774a2332d4c88c521186a648441a852bd824633bc95dc00b01154ae61288790a5630ccc197812125614ade17c832f256b0fdc1fc8026a5670bec36d8333065e1c4438981210a6a4ac6142802696f71b943bf828316f639c2624c28d189130163a88c04a55f22a445687af07b6245a956c86b07820f1c0928277004d4aae36d8714a55314dc09280269ff716347fd52a785f243d2952c11301e94a8e94f86551cb63234950c3fd11793d6e2f885e9026604147ad529f917e22ec1ff8c8ca53b161c5aa529b96d6103445f52998b921c3419a4fdf83e21cf26b0c7b31ac1159e7ef86870d12159c0848b78a52f237416e885ca3b71a0c8ed52959196316c098828f16b54a4e00f8a330f6d4a463768772a51f21fc5cc8d42a51b01fc04380f4a277164c89d8d08a5170154783528982be4a1e3158688a50b21c4434834f06a64a0e0a5809ea5030484044527f8fd62afa93ec33300a2393a93dc2bf16f149e60928119078541de83b8a5ea4ef14d425f5275897e1722939c5270a1149c613e82e2a4df0dac0b091daa4db045c079526b84b60a1a934c64f19ed499e13a8252a4cb12bc6fc5263880a047c45f5261823611ca92fc11f02fd497608c80f498f314fc63c525b8dba21e43a2525986620cd41c781d491630f844584f6f91be3dba0d7c1b5035e2db292bc37b08563bb292ac1b105da0c72929c37b069949464418cc7998e16b28bdc06b22f5493e3ac88a293df) (ReplayFast.packedGroup 6 0x1ad435c85cf11ce027c1cd8352a92721c443681a90556526c01b549184a2067c58591a7292151ee2c98b030b2e1654007887110d221b41df83c11d12092c128819b023203840898b0b006e51ec5889493160a526c2b09498a8f71f3ca3d549b8af25252a4cc6650aba23243a294978ff22c22a4ac86d0d6a1ae42d9871510821c4aa49c8710b0a18644d15491a83e2c22a45c871010e0cd2a40c3f307e2009aa3dc86d0e2a12ec2db943391864e261ff930587fa009a79ec8bf11760ffc61e4c9990da32625dfcb0d108e2c1ca438a5f148629645128c2b0b2e1654007859316062efc5858d750fda25d446593050466066c12293891e7a2c429c4cde70f32177c3bc4f3da886164c5818d750cda19bc3f68f2d01fa0ffc46188bf0f2a237c413877915be312415f8f3c9e5b21b40138c3d1e594c1620d85930b2e1654007887110d221b41df83c70792045c07a81451d422c4461e947b09761c54901c19906ad2efe2c98b03161a211c583948714be25ac52c8c2b2902165c2ca800f10e221a44368251177e106c4658c5b119a1fa43f787f70cde2edc3c68b0912461e5488387c50f8e03f45889433115622a43a2862303ba07b448b938915392efe0078251077e0f1c9828e70908f521c52f8a4314b228941ce85970b2a003c0c38593160621c4374948b108e2c349018bbf16164a943f488cb08360f1c982c11701ea00cc018814526092efe36187971aea1fb43bb866f0cda209c1448b5b12e22efa952c86d176e1e345c082850a561f9a901cb0d0b26165c2ca800f10e221a443683c5077e051c20d80f51196008c3f487ed0fde2c2c5848bb7286635f2423c5931606522ca438a5f144229645128c2b0b2e21c4436948f16224da41e49471078a0efc0a3841b01ea4a944658c5b119a008c07e87e90cca25d4337884716161b0c3cf8e2f0ffe188c2ef89230ef6098c48b48478b2e1654007859310d221b45db878d2866142442385790d72210439d920316114da66a388ab115a2c2c3ca87b50f6618943c689170fd2201c46588c9161204ec3369368a91f164c58185970b2a003c438886d25462c147a38c251192106c3f483bf078e3cfc1ff8b0b01ea1fe40a289ed161152361fe8e5ca917165c2ca800f04a22c2c36185931606067c122948714ae296451289a11856319c1ce88690b0a21b4497948b0fd21ff43fc87ff0fda2c24586873d0e9e2a74a468b111cba4a7c9518841160a3d1c9bf8c25156a463c17787691eb5523643687e90b2e1654007819f10d2094458587f916121d143f68b0d0e7a1344019874f153a1ff42c9819b10e2167c97b8d47283606dc1e488cd156a106c6ce928d0669522e2cb8595001e094458586c304662ed43bb88c9161a1e7c4ba8b112547236c9514de38d86351c3cf8de2a9131cf47d58740a90f21fca40c3590b2e1654007887110d2520455a836306be2a7456f81eb290b10ac1a7548186b2165c2ca800f10e221a4a40834f250a10ac0428adf28d6520e1b48a9ca9030d640cc81eb195651fe54e836915bd480e2cb8595001e09442c98b030b6a21c4434858510da51fc6fa92030b9e2c12901c87d14be28849a688cb03ba106c1e3920306ad51fe36087e90fde1e3458687950f7e2c4443e8d7f14b206ac61589b911560f241868335156951f64658c5b1a194bf613892fc84cf09b4133547b81ea009c0a383fd28f309141df5477901251d64058036a8e709c41f55471878a0efc92ec14724b951be3df878ea8db191c3218026a8d721c42ca8597066651a60e0800ea8cf021408e811f21ea21c42e2545386ee0214a2952f78d864bdaa32c28103b1518e00a8226a8c30d745f9545f8db21b6c007545da1d222f4a2dc283066951660e790790e26515e29a92b0a8ab1adc35d852f0afd514e87a8333130a514614081250829481e1428283066d13a627492072621513e04083891e0151363148e2ea8972dac3c654498b32009c5c184fb0c0d511e1ff83fd0766009c5c184ff0c19490e4189242a59f21e41a98741259e1cf2a22c11927b13b260a78ec8a88719343288026a8830c0c0048bd906f2012c527543f8c86183aa1ec7910f160aa4129543b8f161e3c3729439854e094aa1bd0e91d814a6e94d88baa86b23647bd51d990ea4762927c39511c6493aa19c55709221422a18c00d0a060952a17c4ff004e1904071860aa85b21d43a8873ca8571344a14c00b013d509e30a858724c94f660a293d8908f1adc42386b4a84b06ac14354238d823492a10c11b02f950660a79418a83f1d1c39e541d895e1372a0dc6c31a8e1e7c71787ff0dea3584088826d11fe2ddc4f98b5b0cd619bc31a5419828e182aa0bc0e9078950560bd86baa82725bc48b51cb8bde17a409a91caa82301f402d540f84660a1aa06c1dd2699502e3618b54a8130b6c23b540790aa214c16d857b1cb6501660b88c4a807052c02d4dcb90b621542b287951b953b1e2a78ec6812f025c007540182e600da9ffd115155d4ff626b8ac0a7f709cc16f53f98d3e05e47628858a7ef07bc67d4045808a036a9fac1ed045932d62578cb4a7e707ec39e53f189ce2eb29f7c8e515714fb63fc8abea7d70a041df53e99302233446485e90536151468653e786fe0d3a78ac6c31e294f96282850709a14f8e294850aa7c32b440db8a96a7bf1844303811901e5))) (q (q (ReplayFast.packedGroup 6 0xe8c588887d14b230ac531890b1e5a2b7c68581990b6e2c344388c25119a3bec5828665156a239c1b9832f066626142da85b90f413cb61e8841f18864c4422384450c46189497e8b772529342e43e85b7161a0e8c58885931606211c565887b0b2e21c44348d0b083610c42198c25119a00dc58286650af2239c77d8ab506e64a142e794149df7296461583d705d643fc6ed4d0b94b230ac1a78cfb06e62a7455a83d705d6376c06590fe99eb032c55a495986b2165c2ca800f10e206640f58333153a02141b68a8286830d642cb8595001e21c443483408b6f0e8c58888471596164c581892110fe0f342db8ade92432964615919f1242256466bc7f514752566213913919ea248c9574921a33e29646159139119a316c337892316b64cc495745b7903e0e8c58885931606211c56585970b2a003c438886910da0d642db834f250a106c2198431006e14ec4908ab507ae0bac96d8c25160a05ec2e78959074e08cc0d481ab0386335c58380d10f5201744558c8b063d25664ac8a75233e233489c88ad0cde188c3128b7899af070c1118b07259e135c584492190d221c41a78597250a207c1d18b1110f61654007886d010a0ccca3581c9160e135c5848765259d16de1ac88471596165c2ca800f10e206640f58a9d25b60db466b8ab486830d3c1a881eb153a0d8c1b68ab5150602141a043cd8b2e1654007835f06d22ad454e81c10799129612680368747164c58188710b6e2c341d1892115be1294202948b066a16e445f88c311be2dac5828dfd161512964908adf074616dc58684a5160e164c4238acb0b2e1654007887110d216144368ab505d6342c1ac836506c62a0c54e8e4d03d633ec1a981a904663cb45858f7d048e395c22b84591cba089c46180b91df62daa796c6c30fda24ac5148bb49a17211c565892115be16dc2528b070b262c0c2cb8595001e21c44348585156a0bac43f92db14b226e436086c316122c2c0f68f6f19f62c145edc41b184924861d185b7108e2b2c2cb8595001e21c44368921156a0bac1af83cb1e6924864238acb083e0e8c2db8b0d079a21fc531890b1b3e35dc4ba87ed0fde193c5858b090b2e1654007887103f2248419a833307920dd422282c1153924862cb8085010e4a145b5832911850f3643890348747211c56581ab079a2ad41d18adf06be15a65ed8d3287470f344238acb0b2e165400783a31cba193c0df911487470f3455a81ab0b6e2c342c98b03108e2b2c2c28d0b1e5a230c45f879511be2c147a3856910fe296463489a11c62451c61283d307462482796cab503563cb2685c84715960f3455a82eb0b2e16540078199035612945838593160621c4434858506c62a7467d8d0b08a222ec7be879520e62c2a685c41b117e237ca3d43cd8356165c2ca800f10e207140e08e5d153a0f3456f84051186342c1ac836d21ea2a0a685c795094a2c1c43889030d862c2c5b583731e6d0f362cb8595001e070454e81c51cba06ac2528b070b6e2c344238acb0b262c0c1b482c1083e21fc6cf8a5914be298c337866d18ce290c485919f119611148dd892310460f3448b882d0a321bea2dbc593108e2b2c6188adf290e1f5464686590b6e2ad487489fb21f116de2528b07290e1efc3ca8c3115be211c2cb8595001e2b2c1e5835f16161b0c2c28f610b6e06ac6858d328b6f2b2c1e582eb10e221b40d48233083e16dc4ce83a6a90f30c456f85931606211c565948f0c9e521a7b0c2eb147221fc54e8a5903da3d82a47cc3115be164c5818847159622ec46d9487883e51ee6128b04a06b0d641b58cd78666021454145b798be335a252c8471596165c2ca800f094a072455a81c3153a0d8c0d581c71cba16dc4618f2d879240d22dbc1c9156a070c3e792da894b211c5658585177e2ad41758f2d0b6e1f1458584a516121b247d344a59e5a16dc3e787db177e2ad44238acb0b2e1654007887110d221b4a3d81a903da1292a3dc19f28f6095a2dbc86d118616dc38a547b806a3cac8a54fd5883e2b2a796c86d108e2b2c5df8ab51e5a0494a3d840915be0d7c1e482eb0b2e165400788711e6b3cd40d48233083e3f52a3dc7cf0e2222ec3aa88db00853cb65df8ab5108e2b2c2cb8595001e21c44368c3d1e5a1c5438882770b6e06a445d8f350eaa236c88a520383f207ac3b14f3583d64b6a5dfcbbf081610347964bbf90e20cd4a4585b9187a230a423c87b0b262c0c436948714b230ac4d08847160e2efca3d83c91e6a106c1d888cb18b62334a4787e90cde2c4445588ad0f2a148c312878d16161e9c3ff8b789e6b21eca438a591342211c5838bbf28f60f2452f8a211856165c2ca800f10e221b479a80fd07fe045c58883c7115622b4128819b0f2a148c585871120621e9c3aa8b0916ee2a743fc8d371802469c46481e11a293cd643d948714b226844238b07177e51ec1e48593160630ac2cb8595001e21c44349491078e523c07a8f351622051409e88ad0c26186458292030fbe21b45de8715292a16cca4dc84d0d6d5246436949aa8f7165c2ca800f0b2621c4434886d28f652441df949b8336091479754918836232c3f4949129270f140a380f4a8f7165c2ca800f10e221a4436802128f6106c46588cd0fd219944ba944329220f140a38113292606640e181c92936527621a8036a937165c43888690af2) (ReplayFast.packedGroup 6 0x3bc0a7860d1c6a13fc25e55b1860a0aacad7c24b035156b65a18797168d4d0654e934115bd55761a5955cab57232c58695a98fde2c22ad3c2af054e1e32ad2caab15b2018c56155a391ce2162aaec00d098212f436d870b0046149caae959f829e051c306555d801200dc63b80f3054e183c43881a8aa870c04ac68087038a009a304c11501e50d2e0199543006a0c04aae85930012182436d870b2b3e15642b0878b069556863ab959aab3f164c7708593006600d436d830100120d2e89d80f30042095c1a5559d8eae27bcacdd1151595566688a8adaa9af0c043b1920306f606a4a6b8226ab2f445456991a715a9182601995432aba164c0068009083612fc011852701e61822ac2cb352b0a2d1a653c2eb194d56166a18b42aabb0034aae9584998f331c43e5595819a033c08d808cab271b24390559195f61b2457c558f982e230aac6cbc52b170dcc19755878602003425e92032b0d56265ff8b46ab0f06a40128256ab0b00ccaa1800d0012106c25e802301e63084306460998421822aa6d54d15ed556e46184511175550e18295432276164c1dd955b0db61c2c1a555838dee2c1aac0d3970c0d55fe71c86f7102a2afc0db8aa6aab74e5caad557d871243d2aadd55b2a8555ee5a191a7167955e65a091a7167555deab988caaaeb38e4465957325f6442e8858b40aae72cbc3fc8b2caa874e5caa155719e9e2212aa1d55708362f94aa1556f968237ac59d556d85be23b442c556b871e211aab4d08d1619559e1c7832eaab7164c006955b0c0d55965868b112ac72c2426b8b06aac31b845d74e399c722cbc3648b2c869706a41a58872aabf4ae432f8562aabb13dc25e555b89ee12faaaccb8914be21f47718b40aaaf00342605555918622ec1fa88f0aaa7135c591555183d606a2aa7cb4326062cd2aa6c6291641552e1978335071a022aaa4c6c325f5551e5a38d75168555165838b0d1a862c2a68fcb0515e22c3458586291a3d550e38586db060a003425e85270a5a18342b183bb09a6550639881a8aa7f2d8c4548add2a7b18a4571553b87fe009aa9cc52d097954de28d9126aa6b30cc30355338a6e1e2aa98c02709fe3c92a97c2f90f1a1f047629417a56a505aa96c14b028a0f1aa95c7970d864012a94cb3d0c3e2c5aa93c023004a105aa92c0d11de2005aa91c1b706b6082aa90cbfb2699547e18383c6a617166498551a1839e0e1c19b49fd91be46844fe551d83c21fee3fd872099e7239c6794f7f8d923dfaa8dc7a91afd54661689517886211d2a8ac2dd0e9e08ba9ead0cd0b624f542d4551388161f5c45e51f985f247e2a88c593227638d43074c6198c21722a87c6450b2642fc45d87c5187a045c090913b0c1e38d42e4550d90b2214c14e82730eaa0b7aa85c5a92a13161c5815491804e2f14a4853f583824fd2a83c75528b15416179892eaa0721bc19955018daa1d2c0e18bbaa9ff072c19b54fd9222004aa7dc7450e7e1b543b254f98daa1d2c39e4f8581aa3e127e9c3691fa5389e2578e26a9ef02641cd54f58f32483282ecdf10f2e4172a79c0ef006d53c61eb8ea0a9df25fc9b954ed8b9202cc2e154eb8d321a542e154e981360d32a73c3e1088d2d4636a8b50a9cb004425954e382a62984504868ca9c30deca4754df88560f02a6ec1f306f61d3c9679318a9b70a8442c54d98dc207e417b8d7b0e8a15845d489ed029a00dca688f2b03921d925d4c561029e2ea2a6bc2d704ad53562198431006d534e4098811006d5346406880f006d533e42d885304fe0b7aa66c95d1235532e1e48bf6a993141ca1e54c785ee0dd47374e75858239d2a62c11d02f9530e17b8375291d530627a85630a5a126aa5fc47909e5426e62183a90c26426a29ec4e10a7a1392a5ec22f045a09ec17154bb85ee0dd49e754b9804e12ec2e154b78046046c2bf86b4a96b393c04594b380420752631c36d0022221463180a897bb0db40088bdca96309ec17054af8aa21342a56c5cf28861712a55c1c9066552a66168c42a94f07449588714a94b005c06680c70d621752a17c675285d3e7e3078f9f0c0d528e29b88d9294611cc237811f072e009c13c83c3077e39f409e83070c7e03d2a51c53704fe009c08c927907820a7418282e10f7e0952a50c39508de11c416b811f004d527e3c7878b034e094a8e8c7ff23a152561be8c4aa9230204198548f83e621e41a9548b8c3e17baa43c84f10820a1aa0ad4150c1551ae2c98d09282b181c07491df89fe009a865c3e1136229bc8ef844716c6345c13592950216432a9b4c86d0f2628dc85153318b32448e2cd800ea0e71d7c6604ebf87fa3afa81ac37505ee4ac2810ca8d06d62ba27b0c6bd20421aca79ad28503d6003a2dccd070b723cb645e88bb0cae43a277dcd631ce64c421d5c3af07560bc417983db07b22db2685c40510d60cbc45e8c97050614dc3f04c4191b23df24acc2c12245211e0e0832e8f4322fc45d85b98faa43a22dbca4b0d8231021e6c7ef119d0e8e0e487148683164c581884715960e8c588887d0b6e0f341a08adf0836342c77d8959156916de43e8a631216297c5108a59185616dc58683a31622211c565887b0b2e16540078593160621c44368f2d15be342c0cf81990b7207ac54e80cb156a0dcc1978f37079210049b48f2f160d16e62cb8595001e164c58188471596)) (q (ReplayFast.packedGroup 6 0x59be728842b069659543228e512c721d1c37f863b28da23b4b37841b086e575412487910a0a00dab38d1a7161159be01a95c929b559b618281d6acd700dca3b85050f1d56ce17c95b2acd3569c124878d0f22141440d5663829600dab20cb8307fa42fa791c7990fd64832728c34b2c821bfc72895a72cc600347918f42acc70d2cb31859319dd598e1a596550c76598ab33c5610cf559962fa878b0ac2206ab31d6410dfe1c2c1a58cef0b82106cb31959b0e961d54ad556639c2a0cfc6644c71ac9631c46ed566198862b727a1c5991e85597e4398f0d2cbb0bf40074f438016141c7a1500191b2339234ad00115e91a4e33986950d26536c01b565b8c82009a970cb0516162c249708b0cacb3310c56f4e51a72e3942b1ec41b2ba9565e5608de7157d49fe19a832f06ee022a728ce510b32122cb1e834aa4df365c5884e738246049419a4e51ac820d2c29986132caa18ec2dd864524de39cc385927f0eae1d2488a8ad515b62b3c5698ad71ca2379a93fc9852c8539ce322863b0b821c2c309841b2b2e1d8cb13927f1ce5589e1ba8cc8ab2f1d2c31d841b2c4e514e2c98e16a4df0d2cb2a96410e161d543a38753083618ecacb8533130a18ec2e08533083655e4acb86450c76184c20d82f728a60cd41e4926e9ce72d045a48b2916762d14a788e519ce63942b2bce190c215956677834aab1b0bdcac656538352003ab28cac925b62aca93fd0a510fa29644658c2b24fe376cb08564f86ee3322af3c2f72bcd59360a58147001e0c0c02d4c7198e20e9ab25c3d707a22ac2b24c05b001d591e5688c4315c959165e28330ac834e5cb2054db855e536ab21c8ef18e5556e88a8ad515a22b6c3cf955aac830d2c29996330b264474b1e84beaab32c34aac9544ac7f07cc3a2563d80163d0ab1dc8e3141d58e61a596378a6612fa6a0ccd51e2534466888ccf2b5a3502937c87d14b230ac4568b2b15de49bc5494f439e861842b1ac033028e38d43084d1196662d246888b44ac670d2cb17c5330989585616d95beaaef2e2452f887d161d556e71c88a914de285c37995769a83319c61588a91a813d0e08c814701e50d2e20d834b1e86556cb0a84b9184258ae5c5800eab674ad419a555ba72e578c7a1955b0696104cacf92e32b6658acb1796318ac200dab17c78b0f1e21b41dd860eac570abc5a9800eab67181c306886d07761e427a1cf432c560d2cad9955b0dfe4e5cad3841b1a123b840798021287258b65f2878cac57556c7a186ff2b4e0d2cb158f23829e3c8c01b562baab63d0c37f834b2616446262ecc5d1fa53b862cd8ee1006d50ee0a392e7801e166c3055119ac2658ac25e4f439e860d2caad92e72b66578ca1d800b006e158488c543b8696556c97395b30b26447430780f30046008496e943ca2334464a1d84be9e87556c15791191e854b9e209959f1e8600dc99886071e461584973943b804a50eab15c02528793d0e1578f432875588e3a495aaaab70d2cb11955aac532e2caf88606ac474e5cae1561f806e156497155ffa5c6003aafac2ff0b3212dc439833f256d4b8e2cd92e2ab872e2caf886072b3b1664007555babfe556caff95c30e16585425d95f5130a5672a78cad916822d245a294f1158557d6ae195ff2c2a0d2cb11841b18421c2c25d8985083657d4abc90a510fa296462f88cb185649fcb0f8b370fde2cfaafac5930dfe21e4afa5627a22a2b547718ad6ac4b2f146e2c2fd1b89588e20d8c212c45261617b8373130a0cbab11c34b2bfe10c412d95c32c2a12ec2c9870b0c0e544471a855b0a9e57c40738027141e0b6c2288286ac4355e443e8a5918be30ac46593ed1616469c59e961fa34e2b4c17583d704124e32b0ed6071619586e456862915f63a8457e560595fe2d04b028b48ac331e645c35615883658544348c212c26181ab0bc5830ac558569cb834b2662570c37f834b2be9584e293848b0979584656987ef15ad583eac683730a4e3324add860cac1b2b6c96d8ac4ac172b2c96d8ab4ac13409c56456078f322c2ab02cb2916764b845a255ffa72e57fc21c80351c6a0d2cb01d3310c0d580656a879915ad57fe0198e352b3d57f6abc887f14b2317c4cd88cb2bf24fb4afd90cb15b557ee17583cb075157e657491a715cd57de064839aabeb21cc305860700ae57c2af9c8ed10b21d6aaf8c48b001d57be3a89568abdb4f8455755eb965e2c845c38b30abd3285c3798b06a7db4fb455e55e786e6293aae1d5c308363084af155e591c632a2af1c5932bc3447430355dfa22a1b0c56a55dd8d2e1a6442c4ff99ff22b42aedc48909a15766029809eabaf297c538887d26222bb2aeac8cb2ba72c24ae8c7f91615466688a8ad515a22b6c56c8a97155e1e7c8cc55cf96861fe459e55cdab92216444988ecab970e3419855c98a5a15f2ae1c41b1842104cae18606ab8f221c43955c585ee32eaae1c599098157069cd8aceab7f237442c55bda4da230aaddc04d0c115606029809f0c1203426a0cb35168635045a34efd9dfa22aa533c4c1098a002c533555d8a5a1312aabc023004a10521a5c34b2aae56cc01b955d2b0156e657283e1157556de0e28286ab6b216429684beab030d2caab85931c6a5602ad9c14f028e3422ad8c5cd0cf556b677e95ad1669557637295a6aaaf0d2c006955d2aae1b6c38595b1006e) (q (ReplayFast.packedGroup 6 0x41f420f9610a0fb41f45755707ad8e56eab5ec8eb04b21bfc1a596bd10f25c0c76c84bd22325b9c29689ed0cea04fc35c56bd91d64cb412c870b0dfe0d2c3b196cd0b2612ecb7e97010afe5c1c2df85cf2d7a1a6c01b84c30c06049c013824305960a1ab5ec8eb1a121ae408996bcae0f171435e9421017a01e4057834d2406003a9c8c2f727215c1613e8416ad9f336c3c656cdac2612f488c878b0f22130c01180092d9e00cc40d532d84b21bfc1a5932d2d9a21e4b828bc505ee0dcc293834f0e5a1e2ab82d527097a5c0e2c996ffa12a21cab66d32d04b21c2c37f834b2e061d8c1bd96ff2a4e12f42c99705212a5b34282878b1e22181ab66d4632d995c1601980312d8e206c684878d029a09dc851834cae074cb412c870b0dfe0d2c3b196ff2a4e12f42c996fd2e02518c84a96cca8c70dec01b81ef235e0b4404c9462ae035bf433a96c70c155bfe5e2840105ee589c29396a30f2250f4434819f19f55bf628286730c0d5b36b2984a5001d594e3c6910d2ca54cb612c955708224cb470b859309794cb620882f72aae096438586ff097a1d8c2c996272d46048403f8505082a09dcb66932cadf70e9c09980dcaddb00dcb76800eadf320ac1358824a6132b9c9848aa4adef0eb41d48293047d5bd654e8b0d26122b7ab79cacb201e376ab78c3e1158d30ee08b8c3aaddf086423656ed90e221a40fa83568ed72c943b58b22add721c47959330a4c3048493056e980d6331a807d00f16095b9eb0996e5898600dab71c46f08e60e4c73e56e1a99a06eab6fccc7021e37e2b6ec3752d295b6e01b8f29001d5b66439821b0dca5a6ab6bc8bb2b1e23c2b4dc04b001d5a4eb49869911750966b4d8258adab19d4b6156d38c522c8ab68c38706655b3e07984a50ac21832b5acaf72d6a2c02af1c4c309fe5ac43c682432d4d130e3c582a90f210966af1825909861d6ab66c243001e5b2e0f481a8ad9306fc0d456c78062206cb5656c58062206a676c7a92719130e76c86dd0986447425f96810f1650fc4098149006d130e36e8ed919da130c20980250f223bdc252943cabc75a6caf156c38c1a1ad409e80f2ad8300dcb1bc1ef069e0d5c1c095d8abc709641a596370982578ca888149097e1d6c01193d91c325a22b5fc1cb065d5af647586b9027a05f2b5dc4d715d55ae69c68ab8ad6f0cc41108334ad6b2bf426b8af8aaa72c84aa98b26ad53578ca8896910b8957362ad8e3484b30d2c12c95cd2cda5ad4b5496350046149c26096810c1e5a8c77b88c318623c640298e192d1e3952b5ac86d0b264cec2098f0aab9b5a6cb1b95cd04b20d2cb5496350046009429396810c1e3c64029800925da50f2b59c3d707595ac637284a50f195736b1b95ccad5f1b941238790ab9b0964b5496350046009429384c12d02183cb518ef71e320024a3b878f04a6171401a82d32bba5732b56c0e301da5a7eb4f8026ad5705140768357033e003aa7bc357069e53dc00756a9ad420962b53c0272d4b01f400756a38c0e5a4430756a1a23a1d8440386dd0f155a7e82a800ead3b56ec19a425984b25a6e2c984c0ad3321c44348357069e0ddc94556979b3e2b9ab4ac34f001e07d401b5693aa22411cb48c1492b75096612c966d2bc20d2c88e84bf0982183c01188c318623c649ec8e55009a015cb47d6890ec20dd4b13821506995a2643c88730e4e0d5a12cd6812d1258e41a584bf0046009412c568d901e0b54ad142598ce638d433a86652d1a1d843078f19006e002416981ef04b2336c158568d90f2183c9ec8e19006e07ec1ab5689ad020d2c332849d223a12fc2608023287e3c649ec80572d1a1d3cb44568d8ec221e41ab87271c8e4662b45c6652d132c3c43e8a5918ce2324ab995cf2d0f2054585568595a2107c5725683954a2b4c0658abcad03447425f85330c0d59fe9ec821aacfb2b6c20f8aeeacf72b64576841f2af159e656a841f15d159de0db8ac4acdb191467656398c7633b2aebcb8914be575c43e8ad89ca3232c349c6930fde1fb459b469396721fe459f434b9ca21a4c1a596338b32588e2479558abeb0e2c19855778ce6158a1a5c34b0a661a4c3ae841b2c4658e2aacc2ff2731509617c966c8ebb1d4c25f46939ca20d2c20d875d0b32122ca12870b0d262e0c31f83fd217e55dc4788457050e0eecaac55778eba3944abb942508361d1caea46938eba50943858e512aee0d2c34995f4ac630a9c1508286abeb123c2cc8613083610acb3995f5156a55e466890a51a2e57e2a6dcae920df1e645754693a84a1c2c728875d0b3255dc837848909160d2c29996310c82009c34985990c220eec1d9828710a2536ab18d425069614cc728875d0916166425c841b0cc603a4aaccc210c21477621a82ff23b95096728875d2aee106c24e94252ab155de247848b0b321e44ad38b53077618440a79630aaeb55dcaa254258eba123c2458e51069658cca36966f069658cca36875d2cee1d8416c849d1ca2122c2cc841b272e1844aba83bb07665092b3bce510eba59d62cc848f2ce70bfc96b566f84921e42a6dd487050e536c41d96558ac600da3aec34b0a66106c3ae96352c721d2cad556358eaa12fa3aed66f069659543228e510c261d72837c14f2c6934468378b068ebb164c17f875d0dfe21cc43c87628ebb0bfc24e875d10f221cc35f86dd1a21) (ReplayFast.packedGroup 6 0x5cbe12c8e19066a166cb515713965a2a945738a4b15795c0617b8379199221cc0ce8a4eade3514c57c56d3a01e2c42b12cb470c522c9aa29d6d31679386619a832f0722022a12cc8710c1e3bdc70c416b82d609643228cee9ab31994ab44259961e09646ac816b19de18ec2e0874b0a661c2ca2996252b35514e3a3874b0c26514cb784d5982d614cc12c870b2e021d5467785c11ab22c3ab12d625178e0bec0074d598c2618ecb89887d14b230ac588967f1b2e3562b80cb0f02d6184c12c870b069633bc3b1946d0c765c02b91ccd111595c06474887d2e02296416b8c2b1622365c1bd846eae0321f452c8c2b1622365c9c8967eade33d3c43f8a59185659fcb0654a9a95221f2b3fc8ad2c962abc68b8ac6a9f7592cb788aae843722b44548e4b0f322b5c6218aea82d709640b588bb1186086c3a3874b29f623c4202959aa9f7096410d816b1176230c37f834b11be53ecb0984bd004639545658e1715be166c6cf8665001e18349ec89ec8437086c5874dd79aee2bb210dcdd704b205ac45d88c30696086cb3f84bb21d2305c47896dd8eaa566ab3fd613097a008cb3f96c799ce525ab49cacb083e59c2b3fc6930ec6232433286070c1a21a4438967e8437375c12c816b1176230c1a585dd0cfe236c46f87630436164cb4986071c6a1a4c43e8a5f1442232c46496792e5e5c3a10dc65f0e16584c25e852d1caa134cabb82f72c4e0dd4b5188690b365b7410d809b1e69375eb63825902d61bfc6eb87552d9a12ec56585931176230c60b88f12e025c8ab16c2332c595c8e2c98c1724325884332860b022e00dc013824328965a0e3f49060ac43367c83e88c89baf22ec46186ff0ec6236c785852704af43a4acd416b84b2375c3a3875502d61c2c12b84bb2c425c4ca4bcb0b292e5c2ab10c5dd0e161d1c3aa859309765cc4b9187470eaa164c2ee870b09765cc433f887d14be288458596212d065cce3fc8c011a6e232414b85472e6502c61a780b106ad5cc633f859f2b1a59ecb95887d14b2297c5318c2b1442242c5859731180234dc3fc91a7052e132c4649733827642c2b98cad3154a2b9cb878a8b06d22cf41e893111886111c97e87a502b6449ab97c53b1a6e469c09d972d852e42c2b95c5cf25a95ca6085844a84af09646eb874704ae05acb0984bd00465c9433297278c1a03cc2cd8606ae4b574c464572395b22aacabc80cb158554d6a9a9678ae431994b8bc8c916162334a9ac7f92e1d2fc643e8bf12075535e3cc8826a233508435b4dd784ae05ac12c870b0dfe0d2c88c874b2a6a164cb8f837b1bae5c5c2e2972111d2176c05b809901725464a6b800eae43173caec9510ae2f56eca884dd784b20d2c385816b04ae44643a5953509765c7c4c2925303ba375cb8b887c9baf2d0459d8dd729e15c7e349970aaa6b584c25e852d00461a4c269865f11921994306856327b254d4b8ec59b2dd95c6e56b92db15815c6656a92db157d446612c834b0dfe1c2c0b58257223253ec3b1570780a6003aa7dc59329b321e4b7f51198ec621e4af191192c160bdc1b98c232c1e332433d855d29b25a6a88cc4bd0a5a008cb09876310f244649ec860d0cca19ccaed803703f6336ca7d5119804a21e488c9707184600dc1709527212a19cc90283510bb211ac35a55e3abc62c32b83c879223200dc33990950d661ae41a880c50bb144664f6887903f6003c181835684af05ac12c870b0dfe0d2c88c87470eaa095c0198e352e0d5c5e52f8a212e232c2ca52cd371611095e0198e35097a14b4b8a96a704ae5294b88571590d23bdab88cc232b3557f656d8acf0c522b22a52c8e728e9095e84a8031004a095c0118033103a5a9caab956d0cea51d430680d301da04f4007927f0d6a06a404685d903ba52941ac95fd2cf25c3c69b8a2114be21f456c841f15d95c3e569841f15cd44660b580331c6a096488c97078b263bdab53c14d028a1832af1cb0b2b0f1fb4b8554758cea5c1c3065119806638d4018870b0dfe561c007859b1ded05ae12c86ff2232164c90c84bb02d61c2c1a597112bc651d43c696b12e2a19ec68455e38b264864af188e728ea1e34b5897151a125a9c507827705b61a7c23956a784a65a9c16a95dd0b89578e2c9921928ea1e34b5897151a125c3c2e295e3006d5c3e34c86972e1d5c568158f2f048600dab88c2590dfe44642c99219097605ac3aa870b2d565724b889713ab1a566ab88d6ab11da5c34b87d50d0f195c363f4970b95be5af66bb8acaad5719d468496ad027a20dc41c86b8a23309640b586ff0696584c88c878b0f22067c40484a5034a3bdc43496ab2d7a0d5ab83c13d0d715c0e0898e18adcf48bc1128472ad3f020c2e252198a0a4862a31c243059b0b34143532d894a594a0b5d32d04b21c2c37f834b2d8e1d8cb66969f06f6164c25d946311d248bc23782d105ae009c61d816b227600daa31c7632dfa5c04a31800f0602480c25281a8ad8f096437f834b10f25c0c43c8ed92c264464b738791060227b4b5596bd829a1832b4fd6bd265a096438586ff06961d8cb66859309765c1c2df96c72d3e19ec90bc505242d5a7e0198031212a050c0a681491036016c093969ead8f5b342c98d090c0e1414b6385db070200dc0f7834d00a6003c1808f2b2d615c1e2c985c52d461414b838d090cca5c264649611ab56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37e268fcd1f162103262c984bd0a5a134cb09870b0b3605ac06492a32c86223e3b1966d0cbe55dc007872990e221b4baa40c98b36003c2c9816b11860fd445d82e70b3612f4011808d0a5a584c385887110d221b41a592b9111e1d5441b80170e52180489683c70496067c74280c92d4e4c3c01b5499aae22c3a987d49916153a161cd834e8e53134c438886d0c1a158c394488faaaa05aa394c0ef2e85104e12883c685cf05ac1a582f905ce104c29985c128da4ad474295b288270b9c2c9816b05f2104c394888f0b7e2264446911d066621cc971819d001d223e209816b05ce164c39492d50696171488e807f2e911ca617c86ff0e1612ec439888f256d104e0b5937f05ce164c20985bf261e447425f968125c6009429696892da2003c2c98ef726fe0be437088730bb61ca433d80352e9e5d5c0e09392aeaf55b43b2574f85f20fbcabe56d185f21d84a3487610cca0cccb68822519b657cab47c3b919b61e3ab44c2e70b26104c0b585bf261e447497182f906965cacb61968ea61f1c2c496c4bb2b65104e0b582e70b26171403f84131e4259ca209c2e70b26171403f800f02d60b9c2c9834b26fe4b542e2808700fe5a24209930f0a4e181ca1f8e7d002a1d8477b852d2e9e0be40e0975f0ac25b0cbab892d065e0894af957578ec20fbc19495f304320d32987c2f9261d104eba782f90dfe1c2c25d8f2f256a104aba7d74f0eb55a2617385930b8a01fc96a816b05f20d2cbab975b223a5b0cb44575b8b261714bab807f25aa5d6c88e8761002a5a0477b8673001e5d7e17c81c1006e092c0f482d3077e0ca4113575b8eb65d5e03f80872e9f0be425d930fa56a009c209c3bf05eb091400742e799de0d2c0b5841326fe4b8c17a9539098212f43858023004a4c3cbab87490e8e1d2c2ea85d905ce590c475800f05f25d6c35c86732e9d5d6e05f80c529555d5e0b582f906960bd4260870b2eae17542eb8899066602cc622575785ea1304385816b0696104c97182f92eae22642e98e4eaeaf0d2c0b5841325c60bd4260870b0dfe54e4bab800f05f2590cbad975d8ce61a64b98575b8bb20be430388692c9e0ddc0598350aeb34b8cb36575789a64b8c17c87632cda003cb21865f2aee5d5601b81e92b5d0bd617a84c0aea718a457d57518c52382aba7c2f90dc200dc0fb824b05620f1c394860110e535ae6b58814ae6300dcad78f2b053e2162b4cd36716f1590e07786750c190bd60b5834b08264dfc37f870b05ea1d4c3a485111de614b4b2192e32cda5564269865f2aee4b8c17c96990cea5cc2b4cc86909a6197cabb92e305f2183435980ef112a5a5217ac16b06960bd420986ff2e9e59cc17c93310c020f1c0cf9698ae9f4b8c38584bd004614b437f82f9093a181c3068585266203bc58796392e9e158c39881a907720cd402e8cc715e15d3e17c872d03520ee493f56398e161bfcaed9638ae8b1c2c81888eb0dfe05ac97186b328ea19ccaed96392ce556bead78036ac7321a4b6d96eb006d357e66d878a85eb1c2c37f816b0696104c9719639097a008c012850f261e357c17c8309073a1774b928665161e2c24303887d0b0a4cc452c8a5f14ae061c5128a2115be2c2c69b8c01234e1fe436481dd0a8e04ec210892f03522d6c11989cd05ea1df400184f09abf54c495c87e911924cc46af5743806e092c0fa81a8a61f0be41f78f8b261d58e60b5937f0e161bfc1a5841325c60be43b184bd1cfe008c296954b079258e4b369605162221f45868a5918563a84585566da572003ab1cc8eb0d66549e33286732ad24e663c584c31035104e17c852708264ad438583bf1b3a56cc0788b4b048a57c20b5c16b1cd2549cb3688bb118623649cc8e55097d4e660b595271cd259b445d8893118643a429393990b265a8c82355279cd205ac1a593992c725d0c43a874d0ea2447425f8023004a14ccba295272e82224c2e888992e9e11bc23882e1006205faba7d11d004614cc12c802506960d3c393872d21461e34ba5d1152e325c6c5688a97155e2b1c3f6905cae8b447425f80230a660964012875110ea5d2c2df88992e895d365c38b2eae97164c2e2807f25aa5d26b618c44ae8f3b8c5a15743ac7205ac9cc8e6906965d0c3ac97472b353c3e01a8f0eae8f44743ae80230a66096401287592e8e0e2cba085bf111a5d16ba28332ae8f14cc012911d2aae5d042df88991e015d169a18c82ae8739a4ab25563aac62c32ba0c5932d461712b9cc86b111e5ce41408330ae7f4b6c55d573d83f60d3ab1cc16b273217348c58e692c72164cb9dd11d2d455b3626b8b0ca76f5a6c9085399898239a60b586ff27324edc2c986452a1e571c44985c5009e39a29dbd39902d61d243a9870b0dfe0d2c2888cef2c26008c01293b72d9a230c2078c4527b23564306573990d6223c19957378b265a8ca888e352e6b00ccadd539982d61bfc9cc85932e5f21dcb7f4dd5898648646ea56c3ad4e027a9ccc16b0e921d4c38586ff0696144467796cd2731583e44a83851ec14e6629680232c2633bc38586ff04b25b0c9cc961304b21d243a9870b07160cccb5188690b36583c04556d58ba631aab07ce4d1ab2583ab61c02304b2555cb979399a73209643a987490cbe21a42cd95a109a655dcb9a96c32daa5cc2b9ac893113251d4b4a573190d25a54b7683852515) (ReplayFast.packedGroup 6 0x2234bbd802109125c843a7977d11da357c01a867aaefb19cc01b880f212321e4848577baef65d8691797610e9e0dcc8cc577b91ce19cc239977185aa00dabb0c7612eaf0b74b98c37b08d922362cc8665111a5d8c3a58e172e3635d4b8c56e58d861fb496f56cf956606dc54d5305918612d4982568f853e0a1ab43d2b5077d59d647496e2a06740cc5a055b587e20b3612082ccab6307bc1585541a7da1fe459e83e115cd52960db8aaa9abf00dc16f8d5ea1434284b3a80c8a4331664b3950a18192122c24781e92ec5357e2a9856110b122363a3976283d3166477b92192dc903260f480c902d62234a529680911b357c44681e9019205ac332902525c6183c1db90a11176235400795612ad151e637f8872a14305ac06481e91abe2234812860f076e5d5cab08665214255a2996c6650e9255a2850c88d069605ac17380c903d2357cbab90250c1e0edc0748ef725c61d4c3ac875d09820094296841903b6238c85085612b6a116caac886703460d3a850c8e32e62219c7a980892b6217126afc88d03d203240b5834b1abe58a4bb0830528f1357e81295ff060a0efc0d39558911b03240b58d5f111a2e2c303860b282a2e7c07782810a0a003c372932c911b357c0b5834b2efa22341ff83fd2ee2009a446cd5f069605acbbe95ff223a0d2c0b5977d03d2032417386ff2d0e584cb6885270c060f1c65794810492223485081211331357e1a5816b1d02357c0b581e90192529637f95589abf4474aff41e983d203240b5834b294a5df46af95412d9d357e1a5816b03d25294bbe8d5f2a83386caff4d5f83d2032490c95411abe0d2c0b594a52efa5d6a6afc16b03d2529433280c92ef6357cb1a85272d1e183abbed2b90c06104a70dc86f0c06386abbdc1e902d60d2c7408d5f2c6a5dc629395feaedf21bc1ab576b99b654c2740c3051d01357eaa08d5f0ec155beb43860308265b441e38249049e009c090800f2ade587abadd3990c065b441e04d5f8dfe52940f4816b06965d6c3328d5f0c0636cabadc6ff294a07a4064816b06965b3eb4385270c06104cb4386030cca5b3c1e3975b0492053400780270242016ab67c3b52d9d5d6eb438603078e093cb0f800ead0f183cb29c3b90f21104e1828412aadf053402d54a583d203240b5834b1716181c30594150a0a0924a528d1f077d529612480ef17162e7c14096530dca003a9dcd639001d07a6bb5881f2a825d6ca5280c902d60b9c1a5849d2ede1994812860f1dee5a1c452977103fe58d4260850f118630c486f83c907724a8c41b884f03d200dc29d956f1c7221f452c8a6318ce23344858b0725f61bcc13788c927da0a6cbbd87f915d21ee421193b8aef72c8c573835f0846248c5bc897902be4dca0f4c1e905615de655287f9154d5a1eaa094a5093a2c44587887d14b2319cb438b06aeef21f452c8c2b2eeb22acbb9cb070f3e2c2abb8d4a52a821d82bb7d4a501925a02bb6c46b0ded5daeaa094a50eb55d9e0f5834f044206a2bb2cb41169235ac5995743860a5d0aa52d5410dfe1c2cbad97650eaa05ac06482e706965d8c1828187073a181cbb084e71c6a097412296390a760efc0ee83f1294a5d9abb4cdeb16115d9e5a08aed167655e43648423084234dc3fc802f143a25dc512823d0ef952965858f4f10fe297c51094a4aecb05ac064975b2a821bfc385975d2ec25d8e3329724aec3181c30585272ebf03a4013575d860a480cb1c575b819205acb149757a04a57fabaac0ef078d5a863a796a0ae930c1c4395541819255040b597458dba59cab68c307001d5506064816b2a825444078800f10f21b8469e56778aba15843a25541aa821302ad7c3050dc256bc0fb8036ac7309140d4554182d60324742c6ff2ce5347e182800e8193164c26085930b3605acb09966d10da03242c9870b0a22008cb0987530b3621c4434816b05ce0d2c68f8e8d1176224c44a88d71616023474280ef0c1a19949cecd7516193a160c09525013e0d4268fc86d0192164c38585110a5a223c26996130ea605ac24e91230cbe164c2c28d1f10e221b4b2195772e85223e3a484c08193164c06484c088d759dc55640c98b36003c2358e850e961d1c0b585930192584c2ea9643097a00942ec95390e16166c1a59639006a19cc1709541240a164c2ea86730bb223ac35c80b713d911ae2cd800f02d60b9c38580c90b2654e4b0985d508d6134cb2184bd004a008c438886d0696223cbae939d2abf239c5ef539d8b261754b2185d910e221a443684191d1256bcabb88370d7202dc1ab488f8b26584caaf816a88d7134cb21859b2546223a064c59b001e03247428593097a14b4b0987470e16166c438886902d60d2c24e92b92da2590cba296390ce61ad4359954108d64e72b68c5930b0a347ab44d62515f95506b44887110da18342b183b92a815a26438886d0e5a15840d483b90c193a162cd800f02d6230c2c984bd0a5a584c3a3870b0b3621c443695552c8658e4339860d077206a4398872d2aed0326385859b01923a14007816b0b26584cb2184bd0a5a009401184d310e221b4173834b2d125b4420c88e717be19ccb9856d1ac8621c443683c11d121804ad786b3106e55dab44c5932c2605acb2184bd0a5a557e26987630e5219ccaaf530f944a1dda896c3e11d413a162c980c90b0a12745878af12da6)) (q (ReplayFast.packedGroup 6 0x1d8cb37800b0b32197c533963b01de521c5878b11156a2b7c3ae835f1a35521e24480210a665204b9882d7006e158c354906f8d5611ca3aec8ad1152565cb1a83e120dd0bd63a9870b05ce050c06485332c2612f400585990912184408c80ef004e58ec3ae83fd217e213441b82f5290d58ee38592b505f249fab1acabf1a2e2ba23aec2e70dfe584c0648533028612f42cc86110232009cb3780ef0eaa184c1a585dd16221d74af7cb0f1e9e488e5878ab524462b7aae4c5792aed1d7629986630cfe009c25e84892c26239c16d94812e6211cc23780370d560d642b187e9161e221452f8a211616232cb998b0885cf0324173875d0c8a5592173c2e70b261bfc25c955902d5556e32f949989a659523aec2e70286032429987530eba002c3ac92dd223a18ec322946d0c8e164c309834b093a1844a4c955927b203cc01980312b922074b1d8c452ab654d4b8555d7ab660be413a9686a9330b9c3a9911d0b26050c30880c90a664b743ae946d06962d4c5b884c32cde1fa4404883b04ee00dc09e95d685cf0b9c3ad82e7019251b42c9814306961bfc38584b902d65d74b478a66911b57bcb3742f584825952173c0c90c8a2234a36861305ea0b9cb77848f09162d4cb37970c85cf0bd40648645111a51b42c981430a660d2c24e816b05ce58d4a4c8e3914ce03c40078305048a0efc1e497652ae22c1c52c8c672afe5db2533c61114ce427c18395f0a93351b4124973910de1b94b47909e85eb0324322888d0c7651b42c981430c260d2c17a848b091e18443b094992ddf2c44587887d14b230acb68d7731151526616d8b711e1609dcb7142f5819251b4299834b02d6520417f83c1077e03c417a488d81921914a3685930a66184c1a5870b0eaa12e40b582e72da25bbc588888d10d60efc1e488ad14de317ca4c5739a8da1e44af7c5fd2bdd5bbe16d9481050d5b4625c946d0b2614cc122888d255a5a3e078800eac471d2426255998ea61312abac2770f21551eba68b20aa4f52041e14143819214cca938645028613126afc8d919c1050e06495270286357c3a486650c7e2e0caa3848f1e1e5994ab45527819214cca9384c52aea0324a938d5f0be61704a3695472b3221d43a896232e02566aaebd70b2b4311cc44a846cab3355d4064946d0286199478895992ad1551e06485f70696551aaccc0c90bea2d4c3c7824902d555d6a9380c90a6618ec26255278286357c06485f50be61994299834b0dfe1d243ab95271e223c3c3c59575097a588cad05575819217dc1a584b928da551eaf7816aaa4f357c3a486ff028603242fa9526828703246af87530a66131431d864528da17042dd875d001a1d6496e874d0be6199424e8f0f0286556412d95472e72388cb8b5547ae2e075c88a82db050e56641e496ee828703246af87530a66131431d946d25ba1d742fa834b16a62dc490b8f0b0fd220ec12482770cf6050c8ccc4732e15357e6af977f093a4664aba5365854a5a3a8ccc0c9233218fc6af977f0cca0d2c9b2954711e22f3cacd874b2e2d551ebbf8d5f0192466431f8f0f069614ccb68800d26ca096c3858b830be6305c14382d70ec64e7670b959aa6cb2e0c2fb9788a3335dfc06486131abe2c3c5888b0d10fa29646158de7161540ce09785669abf03242998d5f2efe199426287472e493cc69ce8b0a9abf5dfcb6880c90c2612e432290332efe0324322978b2da218ec3238533069612e46af95d70e9e46645e2976126ca3cc2819c6652b5a551c68c9032af170d2c06485f728da5e2617f909eaeff5b4466e8b52ada303241a5816b0a6612f42fb946d2bdf299cb68909e94cf0c1412283c6911b0bfca3c40c98192002c2cc848b091e2234af78a670c0d5b9e622959aadcb0e14b6156a991ca30ec44c86b6ac67173485055ef918622ec3078ef72b8e0edc9364a67ac665b9c064848b091e07a4446834b14cd4cb6ad696e5168d299eb5495ef09161664996803114cd57a671c95e8ad5357bc01880350cf612e42cc85cd2d5157be33297852efe57bcad0d5a1001a002c24e8b112b5a1314acd8023004a0bdc0ea927f079222ac5378a17161635d47898b30ab4300343ab874903fa56849a4c87726915dfebc2848b0b32002c25c977eaf0f158440c577f8c1e3bdcb5196a91e3249b44498899004230ecbbf8f012e955e1633997838cea00dabc0c2f910e55b965a18b01166a5b945955753aea62c92bbfc7512ac95df6bbe8f13157d5df6789902f154d5dee1df829d08dd5cc638584b7059b52041668026ae430b5423956e7911a0d2c064800b0b32122c24781e92c665b9c3a69720adcf1d4c47196e7098a008c78c860eaddf2b546b58ad0adcf5d0444c860f18763c62533ca670c1d58ce064963311194e86624826927415a761bd96ef19f53c56587887d162229646338b0b1e2a2c1ab45d26d2d39223644680c9091656f62cc8606a9372a8c81d8a88a143526c35a488d8192122c2cc800b214222343078ef72b79575e24e8c212d0a59f4b3c86c30f3e575c3794d5f893a5a2a446c0c90916166430790a1091e07a477b834b111a357cb73849d0cca551cad6903310fa29646338c2b115623347258f132d095b9e0058f19022649b43b2973111d25b9ab98c673006e0b44b984d5f86960324850859909163bdc24781e90c1e002c9368f190226) (ReplayFast.packedGroup 6 0x33761f88e892c7105ae508816b03a502ee93580bb0dae1d540648cdd0e2a074433286d71842106cbb580e907f23672a48c3892921337636b8a5d19ba1e32a3cc14b28f149ae05d86d7019249ac38a81d103920be4a54933101de32bca0a861109fe10dc95654a98dae46a49d58036a8f3048c02d526b81761b5c8d493ab0eaa032436b926b0e2951563f49054a4d728443c687910fd2232c20d803724d603bc9cec871078d49ae27f8a11006e03bc9ce860b24d64fae93c8662a353202c8d44e91ab4e3a429eec63d2cb54ee69f581d2a7571414404878aa73b03bc0b5942ea40b3bac1e350338c2651b4456868904ba40ca895c42d2e4102eebb180ba9cd30f9c89540bba40a02ec2c980c9273a39a49d5938f8b864e3c2e453aba8da0744a2f8714a73b2c3c5888b090b264eac30384e7161621f452c8a250d921fe43ba87a727394eae43e8a591856184ca3688a904ba2c2c9cec87d14be288452c8c2b0ff2300469b91a70f4a2c144648297156a3adc2b64e6985f2164c00480f1171601fc734864303a256ca93fd09f28d949ae68483c3245f0a04a3652058176164c064863b18362e2c30385c30b92173c775945f0e2a07440e4926b1695050e5108d3681771d5405d8143240a0fbc17c842b06e64b345b483bf19560cc491780f103a2072404580af04aa488e152834ca40b2c245878b0b10fa297c5108a59180e1fe46008d37160a23242a396d3153a2bc455a866b219a13247f24e5f8a0200da1a5c02527b9050e587875501763a14064814317164814a2f8f151c29050e3aa80bb10fa29646158e8505f22c440648613115a0f240a1834b1cbe1c040e881c91c2a17ec1734e5f9ce649fa1a5c2f90012166c078861105ce14a41a54143962221f452c8c2b0c2622b41e48e8505f223b4433886902861c540e48e690232198c2978e5f077e106c21a88cb0fd255b272fce5f2a193a165888b0f1e9e5b4c9114e698c2214a495a82e79b3a0f14153825481770b9c3aa80c90176557c2bd85791cd238ec0748e85004d39a6a4088691cd25d7c3055365941e009a05dc2e717161d54064920501760be4064945f10e63c5638a85990392003a05dcf1508360bfc587957114be288405d926f83ba5c4205dc34f06ae0e6c05d80b5214148165c5886710d221ac38a86070c1603a490281d10392009c935c4fb001d48165088eb9077e466620d8f15aaf23d3c43f8c5f2bf2232c9f68f15234e432c59e4f15a1962d0a75cc28108310b9e31e8641004e1d5406482e7290239a4742c42b05b6239ca40847305fe48140b9909f077e5764122827524de0d5a734c86710d61c5421581d127550b9e58880c90eaa18f4320802702860b9c1a5d2b505f2074419a87150db21b6cb4d926f2c7a0be41ab42e78c2657ba0b5c2810785050e309886710d61c540e88a1105020efc20d957b083655e466888ad2c6a550446540c984ae05ac06485332c46191c2c98749223a050c30882e727b218ec1a587512dcd299e5378a71142e290cbbe95ea8e5f2f1414342cd8b3200dc077861082d7032416686450a66131406482cd0c7e095c397816b0b321d2c9ce472f81920b343228533098a0d2c06482cd1706521c7428256859b095c0a180c90a660d2c16682e702d6002c2cc848b0c2204640798027027a1cbc5a98b712d421fa413b8273098a18ec47491988e5f127478a42e785ce164c12b80c90a660b3496e967285cf0b34b1780c8859b050c064834b059a164ca3684b902d60b9c2fe8a6685cf03241668257097205ac2c986ff28da1c2c0a1861101e2347ca3c872f27710b3612b87470e961bfc0648533097a166490c8e172c15095e17380c90a661314064926b0c7e0b9c1668e690286166475c864b0916184429995991abe1d5c00580f300620b94006803317061c2c37f939904b6095c143526fa6ca07f2935c0c90a66050c173870b059a39a42cc848b1d7256643ab800d00161bfc1a5861102324f6407980270cc600cc018813d273207f412d926b11ca515444c847104fa11d2935c2e5050e2f642084eb9859a39a400580c91d72192c245859902861844079803100662e0c006870b0dfe14cc935926f2732525a937c2e701923ae431f82cd1cd2175429986ff0e1600342458b830016192c2cc81430c2203cc019803124d604f49ec834b0eaa005c0fe926f295157c613b88bca9531d5437f8e152b3549be435834d24de0234afb526fa1d249fa935cce7182e1d8c9cc82d724d53ae61668e69091616640a186110016032408c80f3006200cc2998027001a1c2c37f86131d721d8c9cc825b161e2c443498acb1aee2b7c16b8c2f050d3ae61668e69091616640a186110016032408c80f3027a0b9c2998027001a1c2c309834b24de3ae45a98b710fd220ec13b8473162252a4acbcdd715b149be308811901e604f401885330cc6009c309825b2b2e239c16d8475050e0d64587888314b230ac9375597962259eca54cacb29522b7aa43c8710bf6427a17ac57115e90b3638586ff05ce032429982cd0a221664aac42cd85ea1c2c37f82e70286032429994871706192c31f83fd217e23c41669613097a160cb3785990912197c308856329e5521e0a180c90a660d2ca43802701d204941e08871060a0c1caf88610a90f0b9c06485330042198c17a86ff0286184c1a59613097a))) (q (q (ReplayFast.packedGroup 6 0x1b6436d93b68e531ca45655711873e1d8a7f7c7091fdd52a60408336969b164c5a64e2d8a7e151c5208a1f18012e3e43e8729073e5c443b18acb0dae3a1452c8c2b1c5a106c20f8b11171e21a443885990b36003c0e192030e2a33ec3ca938d156138b6465973105d643125c7ce850e520e7cb8887631596296461586d7083638b44649621218a0dec9c68b8f0f2a0d94809871503860854007834d01322a0a716ca5918561b5c3328e2d156a4e346ed87950c261c54303860b0386073427f9733001d2e3e6348c2b271a2f4c3ca8b8e9c5b4c2ca5486131c595cce0738026ae63232c862902d19eb29646158c5f07ae4e343ca8cf4ae231ca41cf865f0ec62b2c43e86931d0a29644658c2b1336106c20f8ab5162255a456f82eb07ae376c9c686650c261e54b88886d0b321c540e19122ae233a14303860b01a60eb411997110e2a517c02992ecae23070c10a821f24a60ac40a28053006e1404007569d82265a72b77c4cb180129768e4946d222d0e7e7428a5d073e1ef436b87150e522b2c36b82f703a21ef40e4943d09fe009c28396ef119a19948159331001e182c70a807b024a016c1a28330addf1b5c3de943d0a0e107c007859b0dae1ef4a1e8e1505ee13fc0138507001e039c03d805b068a0cc42018adeaaf3164c0439578acf7039c305562d9202276cb3d4cf5933a58b41d34a5d8e520e7c3de87551d0a2b2c54e86d714ba33d2b73c19f23c15a861eb82eb074d33d667a88caad0f0d8c1b68a7aa0af078482b4a5d8fd229743c6567b89c2138c28c8572aceb056c5bc439f96221ca41cf8b0eac830f641ed83a120863e721cfc87d0eaa2a745848acb14be288452c8b0b185617743fc86c91802469ca8e88c90a8e0e7c45688ab0a461e9c21389011f3a27fc3178670873f151c36487f9144a0e7c1d08a4d0efa410c242963b89e227348454e858e0e095a394c0bb0dfa3a14394910705fe58ec5878b1101d21e54b2086652c3e596e1e483a4ac3f0f143c2961eac8303a4306877f0f0a58d4738563b85fe03a40929637878258d620d95aaac3f183c4388db4aab7505430688710f0a0f12394ce8501761c24aad865f0ec640d429585370a623564306860701de166426985630e524cc2b02c3f104f20efaaadd6051d0a02ec37e87630856587c3f1852b0a6e14c46ac82ff2ab6181c43485992ece448ab17ca250ee9581674280bb0ec6587c3f180230a5614dc29884192c0a3564aadc2ff0c1a181c07788690b320eecb1b955aac3f09e4142960585fe0efcaf7c41b1ca13a1605d87bd0eaa1f4c3e887df01d23a14a6fd48128f30bfca6f4e85aec63a128ccd46d22753a160748e85256a58f46ce4e85a3323a128e4d46d1a113a16074884310820bfc1e092a9023a342435c8e84911b126c007416bac3e2e2a05dc0c9017605ac36b87152ade4724a3c9013111a2e0c80683ff004e55ee27f9758911b1b5c1409669111a4032a3cc6d70eaa20dc508878ca393590445d460387fa2e0a0b5c60302d61a4c05d91c92aaa2e0c1fe8d2d10de0f04078945ea393180c0b580bb0c7e1a4ca3c945e8c0702ec064871502d61a4c30181c3039a2e0c45d955511860ffc01391c9001e51e66198b8aa3931664abd84fb0d3a1c6a301c16b0ec517ce20d909e82d705ac05d85f30db61b6400780f12c7a31322f9c16b0e021b6c36c886f10ce02ec6738755019251e42f995ef1176230c42683ff07fa009c29c8603239257e621b949ca3930f1c8e494f6abdf2e0c2fb83fd213e3b24b1880368be700cc01a800f2c3e03c42f954798db61b64437800f01e22e2c2f9cb832c7a427a0b5cb0f0eaa032405d87152ade28440b581c703322e0c45d88c3109a20dc42783ff004e14e427b963d060a0f1c15894f282d71d5405d80c90e2a55bc50881d30502230c97c9479001e460c2f985f71e3e00dc21a816aa5f30c1c97c556fa6fe07445c15479819202ec38a8ce70eaa074c14088c3217e213441b800f2ae2297c51081d305022844a3c956f2bde17f4afbc2ff078957be21a82ccaadf074c1408a111b8d51e62808563098e2c246008b0aa0271664a54475da56a0f0205dc75d0dae02ec8099397242e4e6428386030bfe17d427f84132ade5d6a809c75d0dae02ec80985990b3659b4282860526620944209878d2b4e206a809c0c901761d7480986d7295251e4b3695ef09fe141412881c70f1a5054013881b2b4e49e2a3cc30701e255045c586112cd2569c27f8505004e51e401b55ef8192003ca54c50709361e2c2af93989b874ae412881a90a0a1e34156881a8ebb02ec3ae8dc31ab20be4a544dc38eba032438a80bb1b8555e6a3685c88ebb02ec3ae8d5910de52a6436869328be34b4aa0526b8db2003a3aec0bb0d26356469682ff295202ec064875d2af21c540e1926b171657ae00795d98b3255ee305860701d213ec013526ba8da4f74b02475da95202ec064957924d6070c3ae83c7077e03c407483c9004e003c2cc957b16211d7699888732a821d7430586110a524ab23aed3310eb955ee27d86071b93184cb91475d81d2009c12a83b9001e0a7427d86070936184c9ee84c72cea21f452c8a5f185628843ae8b3d168637245a35579a95203240e68714aadb184c2738606aa8303c45c5909f07821844a3693dd024a14a433154a981761d8a935c0c90e29) (ReplayFast.packedGroup 6 0x90c007859b2ab6184428297af806e04a4bf697ef2f5e21f2bf7cad318862b9abf6c8e702e6307ab30d66115915ebe52f8a2126ce42c4bc78c5aaab70bf4bd742258cca02ec11287950f863b14a3580e910fa29646338c2b2ab65fac59a555b8f2a22a445586130792556abf5cb3d28462c02bf4c0e927ba556caa0c11d0d71089605d8225160d0c5e27f92b8844b5f1411283170cca51ac12497e90cca51ac16c8249004a164ca0b800f01e20c1caa092f90c220fc428288ed0afa2164bf2c43728ed503675b9698862f164c33294170c76306cb7e8b8b01de5f940074225af8a1994112887d14b2319c6038c2b14be288418b9417281a5054bf5825122455fae438886d0f1a1e443f4860511965f8620d83c6a81b1994a0b940d04a2093c89197e10cc613fcb478610afc3048c07486110a0a003ca01c3072a82500c01b540d8cca5f84a068662afc303a409295f6a9e730bc27f8790a82f1b8c28393ab23520b32a06c4ff0f1e1e44404880b29e621b43084c2f85f2505c013431786965f6c9858b8b185e2be459e9453157a12bc2d488ad062e16c2617c249001e1b9418290552d921fa4a06422581921994be29791044a5f8457c8b3d095e092416c8b71185e5faabefc1eb2d9130be124887d14b2301c30985a910be30ba112c0c92f221994be282252fbe5f869ee802726162e2ca0a80e910da003c128841326421e32befc6c12f22199412482d916e25f7cbf097eb9716003cbf4c6e5037e0c14aa857e58dca46a401b57e18492184cbf057dfa9025f7c57857e1afc25f92bf3c86d0bf259babf2c25d03fe2c045778ac51b0a12bcbef835f10fa06c46fc83c914b2297c431900918d23aa44e39049237e243c48b97e38026147427257e1985e2b746958ab2985f30bcbefc28703563612112c0c9044a5e462bd9790844b5f7c10f8225256d5f6e1fb82d92fb55f7e17c92b52fb6009c9ee80e926162e2c1e297dd84a2003abedc24903960a1abecd0e9117d587e17c92b52c3d5f5e6738aecafab427c8e44f3f8dca0c1479f57d382621a2abe8d2b91d0213fca4057cf860e5502be6ca6f21965d9e2109766af97261c86557c983fa0d32be3cf5716ae491abe2c0bb0ec151aea36946aab6f091cadb57c38c2651b445682490792328abe0c2f9256a5e4abdfca5914be30ac8e68a21248e4d9cbcc46099a124c2c12d91c52d5a1822bded2b505f2106cbc95597ab2e1bdabddd3892f731efc461540591ba5012a9dd7931d7e54eabdbd0e911855ed60358164af672b3cbd8c3db1f395ebe0268334af5b2b3cbd5cf9d22bf18cc8af57a99d8a4d92bc9c3c1077e03a4bc957a798564734bb357a599ce2b9abd1c7bf2f1a09241fe8b7125f2003c372830527563a44a7983c4af3f106cbcf970ea377232c4018b5b12462ddc4bc82c523755e8620d841f15925e7e17f8ebf2f195e765308a0914b2319c0b093570d1e14649eb428da12e232c1468297040d5e6e3e080c92f2129163718a44af3319a43358b5b16ee18bc1f288acaf2f0784401934caf2b148c37957938492009abc8c7c109fe18f429c533594c6242c52c8c2b07ca4cd445651cd9856319c3d991cd27ad5e3e3608a5f14424d9c463813b0e3e151c858578d97065052bc5c63f2f13236c99d577f89fe14e2986c2bb26194c961f49324a5eb18b497a576d82621a326d8c49d1b62095a9c0c27527015dae6ad86291c3e1dc4a3988acaecf4c9c91044b189621ecc3795765a032057c34757618a864702bafd75b10e25a72baeca5914be319c6158a2125ee20547178d4718024d9c8d3826d0a3e04442b6575b98ce30ac9a3575987ea2312ba6c13d2e73044c0be571185221df2b6ec1b725ed5a765128c2b1c5e55b45d655978b4e0c82a24c1c92422512400754a7967234dc59f544989f65b0a973d4d506a1480e1b68a8ca0270094a534e75a06a555c9c84dd786d20dac53c439f95a61fe456a425b80fe471205dc39f1d0a39d405d825b0dae1f1438a901316762d1456c87ef2406070c0e6943d170613fcac78dd6a4072b64acb8f6f24064452809ce85073e096c3e286d70e2a06ac73a901301765b740e781c3039a50f45c184ff201a563c013811725ce431483e835f10fe296463493019a662b2a973c8c90cca4b9a901c40503a22e0c806425b84b62c3a672cac91aee2b7212dce7501760e7cb6e971119ca237c3498e512ad2106c332825b0f2a30f445988b52406139c43e8a5914be28945218d710eea1b2459c8d651645480e303860d10d221c4b4e4d71967e2c947c8882484b73394742825b1186102420394491ae208549018715001e21b498092ec9ae3494c9ec860b10d221c472b425b99ca19245c188b7039a0b5c38a82870db64bb4a2f825b006a35c2b88c0bb292d5b7673a8762ad8f00cc33a8e3a81770e7c05d8c3d07fe192c0748e750f8a3944ab4866508363a943054e75873e3a143e780bb1cea5b1c36b871503a207245c1943d201a13fc87456c7873e1f3c05d96c69ceb0e7c73a87cf01765b7273ac7cf0c7e33da5c7c6330c62245a1cfc39f161d1ca61e88e74873f1ca45c782f7073e3a14b8883751fea5ce443e4ff5839e1b5c7fa8714ae73296461581cf27220f24b138e850d2639446bb841b16222b7c45587950e2a1b6436d969b25d95cce04c800eae630bdc38a833310ce)) (q (ReplayFast.packedGroup 6 0x1cbe52c8a5f144a288469b8c01234e0a5c2a38d15099204ec49389cd12c634ec0c881e48207040c02b872f10f933562c985c296b30fdc0e582f9065d1cbe52c8b0b1856319c2c9859f0cca5a743fe941a844b072c9c8410380ae02ec71c85dd02062cb4ab98b2f166a2bdc43e8a5914be30ac5128a211a6e30048d382970a8e132409d8d15216225c44e686291ab622b43d387a52c8213c4b8841bb99aa5faa081c057017638e443e8a5914be06ec6338a21167a2d0c58097eb1a6e30048d38d85095e35343d18102837706ec52c8c6716161e7c69241bb95f25d7457d4103852e06242b68d1521525b7a02bc6650176015c3ca884110861f0c76281030e5e2cd457b81bb10fa2d64590410380ae1f0476287c3108621043ca82250cca02ecbe281ff02061cbe2c9946d2392181c08a911d2389040e07e8665098a06ec43e8a5918ce30ac08197eb044322a49c695fc820721f452c8c6714be288461581032be622ac45483d904422c8ca118af4844319a433586290c5a5a6457c41bba7ba515202bc05701762c1a02bc057019208943b386652f8a07fc40f822103762cf45808adb0d82361443e8a5914ae319cbf5826f02060c2417581b1145e24bc804852314561ee2081cb01167a1b046c2887d14b2319cbf5826f14be28844cd8c07095e2b6c3b3881f0bba1cbc59586690cd6040c7b296df1fe1040e431858b230206240c5934d118e200c1d783a7123a040c875472f96022cf43608d8504de1d9c40f85dd0cfe5e44bf980270a4603f47f842218b2651b48e4860709fe2d2c8e241bb90fa089402b94c90cca5f140ff8a5914be30ac5108221235e503430995fd23be297c5108a591856003c372872f025206ec33491610c5218b457c8ab326ce248c67acf9b122d06ee52c85dd164606ec175978f19e9503645688a904e250328d7d4c901921994bc893dd004e518c07e867f14ae19948d7800f0dca1cbc0b680e32142182c2c2886910e2176455a82eb125e33d43608e4d2e1d46be52f8a2114b230ac2ee8aaf15a6003c7cd91cd26ce1cbc48b978f0252316c491422180ae089433297c5235e0884b5b91df8b36182c30380e723bd5ade18495f32da6296461594c9115a0f2400781c105f60cbc1c396588e5f1b949d5872f006d06ee6338b2315ea003c36091cd095e061c6928bcd0f6a06ec8c0895f2cf75b7c48f55f394b230ac5648acf2bfa2b4c68995f311590886be2822500ae296461594c90cca184cb3d88ad05fa0f24b5b84ff004e048c1108e72ad6f0bf42cd8611009a5ada110c22106614df60d5937ca993003437194c8acf729646158613115a5f141e4800f03820bec73982fb0382552aaf9c7b314b2301c5648acf15a612bcbdf85b1021a51ca8d7c0c90cca5e449ee8027235e518e2cd967aa35f19949ee930b01925e44013800f235e20dc41c94558d661ae40bb85d8a35f1b949d582fb03825ac40b690a10bb202049c9472f90165ac2076c8e7183d015e06482250ece199405d97c5103e097402b8b3515a203b4590866910fa296461591610e5e46bc55d8ddb271a18b494951af95a2009412e91af0c2618b430493b517c946be0e591ae8e5f02ec5688b352a9a1cbc6ed8aba81db2b4412e8767103e03b457b887d14b230aca2a8abb1bb64e349928631252551560768ad105b257cc985946328aa2b92af9c6131b2e591c47386ab183d015e02b8b109b131b8c283849b1b123c9202bc0bb0cca089402b80ed01925f14af98d092d925f7c02691c4afbf342498582d90042009406480f3001e5ab40a3813d037e20dc208847507264a048e256c98b264e3aaf9c0bb0cca089402b80ed04ba5f1430995f310fa296452f8c2b1442503645688a90f665b24334866b281a376c1ed969915795b265678ddb15715036557940d15a557ce43e8a591856072c30991af9b2e4e42076c593004a18ec60d930b2d5656ec93a4057844a199402b80bb2f8a0d2c98582d900420094b64800f0b36182c30393d901da1414a3b8ee10afa46bcaf956c98dca091c84a97de8e5f0d2c98597c505b2009405d81cb2d92166c305860701da1414a3b8ee10afa090c39795f2ad93003c372824705f65f7aaadd00914555156bf18d7728aa003a02bd55b044a5f14b6482d900421994bfb859b0c165bf49ec80ed00ae00dca3b82430f1a219c8d78411050e08541108352afef199498582d92fee239c00786e520aa4eac41c880b28021ae2bfbc4112fdb003c0dfc1bf048e0a1ab64c66528c65b2443e546383960b640108025070e239c5e297ed2fea518c19b8ee101155b2652f8a210cca4c2cbf1800f0dca091c17d90552d921fa40ee88cb269a5c3abf1c1cb0b36182c0269626aab7097411287672f8a07fc40f86132ab628bc66897f6945f2cf45808ac50d8212bc6c2887d1bf206c452c8a5f0b16162447d9009180e3aa44e38a2f121e16c43dc806b2fc55fe600984e4afef184cb3f82d90d560b64309967f11ce22b41e4837b08ed1aae0b986ab28ee568abfac39302f611daaadccd12ab55ebe3718507146d556e2ee97c503fe089412e867f06125fcc0e582d91b2e556c14386e304864eacbd757f3967a2c0456d86c1095e361443e8df914b2297c431899b144246040c4818b269a231c2a58803075e5fc609a90b0aab7072c33f82d90cca17746cb8287048e) (q (ReplayFast.packedGroup 6 0x24045ad9019126e28cc5174db18c16034c5648ab305d657ec84988dd15b9164643e8a5918ce1b046c28d2504de15ae80c8a2e875f2b3c55c80372bf60b4cadf8ae2831321f433286c10376297c51086130c92192c6c483af11961c7c9a6813b052e151c2b384af1b0a37e40c491d48acf106c26ed7a10ace2b721d7cb8305b2184c36087bf0ece17743f488c70a96200c82a83af0cd62e0c12e86130d8221f452f8a5918ce271c52b88a5103e177448e890116b624dc5198a2f1592003c01c8db115660bac49785910946132437984dd0ad61ee26d8cb8304ba19243098a63121607fc40f90e903960bf4673832f15ba0d641c691bb2f3a2a02517c6c110fa297c52c8c6714c228244e38c07095e36146928df90b621ee42c590a9003615ac9ab81b109ca028c03743af90fa29644cd8acf15ea42c42578d85026a37e40d5886307520ebc1e4940e8acf305c1bd8cd883771efca0b978d07fa0b64081405780ae06ecb92454982164dca12bc30126ed06ee58780bb160e095c0dd876700ae152443e8a5914c228242b38b0914b2319c2c986c11b624e3c5888c9514b230ac46691cd1ffa4ed4565456798562324466829b145e2324466829b192a159c5884ffd959e500455c4a2f967a40cc5914567a8da09743098c2b239a40ccbd988ac8a93095c02b88cd083623243f481bb2f8a21f451785670a9259f2517c41b0a925c3a2b3ca5918ce477c33f88cd083623243f4859f0ece07fc40f85dd0d8236c42b3854914b2473464a8a63121630ac46488cd05361824a008f9b27162b1a304cffd155d159e31d85930b8647140438ec5004e182416c95dc84af159c51781bb00ae5f1412b8b3d0d8221f452c8a5f18ce28846d890d30b26232446687e908363cfc00780f1060e5f3c84f83c11e1e51b40b591af029a504420c50d38b26141c6c480e90c8e183a12bc567145e06ec2c9805701765f140ff88c9119a1fa420d887d14b2298c62f8c2b1216434c12b91af161223244668c2b0536167c40f85dd192a473455a8f9b22a546be2c982dd235e33542ed8393290211b405f91c4a2a750348a9892308462b7aa06d38b15c546be3e084ff287e14e43c783b9109a5b8a869d46d0f865f0a517c1bb0b265f1405d8f6528da095c9c745678376015c05d97c523be159c58885930c76095c43e8a5914be28845848c2b119223343f486c1239a2ad47cd841b0c76164cb7e91df0cfe167c2ee82ff2f260f2445588ad0f2a449c07e80271b12092484f96ab0f1a219cb60425784ae44748698ec48acf3d942b34a2ba9025e4a2b3d46d2f8230bc01383bb2af2587c12b41bb83762c3a2a4c37b05ba477c473847508de05e40b9817b004e5ea400a82810af2089c0f7803683771d9c02b80bb2f8a07fc40f85670a9228ac58387670a921b048d78b0103762b6c5628d8504de0bac43e81b1145e296429189b92ab61ee28d7c767192a46bc5648ab310fa500617583d714b230ac634899b239a376c64388cd21163e744b8810f020a0c7c0d896f6a35f1b0464a84af1b0a21f452c8a5718ce301c61591cd1a4a23343da91af2f562aba2a4cb2d15f22cf455e887d14b2297c6338c071856271c7cd93251192233414d9287122e28d440285490a825072943cd6110be3d22515cb070ece07fc40f86c1250e2c040dd8ac5095e36140dc81b1145e148c3dc8a2b14624024b3d5287a50e21f452c8a5f14ae298462f8a2114124d9c57888cd192a47346158c0718ce1b042578d851a4a09bcbd391af2ed62ae2943d1df10fa296452f8a5714424d9c64a88c9119a1fa49438af0a7170f841af8d170846449c017810b29dd4a1e20d8c67239a30ac60386c1095e3614692826f0f2a5e9c8d78ab105ba520447395a3194611cc2bc824f280146be99281b1122e40244979181861e16b22b3c76700ae02ecbe2881f2302159c59e8b35160206ec56d86c1192a361443e826f14c22824466841b2cfa422c94389d51656401c3dc4567a302015c05d97c5271646bc57c8ad310fa29645308c2b1412321c46488cd08360a6cb878427250e514c591856711594e2e1848af715a221f452c8a6118be30ac50488cd1b3e106cb4292871642401cbb55287a3be4a1a8d7d1810612015c64a91af10fa296452f8a6118be30ac8e68a2114124d9c466938b15ea2b249dacc8727694e2e46691cd1856319c3608d250f6a5e9cbb597aca35f460402b97c523be46bc01380fd192a2324466880308364a1cb0486c110fa296463391cd1a4a1ed47ce938aa35f097464a88c9119a200c20d91af2716367c56e887d14b230ac8e697aaa7172b24563887d2f4e29628d7c2d9235d4a1e16e838711ce2f1423751df8af65e6a8d7c3870802239c237518181764604580887d14c2282459a81bb167a1b046c2826f0ece015c40f8c95119246bc4018b2b200e1ee45158a311246247c0989286a30302ec5838b0900ae5f148c08af0a35f21f452c8c671b622334bc897bca3031b0464a82f90612361443e81ab14b2297c5308c5f18ce30ac8e68a21141236c46929367119a1ed420d97a72f825dacbc88ae307de4e2a875c7e91aed354e2d885a900da354a02bc057161d3d963e197da8207092497c97ec80af02ecbe281ff0bba015c71c8103165a55cc7b28b2e8207015c05d8e392f8a07fc2ee8103167a2d0cae78f6590fa) (ReplayFast.packedGroup 6 0x601e40a957eaf275a14465557f95be2b2cae88d76a7e312bcabf481580ae1d4c9f8963316122c445858af1160e57443cf84af102a57a45098a2717a22eb469b84e710ee0dfc0ee834d069e21c4a2256338b2618ec60d85cd2c665e4c2e253f1a9aa4c8402b87530af227bc5888b0b15e22c1c3cf84af2bd2289c5848b0b0f3e574465a84c727e2158ac02c7f915f5600e13d828108e555063ec9540a88b181ca228610b003073414357ff970617e43e696aeaffb1f6c0e38714aff7074438a57f98ab6142abfbc8c3187a1c2408a8334afe72c940b08a8cafdb073cb1357eb960e2c3495f8b090fd62c32bf1ce6b11855f7e019800b0a0203cc30857db8502045c0134bd5888a111c144812b17a95f5e27f878aaf2b147cbca57cf8abe156c44657c3a20e1dfc32097c2af8b4f7430557c381c618325b8c27516e15efe0e6903c9e371b2478d57bd8a0a28dabddc50514c95ece56883d115c95eb60a0814b019d5eae1c381c1066d59161c39644aa6713fca9957a985ae11b2bd3cad726222baabd2c0230a6e5c9abd1c59b2f9d5e8636b93aaaf3f0bac630579b8c522be2bc9c13d2b755e462948610af1f3b149d551b58d8218a44568a6f142e12c4534890d13c612bc5e68d130b5216c43da88630b120ea41d38101031646d2bc5c36314a95e265788b05289a2c42bbfc7a3141549fe2fb927eaed7002c285575da38a293c19981c528d95c46ba98b42adc72b949888ad0adb3012c04f56c982f21ae2b5bd64b11555ab63c6886f078d55e60109578ad5721ac1984a458b322912b4ecb112da659ee56f8c43159559065718c43159d58e63d5891724aa0c7480486f10b5943ee3f9882121f62d6ab0fc7ab1aa558263228593117e22ec1fd90e90a6a14acaf9d6a3238957c64319048abbb2e0445f55cf84924be2aadc14d0cf5550632488baaa0b0a0413e82269817316c60554ef89fe4e22a31c083231551565b588c2a84719245c181cb2b193b4e0748ed3185d50763c281a8a837230cae5808116d5505e903946c8c6f007c4fa8636a82316642cd8f34817709440d4405780ae02ec3ad540f8dca06a2a06c35f14f550165a38aef23622b6aa00c11b023a0cc29c5cb0d09ae2c429bbce3311754dce0208070a443162c03751bb91ba231423b8175191946d648b91afa012541447951538f820c5a869c1d5033a066ca79509391b635e2819c3052c71405618283c49b630a7442c4d89908655046464a2f8836234a4eac2a707812136175892e8e5f09041df45f58c8a341c99d88bb191a38cc08b8591aa22471226ec7d7080e23121dad481085a11ca1d7cc6718d240544dc41bb8012022a0c4cd992e91015e5878b0900ae02ecbe28e3903fe06242ee887d0ff21cbc6f5418980ae2c2a081c9112ff1015e02b81890376040c26e83ae82075f140dd818900ae040c1d7cad91b3e5f5a081c7bf282e040c5c1978d171621b4819800e8377062402b97c5017606ec1da83af09bb1efc06484dd2f76008c01284ff2efe4b8c95c8839001e1b8ca9844dd970617d42fb84dc876b28bc2c883b521a5164651787bf01921b042c88593118622ec8e2884d106e048443e8a5f14423624bbf802704ee1e34433886f119a106cb6c4591a12628bc3df80c922a636c43df85911592367ca028adc8b231efcbdb88c90fd21d9c78785910a0a527c3c782771185164643e88c9100632543608a59114a207c4ea81290b222d6a8a9ca2f2f11424e51783b58f7e032446488cd0fd2106c1da953b1b6313fc29c884d11750ed6437878d076a230a517c7bf170619142fa85f710fa298450484dd119a339c517970e89bb0ff4124966f10de0f120ddc18900ae5f1405d81bb160d0ebe5688d9f1b6106ee1d781bb09ba424c869cad31b3e5e92849c7bf2f4621b499890339176094441b878c89bb0ebcbc5887d14b21b040dd87bf11921fa426e886d0b0a1e2c4618af1137213fc87484af1b0a2ad4803c30f198d137646487e9119a106c849930b0f7e1d9c305860709fe1414bdb96ad09ba27562be887d119a232440187e9192a298450486c114b2319c452881f200e422c2c8c93313aa164455c8567095e40ca803c0371a4a3614169826f2b7e401a849d30b1716415679f800e83771efc3098b830c7e21f45308a0903762be459184af0d0e37e446488cd0aca16143f496152f3d06ee43e8a61141206ec517c63f170609743098767114a207c46488cd192a200c67390071b3e422c5718add126627545175007959e2b245639007251248820c4c189161d40ce63389b9236a1bda081c2d90f7e505c1fe8102831302ec02b97c503122c1a7fec0d32bf536c66738ae492030f2c1af8444831319940c483af8f7e03242c986451a12181c461930b1176471427f883716965ab41fe95ba83132c24360978b10fa29643df8189075e21b42c288bb118626e441b8f0b0f1a13fc13b97b7004e0ffc2b5cacb05d62ad22b3cacf05d62ae21d7c87d0d82297c51086650f7e1d9c452881f0c0e0ebc27f88cb0e3e4d34bdb8567052e2ad45828d851a2a06e449989d50ad50626bc587bf01922e0c0c4886d0bf23c2caf8879083772e0c3df97e703750ebe332860709fe14142be87bf2f6e182c069930b10fa1b040dd8a5918ce266c3b388a5103e1fa4463854b10065ab41d7866b1b623614692826f123a))))) (q (q (q (ReplayFast.packedGroup 6 0x55fe36b87bd0e1e1c44961d61322b5439e1cc88a29973107c65c4c7196222c240798c7121ce23bc7d850e781e6294c638957f0dae1ef438787112c2607440e4943c98e303cc565911518e223bc9614c719596294c5788b0518e21b5cabf4c718c522b7c55a82eb083e35dcabf8c710fd21ef487356f18dae1ef438787112c2607340e1943cadcf07245dd56b1ac26592e26192670f214b0e43b92c2aaa71b643874be1824e05040c14a53962203cc5f08a53289323945f64fb591ca174c7da4a539612294ca244fb190ee0de444e4cb987a20bac7d84a5399720dfc5658b0919720de4b2595532d622b945298abb05d65a147d856b18d8232e41bc964b07065f2caa9c37f15922bdc1bc83832dcd45ee1b0917aa6df5ac454e4e9d85ba08bc118819928ca076423b82831d3932e65f080f311c232e25f0cbe126de4eaeaa98b2aa6df4eac5f08b3d15f22cb4b788b3926de217c71453ab97c24eaabedc3832b353ec61ae806b1f62432a5f0cb0517c22c228dad7f106620cccaab97da97c32c445f091b4a50b0bdc2cd8599250a35ac72751b5a36a2b2a5f0c37f10ee03cc5f040bf91c603cc5f1838b10d2228c30586070bae02fc5e284ff0a56149427b885310ba0a8c40e57f1809a045404540bfad5602fcadd814708e15cc6bf883a897270ba44318b93066146d68da8b06921312bc48454758a6e14bc42e4d898806048cb5540f380ae03cc6c485931c6e191444985c51a12170c08a80c916d65cda82ecb07156a2b7c54e905d1615513655d8797157d424e44f80c70bad362602b80f31b12424c46b863f1af2550445d87c5187a4ef608b811d1c7618342a786b8a12703cc02b8d890eae566c742c7571d0a21dc1bc944d0b36166400782f703924ef4a559731010230f2733cd790c7e417c60b8ba10a6251d4b934d8980ae03cc6c483831cce2c1c849981516113dee40f8d5f11b23dec3ca8e390d264b7ac0ac05701e66054c0cc7ef2e15605640f8d5f11b23dec3ca869315e21b0496f8b04a127015c6c487591619242648485a89b1303cc02b875f11aa6054849863f1b1222eac0ad59b00ae03ccc099815303258ce573963315a55e9646b863f1af222ec874852b0a6251d4bd2542391b2508c64b4e6791ae18fc7c394111ccd6066c0c80f300ae2b2cc0a87ef20c1606602b80f330262c32839d59f2e4d342ec098d5f11b20e2c82f8405192e342c5c19073009f0a0c903804f065d605e7718b24b02b0bdc1bc8d5f11b2325c29b92b105062e0ac09c8d52a262e0c3d0544d8eae0de437e8e14809f013c04548159f3a232a079cb09102a03cc02b980f289960463ab92dab01f1d5cb0556c588e211dc21882e0a88b51141a65633883e56aaa24cb0d09ae58ca665c7ef168d320e3f78b30925300ccb6248878a6e1f9a33cc6db0cf103ce494859300ae21dc1bc82f7110e3a143ab95790dfa404ca36802704b6170c44985d101e61054a24832e81e7164c17b8379202651b42e185d104b655e40138c8303921c5429580f299070bdc1bc88772422320c04f46fd8e021bf4b98488780ae24a440a888699070bdc43b8031086607f464148879996221c58858098b2618ec2e685c2910f221c5834ccb85ee0de443b85931e1a42847849681001e096c03f8ccb28d924a65889809102a1774494580b8a9e14942bf4929b0162c3434996070cfe2b2c58588c91196467c7168928b0172c34c058b0ab01b48ac622580b8f321a4cb698e030ae22c12c04c0571e2a5132c03c2fb27793c5636b8e8510ee0de417b8e151fde166c78a5793ad36293ab19c7ef2f25569ead384389aa306ac6a8544d902a4eae9c58b06910f0de426b944d167d20565848b111596015c40a88872c66164c3ac8753222a428643b8984910f015c3a98b0700ae205444390a127562b2c3ac96e72c961b04be5ca9d15be2ad41ad82eb1b493e1e2e98f86adcf2a6c5598add14960d6c20f97caa757205402b8753110e23843ac916790ee31cc1bc89850ba6166c2cc9167274d4286565805723be1d643a993ab0d821d648508a9d15e22a0c55a82eb07ae5ac61b08da4a1430dfc3ac801702f6174c06780d121420264320808ca6fb12bc60882e9125e284c4ef8bcd26fa16b2608c4af06620cbc02e81ab18214eae1c58877130a5634b6a859b0b32459e9428d6b8332003a443c057102a35ac4438895108220dc3a98759159644544c2886d0b3616649d5878d001e5ac4b738bd901364a126b5c0570eb22b2c88a8d6b1596459c58291b595be0f4420f91b515e1459e02b881507161d643a9887719520bdc4c285d710da166c2cc8e4d09a6459c28288092756210c2b1516785ee5354b4a498586f226126b5c0570ea62c1a4c2cf0d05ee5c0443992110dc65a6a40ac0570eb21d4c71c88151126238c42088e1019226145698aa5165a2c8c59b8b3d15ce1e7c1e892c7262235ac55e8a75095e242c57c9167169a2a2a4c2c81500ae238cabf481596122c4458587f92e16015c3a98759102a2c1cc038aca81e73e244c286430c1a5b0c07981471889601e88a838b289b21dc3fc82f72ebe287469b91a703ba106c6414b57a89a2d5c78955e995e22c1c2578b0b0f3e57a453796d31151205602b88150b2618ec2e686b30b86210c0644815902a015c3a9980715a62cb459b8af9167a2b9c25783d11ad5) (ReplayFast.packedGroup 6 0xbfc50c46039176180c45e53fd957a2aec9fe8ac4af874f54ab25069a0d22a92bc7c50705995b361a58886a7ab21ec68593d52d77235494f86490c964e2464688bcad2f0c1c764909f279a016a9e5c87705fe0d449e58356ac770d441ab838303f94f5655a8b1115e25b4c5848b0515be2c1c68b86c114de285c4f184af1a26358437b87b527a957a646688c908361fa479f531f8dc64c7aa9ec03101de182c30885291dd20d2c33183c50246500ca11850b001a0952a11c5072fb948ce1c588e510ee464417b94d5069e1a6c91980369ccf3b14ad146099596182473380bf0cca508cb1054bb8eae41e2a11c8e127cf1d4c7d84e678c1202fc3328e672c413a66b5d8ae49ccf02fc33288e1258a459cb8b46098c1202fa685cd0b161d11ee36b847a9a1712147338b091d32342cc1780be9a17238c68580bf27ce19ec5b98ca9258a175ca2794232bd22c429f3d3e7017d508e850886d2f1d4f9e0a7814d1889342e80094352846342a74cc0bf0cca2abc74c8c7b15814dbe17493e69d3344543ac8e989ccf399c56546098cca1822930d81521412e4e6038c2b172626e2733ce67017d439e988953d115140160ee93489ff352ec8504f4d91ce0b543de880b10a9121658783cdaf86199418497e9079a121456986c10d926062242c665090a2c2436092611e9a2394c1a92da9e9b1b0465acc7b1661121633296970cca0c2436086c92c423fe43a990e72cf223321e6cb0915965f0cbf486650bba0bac7a6863f11ae22ec45f8795079a4004a1a8ce7182e143c5788b0d160e5744585919d095e32d45099005090a132c51188d32c765faa1e6d36f15be0f34586536f91ae18fc45d87bf15be57444674f4daf865fa458883090cea19cc3328f4d26de5b34c1b980f160d60de4728fb525b60e54451869b002a00dc168847518ee08ba9b7c3091e9a2bc4046936f24c32dcc583408d91ca3ed40bd83970ba61d6400b80d1019e026401b808d05aa10c4930536f87ae0bacc1b875926de2a0ac1bc6e907ae0bac1848a83002a3a749b758358eae2fb274ec3951d3a493ac19cae511822a22c17c66530613a66471839505ba3b7433d814f1d3160665688ad530321d4c87357e996125f0c33297e9305e60c663d8b0cb05f2b2c184982d91c660ae9629114b03331ec56b57e9afd25f0abfec27d10b131c63a98c70afd32b2c733c6651e9933867338ce0af8702fc58757a180da18ac2d5577b80da16aa48cc7ff12314abe89c92aeac1f0464b07558191325602b80c8772e01117646b845c8dfb1bfc37e4d1f860e347aa87c67f008522e645c8e8ca89f100ca274b7b860a2deaa45c587291507a628381e89afb21e46be526387f2498a7b6d50f1ed933e646d95131cb61e824fec8df13fa33e460b56398f5a58e274ec8e71d393b4e7698026a80703c4a014a5386e6294ab54c0212fd1583e0bc96a8ab030dfcb07445d8b9a117237ec6d50df952de216977a85cf0be41734cdd860a3372a51c1452b014a9612892a4a7f3048ca5b48b99172528a350c6a127f15176012945ca89f0084a274b7b84a22dea84cc2f92131018e184806283c71b340f1573d8cea5f0aaebc0252bad5cde2e09736a877053ca1d571d8b325c72a80c00d2a015476364951ca80f239ca034a6d85d629b27dfcf6d1f7d518e2e7946283d31b8c0f456b390f25cf2b0ac7d72c2955ae17596b29e873d0c985551985f655aa6bec6e11af950fe1bd9518a59b164ca1f514586c64512931c2f72599116622c92629e4f1b9479344dd91ba1372bb0c6db2ff933563228cd48a27144cbb056eb90da5baaae2c3732b895c7e2ae84d096a321e45a854ab85f652aaa18c0352861470628991c0a57b170495e4f4b8daa3d2ab81c13d2e0549ce2459272a5530a1495450a796ee245c5ad81e311e51fce3e290a683c71fcc0f18720ac671ef4bd05541807a5bda05fd541017e5c7ca1a8b0d303258cac14c6d70f8a609e38797dbad621c42b8fc0bf2fb6550446c971eb04b166c2cc98230386003ac11c86d0b322eeac10d7f10c15607e29587e0afb702fc07993bd10ee3ec4bed889ca77b18fcbd28d7911760a147338e55277a103ac0ec3970bad5bc63cb92deaa8302fc07988d52de24cec31f9540ade302fc673981311aa5bc431f8d7911763954646811d022e1ae42bc8e3a98e3235485f87cf18e222ec36c8b83050209f4720953910b95bc605f88d5258a604cacd55418c92192c5c18c8d117a09f4860d0c110b9365e2eb889a98e355043e790e094a7073c9c88463046102fe52980f318e25bc41c580bf11ca3ed4613886710d221ac6cb8bc50c7a181cb0997c58a561c3a6cbc32f06620744bf897c4817f2c440798a5318e25bc41c580bf25662bc443b92e10dae60548ac959c9727365c5c9581b839e4e42c0ac6d71c294ace0e492b2817f03cc5298c712de20e2c5f180bf10ce36243ef86632de714cc38756f1962231c40798a5317da21dc1bf88a111ca2dcc21d887b15e25b4c5658b0d160a2ad4b798a6f14e6018c4c38a091d62467c8388923131e175c0508371209615c4877868e98e331c458850e7ade255fa65cc5d321cd31c663880f3197221dc1bc82f71f6245fc94288a1236a1a9430557cb91c23ec265ccc7101e632e48bfc8770ba645fab9cc6b92e72183265ccaf115962b7c55a8cb91505)) (q (ReplayFast.packedGroup 6 0x4c2c5c5860d0a0a60f2c23c131088d60f6afc983cb08b4c2c5c58d3d001d610e0c386032845610638982830e1d60febc780ef2f4660f6209800eaf1f00c4019978ead8f074419a564387323bc2a11c0ef00620bfc21b93cb078e427cbd183c101364f74aec96c3001e508c0cf96c7269235e601184188c07235c31f8d790c064f041ff93890a622e8435c86b32c86174c0be4d99949e21cc6cc94b4b07701ac18f5839804600843f35805b00a2be2979c30701e200dc02d89d502424bcac1bc5370fc539ee1ca88e31cf560d6019803101de003c16682550a52549ac17c8d911724f02c12c2d303de08ba85dcb3d21762cd269ec6db1a7927564ea83c4b033217442982a305bd605e45688ab2e221e7caa6514d860a4532c0ac8d52589604e5ec8c77188939e61c18e78a7c718449f1860a8b07181c2b186490b05603e0d18356a79f0bfc21a93ceafa31e5c6c757c3918614e49c4556fa89a2b02a77c3831de13dee38788c3096e4e2279cc64b170630f47674d138502076a673c28303b528a6151822e92770a1420c46818a6a131218bc6812cdd061e58281871452339c5888b0912762c1c57883171a262c2a18bc31714513a16434889c945324ec5838b0516122bc40c38b0d1ef64e2a49dc18720025b4c43d8d0b16e624ea369c6d3115924ee582900116222c2421d839d161a24ec58586c90f32379c5388a291e7235d4ad582930cd619a44d3493b9d0a53bc36b8b09161a1fbc4388305060e24ec00754efac6a28aa970c8e317d90c5e43d8d0b030e0bfc2158a2b0f820c5c43b837f06a2238c654931f001e02642eb5153a94222e2869c5051ff34cc43074f3b9fae217249dc5071276441c0748c330c213a1679d93311d093cee3e383169277141c6ef8f110f151a1636b887708560bfc1bf931f22b20d3c0078e892fa20fcc8834187960a2c24578893b16161a145888187160e344e3cf8d12830f2bc4342893b030e3cec7fc50a1839e559a7fcd2e116211a16584893b1616574443d8d0b030e604c3428b0d160e1e5c1fd86c905f20de419781ab0dea284c5118e51176a106c11992c092772c240c3887b1a16434c49d8b07271621ec685915305f253bc4368ff92141434e869956f0dc65f0a869c30b30261b9486957c3801e166cabd4ee59dca2bf2b35d817164d54be34988d0a2a70be437282512f8654bc404803701de0f148a992b49ff31b8c436886710f6342c007966b086a3fe2b35d7e928ee0e3c37182f9006e05ac282966b2ace540c954969b0f1e0ec4622566bafd200dc078886d0a0a18442a994770eb20e3c37182f92cd64be419887832d36215c1088bd8acd75fa401b80f10a0a18442a9816b28ee1d64954966b10ae0ec41089348afd310dc04e8c44af87202c127952eaccb4e040ea828125f155ee1fd957b2b9e003aabdcb8326fe1f2c76950d384a2002417c83fb258254641e280e916d63864b3490d2aadf0be4a77c87722b24c7c00752df804600843f152258dae0be40e480baa1cb00840e88bbc9e771d4c43d8d0b06f221dc45085d70ea60de49598d2f0db221dc17c8f3b039e4b7c9084f3b8ea60de4959964f1e2b01dc007493b90f6342c0c3868505f224ea742c6d70f8e13fc26193991baa599440b861101e259b2638c757071e5162617c2f9256a4adc19881d10102009a524c7c7185d24ee36b837910ee60548ac931f250a24ec3a992b3001d24ee43b88ef1e2a3302342c30b07f60be41bc8e8525660cbcab78c3d01d24262185c6d70f8a55bc15cc71501921c420c3cab515be2c2415c887b1a160c2c0c387e92ba21fbc586875321c9061e5888af1160a5b4c68b8a6f13c6232446586650cd619a420d84212f462d6c866945f2ab216142cc85a9001e12840c388f68d0317f41e1430b857231c443d8d0b16125f0c55a8adf160a21dc1858a4916161a045788adf1bd619a433582ff10ee2d6c493893b0d0a278c4a08a1f219a02549128a83070a34dc60081dd09920d4c47b809928be061c697d3312ab11a163358c71161a2b7c4d88a41234e106c6978a9d06b60b04413882b0f3a1a1479d83df2de9292617f86d70f8a4c7ca77957b2cd22e0a185c87718e22c345828b0915e221ec68586130c4e18aca778b0b2fd237ac335866924f60c2c5ad86818842469a185c6130cca2e2c341868113c61b242ee89cd203209741ee879d2bb220a40078a3f1492061c512890b21523c6c22589570a260c2c2d657e98c56189c5208deb234e19ac334868108422d6c93d90190f3a20a2a77c2ff0dae1f1498f900d22b253bcb3650e59d9a354c3de90e4af871fa463886930dae1f143c5878d2c2609241288b849a5f0bfc43b875707060d446978099304a517caac4d2f87064f540f782ff10ee0d4412b94111a5e4f14657945f2a3e5d9684f8254a7ab21dc17f834ea5bf0264a2f4d538ea611ea458c3e1089626bc4d98c2b148622c434088289a5f55641c1941085732ad458382b915bd1a360ae868885732bc49ea97c316122c1458686c10fde15c496f87950f561eb415c8a171a5e354a15cca05148220ac15c868d0cd619a45ad976524f51a365208a052fd21a326a9c4af0ae21b0450b89e3130e27145e68dfb09ca06c42648d530c2618ac80c88c3122e24441e488f328c2004aabdcebf2a762e0cabd57e991a2110441557dd90ee) (q (ReplayFast.packedGroup 6 0x1c3c7bd95db1d3b35ac3a04e3b8c1a38ec29397c49d0b1f143f992c30e1d366604687490daa540479c8b8b001e57643ed8f7a9a5b326c01b4cb991c21d6465c4c9b87064f3a5bdc0250c7a505249dd4771d8a1e3a446ce91152520e6364877683135d1c5a340bf8cea60fa05ac307193502360c3887b017e061c05a88e10312023417c83ef07160cc421583ef16d211c40bd97f0811b0624215808c8d2315e4339885b05b611549ee86b8811b02d40c392a303121a4401a8031011a21dc1bf8b7b18965e8c04f47e591c20b6c9ee86b90c0e119c7424691816a061c0c488e116e60f3443b82ff06fe3e1c625834f278a4f221e6c8e10eb23a7465c8014831302d40c388e1079a48cc41c818888330be46ce83bf01d203c49c08e188313106405a818711c2062415482af055a45c20c4c691272e1a4420c803509aa02d40c383cd11c2062434b8fb3111a5d8a0c4c691083200d426a80b5030e4a8c1e688e10fca223401880352546238443b82ff1f0e2df40c48f0706ae0a9414f83bf078e34b442c488d849e477c94595992d5a03c46cc47e590b6214c14e82cf251643b43f2893b0a5614d41df92f910de21c4182888ca5171f0476284c501d2547c6cc517190ee0bfc7c3835722cf4f141e34691883210d420c803509aa02d40c392a3079a5e8c348955d1b3202d40c392a3079a5e8c20c8031006a48cc470887705fe3e1c588809f2e3a0d5caac82a503ea1b9c24c83bf0c0e0f2430988ad14de2bc450b93f1160d1a4601888e10d224f7412082cf10b24aa46e34d999e7e29140074d2d81d224ea20cd233079a02d40c388e1083220e617c818710ee3e1c8b38379250a4e9caac819d1b31106620c87e91a5a20e220cc187016a0f3491997850832061c95188e105fe3e1ca1180370af24a2c42c82df04fa00841399170a51715e4951942311c23e1c17f949d21da55dc49d917182fa0f148b885fd0bf65724aac849509a520e60c380b5254648ccbc2841911c25e8c9ce883925161a449ee948710ee0bfc7c39559013e0d5c0d181fca73b061c05a92332f0a4e72348c6910ba61acaabbcebb174a003401b84d32b915276b548ec4a73b061c95197a311c221dc17f8f8728464bcc01b809f0af20d5c348885903fa4aa47444419816a061c4708fb1016a061c9519233273a2384a118419083600dc2bc8be5299d1066a1182ff10ee2384bd1809f06ae4f2c0fe803701d23a242bc893b083209f442e539d816a061c4708f86a5e70b7c139827d077d4a2e019983f103948ce05a8187241f23849624ea58c124e743054e0f801a3f6a348c6b92e9a05f4305811d1d4918265c5824b048257aa1e6c0b50ea6061c95188e110ee3e1c73c8fb111362274abf83cd0ce619d43488037086a2df493586091c1e4bca5bed28b2e39182617f88772ab249ac36c80f116fa4b8a1e6c187016a238443b8e791f0e1d4c9519423079a00d42bc94cf0ab65ce431e864127ba1f7c42e827b1c822ef424784bc879b061c05a92a3284623847c3949d10ee5e8c935809f2e3902d60c3887b016a02fe1e680bf0c1219cc33a92331569370e08d847696f723948c8842b06fe1a6c23a93d5053e00da05ac187016a19cc5bd85f727ba0bfcafc909e9af31b5c12491070f212dee05a86652ad20bfc43b8187016a19cc98f95f916f6386c37295fe96fb142c84f8d7896f7061c05a867305fe55648ac931f0c0260f205ac1870c06559443b80b48d0b005411841a7b0822df438740b58d0a57bc0c397e7034e10ac0d386850cbe2e2c17f837f24d602d49ea8c4b0b32003c0cf952c8d0b069c0c386030d0a483c6e1886710d221ac30580ef16f5483e31e93dd2902573cabb842f085a00dcb34886d0dca483ab34c41b17ca5eeaabbd3dd2b9e3a04a43920e9b87061c34281a711ca2e2c9858dc3001d3a465458a8f09ae2a226e1c42b06fe2fb412b875e8d0b1a140d3c877034d2dee5c586072dfa5054907803716f63a441408dc2a94f4f74a0a520f801e1b8c283930b0c7a13145328a452f9e13520d3c1870c0659a458898432cda197cad681a70b32166c00795ef0b36483c30285fb294d483e17f83c70496067c9e5920f27a9529e2cc84d30b3621b434982ff0c1a03a4b4a95770aca15d40138245077e0f241408efd206629bc53881dd143e290c41294a6834f59b4af795592cda59a40c481870c06197c17f8b1130865b0400781a703460f1c1ab984527a95b0634995ad030e125424c86110c0e184c58688a914e2290c56f96c11b1e2c1c9c58aa4ad830e0cb6083512aee4f143548f86acdb0bfc0c386032cd24c7cc24886d0b36003c128966d083657e4282984b97ca1e4a74cce9915cd59b62cd800f030e104c74080e90c0a59b449d934906f207ac942875f22fd612617f931f229a003c07897a30c225bb628295f8acd35bb420d96691ca15bb60c396ed2fcf4f7430197a3290e49aab76d6692bde5f9cb34865f308602d62cc84d310e22e2c0c380b501d21814ace96952aee15d401384bd048a071c1df828525555a5643896952dda61161c293c4816b21c45c581870c1a0f1c998824b0336067c01b93cb30464f542a7809f016a45c2bf3cb8b24d734f49359558acd3061c30186d7308a19049ee91072fce59bcb348d3d0a0e5e8c007584597164c2cc22984901d21814883966cb093) (ReplayFast.packedGroup 6 0x3ce41a5907f8cc6095409292f89e73299c18b886d011a1b8436f800f01e218442ab855b0daa2e2c29486dd10de00d41858b8327124be475d82751d1a3aac752c7510e4e51047524eab8e7e0cec0f9832f1d4b2c3483f905c9c4b14147554317862e34bc533830b0836023443a81f90e6236643a887491d4a161475595ad1dca4cb45838e252c4a3b8cb884eab90222eda752c305011a38ec303861106960eec9a54317861634bc0468875060a21cc18b858514ce106c0fc8d990ea21d243988ea507760ecc2fd81a9117e230c44a828303b6232c772906d16161b0c6084ea58c1a0c143248b83271209141e24e5f899e126a6f2d7911bc9378e0468e3b2a7935c6217842d006d33167bd8c7717721cf25d1c9d52805299eafc830a8b030abc40c4317860a511cbff825111860f140748b6a86170c2cb5d97a3011a1d3443a8f21062e20346cc873b099e07e40074317811a1d34970808d0e9a21d418b800d060a33f401b80ef078e067c9d64317ad765e8c046874d10ea1604007859914ce0c5c24882cd0c22203c074873d0cc60a7c29b852f10ad299e303860b01de3dec515c491001d1606bd194231d8a003c074933118390c5eb5d834b011a1d3443a87410e76003c407910d0b3209540778e3b1dd20f0a185c08d06162e8cbd18a6710ea16041a58a2b006600d466283171bc60c1472f8d990ea20b846b895a10782497c2fd83972b8e11ba72fcba31d1207b46b84de394ce0234998800f27a62d7e2678b5e998b00d41a588750e92366466298370e221c3c0cc853304aa4faa662c8111e7e3ea4267800e94cf3c840464a2b8b0202341858ba306965e8c51598371bc6299c0068305198a1d442688d7123be0efc1548818998b0c140468875173e206415483c70bf65582533ca2b011a0c2c5d197a30b020d2cc1b8de32b5a184c00798350b3200dc71d8a670ea24cb45838cc51151299ead68b0b265a2c1c5338e2e9c770be45d74a6794de285c0ec8e3b14ce4bdc25796ce9c770e540f882d10451378e43a87490e221c3c9f884890a66347c00794811d5528ae2c0808d06162e8cc1f8a2b2d9a5052515cba328461f1c8838a2b01d249e443887850c212e8ec17860991b224922c0c30b011a2e2c79c85811746486400786090e62183407485830fba347c43a84c113ba1d446b88e89077e091401385390aaa15448644d71a65a2c1cad683c907de605c662ca67095e2bc24eecd991d12520429c85550aa21cea398c55b0aae35f2304c08d10ea1d246cc8e851c75160618585830e6227743ee86090b322e2c2c084d11989277604686090b3221d45c587491d391cc6304830b0b062e2cc1f8599011a21d4945460986162e2c04686070c1603bc39880370c12347cab0800e8c1318242c188752bb212441f893f11d4a0efc3a494250fba56d2398c60b01de2e2c04688752739160e46c93c088330c14ab0430b811a0c2c43786df0dc2003c07897a31716427c5c1430b93ba0c2c04684190b065e8c5838731099e003c68f95610bf60f041e38ee9033e4d22398c30b0b06023418b932d2b5a184c4548a7114865e8c01a80330e62166472f93d309351cc643a8d1f001e21cc2fd83c1078e0f24119819f21921fa46f18d708b07023401a803310ea19245c184c5290e21cc18283071a3e5f3c2678e5f0b050c5e76c83172d9910664ee830b011a2e2c5d192191a3e003c26087310fba54ec9e494af0aae14e495a8418aa770c2c04689dd17461f7490c84c11716003c68f93c9295e155c29c860d01d2009c12283bf1d72547e0fc9032a79341540465219806a00cc2cc8e5f0c0d1cc604689dd17160c2c68f800f2792155c306873107f61066a8c84188e6354043a88731243222fc44a93d4aa0321d4a4ec1f91b314f264ee8b8b011a347c82a800ea4330ff41dc934aa0ab21d40fc8d7d13da0d3c2ad96e497472e2c408930b20a9277604689dd2f463c8418589dd27925b34bd1808d293a2e8c90c84d09747023490c88751a3e003c43991df0bf62e8c40c549d811a508ec1f9415a49600da9f8c7410e760ab440c53c9a792134424895bca79316044ee830b27921f74bd1808d24323312752c8750ea207c43a04cc5811a21d468f800f098221cc8ef88191d4a1824b7580e90c0a0efc29c8cc4a7935e8c0468875307e4e76985928aa587484c79f528b89a248ceb6d9213902600da4eec08d13ba1b7479c86491bca3c8279cc08d17163c824eec9dd1e720232673cafd0fda2bea5cfc73d03ee067cbaa803693bb023443a8b9f17162774185858121da21c42cc84d10982003c8ef88191d4a1824b7586052f864b0467351df90ea4324b6d819f2ea945c643a81f91afa27b41a78819070a484a876d67301190c5e32493891706192c5b58249062d2e7e5cf88712a761f2c27f88c32ca618325cfc8732f1a2e7c3e688c29f670e0c77649dd811a277436e8f211bca19245c549dd811a3ce43a88875171627742cc86070c1612440778f7b8e82443439d49dd89a22774007430b861623bc046874917d63dc42eb4e9d8daa134474e8bba861702343a486d510ea0c2c6cc8e850daa3ce471d4e858ab6155c39d4e3b9716181c2cc8d6b3045366639e855f0e810c2e04687490daa21d46cc8f7b1c760c2c7424f7b811a1b5479ccb83290e59ca71dc6d5171638ec0748c3d0e22)))) (q (q (ReplayFast.packedGroup 6 0x2cf28d6c4712e0a11d278cce6b235936fe6df926d2fc63c62945d0df117d49e636a8e851c6a1c3c96f81a6a4673d3c88d52198e0e0322909d54f168d477ead68c2b144a477c77e8e4b175a5b8a8efcb4716864afc59a5179ad722b3a83bd07710f945c636f8b5f006d384e0b78e12a1e752041df50ed82be111a86ac2f92b660fdc13a83c4a0ff1244782506b8dbe21ca82ac3012ac13f7e0f994bc9e731c9c1a94f2986b629e252ec59314b928a62e89642859700dc8868a288487090c16582b0969b17442c992d5010a0e44a0b85d107222d3406488a09dd344743c7911d0e061e4a773c5d122f13aaeb898ad29d4b1c0c0644e25a1aa3352697d46d238933f62c986452c1222fc86a92810b9133764098fde99b713447bd4cb197763f6c0e98025097931d60f98383259e39ba5cfc8d711352dee46b93bc96c33a142488f7a8d3b023434e80c894cf52d4527488f8f2a1c3cad6469f90261e4a05fd401030102d636196f0811f023404780bf0dbe1b8436e80b501de053c4ee40b5811a02d43a692e10d3e02d4b5d808d0e9a02fc36e86e10dbe21bc047867b1e1e003c2ae85530ac203c40b5873f09820d2c0f982df23ba4aa442b469f811a02d43a680bf0dbe023c339978509a2203c0fd873e816b023405f86dd0dc21b7c43780b508560dfcb59800f01e2130205ac0b5017e023436e86d51d4a3c82229cba125c502d6047845316c2114c04680bf0daa1b7437086df10de023c43a80b5006a1584007873f01e205ac26081f30676599444e88ef116e3aaa229c08d017e1b7437086df011e19cc26880b5816a31dc2c0873e816b114c01b873f001e0a9405a4453af0e0aa405a800e817f023422980bf0d3e023c33a888e93bb00c400783070981223e471874d10ea31d4c0e889c8d3f114c04680bf0e9a238c43a808f0fca19ec3f29783101e0b546758e9b0d3e0ed2348c27304a9114e0478665011a21d405f874d0fca114c1828cfd006e053c66d8b9e88a7023443a808f017e1d343f296bb266238ec447880717ca54c407484530cea1a4400785071dee3ba417f8ec888a733142298036911f023405f93311c765aec047888f006219d40778691001e27742488ef706963ba412a918293bb023404780bf10ea1d343328d44911f21d43a687e5006e19ec407844d11c20c2c42d47e58aba158439d469d8a6a588a05fc0bf011e023443a955910e216643008d2f0d3a00c40a783c70826067c40c914a8d3b21d401b824b078e0abc34bc4d11e511a460a6814f2d2d180e45488ad0f5256e2260d765078d114e409824f0f2602d4879444d85460a7c39e430b8d2e1a7444d4189854a0aa439e40bf811e023443a96772ab207e4998408f811a0c2c301808f10da1b7c37086dd017e1d344708189089a003c40686912f45062647088750e9a227436e86e10dbe21b40c4844d94ce003a0c4c8e10e9a180c01a800f101a15e4bd194cf06760cf4bee40bf811a023c36e886d017e299c79040bf8616180c046808f0dba1b5437086df10da003c07897a31716184420d86130ab6155c05f87510e4e510471288ca817f21d439f833b113a1a94450408f8616023443a808f017e1d34470880d0af23a1442d885304fe4f7435c86b30c1a174c3f2974c817f0234185808f017e180c697800d21da06242268749111e1f74215845316f6520483f4453a90e4f72226c8e5060a003404688751b3222740cc819f304613043ee89dd089a114c14383c527ba03a45bd802693bb36640cc8e8519ba4f744ee4189a1da34bc182800d011a0c2c04780bf0c063b9c3a4888f0fba3ce40c48b7b256a1cc41bc860d065e0cc40e28b4a96f713dc6584189811a0c2c0478d2f21da3ce47738749060a02fc30181f90e621834074905508360eec0d481ab0312232c86195ad20d62d8c5378a1716f5432682e8b0ca0ab07e4182800927aa41542a89580a0ff0c141df83c1048a03a43028cb1004d3ce618293dd0bf609141e282812a3d3b9e697808d2a02023a772cb31151e45ec5544e25a0da3b94ad68189115229bc50b8de5895e5df205fce250a0a2044bde933127ba181a047c08d011e1d3405f800d09a235ea5f2c2490f861e32047c0bf001a0234268808f17ca56bc01888191af92f9605f800d011a1344047830500120664864858122e12dee77288cb210a41b205fd33121d9023e0468875011e002400684d124660234185808f16f610643a48603017e094418280ef078a4c849524b7b811a0c2c301808f017e4c8443a800d062f134439d40bfb07e4b0a047d331011a0c5c3a4830b0c062deca53857f011e02fc5c595cf006e4aa492540bfa426003c2838a64811f529c010808d1c76180c018978f017e003ca018141060e023cae385d30d750c5e1858603011a21d49988b7b294e0c5c66297a32846003c3e48507006e204c5324317811a21d4998978f2e92003a185c08d062e5aec185886d0dc21b7479080f11716299c308834b006a13dc83f4a6781e237945c5430b811a0c5c3a6887517ca5274046831717ca0034185841b09a21d3443a8a669bc7008c7734be5811a0c5c3a6887526622f944068e850e761844267968e97cb0c5cb5d830b011a21d43a68cc5085e03bc20d8de30c220c1c007849114cf2f9439d4317811a299c01a831710da1b7c37086dd001e03c45c586110a52) (ReplayFast.packedGroup 6 0x2f8c05f816b0e6a2c1c8b4808f02d145a656f8e2f9b3e2b2a515cfa3100e3c9c5158f2492831cd48b497cb0bad1cd639a935d002a1d3443a889d1a9605acbe580bf17c60bdc63a81f3291e21b436e86df045e4f1441e873f2e3e52d47a3920b1616280c6158e2e8e6b5f2c58288750e9a2f8cbe5816b22d24d7439a82f71e8e2b7c54e90dd24160d9c0088161140a25049dd8d5101591cd68b4935d0e9a5f2c05f87352cae2034407975d001a00dc17b98569c5f2c1c7178b10b0af294452785bd30bd5d765288eff14a221d4c2b800eacaf164c5289657001e0becab056578b2621d436f8f050912133cabc975d0cf6618417c9656aebb294417b985f0b7a5d7239ac0bf14a21d3443a8735062f41fc77f8e85062d1cd605f935d0e9a21d45f187e9223a164c17b975d2e16407c39a8e3a82d702fc1bc82f730b605ac5288f2130ba61862c98baeb0bf5b0cacf8c44b0bb0de46a597cb219f2c148678b1082d70de4c2d935d002a1d3443a82f70c265f2c5f194c718ea523cc12841b02963c8421c816b1ee5616e1bc8d4b2f965b4ac2cc86d0b324cc4c2bc1f92911299e527804b14cd3c1e17b83791e1e394c9a48c4503f25e4c0058f06b0ab523c305860f0ab2556ac29c86d0b32166c00781ed2911614657a95b10b51389e5888b07201e2bc4713969caf971d34be557e9aa122bc2a85d1f50b5a507e2578b349bbb022c09188c482d312bca8540bf817e1d341bc92b2817f1b543a68875017e5fa44709851193a0de417b8c751bba3ea4a0f8489099e07ec2eb80170e1e00dc0b487de9bbb5fa447080bf10623772c28d7e9017e1b543a690e51e9612e42ca80270e1e39b404388970b924aa417b8330afd31d347d8520b95062c146d68ade864f2bbc30f8adc817f1d3405f8fb08307113467540bf8daa1d3443a800f05fa31c48728be311aa23844398e4700a201540c182fd10ea32741bc85d7066202fcbf4841483071d3436a8875001e391c01181832cda20c425e870e8307238446a874d0daa21d40078e4705fa21cc2cd805900aa01446388be330a202fc0c1920a817f0e4405f93bc8307196c0c18127064e175c9c2585180661342ae6c03505bd377640386d50e9a1c3cae6880f101a41e48728875096e00dc00b8027193a0de417b94011bba026cc284169813605a4c28c081018d37766ee85d6a79b427c9e683c0b09f193c945584d823a04f40c05849ad7e009a99fc7ab267d611645f87cd1cb52e7e2e68b9eb0870744013583f836e1ea481c468d8992132c5ae461b8c361a3258fce9f163e2cac30a8b00b07b235cc1bc8bd11760ff472d583594360bb43db86d11371608e9548f2caf5b21d43a8889c84470bdc1c2887722023e2404285d1272a228410a8223069e395cbd680d0b03b1b74bf3c75118e95f768ec81f3291e1d4405c94bcaf5b5eb405f57cf9aa216b2be2ce850a1559d62228447056a59d25dcc6d519022d442198bb8af7b21bc438849aaf4710cc1a657918d8235fabc6c5370cb95d8ea8497630b55552e0e082fb080a552abc1c1f105a208babb2c2110e815d8e74f8615163d5d565e294ff004d5d260e081eb04595d1e1b282ef00be0c72186cc6725ee06c43a18c2b0d8638bc6a39795061a0fa44dc891b1ff6449ab9cc1ab2c961afc37b571d917614c435e57138aaa158435d546787163cda7ebc08707221744a3380d085473cec01a82a31fae214a79dcedb1e755bc620288d911795bae46b88bd1176194c8744d4b90ea352ab72c2f906624adc0438283004d58fe435886f2c7d5b8e0d0886b10e221bc6cc873d10261dfc77b8036a9931b5c883871503a20724a1e8529004d2dc65b894c88e534c443948a6f154e2a8c50b919c98af1f0c62b88549f1f0744388412b8e9641e207fc12b01fe3e3ab63c7a50f4e246ab60ca9906da29fa8e1c7af23855aee0e482b8ad731d446c04e199ce63862b56c49109a15aa607793e2ad2f1f4c42b569596022bf47058af6acdb1b543a3873aacd30d2c44394c8aa03141443388692f7a1e4ca80800904a54abe06e818b07592e3e89c8b8f255d599606e83acaca71b845275643839e1c5ab12c1c92661588e13a8254ac13073c1c6832e8f3b0afc3ce8826a7a70bdc9e955ff83e653e29e9c09b27a557ae3ce82bd104d573e02e91f8ab931b840f68d98ab7b12bc66355b989562de2ad8caf5095e2c8284dc3d12135507e36a941eab432ef40e68026a7bf166424893dea2971b548a54cdd8dba1d4466e5599a6222b22ac0c46f08ea52045e28285023a105aabfcac7109a2ac2abbca9b2abb0f2c51c554f964a2c8455c8df1154154f66928b3085eb0bd457e4f19917e3c6445d553ba33a2c1a4e7c0e7139d2fee115823103ba0d645fd8720aa63051ca5ad4b50c21547e16995b0aa0300cc28293dea3672cf455e91b315a552d62ab849127c54aae0e492aa97571dd45d58efca94f2d1c56083d715ad49b69368ad2a8b75edc874945aa90f147c28c8686a88f39544615425853a499a81ec1d12079508e36b9840a82f164c3058eeb2389500e4919164a7d7447425f878f0a5a0a7442b53d386ee0d4276bc2d71dad4f2616c81cb04614ef600b80c6a75b1b6c0e38710a73b30f401388c305021c42996c3b9174a230a97cc87d17324f5a961c2d904620a0c42b52a5978a5b1a936cabd07ae)) (q (ReplayFast.packedGroup 6 0x87c23b4cbb90de1b7c3708f151975621639e8d99103148b6a6194c72b8a012c916513d8dba00dc5b0913ca8b31b54a2c565d85f65972c41c8d9184d3cd617b987f0a6a14dcc428387310600340e086e1272a3cd496b58878e9e0b74114588580fe165c2e4588385ee61fc29a852b001e1b7c2ca849b099e6206a6a94c6b0ff0e1c79b8bc5309161f652c8c2b11522c42c3dc5350b911496292878aae0b038c30756bf8f8215ec4295639a90210bc23955f3822258e2ae3c87903e61d3c49c557b95fe187c58e55538bb21adaa97c51b1c5524e636e8938aa332a0c54e8af122f62c1aa49c6dd1e4951c6238847518765c12a0dc27305c1464e8c98f60a6c70214977c5cf30b5444e0d8800124aa0c640869112a51b181c77b92eea4bb51b4af9516d91920a6c466501f8e9a1d4496d4c4f8726313a701c5710c32380a4d6c1b70c9e616c2e1805d093a26b27e4d837187a19541ff88be9e0722ec387853321c13b061c18aa69c3322fc32a8ec09b8b2b848b68a9e9b4f1e3c5bf8859093215e42844c138716304a528c5350b85222e92e88d717ce29445f3888b0016002492e88d705f20fec6d38e191b8a40343e286d71f92571c7814fc98016014419888951e0733bc3874e1987f60be4445804d1355371617c83fb078a0b9c010802504f219749bf4a519ef229426d3c88b24ba0be41fd859700fe371419881d1112e39742e24be79116002c004808f0b2651745c592e304b655ec8124a519116002417c83fb189a0134aeb92589117497446a88d717ce0be41fd8e1926fe222c0478a5106f20cbc198808b2fe239ac1e28d9d0ece1e0c3c082512702106c00795590926407c10a8fc91e8e369c5864a5194a238649bf87db0f8a0fec445925d17ce5fc4173800d0db6601c0e48895177529461fd82f913570de4198488b9c324dfc92e83fb111630f43ec80872dca47e444b870d0b95222e4458e1926fe3c0c4d5925d26fe235494687e10a6a3354a8c8a51112a595a946cb6b0f96021c9b149aba4ba235446c89ab17ce0be41fd889711260cbcb72801503364e043e58255054a08ba781d25d111638649bf88d511ae0be41fd92c1078a106c0a3941b06625b9494687cb0a5614d42c9860719aa1994787867b11262224bc3855d1e06003c782952ea8370be41e28147112e4a9c2ca8593251a4e7e93b85caa54f170c2e285351695222e70c937f24ba0be41fd8025004209e43ed96e52926225c445859319aa4b744394e19a4ba2f9c17c83fb11665174a388e191cba09d49cf4e199c32066c13a800f2836048c95383310db222544459307a60e1c3aa0dc00f0116009c19892590a662254aa9525d87f622fca0d925d28bb1914047541b87f622f445f853730ea0be400492a71d82009c84c804d28b94a9e010812324b149761fd88bd117e14dcc3a82f928e209e472e80271c32048c0cd925897cf0be41fd8391254e0cbc198808f010201dca498275004e2f9c45e8537117d2f9e17c83fb07220cc4040832f254e023c03b949304ea009c43b819b001e235c7a38be72702326c12a86e316d6506c27e878b0fd249745178d9ca4bb49749e980f4a9270be41fd949297cf21dc17c83fb07220cc403b8081254e023c1978c2f214207240e88c3d001e4dfc36c84b70a521c3c3a49211013603d46ce91dd08362f9c3c54a5185f20fec197833114a24e040439493a9264b02a8cc2f907f60e3ca8c96bf06625b9403f80870f96426407a8031028e095496049a39302268ac3cca0330ef26844d149e19b522784721587585f20fec45e88bf17d230f43ed81191ce607241735873a912124c3a05871987a1c24a54586f8f523a1ac36c40b11793a2e7458af6b0d718c4c34c7a51151619e18e8319021a09c41f65487a90e16a2b16c0112c59619664a88010a8e1c923f5c7eb1b1d45763e286d722b96116c229836b0c70d7c86557d78f965f5ac2fd07121de1a22c22cb81308916de17585b6b0bb193c99d585b8c9e1712c2bc0210492512a76fc8dd1dbd61461c7816ab06b14b429986b8af130bdca2c575d85ee0e2c9a48c2303f2299ab98c3c923ed401620d9004a53321ac434808725315a7629983351ce6170432e475d90d61d720bec6b30d76047c0be565790ee3272b20c2f7292137866f0887caaeb0d042e254ef90ee53ba9ddd2a9024a1b8c9dd548ba55204943718715277714cc2459575004d3d562ca84b90b9228ce95487148edb30ac603858723ee22a42d48271021a148448b88ff003e24dc5198c070b0e16a429089a1095e12843db8f5500de00fc01e89b90eda522a7aacc070b521484866983511e5000e001803d291629dc713c54309e5352e90c9808945717348c549418042198239ac37902d71cd457893bb1a965f2c5158b110e9a21d45f180bf02d61cd4b20830912820284583866b0cd22b7cb4e8acb1c4e12bc5378a69083e0f44431858b13c624346bb83a9074e16c408082951ea959065718b2b2c822b3c5378a6907a2278c48696570bba278c20f985110c635dc62d83a7052a5cc2b2bcaf51626161cc2853bb94561cd4be5935d811e3d1a515c73515e21d3443a8be32f96352c39a935d13c629bcb4e874d10ea2f8c05f97cb02d6352c39a8b1113c629bc45683c905f20cc44f18a6f180e280c583920b2f12020403b8b0b1e4228aa9aec74d10ea) (q (ReplayFast.packedGroup 6 0x397410e8cf10bad027604e800ea1c30e3c1984f03a77a175a22dc87711aa22ec45e81251136116c013827d10ba1a8c860445b91aa2274092802528ea194c32b852f08b6606432d8e49081d087646a87530f9e43847818867113a22ec45e812504fa116c01385330a5e390410e98189e071f3c3a988d51e0543863e7875311aa217487087cf0ea6235442e8867113622ec35194752181438667f90e096cf1d445b3519da33a2aca4e8c543047a25dc4e8802f0cde144ac4fc17b11ce11da628c2f706a2314409f8e12b13b215c2318852a6bf12e438a4ca58a6e4aa49af490590fa2414652589b8f2a0e92139c2ff08da626c13983beb1370bfc170829d077d502672d84072811545e16a95168e4705ec46e8389080a307c23b944f05b6323472d989483271b344dc81930e4562662578a80a5074d249418bd8acd72b3c20f966aa5af1b7496b58978e221c5c36c8cef11856256202982191be2312bc6c8bf2f1a22f2b75d29b1c324aa4b754511b0421442b73c00d0db65b9a6eec32d1bb9517e25b8026a60f0264a2f9307001d52a636a81cf025630f445a94a89b87101464687d7108a370c7804fbd91763ef445e4f3b84f60b7a151cf3b05460b7a6f6c6d51bd9624e40f82f52139317662e8884b1230204b4ec37706615326b4e88c2979f61d43e2929b17d22f3c09294c8b11f01ec0074f8f8fb63e3ac46c59d1a79622ebf88330b1130e442e99384b0fb199cab45879b0860cba7dcc6d70f7a3ee2c25c11b2d89144636b87c517d222ec09280270502522c28858218f9622ec5d0853322b95f760068497287931f626894af18f953a62ae814d006d50960f9874f1cde523c0a592cf29a23c84370873f013252bc00a92c303b208b2939c38129d13bbe00686e1291102ae939855b0f1901ce36b914d195e3f6c1838eee807702ac056803b00e5383e42988550af249cca12878e9ad736643a094892bb6383a396c00d001235ac3968710af7b50bc77b55f391ae3e1a92acd2314b231a4603806b06ca1eb492a8cc7090e218caf9525580d60d9492a86f12e8e0c840889140af57235c45d5765828204fc1ab4f8d90ea3e32253c8f7094e2ddabb1c2f907895b26436965f8f1a156c3c8562b8f1a1e4c2958508a3cb10d48f254b9a712235432b929e9e0f0de49428e1711165c047839820a77f00cc01a8438a6bb2d9ca4751dd940a280c4f18c2b2a164efc8fb5151a3ba0f027bccb3913c22cb232dc08f0cb64d7445b8f791116184c7a397e92972597c8a88add15ea2bccb158a80a2a33d1c582915115bd597ebf48a7b15722adc558962b82c21a2417f9878aa973d1cab454b9811e196c9ae88d51ef221dc17f8c9b29725284047865b26ba235458654b987325f72a50cf471f854d76047865b302a4d728a8d15115054d76582808f15e24d7430994a09cf321dc73c54a1960651a443b8a051cf2278c7218b06a8d336a458654598b3a5582a2bcaf50cce2bca706c5711c193de6047865b07ea3a3446c85371ef252828a9d48111b2454aa01c64701194d7e1e096050232009a878c5cd1732171487896a4a4fb0fd41df52078cd6500a8fdd30b2c5546864f18b052ec62bc28b8caf515e60bd49d9501586f24acc0e78fe910ee0bdc9af4c8999124ba27f4c87705ee0de49088031029607f49a44f498daa33a4a2b87109c2750040bf4e118b0e47d42d48f4900d201848fd4c1d8b3230726a7c2512029200e40184251195346647396c899771b2c7f44c47806e07dc252881305612e66a2194b8948b1c4438781d1188d221ea69878b249613e401b473985060752192c74b28b10b46438927c84331144a634077870e0b4403b8219001e0bec423421984320b4402e8f351976384c88386810dba1e5424984911a320a0c19288870e72353c43a8793148a3bdcb51824f22e129160d58b992fd229145784d4f8dba21ca39cc6dd0e7221ca68cc3871a9d2916c25887d198e296460391f5240d086616880771e6a32ec70991070d021b741c3821910223844770874503da003c28197bd065d0866168807700ba3cd465d8e13220e1a0436e83870f2a34647088ee10e761d143a881f103da003c10c8037148a10bcbf491a128d22bf457f8af31592248443e5469afd24684c25887d198e61f430f9207895e2c528d0cb491602507c6634ee190d60cba708c283038262243f3800f10d214ac24d4d1985a201dc79a8cbb1c26441c34086dd070e1fa43bf8813006e3464434886b093651a41974d198dba0e1c68c832f10e25ef4b2f4d1982de1b741c38e11043e5d92168c6dd070e0cdcb5591a102de0b44a69988885a346840b7817b070e32ec70997550a560cdc0d59107240e221cbd58f350f2a0b4401a84cf0aba0bdc0078ee124b22c3c58f8d1917310b46bd583872d5600dcaa582d119ba23a423751a1870e32ec70997550a560cdc90396ab0dba468410f82111b326202c44c73b042a1d12c25cb45166655ec714554b8dba48b434f8036a3430e1c23697ab23420cc2916d439054e10bc01b4b9996922cd4580887d173242128d0c41b0dba0be4a1c984a9c27008c0108403010246843f34cbbab8a02bc46f8387245a32ec79a808100ee552cc44421983e208647098036b1130bdc43c94c710e6106c9988f72815f0e1c9168cbb080a0bdc0f994c3298e57149c880af259e) (ReplayFast.packedGroup 6 0x8c27d8e550116003cb2e832311130e3c5a7432381660224046887504b6068402797ab1186023c6af8f071ca9096e02788bb112a022404687490ea25eac6af825b2f6e13ec007965d250a5582027c0b30112023443a852b03421d443a487e11cd60a1445f88d7112a013c46c825b81660224047974a8343068483f8eff2f8906862ad88192ff200c47908b60811302cc2c98645011238dc46b81a119aa471c2e8889311125a8c12d88c3064630f43ed808700fa29743328f0f2f0e0c5cab443238c8a164c04481a1238e5a8c12d88c30a5633542e880b306463bac5f38d58864702cc0d080890c8a096c4618593238e5a8c29587e10506359a12dc1a119aa174432285930112471cb518e371112224c46c80b3116a0c1c38b8cdf04b65edc19184fb10e6003c0d1928299bf19142c996a31dd6356472a8be7a2765daa183c12105020cb420741a1811238dc46c86452e6e544482385d11126225c44493c5002a0c1c25d81a117ce22d48748117081e4e74140827d275a21bc118921097cf1914a8884b90b26230c61e8b8b81ce45240074307811238dcb9b904711121914a8885930166447477b86071b7e19142c980892e6e411c88e86071c6e235c77b867b11b24efca8885d1278a222444b88931f321f920d0c6450b2612e425d86d529124e7443981a120550226585808901662c32044c45311ae2f9c32285930166337c2e888891716471ca0b8eeb1e1e44ec33d9419060e02249408d5900420f0c69e8254860f191400483069ab3022494097e29717114c66f88891126235c32285930166544407480f101de2e2c88e86070cca3c3c33d97870aba55a420c8f05001d337e32285930166170ca8880e91716337c88e8d590c0d33f675288a099bf19142c985c308324b94b144b8b897630f4a1943078b2603c41838b8b22763c3c33d94190981114ea2e808f1c4a22fc2e8938908a633f2654c3992f592dee79e8e5d0fb64a82517c8d71f9126b61ad8b6507c260fc537498b856e56e481d49099d3e4c5246ace7b222922e674c8aee90cb26bc7db45f590e221b4bf345b98f620f8c8ba45b78b6e29fc7948a7a8b6f16dc1b0835d153116de5588367152911768758aae889f07b4a1642bb96422c943cb8b26854f2b048ce8aba843b1b5c3e2870f0fe660a4b09888b22b5060e36e82a721225ab434f40b78166173422e889e8167060c3a68b0911aa16dc05b8183089e087443b8f53016610ec15d8ab515962c1c3ac881f153a2a0c0db85b8816f02dc57845b986c2004417586c11eea24bc4b38a1d1426260c10797970dee3f4469c82c7095a2dd2227c5b703061d6446a842b11724a7a059c5b706fe235465485f503061d6410e95c50b7210146e188c51ace113c4d6934317b25104059898a8b6f02dc2db8b7b15e116de05b8af10b7216da428c2eb10c916e646a85b8908b3d9c53c483b8c2a2c1222dc5d71951113e3539408816f337c1bf818311aa113c45e88bb231a02da227c7d5108a305c63240b78bea167c66f89ad06fe235465481830cee175c22d883b016e026ca8b803710a2113c3ea8845182e11da428c8d519be0dfca8b81830e9a21dc15d8759043a60bc2388475182e21444228ba11176527c2b186131c72134c00681fd26de2424583483b88b6337c1bf88770b3e17d40c1874d0eb2235441d88bb1f7a113c2978f6b05aa56fa41dccdf11aa32a42cf85d7191a05d40c1884519be0dfc43b859f0eb2005c46a90931c6611da227ccdf0b3e17d446a88bd11763ef42278e3c88b7337c46a8ca90306167c2eb85f51e8e1d341bf88770eb21fa441d8db908b628bc7b5445b816e116a6dcc2af055a545c6d2c0b70699341e01b809b08663daa66fc5f51606341c66f859f11aa31cc67c85d69a0f235466f888b1f0e33c65828adf19d735bc5654cdf83061d3415d8759043a23542db929f0c262c1c25785a913ca2e2454e8b091b722ad22dbc1830e9a0aec3ac821d0b6d0aee2fa82bb2fd1292e58b858715f126b601280210cba13724c5d5c505ee370c6ee8e4e857730c415d445b945e11d215dc8d50b7223547c48b7b10be17d40c1874d0eb208744d685cd15be2c1c5818a9d16122b2c5418ab5160a0d6c00881b7149605844c4898b171225ac4a186f72a464ebc05684ad03be0aec033845a935b23547c4887716f6060c3a68759043a227c1ac886310be161456f8b07153a2c245658a83156a26b40db8a4b160a3fb44c48161127e2e2466f8dc10ded16de5838acb156a2b7c54e85b7161117d60c1874d11aa17d40464b7d9a0e193c9bb985a96f72354a5c8d0688b73fec48d430baa322ad20c1c8d510ee22741c288d510ee227467888bf07921e84c0a845b0f7e08747b98c8d08124a7c3ca8b0b03062c1c1ac97e90ad62df454e41839ee6235443b889b0bae33c422d929f0f7e2dec04681832f0a0c2c1508cea96fb1b0c5be98a51b4a4b1c56458a5956e2f0455958a3952e0bac54a4b7d94fe2ac48bd8adc8307235443b8f711ee6116c6468cf1117e045c94f87d50f7e2dec33a808d2f0a0c2c3398b7d0306183c36f850a9ee7235443b889b302a116c6468cf1117e10243d0929f0f7e1e5410e85f50b9a3dccb3c96850d862ad454e8acb258e2b7a669d4d119a600da863d0c71575628653f917b153133c622d87bf0fae21dc46a8f711136))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x353a078c0f11b72441c07487c927ba37743328dc09bbb370c7fc4db98f7a03c433287951b7236fc6ee8b4516522bfc6ad8629014937760788665119a441c074841b1bba0f246d94dddb13636e26e1c41317522eda6e0c5070f0a347c62a83c69b7f03c488380e90f9236fa6dcc7c50f7a03c488386d7168e2cac6dc8b489b7f164ca36860f2276141c3c28d1f078e053c33d4db98cca03a46dc8dbf21a6184c6d74dbf81d20bfc8f280371d9210dc09283c70f0a5c14971959c9b73104c1288ba90f262e8e2ac95f881e3441c07480f10826353c09296ed0c1903c688380e9183a347c3e487c523f603c400792a90246166c5d14a49a20e03a43e487c7256a29246a787851b72184460e91229b731f2488380e90f8e4ad46a782f913aa3b246dc803694931b5c52494f29b731b5c17c9331242e32bc3e39107256a5f047698123067e5aaa078d1fb26621414308811901e2009c40b800e8b43217c45485a10de53606433886f06a6068c90842a1854252c26afcf350255356604186470b89344e2ca86571cba1f34b5782472d921422670c0852c9d337e06b8b78998b3fcc1fe8b811f99325e2068f00900b00a40158804992717440278645208e020ca2a4c918ab22eda5f3c7491ee12e0e43a932296cf324418c48a3a1960f847684819829e3312025c08d0b26228490c85c7009e227c6a5875311de012c0798665101f1d4cab4404b8b26312c025926a8e4f1a5c3af46a5810a45ba1ccc6970eb2022c2e688e11146022c1cc838f1456602431d8eeb2a211a761c78593169a174404292d510d6572c91783328d2f013c10c956488b70e5447742198116013c43a875101322d3c2e68015043261446c0838f055623ba22bd10f0df50c8e4378e1d1e410aae6808457298d086604581f18132113a0ecc75110ea0c8a0d0c7510706076204cc5d107324762045c09901160e640468751011e06840f88219190210e415541f18ea200d40f8942d0e7e1b7c26841a18132022c046808f0342203ca68821987321d440f985f5013649cc9ae8e532a61068604c808b073202343a8804f2f5a45fc47740998116116c04687511f6a06844378f21013253820d0c08d10ea1d4404781f30342366433d875110ea07cc10c874127be522222dc08d10ea39ea0eccc0303b23402045c08b011a113e3a88875002a0c8e1c181f31806340477781d984f60762181cadd1592339c6bb42ab90de39ba10cc751060631d20d0cc81006600c440c40b58bae2d3a045c08d011602d42eb8c04816b0e3c0468c0510ea1d446c098510d321a9400a985327ea003c30384fb0341022e1c7808d180a21d43a88d81011e013c2cd82fd01161a6435288e5236a182a045c08d0116002417e80b524b2012ca6140b5809e0234c2888750ea2360410c88ee81170e3c0468c0510ea1d446c09851011e013c0e5808b05fa559c13e86848117072c01080251c9e022c0d0975504b21a94477408988ee11bc0a0925e809f013c31f864b170602cc044808d10ea023c05a87490daa1f6c387985919de12249f887e52fbd02d6578805396162c3458387ed016a2c12027c0b30112023443a808f009e014c46b85d317d6227c66183971e31014e0278089011a21d404783850646415402982ab002e45644398ca90ea207cc8ec800f16ce3664248928c8647022402783850166023443a808f10da21c42cc859b001e07e41a9834f01360c8c39893bf2cee236482f9072864713442c096da80a7013c044808d10ea023c82a82ab10e60bdc02942ab870a21d443786df1e4202641a8835328761c9c155921d0871014e044808d009e0e1443a808f22b2014c90e889d11420c8c30387e525190c8e43a80b30d2e0682029c0b30112023482a887522b2003c439804f070a023c3a4869d16be014c44988bf1e32305c2048ba104b1014eaca955b0c165c0ca51404f811202340278323089e235c22d8be7001659740294c0590ea3012029c59b0016002404783791926299c0299854992731145ec943b19252f9e22d844f11ae0c8c0598089011a023c2eb974b169f0e0c8ec488983e61cfa34bc52b288d116e0278089011a21d422d444f809e02240468875089e116e36a9158889f02cc044808d10ea013c191808f1e325ae42cd88bb117e0a14c0f96a32e010c8e027859b016602240468875011e40046af88d91cd622fc60b8ba10c1e09649ec887304b721d41bf8f3917d9013e0598089011a21d4047804f1e42096c8008d5f11b2249473588bf192e096468988730b32003c22d88730b323384bc286731e561a5a12dc089011a3c840278875011e096c3a48323187a09649ce88c30e2221ccb128e5486470224046825b0e923c840278875064652740278089011a096c191800d0e9221d474e43238e923c8443a93310c1e3bdc30381170fca42fc46b867a84b702cc044808d1e42013c04783231e32235c12d8e6b1186045c306860f0b323c3c0079787089e5d2a12dc089011e02cc1918f1911ae0234790804f2e9602cc044808d0ea2023c12c887510e6096c99895c903da2064a164323809e02cc044808d10ea023c5b0808b04b20c8c4448b4e96c3008c73597b6969f003c2cc906a86470224027808f2d860c8cbd286730cea604a191c0891e0e023212dc0311e1e5c9a027c0b30112023443a808f009e230c6af825b0342) (ReplayFast.packedGroup 6 0x2b3218bc1c903510bf67238f09001d0a8635a88970d71093626a849a80f70bdc43b87c50f92441c3e387bd0f2a1b5c1bc8fef256209345e29491066201ec80a424d962231c41bc889d11de22842e9901500f60cc41e48a9d16122c348ba82c115bd03c6a948af881c711dc150847080b71f2488380f100b601f412682fd030e500c2c99579010e038c38685c510d6224419942fd849a01f43a482fd07164acc9988e1685fb1f24078807d049a21d407187490f8a1ef402d88ef17ce365a126c07d01e2441c3e386d705ee093470b88790b36166400781c903f2563473992b103520ddc3c287812d86452c9df8356849b1f14588805b00fa1f1407887c9220e1e54587887d14b230ac45588a90792184c12681f72532038a0fbc1f72bf909363de910700b601f458787950f8a0bdc43e8a59185622ac1e488e906e65004ad58221883611c20fbd31121ce2b72071c6d70b261814723831680fb03c43e486d700fa038c2c9860503eb21e48ac914f001d038e0718b0f0f8a1ef407881f72c1a1b5c3ca87c501e2016c0fa807d0e9207dc12695fd15922abc53e88a900d629bc4f18d270b621614110424d80b607dc88a4221a0aa3f720fbc7c500b61ef403e81f50bae476422d8bea83eb07d43de80f12c1507d6071807d0f8a2ad4588805b160a2bc43ca87c501e2016c3de822114e62824534890d14e2290c53789e30142177488380fd03ea2d1456c86290ae236a4866868f0cd619a40fb87f7084a20a414496a083ef2d6c8778949083e0374afd41f58c521e543e280f100b61ef411080a1161a32a4477843b14e62824078910701fa15c46d4868f0cd619a456580e7a33e43ba071c7c500b61e540718ac515722acc6688d5a81c71f1458887c500b61e540788cd1044101f63e287bd00b603c43e491070f8e1e5403e80e301ce2d1ca5396891bc1039e07e879501ce07d40fb8ac51572069455741f790fa297c5218a59185608845958adb1602332c8cf8eb1104a2a4c17590ab237d07d65458abd06ca46ca073c79501ce2be459e945324da3782073c0e710f623a43ca81f717fe106c0fa835907264454ae0965083ef53ec1d241f58f2a05d4ac0847105660f248ba40e790f623a43ca8ccb2c1a21f452f8a43104e501446582b30726106cac040e390f623a4a3680e303ea583459e8c7b214a199420d80e72cf907d6565881515722af40d2c87d18f629643348c2b233e481a071cb471b722b5a03ec7bd00b603c43e486d700fa2d140c385930c0a21dc52480e280fb01f402d80f11a1501f63e287bd00b603c43e4910728da181403e88e915b22cecad287ef1aee2bb446488cb0cca106c073cd0906f6044ca38407d80fa2c22071d159001d01f63f785931192199468480e71492003a02dc0e3161e1f249ee824d0b265bf41a1803701c61f1402d87bd220e03c40d2860528c612143ca81f5001e039c03e8c1b2316199434c869b139e10440fb9687287e2a720fbcc7b236507d618091070f924f7412685932dfa0bf41a180370dae21cc0fb81f486874f74bde42fd8f0a5c14252405b8f9203c412686050b26038c0d2805727ba441c3e386d72af2021c386805b001e0bec9598679066a045c1a1941d0c1d016e043859301ce0bf472392b1068a016a242c5930f2a2d1c5a28ad710fa29646159311271a22ac5758ac1079205e494c89cf062f19e4007424d81c6069402b87c50f7a03c43e487c70f2a1b5c18b824d168e2d1456b84851b732b0440accd1271912161ac84852f122aa2242c36906da2bacb208a8e849b038c0d280570f924f7407891070f8e09340d287c501e2441c5848cd116221fbc07e879511561214564887d2386297c63d8a43104a209c9d088ca890b1e5445487ef2272121428d9076890b1fbc07e879516ee21f452f8a43104a467c4648c7911950c5e07181a50f8a1ef433f80f10bba441c07e8795161a0c5c5888b0f16122b2c43f87ef14b2297c4648c2b148614fc8e1913910290c5e57f8ac916020c5c57c424d95b22cec24287ef158635dc5768bc51192199498582f706e6093218bc87f0fde296484e8c2b115244e4a9b424da566623c19841f5849a038c0d287c50f7a1f249ee80f10f2a1b5c43481f503520724b0695a5062e1dfc303971b0cca0e9463d926c862f5c6c6dc843105620acc1d2926d10fa0c5c52f4db99e9e53ec7654317948648020fbc1c32d95069636b8317034a14143c2877f1b7200dc0fb800d229621ac0d4870909a21cfa6dcc1a50efe141418b800d0f9250bc43481f92295069618b80090f7a1f249ee80f10dae36e46e0879324ce428c0d28ddd006619cc30695012d1653e4b054ddd801a00dcb8a914a9b832044b9e80369b73093434f46058b26141c25c925c862f1ef43e493dd01e20c5c007859926165e144098e1710f257fcb0543178dae21e48ac40e38f924f7488386d701c60024005859b01ce182cb7e90f10cea023443a874919b5038e3e493dd0dae038c00785992616141cbc290f1011a21d43a481890d3d038e18b87c927ba03c488387c70dae2d2c0718a2b011a21d43a496e310e618146dc881126d2366218bc7c927ba1b5c52488690b2602343a48dbf0c1a1dfc18b4dbf8cea19cc2ff8db9806e129434f4a4990ee4522078c7c9220e03a452480f1011e164ca368dbf28c628ac878807d2502)) (q (ReplayFast.packedGroup 6 0x1c54bb08fbca5072dec9bf87cf11e14a063d686f4a4db1b84439526ba22a023c565525f8c4a246a92ecadf241a2a72919c2af2cc548c63d49310817b02f4b8e522f975e293c168805129664aea913c2fb28b1279e36084af10a3279c4284c438c3e310a288cbcf0a2148760b9847108ea10041704e118c3e384290cca8500d62bca90bc7511901418e36e82ff2ab2492c03f92b904a21cc4afc80372a5a27b25e8c8771cf62c1c54e8b0b25c21d344f788771cf62c241bf9005156a4454b6e8acb142610ac5e8906327a9401617b975b143a34dc80291a6a27b174443b83852bca22843ac8017227a2ad456f9773160e42bc54e476d8c3e1db2903c3e50c5e34a2066cf152e660332900c423308d43d61bb90f49ec3008c2bd85331ec147ce4718f88a3cb1e9c6f591a70ada300275ac6251d6920fe0b988e7107e15ecb1c51b58b0e46ce25792309cc71d3c92082dd11121b7c73148898e9e22228cec87903f65dbc848519ba9a231dc39f519594722b528c6c08f0b264f8a8c5c0152a29207642a8edb103945d60468735011e022cacd515991ce53449139158a2b70dfc6255159a9a200dc16a8854a2a70704c43514585ee4b9a89ec0850ba23e247eb88e122dd448ebb98b10a233239c5e2847108de05e456cc2db004d051688c814515b14466b83814500153e664338f98a21f1a1c344851d02b1440648b933f03721bea878c8db30b9129e967834e82070074291851b094e40bc08150e7895e217c97d8d25036e06e40d89009121e245c291851d0b6213940358012a1a704c40b350cd8e96015a85fcc2b264942de43e8c2d264942ae4008bf4a14b24e462b90a2a1271d3c16e92c910ae239c76350838cde4d3a83fc17b11ce313a83bc3e123ed41ce377919aa0d7016c0fa8b710e213dae3a88c7522fe0c0417b8f6aa0bf17348f941f58dba07d2614c5cd185106061bc82f7013217447c4808519c2440400b80cd05023f5c6e9809b004e11940c088d72aad40de1bc82f710ea07e481b504785ee21d482a88730dbe003a81bc34f17b240560a5809ea0033c340074ff98ba24d827f7c1f52616141c3f290829fdb06640e94fdd8e9260a27e8d0953039330e2e98cc297af1d4c5eb4fcdaf125fb49598fbd8db2003a6a4cff330464a6a66ac1ab1a91324e2e888a09837174460d804f1926191466a90472e822dac18380c90fe6447234ec69d01193ede2bf80330aa644627b9c6672e113dae00a81a09ecf06c41d78a1a9ea705ec1be84749e735e549ad4f2b8c8a5b5a2a5c54b051e248a794d65d06693c863d681b521093c662c38df88057161c2f585e90006036c01584f2977f2efc0e4807e9e0f1e5c8ca4f018c663bfe0348da09da74c9cc3589172ece3b468e888ca9d3b4734b4c4e998f5a0f740dc90369ce71fdc737c4211195393e1af887f185a2d92723c66b02621a2271ec74b17724c6271bc10d0b611db6603876d23e938761b19145063a0c848a0886104e2463a701c363205e1bdcaa48ff104e24a426f0c2ef00ca0c721d7c85f10c60eba253d0b70dea1bcc0d884a69bbf1b7c370969a81bf027406f96489bbb173c2e292d900f1370e3cc87ed1c0537060fc8db980fe21ca6cbcb2b0ae22d1a6acc3672ce9302e8258c0a97f71b045fd4bab8ece2eaa0fbc8a503ed344e84a94f6882301fc2084d0b801a44f2668c3092465332e40593ea9923164c92e487b90f6032a644c6291bc1314eb2e97928e4f1c9c02b49dd81d6277218bc2fb062d306e2c98d5881f703ec6894beb85ee62425f3c80729252d7e8a985828b3316645af4ba98b264a125d1cddf1a3d165e17f91e481f75ffc99840f5a86a013a03fc59501e9003e03f800e81cb039400740df81be003a075c0eb001d01d603a800e80f301e4007405980b2003a028c051001d03d62cb800e809b0134007405580aa003a01cc039001d002e00580f481f3002c07d4009801203e256cc00901e9027e004809e959b2a945458b39196e2b9a55bcbdd155929b65408a8523ee2a4a524c32715c1273e40a96c89123161c30e84ab1bf120a67538d64902b1f14588459b80b61f143de879500f60adc33c859b16221d5c8bf8af116062a0c644806b15691f2668f8cae8cf30adc33c85cd29dd19e602d87c50f7a1e542cdcb11068b2c347a38b05160618640528e86856f1b5c3de87c7220e016c15b83450b3601ecb05459b8b9a194443b82ff2ab23c242cb800f08b6166c35a857f0a9e15545db459b84a20bfc2cd811701c20efc33e8ba91921166e2098ba31b85116e08e81131a9d0d1643b82b700b601ec36b959b1e8e0bfcaac8f090b2e57a400742b78f8a2c443e2805b00f61f1c3de8795056e2b0455b90c5152a2acc97488cb14e2106c5218d8f104e232455882b30cce0dfc9f79580856f016c03d87c9220e1f1c3de8795056e2bf457c965115e62a6c3f7920d1c062b7457a837f11ca05e4a4096c4856f1ef402d879508b60d142cd92e914e2290c5848b0d153a1fbc9068827056e19e45738a8b0d1f174c8c84679931a4b6c46588c90c0b04ec4d3459b96362a7c58b8a850fde174c9068c52868b1e543de910700b6116c43b807b0f8e1b5c0358c8916362a7c58b83610fde31ec1a2920d0cca5564c468ae1082210acb0794de890b01748fa445ba9422c32208ccb1091a3f6a1a2cab714da) (ReplayFast.packedGroup 6 0x1a3c078808d18d230ac18486e919da2bf43a68fb5079a2a041cb8361153508d634780f1011a30ac11a8ced06fe239482988c18e9a2c3211ac68f11ca03c40468c6906fe2e0c18482350e9a1d44b9f423591ca2e0c1eb82eb1f6a2a24c1d8235002a06ac6018aa28d1f178456f40f18bc230ac45280f11492376a078cc2b14960dfc078439787ae0bac18d8bd3061229547ff96ce81e330ac078839711ca0f5c5c1868f19da3e3461583d715fa5fa430f89f48d1f30ac8fb8af6872f23946348c2b0d1e0e5c7da8b830e9a2c546768b1a8d1f2bcc1eb82eb150a486411a831b153e0d64bd640f18bc231a461583d705d603c44608af3162a2b8452588e50d1e2a1411a8e79153d292e4528b1f1bb523065788c2b07ae47da078cc2b07ae22944608af9162e03c452589f5915e1e7c3d987b5133631a41eb82eb1eea286c36286ed1f0a5bdc86d941291830bac36097e9137117864cd8c2b05d62d8c20f8d170f2a5a8465382330bc227d4374977311820aac5b28af9011a1b04a948af296cb107c4cd8c2b16ca0bac2c9933721352d966158d1716c61e544cd841f2d4208cc2f089f50dd25dcc1558ca708762fbc43b8b6497df1ba463482eb06120e746e295311d552d962f0875921f223845f748c1887631a461583d705d6167c8f488c123ee2d9404682ab8dba0aaa5b2cc6918560f5c4528dc5162632e453649f58bc2207c6158d171336107c653810516c6148c3ca82eb21a231a44528b6517a6247c0d58a310f6e1d9cbb9903113ea167c04691a701e127d66158b630bc2207c175899b083e434468b8523194e04146348b65123e28c43db8bd32d421dbc4af818b037a07fc00f89f5188730ac68b899b083e329c0828b630a460bac02189b90cfe178c31a4b658bc230ac5b187951a2e10ec184835906b62d946218a9b0b6e2a8c2e89386988730ac68b8b630f2a17845b2835d06b222943ac8fab197221dc6498af7163e310c0464fab95022a2486e94ee96cb0d7421d8c6918560f5c45282eb0b3e47a45b28fab30662a1c4708e789f5732e458f8b21011a21dc621cb512bfe3e942448faa96cb0d6c21d83090b6e2a8c55088770ba62f5a2f0cc2b1a2e266c20f8ca7020a2d8c29196a105d6434463483d728b200f448f891b122e257c4bb8935128e2c345b285e11c620d740388c430b4603740148195137117860c581bd1a2e0414184839d03fe5c6c896826100521fdc06e85e1119d55063d48b0ca8b30c6c18f835b03162c3448f8b6528b1493e9278759072a0b742e88684aa631b04a94c5e31371524e02e831f03560ae438b86d72e6d3dae36e8f6a840b1bb4102504fa926345a23fc47f209d548e290851f115d5466008903b0a7a147428d88aeaa2b1894694550191be3df2a7bc3d11a5153ceb4783c4a9cf0ed401b54c99a3e0f12a5cd3312b86409430754b38e8e015aa53c74f00ad528e17b837317524b5aa50c2f72b152fe643e8bf91059527638798410fc5524e30985caa6f72efc2e0937aa8e3021c61e54638d8e5176178892ea77717142e393bb097d51664af81bca88f1f145f491431176522c6775441980e587c7544b9190de0ba45c8543fabba22eaa1dc8ff1236253447d847d2395440e998812502425c142839648821321e4b59910306a102b6084810d015950d603c85c6a3cb1e948f24fc185023f02a17c5930dae0ae45b8972ea83b070c0e6802720564722687c7b31a1e12c2a0cc41b2eb9501636b805b2d764fd2055c6d70fe61f14508870f01561e429fac08d26622eba6c8c6591cba0ff417f82491e124f7c6c883c52d921b9402685c6a7e3347c43953eb8b2a17142e1808316d64c1210ec749043926660428998a0ab47dc82a91f4a7c721dcaac82ff1e1201fc12893eb2d924f8a917c37905ee40dc91753ef82e658e29f5c78d0f22156c28453e39bc64f7a712ce2501194f7eafc83bea79b239461c4459871e3bc20bfc8d9071610142378477028211640bf53a1806a576a9bbcb1115e238367148b06943321d45a7921703e648542eb886f017228626abc367002205842b8894313922824056903b1c1a01746ab521590ea300c90b81f307063404437834f04f6485283cc6d520f14dbe0078330a6b70e5c649534f90de1b8436f800f2ca54d0e03589b6a6471b7c370800ea63f108c0aa94e6a62b312c9e29478a5cf0e1464940bd8b9a235c44f864f309e462405b85cb017a4e22950cc67180e5f3c37b4c5185ee314495084331c25029630c88a90cce0292972c5cd18d53f5e570861915dd1a961c885d11fae1a92971c10716f1411e8239700a00b0de48024e1b90ee0bfc98f859310ee55648a791fb2d1e165c307913b006e50ec70d52d591ae6112963c4af1e253e963a48fa4a0ab017482a52bfa9aa5acc01b5055879226aa155c8070f1906861c185f520aa5eb40f988ef2f060aac0d086d51fde6212958c7ed257d4a8620280e3065d4076210901c9477420c49191d114754a6677593cc933332f40e889990b8e0cc425c965c997b0ccc65e8336a51b01c40009540a50b61840474f5583124fec42b49ab85ee26aa65ec86f1eaa59722e0ce5d08161702631cc63197a2f727dec6db1f79170632c8e5d187a07442e0833510de4d7cb2e45c19cba074432c8c3d0b824a12941cb7b05f24a0c72e864511660744a648335250b))) (q (q (ReplayFast.packedGroup 6 0x1042d185850dd2043c30985230f2a01741ac88ff252624dc3b3807101420d941ae836115fe2bb455582dd0eaa17242e284b9212a005471e9825103a239c2ed400798d20bac1eb831f185622b40878e3101e2001c2d18041032a27d4038419598560f5c456938d0a46266c1758931126e251c47f826521a20eb421385e301b9001e63482eb07ae0c7c61588ad021e4e342918e3101e226e4003836500be2ccc8be8cf4800f0bac4dc8c2b271a5dcc3b38c6907ae0c7c456810f0a461b44718820501e2266c1e68b3325260d8c13290d1153a571c1d68b2d007a1b3436588fd000e253449b8977032a292e8fb8070879b30ac1eb88ad021e4e34291899b05d63e6c50d88ff123e253449b8977251a5bdc30f83cc8da3081458641a190da21a4438807f03860684aa8420581e2266c6348c2b07ae0bac9c688ad1d4244cc29186d10b3e292c31282051c620c7c47f891f126e25dc94689f586ca2c3a102ca4b133630ac1eb881f1d4244cc456938d0a46189448f897713ea178c4af82eb1372018c1024a4b8da2167c61583d7115a4e34291913318d20c245258a5503fe0d8c88a8ead15c319fc8934a5594962954615938d0f520f5c45691331d42266c5704a9f8dae0ae2525c39d0612229461580f1103e4e343ca87a907ae22b430986d10b3e148c8998ea1133631a41758b1d29e22cccad286d7219a1c44a4981ab21fa0c7c08788ff123e449c49b89770cfe3d7494646d1985603c458a881f15fe2e3c4b78947264a1b441eb88ad271a266c63482eb00c62a7c525831e962b1b44615881f271a1ea489983d71d4222b44cd8a5500c62b8654f81052ad627d40c591e312e52a7e615938d0f520f5c456852322663a844cd82eb11fe247c2d9894d12be25dc4dc81bd13ea011c0c596fa879b30ac99283d7115a4e344cd82eb0b4601944dc80dd02660f3252acc2b07ae22b49c6852322663a844cd8c6905d638c418f8365021e23fc48f894d126e25dc9468a4b8b4601944dc83cd032b109421381952cc90f36b508ca7079a0652368cc2b07ae03c440f88ad271a148c8998ea1133631a417585dd23ee1894abd88ff123e246c49b897700c61a3c718831f06ca4a32347cc2b07ae22b4312938d0a46266c175868f0da1098613096a093eb0f5c17583a92ad60a4c13046d18b6626e22f0cc2b07ae4e3445686252d8e148c4cd83d705d6178434789b88bc31b443d385e091831b0458348198eaa4b2211cca4d167503564cd96a1194e08e406a8cde8fcb1d5416e837b046117864cd8feb0ede1782347c5e31ff6062cab545e19f0a0eb22d9c26f299a081211fc7e510310686119819f1c0e0e9a078c1a10d1e27bc07841a181e2178463483d7034208fc57188e30b662c844608e3113ea4b1455049f586c23e2454348c1835606dc9278aa08b6706842f0823f16e62b8a11fc1a101e217844cd8c2b07ae22941758eb7271a22b43ca85230c2608fc37485b3035609bc7208fb9123e257c02181ff249e06f47eb818b216a54422d9c1a1047e30ac1eb88ad0c264e343ca8bf701e2178463482eb063e01742d991c509762b7c3a988e321820b7402145b396e62b8211fcc2b07ae22b4309938d0a461e5475b8bf70342207c07885e118d20bacbb98767047e2b9458a88e3252609bc18f805d238a03245f6423f98564e34bb9876707ae22b42918eb717ee068407885e11f3608fc570891f11fe238c4bb89370b6606ac0db924f153d16ce2cf899b18d20f5c1758e31063e4a341b092c5153d08fe615938d2ee60f5c45686130f2a06840788c6905d60e742c981e9047e0c7c02e85c9019212fc88e8ccb2d02008c0128f9f259a3bdc2b0932b04a63ba211fcc2b271a1e541eb88ad0c2607a407885931f361d9c2918eb717ee266c17581b1123e23fc4bb894d2dee21dc8a7803901ba00a4213823f2d41068661581a119da2c321e6c02901b9068661588a5271a1e541eb88ad01e217841ce81a115c62bac5728fd71d4250bc57441a1960a0684ab18b0d07ae30ac5fb88ad0c264e343ca80f118d23a841eb82eb073a010c3ab8b030b26524c2e484b9161608d636b972e834330ac1eb88ad0c264e343ca80f1046a2fdc0d08b151dfa164c0f481f483430f5c452839d18562fdc43a88ad0c2603c4184874926b600541e68b1b03425c6a1e6c0f107ae31a436a8c2b114a4e343ca87490e2206ac7188359270a0bac18f88ad0c5e0e745fb88750c26148c2cf899b1d4244cc8b288ff12de24dc9468361079a3c740d08aa6879b21d43a48fa509721b54a4485b30daa07cc8358a9e846b21d4615938d0f2a31a41eb8b21164e1d2436a87111f4a3a849ad81ab09722c945438e3106c23f4455040f198560f5c1ce80f1011a1a3c11a83cd118247a459089f50daa2c9c750938d164a1e54524cfa52d620ae24facb731641230611a868f185633b44fa88e3185608d467689f50dd203c404683d7114a230436e981693eb2294b448dda918303c40468c2b19da2304374823510ea0f5c452839d271a605c3ca880713e90f3611a868f01e2023443a8c2b07ae22941ce8af5271a1e541e686e919da605c57e86dd100e238c3a689f5a14a1e321e6cc2b07ae4e343ca808d18d20e7457b8fa50e921b5438881ab1c620d645c188e32d62586a11ac68f01e202344728235079a3ebc57b43cd846a) (ReplayFast.packedGroup 6 0xea41ac88e702f6106c8d640d580c6266c61583d705d622b436880d50c5e04140d683a9153a106c16e89f116090356615938d07ae22b4291800704de266c17588ff129a035402181ff0b66035e4dc81b3008e00040c583a7075a109c06e4047800e30ac9c6826f07ae22b4291891f12ee246c4ae88ff129a266c17581bd1a8e5bdc02380dd005204cc13040d5800e30ac9c683d7115a148c13789170da2018c4cd82eb0cfe239c0bd81ad0b6626e454e8c4f08365a84653818b0bc640248934063800e0814078899b18d230ac1eb82eb01aa2d145478063271a22b40d98365237e3abc5f9826f0a4623fc48d81a1224d035606a80d7008607fc10681b318560f5c45288ad163e167c02181ff271a148c003826f133631a41758a8516260d947578bf311fe246c0d0c1a1129a25746a38228841b035402180070356083400a87e4845306f475892ae841b177406b8c2b07ae0354456938d000e301cbb98767041a553437882290c52121c543422998d20f5c540836517e60682106c59f185603c406a938d0f2a0f5c45686132ee607a43b380d70086529c2ee82dd000e06ac1bd822903d600e454181a198564e341eb88ad0a46001c1378205133631a417583651d5e23fc48f9127252625344bb81b12dee3ac406e40d7985603c406a83d7115a001c0d58f410c6a035c1a18aaa81af0c240ff911481ab03c458780d701aa19fc6348c2b07ae22b40d681a104133ab410441a191ce0d640d08a9c84130bac0038c2b07ae22b49c685230b6626e4137867f18d20c6c2d181b3224d06b60038c2b271a09bc1eb88ad0a4608144cd8c6905d65e2c43d8363194e0c6c756929304ca168c11c40d78cfe001c1028c6918560f5c17580d7271a22b4291826f035a5e2c43d83631d5a21fc9498c5f041106b607881ad14f206cca538a848367001c615938d04de0f5c45685230d1e497a0d6c00718564e3413783d7115a148c63482eb06ca46fc75791270d1e246a06bc00701e2266c6158c6707ae0bac5488635163a035c55587550e9e2ccc59d81b9036232ec36089b91ac23fec7c2897312365bdc3128d5c81af03c40038635163a31a461583d705d606dc1b08b331d5e2fcc3a3831f1676548c3118011115e147428b80d7099619b4400854d1382137a06bc0f1000e18d463482eb07ae06dc5998c2b163a0d847578bf3063e188c45787a5036606b43a38b3b197623ec4b9899b2dee035c47989d711ee0044a91867f040a422c7f28b5d2d420a24106896d1392546231ad4b3294e5294599431f836e43dc599874719762cea06ac8e70af20c7c33f868501e214ec0198007040a30ac1eb938d115a1e54291826f0c6a2c743128f9d01aa2d049499477036e216416e8aaa8d0b14ec003820501e230ac1eb938d115a148c13786350fa6167c3428a850bc21894949891b036e1a3a342c00718564e3413783d7115a148c63482eb06ca3abc43f8685224d1f4e0038c2b271a09bc1eb88ad0a4631a445282eb14da0d948df8eaf10fe2bcc342cf9d21fd18d63ca94b300ae3b64bb9431f8af2239c00381ab01e230ac1eb938d115a1e54309885310121584bb98bdf0af2239c18f8edb0e2e0b6c25d94431a32009a1a1c2dd06f61a1218fc7d30fbe510c68c423b801a4e7a11cc5e3224d068616e94d508ea05cc01b8015304906562bc8edb10b63b749549242800f31a417583d7063e38c4102899b18564e344568523021e001c3748195034223fc949894d126e08e41b289b90ede0e9c1d68133007a292c06e423985d603c40ca820518560f5c456938d0a4631a418f80070dd2043c0d0929304721c643688e3106b208ec576834315220d8455593c3231508ee078820518560f5c456938d0a4631a4175831f000e1ba408781a12526245c3688e311336107c1ad96a1194e469c555823b007a2cec9e1875511e621e436a847929110d0e0508c2b07ae22b49c6852318d20bac18f810f03422ddc4c88205000e1ba494981951c620dc4132cc2b271a03c44cd82eb1372032c3b796a0834331a417583d7063e30ac456810f271a38c4078899b04ca43441d68133007a068430f983b01ba252c4c98343083e23f21a1cc6905d60f5c61588ad13364e3486881a1307618a42cf87a704ba001c3688e3106b222941b18d33153a1d5431a8a87151a29b453f963328223d341a180368c6b106c31a907f15bd18d62cf900e834331a417583d7063e266c615938d04ca0eb401e80d321a204cc20d87a7032a001c456810f0f2a1b4402e8e3106b2229431a83631a660d944dc8a9d00e21afc498894701ba17745fb81a115022b7483f8b1e93e3239c7a941a18eaa0e740d087110e1e070c25c90952c925ccc04e8a87151a29fca3b88e71c1d18d663482eb07ae0c7c4cd8c2b271a09941d6803d21a222b40878e3101e22bfc20f863500e224cc4c888fd81960dc231ac6d118564e343ca800701e21e9c5a086d705d6266c868841f15da109463483d7063e09941d6803d01a604cc0ca805d1c620d640508361002a2aac3f287552b8e06840e1870f304a2cec25c89b90d9a1b2c84a8b5d2c9214ec1e6c09d006d06560038c6905d60f5c18f8c2b115a043c309938d0a461b4402e8e31040a03c44cd85a30082065413290d1075a04cc2f180dd1296251c49a89f100e218d405083650cfe2c742ed90fc832b)) (q (ReplayFast.packedGroup 6 0x436e36a87531e825cba868ca1127710ade36b82b727c543360e78757071e08b4118829f24e2359a746c7490daa02cc63a8c8116a207cc17f855f069a60a42c04b5f85fe32ba2c1c5831d1a14dc2158b5e8a233db4288505185f24142786c59d1e1942d603081aea14b048c2068330a137249c4b181e4a0a7305c8064fad8daa3eb438846af8d5a1abc0715047a28e442430d50158a96245a639cc17304131467d094ce843f19943068f4682ff02cc1bc85a311b205fc10f8c5097a717344708c7286030c045e94fffa2ce31127f2c00f1fd250a27efc87705f209446dc4fd78ba20e444cc46a5802e1a927a6cf4d09e51eee48f8a310f753f4603f85c89f9b1b64b998d80928300944a04a9f80b62a7a7dfc2fb24d93ed60e096269f570bdc87a4f9f871a53fa7c7c00f0b893e1636e8f60933302147c289989f17021470b83771f0b52ac03f4f63a08e40dc03f4f6190221e4a7afc0350062336a7aec8b32d3e2daa50aca83142a2b7a6c3cf4129b1113636a8d87089a3f7a397d6310e5d3d4e25c8d1e8c6b21c431a4089991a231472e82db01113d364e68b5a9e8321e403f81f910f515f6c0c90c12b9a15f26a3c4bb1a8d3ca63f48d5c9e3b21dc2e68bd694a721dc514801514a630e278dc1ed1ddd2ef6010969704f62ef2764c1cf180a0e3c6f985bf19793abe3aa83751f993ab6c21958c9d2b07aca824e798af614e2716c0871f7a5fec01343a390da0e8c03f4e25860e1c52666cd6f152d317662e8aa2994f1b943c84bc9acba2f22513c5350e1a5632100c2010fde38b446442019aea08046668a268403329c5ff813b124e258c5ad87ef1e3620e47128a6f14e2287c62f8a431a6e21fc413819104020792712c8ab11520444131851516ed329e36487ef1dc631241498ca729ad383e3f78a5f148631244134e07ad1e52e215cc6d50571377e36c86db1e2937163f486931abb21e4aff4d478fa21c5a68ec1c1035933d695a89d499db0444893414f99da053c2c9978f0a0e1b8c77b946d049259bc142918299db053c00680ef065300c417f84370981053e077814f2392347c21b909e829f0ca468f8593029e053493f8ced1ded0ca62c98d1f00665aa40a7927f1dee142c01180ef078e27740cf95111d9205342e485c306524ea4061834c86530ca41a64ced81de0f0484f84ff0826440c01347c98b2612e43e4951099bf1b6436d94f299970944a074cc1a12a0a040e281cb06ee3c54b9996ab242132e63d387a5122d329e9878a3e994b07247c54247848e009a589ca051625324e2e88a8a98870f7c87648d3a102234a288cfbf0eae144261dce9515f123064608b089467219c2998a3298072cc40598b3497ef12bc5e686f304de5b825f7caa51546135c55441f783ee22a25efd7731ba12f4e1a99015069d2d962e18f61097d2d165ec93491f0e405258ec7930ab258aa58dd2bb2d352c5eb2e8b16833b067478a86d903a909fe20296c504fe61b258bcf1506612c5614e941a962745b470f985e90eb0a7423644778b0e18546d0427f88ee09fcb6240bf87221d2443a8cc1311202fca5488ee95e7073c9c883870eaa073c16e82312566100c5de86d92a063c5400a4ae1839e3382542c4b9212920ee04685cd11ae389221cc83b15e1060e9df8439055e060a536c2f703e6531c1ba94c3259e377c1984a55934229da525c251049203ac07084fd004d27d601993de93e7101445e49f18dba1cecbdd96ad14c927263d480a493831c4c2448bba932b0bfcc0e49938f522c824bbc6311ec525ce20d94c692db0fd476f495d9866490a47ec64d19e521ee436987290d717042e484bb097243a479447f38f2e42723e9cfbd0b911ede1fa886b2782329445e476f81ca009a395c8690b9e52b40418b988bc718d42f146ed839e168a368c80d31011a3e3aa8c8e8d0b4e0c84a4635a72a070403f45e3810a4e540e594ac8bc30bfca4245a385ee1014ac5454d802e174435288d918e5137e2c391dc89230be46b39349033207f401a82a527bd121e4718f8c87af21f430a85871a390eb6c0181d286e330ec0a243438f7a0aaa18fc7f31f1e1f14387964b0a4e584c72e97b6851321e439e426584ee396a130c6dd29a61d1211ccc49058508a62e4849d2e7108360038f5e84130bdc96542058712627a0d9c249078906b61c38caa834301ac4f341058eae3f3206bc6652bc2505a06ac8750e6a23bcb5c4063ae5e124441884890e55011e24e85ca800f001c0238c2b07ae018c4568c690612543c7a78043035a0822003c04718560f5c03188ad18d207fc0038ead01970d7c56f400798564e341eb88ad0a46001c137899b05d623fc2d9894d01ad011e61580f100c64e341eb88ad0a46001c137820513360bac576841f2d42329c0c58105123e23fc48b8a3113e6032c4dc85e32012011c0ff8c42819709bc376876f0f6d018e10280d500c6001c4cd8c2b07ae4e34456826f0a46068406596a1031606cc0ff81b725261dbc0038c2b271a0f5c456852304de245c17583090bc226e488a900915c106ce615938d07ae22b4291800704de246c17585b30d1e011c4dc40cb800e30ac9c683d7115a148c137806301aa068447f8995126e03c4050843b18d20bac06585b306e20c6c4dc85a326e506860788205168a266c63483d7114a0bac184839d01fa18bc0828ead1652) (q (ReplayFast.packedGroup 6 0x2c1c3d489f108062f1427f88d52e4e00ccb53914491ab19940318f47114a17ccb2e9405161a2c1c3d489f1178a13fc0c386dd27ea21dc439838b011e5b3476c964b0f220b4472684a48be7061c36e808f133e3074985805b0e924f4438742cd960e0b347a388770b2617cc36e887305ee2c1c16685f303e2566a2f9cacb1e8e018c43b8665161203cc26b8b0d17c62352166cf4700c621dc332808f28d6164c12482cd1612135c58688e31d490b3636e93f10a0e3d8434f82cc88f32c3426b8b090f523d1c03186651616086454e84791596023c2c985f3156a37c45098b89144629c4958956d115117ce1c5934f1c7511e658684d716123d1c10c8b0b0d8642043d480630cca44541c585f32ebe0acc51f853f21ae3b8c845841b139a4d2462281f918a611e402982f488f311e4586853f00c60e2c7a385dd10ee2d34a14813f0f3611b427883c9175527c65838b0d09ae2c24031838b114a199404789f10dba267cb2e95f5065e2ebc02e81ab0b0a2bc42578c0f210927c65838b0d00c60e2c3328b0b21025d7c51f8b871609267eb34930a908359747a18c1d2e0611c22f9cb0d00c60e2c3328b0b2102209cbaf8a3e80c7018c7a342b9822e0512064c06516dd018e0648acb05722294477806310822c2c2f99115116302342c9887724c1210656f80c91596107cb38806301922b2c15c88a511de17ce39a911480c72b7c0648acb083e0ae445288ef10ee1d6442081870bea571c0f982190be650b4031874090830e0c15c88a511de1d6456f80c91596107c43b86650b26267c00a98251082453c458886f0dae1b8cb4089f1156a4f24abc800f082a49624f8c759133e00541848a5d0f860b6446582310fd2499c9618ec70f1d22c643b914f159621ccb97850721d613aa420c759133e005458585f32ce20e0c3ac8d01107a485a2f9cb0b234e2c2436a821881930ae445288ef10ee1994047814f0be60bfc064883729a24b9c42088b10706291a458c66510ee2b7c15c88a511de023c2f980c9106e4b9c420814f29a2164caac89f11b0121060478593029e4f14a1486110ab64632064c08f0b26556443b82b9114a23bc2f9814f116234244498895108203243a687530b8e360489e96d89aaf50a4b4d4d0985722294477887715be023c2f988b10b26556468489f186f22ad454e8b0b13e21b546ab4d0990ee023c97382b9114a23bc2f988b10b2655644508d0903460c02684c2ff0b26199477b94b51a1218448e485bd0932427cb24841b06921cfcaea4ef785fe4f14b4786df242122c604782ff029e21dc33287590706267c696801511624f14a478a47ac7a0d42458c5930c2247242a792c28be7164c0a7866528d651dc8a687c304925ebc274c78f2d1e14142cb8036857321dc33282b909d22c2c7a385f315963a9404745f38572291c7d8982a89d313a454e8767148e2b7c7d888b1156a3d1c2f989f09aaf164c43b8665161244548d38acb08360bfc4398d3d19531b64b4797d48be7164c43b8665222a2b2c17f88731a7a1b5436c8b092d1e47242f991a693e32c1cbb990ae9163291c7d884e924d63d1a274d2c505730ae43b3908111625c2a15ccf471dee2c2c4f88b0d11622b2c6ab8a4715be0ae4583841f07a221dc44e835909d243e45418ca915393bde58588b1114a3d1cab28dd5011927c64588acb15be3d1c6bb901b13e20ae602d8fa51df60ae24f8c66511623d1c56f8acb114a35dc3f4901b0dba291c43b873d13e2008ca9984ff2e4e4da477b4dd580b650ba458cd57148e2b7c43b86651e8e023c5868593113622c4585946b229a47ec2dd9423160e135c6ea8b0891633d1c0478877113622741ac8b0d0fda3cac86e81611f620e0c55a8a9d058222c2795cb0d0fda21dc44e8fb107062ae49068aa09aaf1e545238b0d0f321ea45858b071aae1b5c388870f1df73d1c36b942f2d61355e3328b0b160e3d1c5d1c8771746023a523c8770cca2c147a38f2b161a291c3ca87990f522c2c5838749011a03cc5d1c593174632ba523cb0d1e8e2b7c3328a47159603cc3a88a9d05823bea523cb0d1e8e22940478d571efa2c24ab287ef148d3df604785931bab1b74aac4d579e8e023c58688a52102291cab286971baa4172523cf470b262c3456f87571aca2a7492e8a47156a355c7eb8a829e573d1c56f88770cca1d343ac8753161203cc0468a9d160e3a945859773215e401455a4ea5829e164ca35914d28ee1f0c12497af17461e3ca798ec72ff9375617c87490ea2023c94285931d4a4c8c9a788990b8d117e6188b0d1612540458287ef1efa3104a808c31161e0d0443e8df514be2c0c52186451aca1e544618f2b2aaa1024228845f09fe4b346ea93d91f3130561b18c14a31721b42e25183a51e2c9a8b3c3812e660d4a60ac1b71829413e1f083210ee6017437b849d209d45961af928f161509ee116827b045d451e1f193591d95440e45e8e6b2f1943fe1bc887711c25f2c5e98cc3274d43f6ad185790af64fbc01b437190ee0dfc625842b06e251e287cc7a905824822876c9752bd201fa866c7f516b5416617f888b10ee1b748318db90f9a07e4128934a8fc702cc46c838b080a09fc94d811f2f191c4e7159059205d01ee43b8757071e073c22c90cd002a030405f93932a060cdcb2e94bb0e260a1425b807b0fc53f3636d86d51f99) (ReplayFast.packedGroup 6 0x199c6cf8acb119a45b4841841b09220f248fb8a730b36282449890711245124617f90a10921166e2c38a6f14d229cc4f18981141216ac2f58dad251200f4037405985fe21dc46688c908361fa49f68f3f0f7a354c36b8caf0f1a2d4c02c824f00aa4f2a099cb0515be140c58186671b3e04cc55a4503816a167c452808d011e1cd456591151aee3ca404541338cce161c314859f1a2e29a4464898122da420c2f485eb0a8a2d6c4a489b7121103562cf8acb011e2c0c2c3843b11c60dc41e491f7119229a44c088cd22da17a42f581330a8a269a05acb0500fa035405a85032ac618a443b95691192166c36b87e9218a180c45691e91a2e0f24565907d19460bfc6578e8106fe312c1248055091a2e12301ca73141251a2281d635016b035403e859f10ee229405a85030c061d2436a8d6b06760d2444e88ef1896566a301c5030b3e2c14314807d01aa02d4452960b085623bc58688d31ee2180c523ca731412482a281c50311a72c143a4807d0b3e229431480d5016a582c04797e926ee2c32281c59f114a21dc28188ef1b35140e03e85030dba3cc2281c59f01aa01f405a837f0a0607e443b88a10bae445456582ff292a0424b9984cf1a89140e9ea959a816b21dc452838323b207cc3a897ad11de140c67d834d10de366405a809b01725e0c01b45038ea207cc43b841b29aa366436e88d281ab21dc4528a470a065ae406a94c70ea2114453645038b3e2294523837905ee01f45828a49119a232420d87e9210231149a481090dba07e49fa9733160619dc28184cf0ac63ea42b284df276529261bc82f7119a40dc2eb841b270a299c6224a4780fa3f12517d4191195288e63d8b2c9077023436a883a936f00f408080da91af01ac3b6485196d20fbc17c97f12be920ee047805b14911c0643b88e320b51a9e346962c84ff447c7a88e10830b4aec010984a825b4d8493b40bd8236061205bcb11025a02f405b827e8997464c2968fb684ff09fc55a4453a6621b746df427f91ae5bac05981a1a1025af205bc0bd025a2c4405b8acb01660684c08982904fd0686059887730222e7a05bc12d017a2c44af988d710ee02dc5838acb0166068413fd0811aed068656580b315e206847b592da834357cc41d95091506068458440bd9622222c05e827f156902f643b80bd15e109fe5888a2f2be62c1c46b84531606161cc1e879525aa28bc541917b26861b0c71c8aa71d825eb2096cb112be6235c43b812d11164b54c1e8453145e02f43ca8b03099629fc5588ae915ca09fc56e44cb88a60fd41b8427f8d86291a096cb1115be03d409689ef2fd104b65888acb15be214413f8f6f2be6235c33f80b310ee2fb44f78b07279a1d2455a8b0b161a15ac5418af1153a2c24008806b06c21b247bf8a4d125e132c49f8a1d13064694054951d209604b4380427f960e0e2c43b8c6b11ae02cc9e6827f0d4e05e461e989490a3214443b92e501ea5fa4202838b1ede0bdc3748d1118222bc2428c9ef15962bc407a8b031ede57cc059858710a229ec5468a8f31320baca95485181ea2c0c2c386e901663dbc84088d7095e288c4928e39136e01ac4284a2381ea2c0c0598f6f2102161c58689b705d645ec5538797178126de2c386e9157e431cab782a7178226dc50982f300d208de511892f0eea1ddc17884ef09da08dc5b64a478b0e4d0a514c0eb078127c643b87e9197e42024cfd08322da2d6a46ac1eb1995022e047808d10ee0e0c04588d503e61d44bd695c7303a1b747b58cdd133e342c477814d047e494a274cec5049213a2380d0d902cd166617b987e89174204465446590ee352c614423596e208d21a5d7ed24210bee0cc81fc859b1b64245870e830f0bec98b40f38fa25bca03ec8a50cca21dc031807d01e61c041668f47030e023c3a486d524f227c455a838b184e4acc4508a290bae0d2c7d2949d25be14dc30693d908ca4f642cc91448697061c3a48877071622842eb8a47069614ccb204a47a566580a232c04d162e11947814a2990ee061c3a492790daa023c83c8c711be64b7cb2e84b70cc609624f8c0f31e8e023c43b82cd030e1d2403e8701114a49e4031866506fe27c40f985f5177251124f8c0f31e8e023c565870125b50b36166870181e601f40318f47030e023c39a8acb22ea238c43b847998724452079c07d00c621dc23c80f327462f42079c47900c619947a38975059a03cc38089f11452597425c95793082069c6484a2993e21c041c5887701e622845a69467148a28a42de85bf034e18349e295bb00664512514c38b2bea0ccc954870d238927c61c5886f1f7a57d4a8184010e0a34ba380c87705f20fbcbc08fbd2be903ce43b874901e63bcc3809780859b01f416644799e8e018c23c839500fa21dc73d86970eae28a400a8ed70b26199452e91c9097212ec5c5802688f3445423c8aca8be721bc65444798b26018c43b866506fe10acaac82ff0bc2068c23c81fd054a0f1c1df968f07e251b4aec447980fa018c24386d5059b11e4583407d90ee19947a3807d0b260b3402d8a9f0dae2e8c5b8964b10e62b2c27f965d283a445203ec0631e8e061c0478acb00fa1cd4c16407d9e8e023c0c386dd0be627c403e8749304d27c63328f47011e17cc0c388a5133e566c46ac5f503e917ce586866500c63d1c0478877114a0e2c2f9965d280a))))) (q (q (q (ReplayFast.packedGroup 6 0x174c1c888a100f6038c37286e30dba3c543af9503042a459a03dc877016a02a42e981530722228404584df114a01ec37e40e3816a054c0548391011621bc2cf8b0701c602341cc81698dc21b7c78a965281c7137c15240a9811621bc26f8153016a167c07182590dba1b8484081691606023c1cc8acb041602a41c588e514ce096a105c08b04b205a4581859f011e2b2c36e80e309be4204bb986bf04160ad450b8d24856b29bc13fd31115bd05a60718b0709be17740b4425981c6167c0468b030c3e161c12c8a6f13c6363458342598b3e023458188d3143a054c1bc861f0b0e137c045886f0d7e47dcb6883c90dca1b8c1988c112d362cb45ec8c831a69061615f85b881c7167c04586d5011a2c0c0c28a6f23ee0f240714185914a167c05a815309be01ec04586d5011a2c0c4f18a1f01c60f248fb8a711486061203dc877279a01ea0c2c1851539038e04586d90db61b54437815321420de46c0969b1355022e26f8153016a167c43b808b07165b54472825918722e0c0468a9d1606038c5378a7113c6287c5218185961a2c2454187ef04fd038e2cf815301160e2c05a88e504b22e0c0468b0310ee30e4b6a84df23ee4ba41e48271030a07440718179004e143c5868b090fde2634465841b2f6221445654259960e137c12c82a5960605a630f81692a824ba20b4ca6f13c605a212cc08b09be054c05a859f04b24204105425991ca0234492808f10ee31acb6a838b04b2061407181790d362104afa81bb27e909662008bc508064f7427f825910e6114cb9380312b3e48720c2c337065e0614b2e420b8b3e054c05a88e5011a249443b96d510ee28ba054d77315ca1ca4598408b8152137c0a9859f06f22c3456f8b0701161ea42578b032fd24ba430f8a6f142e278c8428d510b5d022e05484df02a602d42cf88a5011a023c0458acb04165dcc84087288417005c1bc820b245e174c1b8420b85ee060c9fa81f9269102a605a81530152622426f8b0d0b3e023458188a500f6234c2cf808d15be2c243f78d7715962a741608153147e363ca6b88cb0f2a2c2c20d9559269216748f040a982a60de417b88a50b3e137c03d80a90e923d240d5820b1606234c4b38b0d15be2a0c65b8a9c84170de4c0382f727e902a60a983790b3e601c17b88a509be01ec05a867f10ee02349d39211160606ac04882a515522a3c5758b3906ce0044469893f12ce270c05493af041626348418061056a077c35342a595be167c0468b0311a6054c2cf8379114a137c03d8877274e06acc0382f712ce287456687ef119635dc20d8acb269207740fe82ad054a211469b8e71151921162cf815306f2601c42248d382a6301c6159054908b054c2cf837910ee4e9c0d5808d16060bdc9088fe9153a50a465b969b12ce26ac615973089bf054c05a88e127ce137a301d5d31aed140e12797e089bf137c43b80b502a623846618e492f96167c87f82f706f20bec5ec8b4514cd137e018803510ee02d40a988e1198639242cf82f706f2604c04f8a668247048c35e43978f1a4fec42c437182e2026c0674153816a21dc45281530a06180c47092c5072e2c0c2c3861f09be0dc45448aa3002201ac1b08c092a162b2c4f489e3128a29bc0548d170122456c572437189be0e5c581861f0b0e180c05a88e1258a140c1b88a6f142e278c7e3884486e32c0c30f85871bb6345c8fb8acb07920dc4c5044df872e2c0c30f85870c0602d447092c5103e140c0a9867f157629ec54a84af002216a44f289e3138e29bc81d92e923ee14743da83c90a7a27645bb83db07ca2b2c1b88ab0872f180c05a88e1258a140c0a9859f10ee0234047874d1f1a2b2ca24835909be53ecbb98b0b2d6e29bc50b8987072e4b1c55d43978b3e0bac1cb98328c07167c30188d3011e582a469cb030c3e161c301850302a6234c7068ee491a7187c2c38abb1c522b02301c503002a054c05a859f114a022c0ec8b031d224ff42c3861f00d6542c4f18a6f1bb6345c8fb8acb11720f2447283708a07054c45280b50ba63e1c4708503169e5592281c0b51f0e238458685d32322054c24844df8dba201c49c8fa318ae428c9f28bb0854f0a9c55f4153956a02d430187570ea6137c581861f30222b2c2818a830ba60e148c88adf07c241dc5378a7513c6242c2c388770b560174a928153153a0d6cb7a45039606187c2c38877014201ac54e83610a060dfc62580910b5627a44a280110151180e05a944922fe137c2818ab48b37252406d450396062b7c30f858720ee29bc4f18d271505137e2cf80b510ee023404787490daa2b2c26f80d91ad607e47ec8cb109125a0c7d444df816a483c2cf808f016a21dc9e68acb107642048304491956a2c1c54e89ad15bd04ce43b837f08560dc41a8834f07e60514209859703f90356a278f24816b02d4582859f0c5221dc09992e11cf61d340468b030cce124488a80d489232c142cf80b502664b843a6808d1606199c43b8e7b11c62dcc1bf88a50c520bdc26f868902a6545c24882fb18aa4d22248c59f016a4b843a6808d16060dfc4528d6719920f2402e91f7234229ba099c0b5160a2b7c2818b0302660de424883090cce18a446688c922da420c3f4860314061a24838843d124e47dc49a859a8c07199c2c38629185626845c988a92da217a435f87952099124639a83090c52) (ReplayFast.packedGroup 6 0xad66cf88c90ffa0ad2240c3e116ce1204190886305da17ac2f488c90202151415a45af940a29bc70f8687115222b43b8851d28e5169e17b92d68acb12ec9bd4541929226da274cdd72d8113769e283c289b71b541a188071ea9114e14b820e883b0f94b9443dd8f5e54ba1adc8210a8222ac49183e3122d083e1b6904483d305ec1bb83ef085611c4473827281bb377ca81405f80be037459d405f83fe0c2421d805f18d22964ab8405f841e148c3ca805f103e2cb40db835b0c2621fc0f48a59167a319c1ee8af91bc2107459188db118a0f243b99596883b06dc3158e030b4e38721eec8c307921dcc19086f700ba12741a085c883d3148c1ad887f14b231a463381b707c21ed418c877306420bb417786f7021e2f0a06ec05f06b62cb4309843b10ee08540598b23167a514c30c862d0c5e2be4581859307ba260c6348987121a26bc5378b631f361e54bb988ff03d2386c8a7894d15a65c3c01c95fb083a03721eec05f01662cf421d821516461864581945315f207fc1848eab04b65dcc107c05f0c262cb40db835b03fe0c2421d820f207229bc2298c6914b222acab883dc88a706dc1ad8773231e42bc1eecb3b01662cf2107cb2d07920f8459e80b31676463cbdc8e3880bf2cb40db835b16720b0402f83dd167621fc52c8a5f18ce25ac107845309b640ba229c1ff06b606dc28d887f14b231a4531890b18ce3a6452f896b22ee13744d6845289bb10ec27444538f2a360c59e43dd967210ec10a85711645017e59c82c1165a07fc0db835b0c2610ec229805f1312290c4b5882b1c56425c3ca87a90a461eb459e88c310460f2498487f50846042c5bc405f88a62ce41608b2d036e0d6c30984dd105a1c4c520849d0a3e285c62f90390dea21fc08883dd10c21b1c36290731676246c18e88fb15f2017402f8c930b9513760db835b03fe184c21d87950f52148c3d68b3d09ba29044b4917711860f24274d1fd09d1137616081b706b607fc309882b1c56148c3d684dc89d34c2419091ff020e079c4b1891a89bb1e5421d88c310460f2414d930906421fd421192e288a72ce41608b2d036e0d6c309843b136226cc4b4898718be290c8bb887f105638ac14c8b3b0f2a1ea429187ad042a2cf459188c307920c843fa810f26a22de210ac215016d0b0e161802f12fd0e7e36d886f1422074c66f8940872729845048e4686c70dcc2bd857929aa44620c7c8dd13e5015e3498057031e114c46e88bc831f114c34987e9080a305c1fa93ed0a5e194c1cf95bf21660b74a8740578d2602cc88588dd0fd22c243fc8363118a305c0c782dd2592216402b85650af62c6485983930cce538c43e436396121fe434980b3221623743e78c8d02ea10241c98c3109be1c8cc02977927da0d8c274418f8d2623743ea88c5080a0fd49f6839f2a1e42cc0bd818f19e50e4e34980b3216623743f484dd2ef20b741c98c4f2376106c60b8e9b00ae309458c44dd8d2602cc88588dd03fe13743ea88c5080a0fd49f68043073d13760ff84dd11ba305c01388c50f2a1f3cab98e39231e513c55f44e98d2602cc885817b031e220c52c8c6709d233cc63987950f9e55cc71c8d2489d305ec34988dd06fa50220c7c6930fd2063c72d86a32c29063e3498c310166442c46e87e909d2143c3ea857b118a501cc4a95bf07920fd402b93ed05ba0e7cbf4977905d60d8c4418a5918d23dd4718831b202e063cac88b0b0d9e0322274c6930166442c46e8c1718e61e543e795731c721c8c9f684df231e5de226fc2dd2fe9116e236884908e1114e34980b322161e543e78c8d1a0a55cc32586552166114c3fc8af9095e3502229cafb284e2c6215fd2fd04ce5e42000c8cd119210eca9a82ff2ad2106c18488a510ee085485980010c261864581808d0b260e64aac92990b92123ca888e07278a603a000c8c9087608548598d9f057e000458142bf88760854ab482bf0733023443b913d0ba20e1402542bf919242cc1f082bf0ff22a2c0b08dcc857f232485983e12fe63732000c8c907c201ec15b800100e3057c6e64001933e24cc68b8a73141229bc4c383e1056a0004176831b1b5a01c215bcc370ffa2cda15acd1714d22604466842322da0f844cf892712923fec2f589b705690a9694c85c5054a171a15ac6d305de036a152c5330cc204645c642a18c5a61a212dc2ff029e164c43b914d28ee386c784940309d251b212ccadf042b096c10a80e30b9a0c2443b88a504b20ad4470889b113e0d6415282b715960bfc78482bf10da01fc9f182511d8a20bc4218b1d0ca2116c15042bf90ee0bfc78482a511c23e1c2e6955916ca1934328944325ba3b1412485c71dd60f1c1e2843704fa51dc6d342b7883e0bac5838a9d036e228a15ac2152ac50a9631d98091456164c70d973a84b7085407185cd10ee229412d924d2ac9096e12d82152ee62d8c5378a17160e36f454e425b842a5dcc5b18a6f165a41a412cc215241e558a10ac0e30b9a53bc0718f1d0612229410a92db1596082c15b825916163c8c54e425981c63c74586421581c63c7418488a516722a940788acb04160adc10a40f181e2219210ad08129ea2cda105c5cd10ee18ecc0485930f924b6469e968e82a7420c4c6892281c701ec57840b594ce4512054cabf00d62a32045ce852d5901ee05a887702a6137c045886f0152)) (q (ReplayFast.packedGroup 6 0x35ac7ec84b921b5085645288ef21023ec4288414590ee0bfc04787491e8232bc1bf8487160a2c346e18b0a8157011c10a80ab06fe121c1a240ab811e0bfc43b81450e9a02ac49c86dd1b8102ae5818047042a02ac32d8a73141229a40478877028a1d34973844f00c62c144c085b715be186415a8dad14f50ad630c8481160e18640db81b1154e29e430d82b48cb73a1c4558ab907c22b8a248cab916422a848578ae2828b023c05588a5008e23bc7c4844f09222c32055c047114a023c43b8735028a23bc7c496b900c601ce5418b0515be2c1c54e8a071619011e02380ab160e023c4f7905f0b9a2d3c43b87492cae3d0403990810a232c3454e8adf2c0e483455a40ab811e27bc12c80ab156a023c2e694ef10ee2f5c1bc8c9d0dfa135c0478fd706f20bfc43b8db906022c24585819f301a54b404f44d7811e0bfc43b86791fbe36e435183168157023c4f78259008e229405544578a22206a055c4571575011e04780470156417c5864215811e1e548319772815702ac04789ef042a2ad445286e9011e115e5e99564808f023c2e684d7008e2d3c5844047903e02ac374808f13de17344528877008e08549fe875f1939011e3d486e9011e27bc2e682ff09223d8c87a8ce1010a0f241fb81ab08ae510c02340ab811e27bc56f408f971a02ac05988a5016e420404792348a2310d43e440ab8156229405b808f01660b8e5818f47161a2c145838af108722782055c8a5016e222c171808f05fe21dcc468511015632bc36b87c5112a1d248f0835300aa125c246915c88230ff4938933c85c72e3445280b70cb610440478b83287e26544498583111602cc43b8c9b07060bfc2eb8b91114a0bfc05c94bd03d60d2475f82e3267a20549834995971a229405b8411132a023c1c188771de23d1c58280b316061854c188f7897230e0c43b963506a126562088af9171a229405b80b315fa023ca2b8c7a8823023c4ca841115e12e3e4c6899e971b038c5884b8b816e552a208c59f00f62c44208807b162202cc05b805288230bfc44588770daa1d244398c75311a10422cac877001a16546dc848f0b863fe42e44b85809e2e0e45280b71e8e2dce059956889df265482c44ed89de13b45b64801910206c40db8b731706295c400892f0d825c3c61248018b1a163c47b8667184a2324b878801133e422c5634b8394b2571c3338c2522da2324b3c86c30ffa26e47fd89271d622b2a5b9cccd153128c61af91aa8f733fc43dc8c4302be28c4211842118de00ba435c5c910d612ec38697b696e31b74ae3924b0f163b1c1cb4a5d87c20d7c69588811d9618bc3168c5f0f4e432c5bb9351084229725b7c7bd0dae1e343c58ec72a192d9e3729378832307940c880051a7502561ef8d3f28c202525a6d14712462d345b2ce1f2172245a5a6d799168b4d5c74b45a585ee43a45f5984884bf107c94a844312922ddc12f85a496770ddc17b90e917d661e259cc41f23b6367a496cfbd0e0a24b23e9c86d0b8212ec3e9434b8db61b544338ddf2e660ddc1a546ef90be1bbc6634b1da542518c25491ae96330214ae54b1391860f246304acd8db24d7a53ac8c31946092472e4a7185de23ea52ec9190cd22d6a402c66b100a232248cca59185624644644a4d895e1b0443e85711b0a4be452c8a5f036e06e40d889c72882139492a901929f9292e14b89a694931e2c7638856945f45b43434a1d87ce1ec464446178fe243ea2b7c56f0c2d27ce1f782f9066a0cc41c381d493d3184cb6849c3880a3b7a4d9c37305ee0d3a4d8cc871d39256e4408a5918d230ac7cd81b7122e5d1c8be951a89430d7c43f8a6312162964634801907be41240368d6d10c60bb41778cc71b4212bc250810b11e6112c4ad82c103791c7e3f7886105da0bbc739868d0e3d040e1af887f14be271c52c8c69180e319c74c84af21ce5ba46638df900ca040c31b49ad826211224d5c1cf0daa37cc3a587110a6a40d24c4c40b0449261e95a84bb0e2a07241968fd089671b54b39874b1e81028e05184b29307173c1bb899892d314742908bf092cf0fec536496380f2003c1cd4945a3fe426a3bcc377189a5fc48fc42b985fe4f7c15c83c68edf0df417f81088d1f0b7434746cf94421816a8e86c92156469c3028dea8a87093c1248a4b006e13e4a18876e8a2b1ddc3bc86cf0a2a150c89a84f08a4b14c4292493f800e3062499c2dd070e11ba486c7b316ed242687e81791d890516215814491c35fc4a3c41459846498c0a28b6891a70dcc17b94d508da384c09f8031228a0d3443c82fa9147332434d85c5033221a4180489b810a178c43894ad08023e7a34dc07f187e1a6a432c17b0b9e23f46e98bc501da005a428d19f12462e3a424ce7d2ead211636090ab1d39210e37a8311862222aa420c007199d20be16e989e904704341f547c985fe0aa41568597077e0ae41ab429587960bac4d889af130e266c18d83a72bf60a5409a803d020231623b8c82b104e09bc28e8b7681770c1405d472996022bfc6958adc8e473bac7e083c48e27062412a46d386924b3a353c3872f111a8e3c8878d1252156c886469b80fe3e3a343ca6114120e4c83889a68cab317c1c98b128ca72efc43585bf1f7a1c520a0c2dd08de307c964814129a1174e7a98b908b734b642e285c300f2020c25d86db2739120668b8c8b0901) (ReplayFast.packedGroup 6 0x5a210ec5f510da0bdc1c88001043a293c0408f1516d6125cbee964b0816359a13dcb1104b701ec81342599752169c027423d85ee21dc5278fe52421085636e80b3000221dc3f489f1011613aa105c0f1160907f607886a483eb0004acd40f181e2038e07180b681e303c45e980b701e2417c12c8ab481e3173407894ef01e207d42e680b7114a21dc60284592ac907d60f881f481e307f4000971b153a000456580b715be03c455a41fd80022b2c56f81fd0b9a21dc64e8b0d0e9246c458441fd95be2c340fe8001159602dc20f83d1153a43e458341fd95be2a7400088770b9a0d64450875f06ce582c0c08a8283eb02dc452825927f9075e371943c808f011c58841a38336588a0a7c5e52fd5051681f823c82673c140398f7a81772b7430a8ae2811f2c8c30a8f7880e715842aa86b4809b347c6db93f0809714dc528400190ee0bfc04780010b26012c7848e1b03ea32bc322825b2ac9012e000808f05fe013c025837906fe0e140399299009a427ca368590809b00040278b1105fe023c43b859310e602ec025837f070a0de40399299145601f4bb9804d01d24f141ab81a32d1e1b7c247859503fa171c3098491053e0ab444b88991b963cc2039c04b06f200040278b11070a023c0a7841b086a00dc0998eeb145601ca099c04f162244ec31d80728177000417f808f10ee164c439820b0daa58f436c86db2d1e130478785f28097023c00082ff10ee164c4398133009a02ec36d86d50db23604025969b028a22740eb85bb1c0d075e00082ff011e21dc2c988730db61b64b47804d009e1724321864728da537c86a88ef0fbe390475c839e828b1b540278b11026601f4407413390ee173467e9808817700040278b1100fa0bfc04788770b2621cc05d86e10dbe5a3c62a82ff2d66130205dc04d0002013c58882ff011e21dc2c98873029e360405d841b27aa068c373942925ce44f439340bb8002013c588807380fa2332026c04d0836023c43b8383000201cc17f814f1a5a4b9c00a80bb291e575205dc349278a09ec8cc40738eae1d643a88726809b21dc64d83830002013c58882ff011e164c4398fb304ae0d44260968f0db21a5c1cc93c480030004588808f009a02ec44581f1016613bc8408583219101360008b110166023c17f8b85009a3974b1a8ebe809b023c0008b1110ee0bfc0268b851e1236e403f807328aa230cb5287030b9101ce047813300022c4405b80bb170a331444988970ba200547a38583016601cc2c1888b016621dc64d8410826700045888b85011e21dc0998383113e0004588804d01760bfc6dc81450cae22cc96e8d90828b023c43b82ff1e12326c03f80b30b8a5a6c0a2413380022c4402680bb011e01fc2c1888b01660bfc43b81d70ebe4b9c5c28f09026639742e28eeb2d36165c0a2d635056904ce1fe87cd04920a1c39782e481770004588808f10ee0bfc0268db90daa02cc03f8caf1715016654e91f1161901360008b11016602dc04782ff10ee003402c86db173625d405d804d04a2273c22b8c9881771d246c34059811e000458880b3016e01642778419210225d4464405980022c4405980b71e8e0162055c6e501750166af49568809b2dcc588404780fa55a2000c00106fe01340558701008e21dc2f0805900fa5c9202cc08f05fe21dc33c86d71b720944351404d800202ac04782ff10ee013473d8bd111c604ca026c0ab2ac5000605588a50002559400080470156023c026913d00b1018e6158e8680b3018cbb98b03119242cc30c8a471151013600080ab008e229404782ff10ee3c2402c814527c61b940268de3042a4474296867709a60a941df83c1049e5c1c15ac8772c750a9621b843505690856026808f00b222940a293e30dca21b443b82ff1e1202ac0238215286a170c152852f0a5210dc21a867709a60ad210ac8a5008e01640268de3011e05149f186e510da21dc17f8f09000202ac2e8867709a6005415c85c91dd64a642cb83c5086e00dc3c4878704290ae604785d1004a21dc17f8f090a5e14a42de82b92c920d141c18899112e60621a2c2ff10ee48441a892c50eb24cf41dd883d0f1d0ae69e2809d0b2e0ad6a3b9654809b023c02c88a5028a4f8c372886d05fe011c0558063056a3be402685d1002a0ae42e48661023204946da42b9811e21dc17f8f092d4a5a6c013921104920b643ac8723046101360478ef910ee0bfc78483831132225c860857d04fa250412483c5009a172215ac08f10ee0bfc7848001097d05160238ec5011e21dc17f8f0900c657a44668db901ca106c3c183c680b300040478379028a01643e092b52dc90516047887705fe3c24055804710da1b94800898521c219dc26992b5028a0274696947709f208562bb8562828b0bfc62283b32c91016604782ff10ee21cc7ef96c92bf20ae462240018156229404782ff10ee000433c86d727c636e426b81c91f71000602380ab2a96011c0558001164a2c8c0318dea80032c0c33386190156023c0a28eaf00b22b7c1f08dcd2baa10fc00041459606199c43b808f0ea64b9c05582ff028a0de4959807f24223f949e2833107f24ad43ef84bb0b9214bc46488cd0fd2106c42b8fff053a13020a2c0ab1606199c43b808f0ea64b9c2db805900022b7a055c0471606023c17f887701561d2436a8f4118ea32bc0a282150e6a))) (q (q (ReplayFast.packedGroup 6 0x2c4403e807b3061016e38c8877009e010c023805b21ba304c047405b8e32028402d808f80f6011c021804f153a55943ab8a52811b21dc0278043008e4b9404680f51e8d023643b804f0086011c972807d1621016e43b804f0086011c972805a80f701ec0598b11009e010c1c5816b11c621dc72493a3008e22c45e8407b809e21dc0218e23008e4b940598b1100fa0e2c0b588e31c924e8c184843b00022b2c581807b10be2c245838b05219e43740528a9c80f7013c021838b02d62c24027804700860e2c0b58b0310ee388c97280b3162201f48f988e31c924e8c184843b00022b2c5838b05219e437454e88c10b5e411c50b8a1f12ae08f47ab8d6105e20bcc180891703ba23cc2648c84808f011c0598b8c808f038c0278043071621dc0238b8d01ea620c2028b032fd22bc47a3807b0ea202349be86c1011d0236027804310ee2e34c41807b0ea2038c07a8f4715e2011c06b407b809e010c5c6840511b203d402380e30fc6440a023c047171a013c021838b10ee620c20298712de1011e071804f10ee010c023807b1622175c609404781c6013c021838b061210ec0008acb10ee2bd454080470166238c9d18e4902d62c4461d8af71536023457c8e9f1606515c052cc950b5e285c6b08f57014a29cc50488cd0c363e72052c00115964ed4466404781c6010c0278877008e2c4402dc17f3105011e07182f515fa2a0457a804300022b2c0238b0322e202945028a030f521e643d887af138a30ac57b8afb22c21b5c48d82f718e226f4a728a9a808f0234071804f00860e2c43b807d0bae233460293852831010e00080b9016e016c03d8043009e239402389252ca102e6023804f00022b2c05f804300b6011c0008acb10ee2c4403d8ab315fa0bd457a8007140601f48b89651203e35d47e5985315f6184c36e8fee8087013c023874d2892016c0598b1100f62acc023804f090e013c00080431595016e02d804703e2000405c959a80b7013c02380d9160a011c02787490daa036402d88d916223d0403e88e300022b2c55a8b0d000e15c451f8fcb219e41acb0c8b0a80b7011c7d7804e808f013c0008acb10ee03c404680471cf6016c78e911480b7013c0788047011a21dc73d80011596041402d863b2229041602780f1011a21dc0238e7b00022b2c2e6911480b703c4046859300021714b9d85c2808f03c4023804f01ea0234ab2859300022a7c02d8234808f03c4023808d009e21dc23287271851011e078804f01ea011a078cb03020a199c07881f503b22be40598e7683fb319c63493750e862fcc69c81b116d907d602781d9020a02cc620987d1605076602781050cfe00045658b11305a041458186190cce00045658b0d0ae23f2c55a4105960a03c402789ef15e103c603d80b7160a2c0c027807b1622236405b8001159621dc33380f108f2035a078c6670c2a01ec58880b31c86301c501946881af01ec5118c02817f182488a4043872a010a05cc9ef009d026681b805980fe385a027c04f01e200045658059011a07d47a3962080b3013c578804f01e207d402c800110ee01ec58880bf070a04143a881f3169e286406b81d9017202641a687330abe134411f85811e860b8a06bcb4f03e61d441c288770daa3a346cc80b901360b2a05fc04f01e2175c5a780be81330e0c3a8935c809f00045658105013207d410580f110ee013c77388ef18363d14b10404f820a02640fa8059000208640fe8b03009e19142c98dd501ae5c220fec00103ea3dcc1054099813200541c181f500b221dc3a8844d03e107d60598218820b03c405fc1f500b302fc58880f100b201f408280012e2d02fe08280b3210202fa082c00115960164082808d160607f410580f1042a02cc5888b1f00f62b7454083d102c2199c6e6421580b20414105808d042a2c0a082c001043202cc02c820b01e221dc10e838f05ee041478497090cca3d144ba96812002471a10ec21903fa0164059887705ee08745df8cae843b0de443b875f130a08f445085b5060206646644219962203c403e800122d107f61058001159607f47eb883b1606199c13d8001041601640fe8fd7107602cc7b98b0283fb07f410580590d3a2c0c33380f100022b2c1118219016609ea10cc20b042b199c000970883fb0e4402c80f1000221dc4588f4703fa153410a89851e1a2dac43691e11fd2569c9a441fd80022b2c58881fd04b508560108081192d02fe027820b1bea2c0a02cc0bf153a2b7c105828701662c340788001159621dc20f837905ee0164541903704b225645818f47136a282446790810dba36e421c8dac80b30a1c0598adf01e20004565818100b21d24c14804f21023d1c467405984160a1c56f80bf00b229044e280f10002060457880b3161a2b2c58380531bf6131c2d3821d21d635f202cc0b3153a00040c08b0d058201646b187e921021e5436e8fdd0f1a169c9c0821d1ace489cbeb90e8817f08645788287180a2b7c10580b301e2000456585d7017e014c6cf887719ba1b743a88f1b00022b2c7a293f5042a35da10cc28710ee1d44059820b000206047648f1b053e19947a282190c8a1b7417e930b2cb90a7e00a875115be000456588cf0fd24852143c20b01e200045658b1100f62bc456f807d03021cd41e88a83161a28545018a0d1856242c9188a2d160e3b2454e416990de) (ReplayFast.packedGroup 6 0x3146d24789a5462b2a3c3c377185d1c9e53787268f0751748d7476f90f237b4aed966c8ecb15342be80268ec7005476b80268ec307cc929455b91ce15e42ad8d1926c91d7e91b8b75230d1a3e473868e855b0b5415688588eb71d1c8ac42a985aa0aa442c47598a9a15f456c88e71db621746b8906e834f584c0d347578af2160435c4753878221c42ed4751a8be17623a6c55f26fd1d263aa88e705ba05cc64796388e6b157c45d422b91ce137c3aa82dd1032005440e82ad0455000684a8001276d1cce2f491090d111cbe5de885704223fb234bc5110bc9153e43c81f331090b663aa8292855f1d5442e881d10aa0abc15483c3077e03a44378cff08ad0b363aa829305b203a42ec86d9059a1c3c22b85330bc90b663aa85db05e217342c882cd0a165fe4013854f05b25a5a1dec3bd10ce4ab438a80ef0bb216f42449617006d0ef61de886f0d2e0f021dec8730e2a0ef4b0982f089af3cf445e8591271103ae7a587470e5a520481887470daa10ac43c8f5f09ae068c1e180eb01ca534466d80272cda15445de42938db639120a2c29302891cb636c84b90e1d1ca636a874b1d9d1b4e28786d320851c5e3aa87168e4f5d9c8d34717839e32cc49687168cfb173433e47238bb217ca14fc29f07f60cc419797f10cf11c062b28b3a8dcf1b545bd81d90e8e3d04b3946d384664e241df46a58cce16ba34fc4ef1dd603d42e2469d89ce179234bc5d90b4a1b64439469188560efc2f094b708de3a24348467d8b22009a33cd76313aa068a33bd35118b62d6a33ac031034627d2339c7fd186919861fd92c1189a5fc4198833506ea4e02241cb5b139a1b0c5d38d3b0906300232ec8dd2eb1196e45e88bb0b22305a1b0c36101ad192e2f296910be519268128e352e6a176a323d6730c8b1b8436f80788c870bfc1fd90f48c8307c46d681f48c7f03641ac900b05ca082a31ec1bb1f6918ee5868b0b0f322c4230dcb0b0f2e2c1a308ce8b15f90d4e180805506a5183e37086df05ee0ddcb99948f02d1123e2478a928c1b0f4445381f115d6382c572460b8d9247f43fd460987c62dda303d2eb10f9025e04b803682d31b540b444a790f21b840fc84a68c03209c28e882a8903173c27784808bff093c1c842c9857a262a11cc239059117f61769112808b218c02240718c5e01c226dc74709b505063a7814084e710ac13945fb8b0e542a227c02528b5013e5b3804e868f2efc227433d867a0d1a100c79904010d2e36c834a8bf300846bc45dd8bba19f22fbc5dd0cb900262ee80088017177400540f98bba03e22cec5dd0b3914262ee85088a1b177428640f78bba03da2fac5dd0ced17ce3078b028bcb181c58145db8c162c0a2ecd68f1605175e8158b028a03140458145d58c862c0a2e8c647160517363258b028b7b17f458145bb8bee2c0a2dbc601160503a60748b0281df03bc58145b58bfe2c0a2d2c5fb160516562fc8b028b27191458144fb89f62c0a2c8c6491605160e33a8b028b0319cc581457d8c822c0a2afc63f1605153631e8b028a8718ec58145058a0a2c0a27bc4f71605141e2838b0289ff13fc5814511a6622c0a277c593160500ae30f802a89d71b546b544db8f7a136a0a0c3870281132e95e84ca89af00347d6427386fa09ca264d89301c5000e30f8002892f2294c0b42e3acba0b8a24ac3d92f61098643c826089230d7498f448f956e04121afc35f1d31121e1be8d068903236c5be4479ad2a038a232c79f16ad1166909810488af1d54ad0444f8b8221aa1a3c3470da5037e84a80de853f0fec14f444d8dc21cb220cc8df281110469a08098878f10c49fb43bb86ee16921a5d65d06950c1618288d4873f53543b7439b871221921ccc6d51abd0c7e36b831e872b21a443d439185fe4f7a1c7c37322890e2e1ba9748870b21e49f94383870e5d521bfc6dd0d3d0de6128854281f703ec03f43178db60c5a095c6d502550606810818086cf1224a9c4351a9a20b921a4c87d1b5e241452c8a610c5e18b46158a09226645b40988f68868b032c55a42f58c1a2c0a178c61116050b963a781f310f22224a7c8c81092a21bca1242e3804e623c5e3964503a9000600089628597000439442b98002421a15ac00126d50a960009154853f000494142878002554a13dc001271d096e000955e84b30004689423d8002555211ac0012785088e0008bb2843b00042ea421980020e6a10ac00111d5082e0008aaa83eb000459441f180022bb20ecc00111e106060008b4082ff0004474416b800223b2082c001169103d600085da81e300042ec40e380022bfa06cc0011585035e0008a90817f00043b140b980021d6a05bc001166502ce0008764814b00043b0409980022c3a022c5e90bde04d4022407187ca01c2047c00116922b6c59a955d1559022e045873a811b5dcc32d407d9c7221fc52c8a250eee2a9c597918f157d01ee36c848d0e29016e68f8a28809f1e342a1878a808f093c21a951e808716a42d58069228100060278047011a3104588805b00fa2c0c0218001030201ec04c808f161a2724583408f808e010c027887725ca2c1203ec07d011b01ec0468f3080fb010c023800100b60604a51804e80b72c2403d8877009e010c02392e50e32016c0ff808f0ebe01f40238043009e236420285c1117d023e43b804f0086011c972988300fb)) (q (ReplayFast.packedGroup 6 0x2d843ca82f70ca6142c93b85c9001e14ac5858b0d16121fac54e452b90f23efa285c00d2132002c0188ebb13e9126604c800911860d1c67c888514b228945b08795117e0bdc277884f093249dc2e494eb0c96003c2ed852b265600cc2854499893217942f9814927491266273849910e621e471c86931ca21dd4b3c484f89de230c1a38cf916c222fc32980b3109e49dc2e494eb001e17945d291a3258235ecaf7484f89de230c1a38cf916c222fc00690990fa60e4499682790bca1a6495347d38a02222a2b2c0850b9e4d8c2b285ca868f51c41a342b581ea0ad233ad0e907f62efc3ec84bb0fa638942e4465385ee0dd44c4939103820cc442382e70cea002c51446438d36009a15ac2b50b8a159624692768a4f13fc325438b9e12400419a430789fe17ca116c0b31dde07520f7c8bf01ef32340ec400986b2026400484e903de294451f8657002a03d413d869b009612ec0f581c1145a0e2c11388790172213c796400994a2195c0f7802305ee0d6467080850c863eac0048a3f0382172429384b52e665924c2680c704260d34b2693bf01ee19ec2f2400994a2195c042809919c206ac2b2864300121f541a085c9093a149ca418a2315ca2964aa48c672e722ba2004ca510aca338417b808506b2293c04c81ef0cae06ac32180230166129c11685c9093a149c0ec8a1f1a92002471c821f25f632d4596422d868202620f7c0990c9e07bc04285cf2ae907be53483fb19f2193c528809906b213a451f81ef03560c1c0e78a6f0b920dac24e85270a6a2b9452992fb03021afcb2541ef94a2008c0128359013213a451f801514d233e417b921b03de1f643298b9883df005405c8a41045a07bc9384a6f813233e4547835909d228fc53483fb0c9e06ac18381cf0b922a2424e92fb26061b040c085a7151529a667c864f14a2008c04c82f706b23eac19794550356060427481cf14a60dac54793031511294e575930315c9294604c82f706b243a47d58331065e021c01381cb09d1291e0438c8c9483005405c8230947f21a403f8635145b07ac1804a2b89f6003a514c08709de164c1fd8b590e9a22fc42380270a5612d4a7585e4944721f40f84a1f89de164c9b181d904f63cb429a97d891fb05ec2e788fc943321c443481eb19f51fc636087f117e928560fc830082b7056c93d47ad89de1eac77585f30bb6149ca7547ab89de17142e486990a4e1792345c7950d16193c46f88ba8d1702646188795164a1a2c3498df509de164c461823d0f560f2460b8ad5165e12ecbcf468b986228345928099167e1e543948b2f0f5a1eac30985930d16285450b8ad48f572c9404c8b3f10fe273c52c899b18d21eac3d68795118608f41e48ad51c6246dc1758a17211606c47ce897102025bda394c8eb0e5212ec72e958e942f0bac88d83d5267e3ac48cf91b71245285692b8a0d964a026459f83090f2a5c6411e86131c02164a345cb250cce2cfc04c87ab10fe335c4648a610fee208450489cf0d16041c0978b788f732ba459281d9103e1ee2503c715035635b245ec8bb291a22f24f8ca8d01520d9492849ef964a460c590485d8cae173c46f817b10ba14c445d49e18ad60ea456549cf984a13bc2c989c9139e305c46686650bca13fc24549cf919a30942c984ef0cca17942ed848b022b164c2779455201a045488e85c89393164c27781d91842271645d88bf050a179473285da937b14142f249b5801a347c215887903f20d3c1ab837d013d26563aa96428eef003401a881704a9041608283d71655048e0139491066203c4091445582f2115473344f18ef61ddc3fe84f0908f5974423800e931721bc37286e326dd2616b25864b066d2606abe88712e55258e438884700fd256627f879092830fbc44b924b1ae200dc0778d9c927303a44928f270bb124b6849878a924b141c371878a91e71b8470448f189fe4e62477c8ef2cbe16f2477c86f0dc617641e2437f912e13fca1e85f30bca05241bf45bd849259bc6b885bd2a4d18ae2828d7087db18ac31383ec91db189c88885b091d71b546f748e9b06a12f20e1c1c303da02aa472c2d707e20924c0044c389864ae401b85110b061792471c5050bf24ae444a48d9805a19c246aca430585233e92586dd16ce1e2c282850709fe35c401b948100b522ce3fb90cc912f1b744088896913322643c548b18f162f9444cc4ff004d1f86277872d05261fea252c6f30df61b1c13696e08623319c61583110df50dfe01b84a506fd1f760bd87e10fb9210e6338c2b10851f8646f88990fc214c442e48a181d2353c093851100ea141c2f9489f8ae220a443e8bf90fee382c52c862f0c5a30ac7498269115522763ef817507e6116a44cc2d7050a5fd244bc5050f1522563b2851111271414445c5810bc921ee1f883f317310b0e3358669118e20acb7c8c49058521de33386190ca921ae27f85e481cf46dc75880e690cb1fa4a4f485d91be396c35e483d81d217ca41dc09906ca2a0a40dcd71078120669c483c0902b1b545a8874b2bb61c3a34bc55f0d2d203e30991bd0abd0b4e3aa82d310a91fee2ec85da8edf1b543a387fb00661dba3fdd4d124820e1401b85791e76215a3f1c7470daa21e4920966d25e60d9c42b47c98e8e1b5443c94d1248259b41c295db099e48fa3cfc7470daa21e43968f412dfd031635c86b3298a) (q (ReplayFast.packedGroup 6 0x76400495e31fe622ec72a828516d6048408b85c9223a12fc96e821f001a122446487e91dd25c248488252812301cc0ec88bd0122164c72e92a928f609e417f88f4812301cc0ec928b0b92331404880b91446191c34940b980e6076494585c9198a02442e180c329da22144e48665083655a47cc9672812301cc0ec800901ea02e432b80912bc63fcc9dd805d04320262048c0b90cae196472e807301ea07640049389117a331413c80f90b8e1274048809881f33bac9b094c8817301cc07a81d9001217142e188bb025a2dac0908ff280e701cc95190f1081601cc07c80990b9e193c194807f19ee02e411d432980122ad4065807301f2120432785cf0b86127419440f980e64a8c87880f908171f3c3cf94968343180c56540f981320d0404c800900e6025407c849d223a0684194c0091102295c52c899b18ce01cc95190f1156a085c46696852cf23c4c3ca9268842f2b7c5658d110796107c42685e713c10686951864f001217cc4fd9269022e1f5c20740f9801201cc951864f034102e632789fb1c6649a204acadf06d65032039c09906820254039864f2bc65c2c3e2900d0dae1fa43c5878d234609dc851925b2c210256039864f012a173c2dc409580e6055417f864f001203e404a87c5201a0ff49c483ff09762e6405c85c8812b2ad434995692b5619b4337841b10762b7c5868b0b15062c244408e7314761b2452c8a5f14c224746348a251486250c49e86d30f3a025448b41558daa59ca07ccb7b0c9e102c80688c3081a03160748c3c80e70d0403985cf0c9e002497785c301060314af18b6b28aa395420782771311031632780730b9e170c88e849d25de0024c2780911eba4fac3834091956a2b7c5869165160d01ce1a0807302aa0024327809101f2395410b85c924ea5c3400692dd223a3ba45a98a37214650e412988b5006a00c42bf85dd0189085e004807301f239540909361097e085a07cc15500e602443278ff328aa008c010832900ba17242e292750d62003409380f90062094cb868ee8865301cc00482198ad62ad441d8adf0f5a2b2a10bc0090c9e01cc0d0c56b156a20ec56f8acb07963182048c64f0012024408a8e55081e2dac13b88bb13121724a7581a0822b048408b85c9223a17ca048c64f1fe6024488e81150ce9024632585e50d321712039c34100120554194887d14be288452c8c690c9e5d1455a853111860f249c483ff2b56106c048805d1dd6065c2cb80b90b8644742968219284200dc35a80730cca1e2c4648f9920fa0d6484182170635086620d803302524e647cc835906362b7c10bcb0d0e3e2c2205cccc50c9e1ac435686990f950246004815506525d14327853111864e2428783ff0b924c1488e92b9007221f455a8a5918ce02e417f8a611286297c5108c692b56106c10b85972c92024404e803715be2c345838a831612230429d908306be34fc38f8cbb214d085e88e92b928ca0bfc00a93c507723ba43c887e910ce3e64583835704322c2410b8bfa8f97230c1ff93891dd616fc0cb85972f8613e401b87ab886e0542298c1550012331417f864f0f9a2dac5c087cb0a623bac07085c924ea447424487ab254e1e0412786ad0d3259523d5cee926420efa298d74505fe58da194ccc50c9e102c3d5945482ab21f452c864f02aa14341a088f882ab578c004887d14c6242c52c864f05fe0d04194983711861ab42058ab50a1a12742e480cb02a91436633954482ab230c9c4850f07fe0f240048eeb0b7e4d849d497c30a1a00d4260841b02a90ca673582ff0c9e00244fa83c9081622d49c4928b0a1e14c42e48eeb27520ca4a1086b90bba00d4260841b150605541b58ade93eb0bfc4fa80250a6a172477593a922a127d617f802704f20f141c889f51dd649d400587d29313447496e87908e0f4ae403c45b98b8616e425d87072865221627789c48f5b0f2c88d412d9cd604b23d5c4ef107a03a488e8675a9d6176a2b2c4ef0242045c293ca1f0b91103627785db143e53aa205c4ef0c9e4e243d68ba121be445c2f941a19dd6176a0a2c1451769002656f81a121d2102c1fd8565001235240ec85270f5500260d0856507f6149c00440c7883e2b3a004c00906ee33842b281a121d2195c0428675081a0fec27785c9223a287c2f2984d27b23c3c72980c7069a084c00b47ab8f96195c27784ff0bca17cc787814928ee527a2b2c1a121d2195c00480850cea0fec2e785650b96462c67b911d19c2592caf1415b831a5b82004c009034243a41fd80f519e2056a293cfd528f5056e32b84ef0c92149c2e2400999f2056c004452b883e2b5a0adc1a107f62622004c1a121d2143c1e4809900122214531890b0a5605565868a8319ae2b7c222844702aa056a295d0e90cae0fec27787ab1482192c27d800f0a563942520d0e90cae0fec27784ff0c961eaa324c4ef0c9217123d5c4ef0cae17243d585351e5928a63988f8494473f9c4644a1f8be640942ed40f7917e03dc46149899faa2b7a0f7c1ef26fd1926277864b0c92170a427c8630bdd06867d581a10c9e164c309800901321fae442865394c2282424ccb050cce482a0d0c1a1201a230ca2a80870046026417b833506620dd439c800d068249d20d0c8c3068e22fc7d581a1056a291c0ec41a195be126404c800919f2221452f8a4303420d04461834719f2) (ReplayFast.packedGroup 6 0x26402880910d26000443e8a5f14422b7c5788a4314b2301c1fd8e512ad2106c09d84211b3a03142c3866d30362c2c5848b0d153a2d6c448879d180241d45bb86211eed0316062874c812321f4028809114b2301c0008af102aa16740708e5b101e0744ae740e182aa21e436a82f907f64dfc61e909901ca03840898beb2fee124c07881328123000417c83fb0abe1d343ed8c3d01d20b9c6268679030e106c19788cd1196024433287e927f235f42ab82f480a30e7433f8001114a026443e8a59180e03e41fd82f900a238e45788b071b0a06ac19791f900ba203c9bf8b6106ee03da07cc09910fa296463382a7160e03e457885871a223e9c6c2830f2b7903e643e8a5918ce0a9c07c86c315d22cfc57d84a10205051673984a10f3a2de207cc87d14be290c52c8a2518ce03e430884af2a8903e637a81b9036203e408b8d2515f5045e6ba8ee30fda14fc09d814481f354f457e4051800221f452c8c0700a2396c578880f00ba575c20d848a80a30be41fd800111862d8408b83770c1e03e419896730a161674028411790f22d841fd88c305f2198407b833123f2113c1ba833b045903e617c83770c1e0cbcb398511094e070405940f783765fc484c40c38a221fea048c0c301e10006000809880e70bfca96835680131b5c3e28b6730ae01fc72e86d70f8a230c1e493890976172402e8a0680032b7c000800900e633c2004c0090002164c2778345110229644cd80f91c5d00061188001001201cc0488345022e085c10c86671102296463482570dae1f3c4668a2301ee57a420d87e907920ff49c483ff0ba63cbc766875521a1095e5848e83161508ee1768a70846301cc58240018432024410b87cf022e00241a2859309de230c1e493890976172402e8d6d140e06ac43386d90db6351c3aa80008433002455a4117801201cc1a28091042e1f3c7a59157035608c410c81170ad21d1c36a8acf0cce23243f4887905121cec7d0872e8463024410b800900e62ae410c8aaf083e309408bc7470f9e1cb48ab8f4b0daa164c27788c3273a0a042b281170556201c2ed971f21461cfa10cc09100e61b9a10bc073012207647b68b7b042e107c4e7966a842f2b3c56a8ad70fda37d446485930cca221204bc0972c7d05268d18bb681f3199455a8adf1596176c20f8ffc81ef2334464841b0fd229d2060c0e9078102f62ec8f0f0981024604c83410121025e8a7868510e5024604c809101821efc05e809700e600241a28ab5110229645308c691412288ca3d96850536231c0638fe10ad6200418c831d0792043446186131cba41c41c9825d16f1030605e809700e600242cf8099068a2ad44408a5914ae29846338c691336282410b8a2328f62c2c8b687fd2d0a1b0c3a180c10c26126405080c71fc21a241c985fd02b2249c7fd957e818f031c57140c1812e01cc00480bd01320d144408b0b156a2964633947b2d0a1b0c51187e9292e024406085c50b9203d424e86f7036e2a741c082e48183025c05e807300120264a4b8ab510f2288c3f4809100ba0864041864501ee490443983c905d2334205ec0bd0b26025c048807300124cec3df88c31caa04542078e3f04ee0a044c485c90b86192c07a85070182030c03c86e516fe20dc118959a817b026403980970b26192407a809100120d144408a5918ce02f42e4849d223a287c2f281490cca19ecb339717119a15744449685222a577caf686f6817b00241a285930c9216fc0418c8d0b262ad456582eb1625025e04c80970b2639741fe825d0c2601cc004859f068a220452c8a61144651ec63489a11412231c20d80bd01420bfc1e080d30bd617b42c7858d0a8a2ad456f8b05160e267c7f085fd11ed02f61a287ea812f0244039800901f21efc461938907fe07ac2fa81eb28f6288c20d87e91e7e054468f80bd0b8a172407a911d0a5a3ba45f3824f0772134cb248563012d02f679f80790179054637184fd0f1502f607a80bd1dd64d840cb85c302a244742968ee917ce093ca4c41eb89fe17cc096c93901de51da07cc099001201cc1a2888114b2319c048929f114a03e42fa8a2328f61fa4463841b025a17142e480f5093a44740f588c32712143c25a852d04760bfcb3988790dc22774b99835703f61cdcb2a41eb893a1e543819673160e38e4379412d80e603e4096947b1446231c3239724825b01740398009068a220407c947b0836288c463829b0fd2298c4858a61141229644d08c6918ce024494f839d114a03d477585c3093a0bfc1e083c927120ffc28784b52752065c2608039006a576c8ce8b05160e38e455a82b70dee1bcc0dc87b906361da44318f5a81f3002403983451102024405c8c8d01ee4e2407c85c50b9203d424e911d143e4c1429685e507660edc1dc80ef0bb25c7c78796671afa07ac09681ab1c722964633958283d74bcc0528856825b07ac1c0825710ce06a207cc073017203dc9c4850f01224a7c00488a501f204b424e911d0bca1994323823b9c720d144408a63121629845048a5918ce2c1c37b88c90de609bc9f697690f7104b607c83451102297c51085c329da030c32395d508360d340ee9725160e2c24463934c81f303d47758a1f0b8502e60748a1f0b92170c04180f4812301cc0ec80910172164c72e86592bc63fcc13b8a2328f61fa4463944b0dba5c2205cc09100e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c02081d91bea0d7c1a28264874f0c6c10b8b0d00a601040ec87f5074e0d141dc44498c2a36a21dcc7f5074e2c1c132c87d04ca29621d3c87d14b2268494d835f0c264d446b7866707ae29dc2a0899e84cb099455a435fa53617342c8943686370104582405380a60262179ca2518ce0bcc6a1405380a6578a179d1c1256109e655f8dfd157109966338c6906be301c7399351236e3d9c5ad906721525e8211bca5f14862964512827880a70e7402081d9042e08dc2c380531e7a61d430983451102368452c8a61134228245118ab528f62b7c85688c7211e01b42119071133e166c53b42378082076402981b19e7a135c2e68c3c80a7085c020805281ff161c3648bc1095e303437982f30c4208dc509404180820262028cc67180e26e48c086f880832b7c02880ff04ca4a8c02081b119f21d9c40f887d14b2298c634899b1216112c841831b18fe26345ad8971074e107c55a83b785d60f2c24f8d32874f161c6038cf911b62b44557933b143608b408e431bae1e2b4c55e947d11960a3c480426580a2120407f4041836233e43b3800115ba2acc0658af704ca30ec43f8a5914c631a44cd890b25462b2420f82eb079634cc7ba8d9f2bf6099c0204265800206c457b8cf915662b7422495c72aee2b220d8c7bf11b6099439a4041874e0c6c0d880410bce04045ea410385de450408141a1836e161c36188832816296417682ef18ce301c3a186f70772450207fcadf00a203fc1db92a303410ede56f87cf2546455c3b787e92d7903fe56f83b701fe0682266c7f90b0e220c52c8a5f18ce301c51289b91ece28843a183b909820bbc69b84ed12de0a445d344c1877208b4250c743122d0ee62c386212ef504763098e5b101e16a412e84a9019101a6034918481ff01441dc8adf023a4a8c10b867f068a3f542c38ab51a2215ac56583cb1eea46fc4ab89af133a24042238d7718b657ec14780fe877333e40284395895e492208ecadf254604741dc8cf91e9e157c46d88bb13f61e541e483952d0a107c2508aae872b2ad4250839515a1128625086c3232a2a9a250d18f153904760f9874f0abe236c45d811d1066212c920873f09331b7c63e43b999f2236c0008af715922acc1e58d9f147233943328a9b0fd20ee2227c359012a3d3ca47809b06a1099667c87bf11b64a8c36b8be91176099472a844f1cb512063df88070dba1e34132c8db2676099470c444f8502597c3c8948b0a11112e46d855f2675112636e88070f7e236c9258be51cb623149c4857b2d7e1d3c1cb440b95f61b0c57b411d91b6157c45f88bb191a04743ab86b90b06334a1fec0ef0b06176a1dcc74f0abe271443488f30a210ede9518050872b220452c88cd1aee31a44cd8c0a867704ec525432982ca4d6215bc44926aa111a155cb6b04320094bdb42a7981635da13ccf67022d09d630d8b0c82274b04a63866127024d4a028c0510131040e8c08bcc81a714440fc839480a32b7c02880d30206107c586887d14be298c521890b159600043e284210846106c33f811304ea232457882ff0cda224475f891d16b6396c4a9900d26fe0f2455a80cb094249ec3b8844b2f6a35b213ac6d70f8a106c3f487ef1e7e1e2c02798572c2631348a1870f03a61d2c58440d382062c340698050826703a401340d38842107c211800110fa034c10b8acb14b2301c52f8a4314422c1c33f84af04ea2324332813321621fc458442758b0e08b446496df0cda248c93d933f104d085e0008af08307160c01b40d390fa29644d087e90fde1fd446388b312922734578818301a62b2a0c1c6dd1611034e20d82170b0e0bfc79f889101a61e2c27391a30be2060c4db95bc81a71d9c5b58b810782034c07294bf0be1040e58680510002040c46587c50dae1fa43c6878b2c26450c13a8e5b201a0f243f7887d14c6242c7e98b0911d62a72081c103119504ce2af86dd04f2615c09942799026204401b80ef05ea13fc3bf943284af19fc8eb422d8b0e408a081c103160d060e59687671f2a496c0f980b282070144586800115e221f452c899b0fde1fa411681292106040c5658b091b3e21e40c181352bf62ad42d394c70a2202cc0fc8eee845b21f452f89c714b2319c3fb87f50fde19fc4598927122626fc116836906d6004c25784e509c2208469286c5099908c6a6394c30296060a116c87d14c6242c52c8c670459040e84181290cfe229458486dd30ae04cc10c858101fa0ffc07480370206093cbb18ab4845b12bc49191d70b0e2244b6f927b16ee440499f84451e42129210ccb6b1131085ec2b82ff0266160c2c08037049e10d473841338abe04cc27f85072712009c061814581d2353a099cbb70d2d044e36b87c511c6157c08984c309fe4e22028c0511615044e2af88c281f3161c3368f9d01ef188477f405180a2561c58640e18a223852048ceb310fd014604c8001012221f452f8a43144203840288af1156a2b7c3498b0d16162c243cd86c9215603da070c87d14be290c55a8af1161a335c56f8b0b112203da028cb0b00020144048887d161a2bc42af8a5f138e290c7e4867f114a35d43f68ee30cca106c07088c32712143c55a8adf09421e7473980f702aa15b45bb863718da161427189111dea41d400940f79aea3b8c09d87ed0289038661e88b501d21d4a062c3c12bf2160439882f48123) (ReplayFast.packedGroup 6 0x4fa40ac86c103722f32148c61500e5085e17f804f1031066e36b8ecd0eaa0e9a05dc051000201040298147018e0d144408767103e2c140cd8add017601ca0cdc8811ade207c3b3819b15e1031e0a380c7008207d40f88ceb028e000406380e30b0e01040fa86150cce0bdc1fd89a313be28042d5864100ba5a7406b40c7828e014c0288767103e010400080c715ba2b8c05d811390fa01ce333858714b2295c5308393180e26849f48a0900e616a42f4916d131a11f47a640c7818e0da40a380510ece014c40f804100022bc40898aa1195a085a089cd6f0c2a199c2c39083184a45b44648113087e34342a2873283371854333858714ae0e4c0cd4217828e0004020805300a2031c1b48af10b0e0d645508b212b8e2c8c360887d14b256c495040c7828e014c0288767103e00044408a5721062bc42c38217000201040a38af10522031ca3d4291828e161c020888105ee014c02887bf07f64dfc3098da100ba0cc41bb8652842f199c30a93e91ade044a0f7d87714b1066e08993e8828f014402980410002051c148819b2b360a443aa982883371b5c3df8bcf063e3c2c27f96132f6e40f40f7414781322b7c0298051028e0a447ea414780a601441488767103e010410b831b053e051c1a2887d14b2298c634899b12160aac88a8d9f1d62200c0cd8c5b03fe19dc491897112f20edc15b8abb0d060afc15342ab90fa298c4858a5915a22abc15f8c431ece316c9a88c7f20cd051e14f82170636014c0288041059a0da41b5814706b20bdc028835f0e32014c3df88cd0cca35dc3f48925055617342c888b7004e0cbc0e58cc109d1051e14887bf152e29f41dd802509fe051c33288d11e1e2192166c30905221efc4408a6312162b2c6cf8d771d62066c4018c5b0cca1fa415586130b9a1644013825d160e0a9e4918931110229646038c670d82422448b8f392f3a488214fc21700a601441488041059a0d144408a5918d2266c14f8abd15a60f2c1538d9e853f0a4414f8aca859b014c02882cd1611051e27f85910f7e0aac09282f528ee21a40a393d2859b1efc40386dd0b4e1e2c2da859505575edc011812510da0aaa14fc7bf100e1b74ae3878b222a13fc2d385952f6d0a463df812d0522164427f81eb25721442148c59705fe4e246a783c1078a144421b8249006e009c28285cd107909de09285db03df1734013419b82be0f3c22340e18d82220452c8c371ece47547d340738c4e521a028c09900a201cc0208cf080a30e7403980e100a2066c0f78ae9166e044e30a8667184a2e3c84189490226280c52c8689087e2202089c587180e044a0f7c6150cce3a0c464916d15ce1ff484181ef16b6220423b894914b226dc52a419b80a201cc02090b30082288a028c04100a22c12070c0730082000457a8051300a37d2028c0730cce0bfc02980510f9e00043a386d51bda3094464841b0fd20e143f14073961601cc0cd86c9042e0144070969315cd038642f86bf00a61f3c43c91571bda03840d5849d068a220452c8c0718d216a430988c307921dcc55a407383361b24029805116121f3c039915684cf1644461419b842e0144029804103360a441a28adf2d260bfcbb4888114b2301c52f8a21144a31a43328ab5161209dc3fc91a718fe106c09d86d3160a2a74334844b16b62ddc600911f04cd0a4656f805103365a4c17b805300a21f3c020800126fe17342c88787004e0a7c0e88779083659c20cdc0530f9e21e48ab86d501c206ac1a2888114b231a40398adf26022ad2039cded0daa1d1c43c96730a2207e49d6819b1af60a243e48e6100e509de3e782cd0eaa0a4c28842679f9e0bbc34640e183920382028c0510131064663381910e86301c3618f67201226e417791410b5a0c3caa442658b16162452c8c67035e2f320dac6c30f4606d20f7c6150b0e232446690831b3e1ff421f899f0d1225245028a0313c6044e4d085ab136e29da028c05102265c920eccfe31649044e56f8b0710fa0c6c10b8051161629645308a092512367c6338001119a23249a8841b23a2044c0c88ab48227044c56541b5836a1bd2089c2ff07f6044a028c0411fce01420c8cd4d0941014618d866b0cd22b7c5858b071a22014458487f910fa2ff452c8a5f18ce28945109593234e31fc6bb8d15005e120c4b889cd12ca0a44bbf819080a300045788b0715be19ac33481d9068a2ad44408a59180e31a4512844b03de35dc4658acb08361084493892305fe1b4c48b8a310f46218c11d84a900a107be56f83451102298c4858a59180e319c33586690ffe231c8e8826516b507660008af1160e2b7c02981ef159635dc56f87e904ce0daca3f81d91505099e33591d10cd21ffc5ad8adf083e099a0f7c001160e010417c83fb06aa09dc465841b189a03a433081ef0c1e1694b39435580a651fc3a7896684ef19a433587ff23a22d6c463800115e22b7c133c88114b2298c6338c07121609966a682652032245c0ac8447095e38da132c7a304ce1bd20ecc60f248106c63d095130cf904962c8886a80a7014c04c40c1b0ae08641ff80c080a701040ec805304ca09dc3f48001179e1f1445d8be9024a2c146fa81b1081e0a04a2342778f8a22ec5f481250dae1e343c5827706a9112eaf897a0877344dc6fa43a78f8a1e343c58a112c26450a132cadf074e0c6c10b8b0d160e)) (q (ReplayFast.packedGroup 6 0x1b7c00585112ce5045e1ff8097000202a43498117063e2b5208bc0970d26000421582ff24fa0386119887d14b228945da8b0a8153495c5654097960e024402883ff012e038488a81ff014221f452f89c7233e3ac48db8923121e004c64f8af0812f014404883ff015200044e7841b01c2445422f8001263207cc3b08871212a49cca6980972c7e090c2448e5d29d903861ff8acb0153000421d839d018237d433387f70fea112c466409180a2000421d809101522c845448abb15ee348c035836514be11dc521896b01c22b44060906d165e35d477191b70cd6269c62482970506083c55140e19a4629646348c0706ca01ac8cf8eb11a720bac8db8b5b237e0f4c5bc9019095616c2060c00107ea10ac4f582ff1d023afc93e824f06f20492054c0510122000443e8a59180e31a451280c101c2045c88a81fd08560bfc578927d046602a48618bb5157d02a652c8c6918ce056460380010876229411b80a9154e30546ca81b710c2388494083ec822f014404880c101c221f452f8a4314b2000410b869330fa0a0c8db8e51022e2b2c84589cd03360bcc1b28a8c822f0144048887d01820004070821714be290c349987d050639448db8a590372422c08b89cd03350a0e000837b07ea10ac4f58e7d01d211b4bd48027056616446aa8826842f21f452c8c0718ce495c8db8acb233e3ac45ad8923139a066c08b828306ca2a3426082f2822f21f475891b7233e2d6c4e68a5918d2301c08b904b042e0644546419b957e09e4179411795f6339c6fa82f281c321f452f8a4314b228946348c67164a2a1c55c8af5022e0d941e740c180a2024443e8a5918d2301c52b800101c244540cd81fd07ea10ac4f582ff1d023afc93e80c1049e0de4092835f0771049607780e90bb2144401b8b6b004e1b8c3c58561024907f60ac95ed2ca22a5c53e8aaf1b5601ac18d40c180a200044f581fd0cce03020fec0e9076d0306000842b05fe1b7421d88c9119a45b43f48687087203020cdc159150e2ae457a8aa100d606dc60a83af10c20c3c77a40e180020144048887d14ae066c0fe80e085072a041b28ab2842f0bac825806b237e0f4c84441b9859a2b22070c19b10fa29646338c070372085c3358acb156a2c245788a830ad6467c1b280e0842f21f452c8c67180e06e44648c7b042e43141b28a8a842f21f452c8c67180e06e44648c7b218a44dc5658a8b00d6285c8b941fd80020fd417f828506be2bc20dcd257156a2b2c5788a8300d645cc1b28a1683370a0c57a4091960e01441fd821701220564b8c91152bda3c1a048c45303fe01441fd82170122000421d887f14b2297c5128a43139e06e4ab4987d12ea066a0dcc05107f6085c048887f139e106c5308a0914b2000498c887101ea06e42e1849d0a1902465928a87215a0aec5678ab90122159c1b2887f13de1fcc52c847f0a3207f4240c3a11dc5114e41d8ab4842f0fec02882172b35112e4d381311209085e1ff8051139e106c1fd8001042e117a21fd5a91be9085e00093190ec203d484a94290062025c3f48df5042d025e43886dd10f2025a207c66b134d0ffe0288b0487f7014400089eb1cfa0fec20781591d4e0ffa207c051000210ac17f927d046627ac1fd80911cfa21fc52f8a4307fe21fc52c8a25000210ac17f927d04660d04207869300fa2ed4345944c881f01441aa800113d659cc35f86e10dbe176413c8dfd141a463a1ffc00108560fd41bd92572f5211b43498e5d05663b0c11e4091964a2a1c8568ab9176a0d9404843fb800210ac1fa8e8100fe5d1422f43cfa09606421e2c5710585045e59290ad05762ae43a18bb51ae6062c08b43b796d6000436e823d112e16442de802686bf161c30a89a286ab2a8455387ed063f1e5c414431b9c422184187d255231d08de52c8c670f2e1d0c11b42cd95a22b5c5578a4d15a50afe28382f0855726f42ed80ef006d0a9e59780a922e50a7e5688d2515910a1614f814580020fd41429455028a144214fc00107ea17342c88b6b004e092416b81bf11dd0a1600083f51186515441e85070a0a1e1468f8d7124f90a0e43e8a59180e319c5908b27150e56c455c8b950b6249548b942178b2613bc2e185c503eb447432541b980a2184c2c98a2328f642b44638da883370b0c7c8859301910566b438a9c829f31242294051800227f4028414790f207cca709319078e0984a6a94e9137903266ba92b10cca1a72063c7950de2362c46240bb9ede0002057c58715e101460008f6f00a22c3443e8a5918ce2bc4a9d8b0a80a300044fe80510002540446f864f278202bc05d8e39156a1a4c565887d05d629647d38a251192053c58540bb90fa2c34057800111be193c9e09501156a02ec06488c518e6101c204885d018d032673580c70b9e1f72063c37b14b221e4286849d145a01fc2e4819726c24254a7040bba5b65c6456893e1260502be000950111be193cc4a85a30f2a06ac14180af1c7235fc58340af85ee00041b985a3015e02cc25381d480a727f400040518002237c32793c12a0213bc32d89fd23120a14c0f8c170c9661ea020c0c90dde0c72000c0010082014c0288147018e02ec0f881f501c6056405b86671ade2b2c36b87bf119223343f4841b0336085a0acc0d903ea1d9c40f86150b0e199c80189df13ca301c5c48a03210645b483886891fc2) (ReplayFast.packedGroup 6 0x3e208ec00111ba047460b87d528ea22ea08ec00111ba319205dc12f02ba000446e87bf01761fa408e865a817702ec3df815d00020b7446e88591d8e45aca37886710de1b9476f83c7080e094a0aec00106f60fd42158cd8823b026409780bb2b8e00044e181451bea047457a4145800230c4097c0090131049600088dd0f9e43042978dfe823b37d4590858715722c8c2b38acf0d82279c94e892b062a241a089c00107ea1a42085c88314b2301c1168a570b0e00047b3884d023a133432e8ad28183030455f40fb82e610cc23a40f98002237432d87d7191a19f467140e79ae211ca060c4af13e102461c4817501020342028c4b90bad002602880010122002406084050e0257142d18b3b00ba07240e887d91e2a039c1338af114460f5c85640e78fb240340a8809f0cf9030658683ff01f203040488051000210ec073911504ee2a5c43e857114be290c7c9810b15aa35d477191b7081d039e07c805107fe03040048091000203ec08980e71595044e00083f5085627ac17f925701d2038432f8c3d047a19f42c885bb0b4a0734ada8245077903ee00087c50dae03ec092865b022619f42e688b72f7e0b5c0df961319de1444141411380021f1432d812501f61b5c8068c17080e102422884ff043250f49cc89292cce28644de410b959603ee3e28001028a19f42c881fc81f32c3404880c100a203e407d959b0122030407c8051000210ec0ff8dc510fa297c5218b05139e0f1446440fb8b2613bc11e80b9187903e62c980010336403460b84bb09fe4572060c09100a2000407d80c1164e2b0457e86670b0e185407c824315525c6c7cb83f505fe07ba07cc05101822c9c07d8afd0c2a1d9c08940c1801202840288001087603e408581b9018237d483d90c2821703ec07c809107fe1b5c0e240f98122014407c80fb01221f14092887d14c228241ff86671bea112489b40fb961a014408580fb037204bc83d8dfd157d03ee048800100120df40858fcd00a21f1407d8a11013e1e32097c0090142000421d80c18cce03046fa410b812201440cd80f99b8a288a060c7f70fea24146f488cd025e042c8774009961a024402880010012030437695c50b460dccbf881c903a203e4288867d1c2e17cc2ed85592ab63c3ca6a97c881f3000400480c12b8a5fc44f580910b4607440e4805d06e61bb417b805102ba03e46fa83d719cd03e65928a87215a2bd45508acf0b0e0db46c98da11192297c30e8a432bd603e4771415d800210143e286d7201a50f485285290bed030610b8051001208dc0ac888114c2250c52f89c714864454060809104ee5c64b288aaf159e29f454b87ed1aea46dc8d285710cd60574164882a84ef00041fa89eb05fe03840748a11187a08f4c4b82b90b4a1bfcb3980be846f09e404880c11b8a07fc02880010876005411b887d04ee297c5218e51078a423213cc0910182014400480011b8a10ec00a823710fa37d452f8a57164a2ae457a8b23144235d477185870d922634ac9866f109a292a060c0510012024410b80c104f2056488a965111022b3c53e8a5914be29846038a4312862a5c557806b0dae1d9c37488a5074e1fa48d285711aca23b40ae96f90f7509e606087c500020dec09287c50002196c36b801504f2403433e85cd0b225efc0e69613097a01ec141c78b273224a42b093a505e109e60008c17080e118c4ac84ff2146592c113421780a2002421c8e01150e2ae48dc8af4824b3574408881480130244028800100120bdc2d183730b823cdc0e48ead01ea1a6a004c051042e00242c980010d3e27aa004c21700a200240924277964a2a1c55c8b2306ca220c5ff88c914be04ec510876b2dde5cb210bc277042e199c0048051000210ec4e791b704f245b496d844a84ef085c33380090122090e6e288c8846f0dec36a874b2f06153a10bc00900a206e68568a228013024400087c50dae066c0dc80fb142200244ac859320a5002604887c50dae066c0dc80fb14221e343f48df5001103ee3e2800122862b3425d9095182e117c96b80fb2019002604881b9033605640288ab925b6288c56787e9001107f636b85bd0a0a17e20e2c66711921fa41d341b98b82000420283471185066e3e280010e52117a092c59301ea1922048c0911619025e5468c63154d024658380010122168c04b81ab26062c2a04bc091012e00042d195c505ee10140288beb1f562daca2a81252702066c0e28ca70a5252420cdd3811e2a075437180250f2217dc2834117822e0426a6a8108824b00042028beb28aa2dac2d195c500a20eec0e085911e2a054404fc7e91445025e000809106e6168cae2840500a2025c09283ff2b56106c21f819b2fe206e49b881bb06020d342e68869013e05342ed41b9a7020bdc39c8a671b021a8c1a6419b80021014043859328a904961b982f7022e535446996b32961045e36e93812cbe28a439c409780020244ae285a3080a08940e0809707fe10fc28881172fe209dc3328fc2822f117c00040e1800210ac93e4097a98e530c2198d5681232c1c1ff80970122014400080e1222a039e050848b10fa297c52181ff087615c416189051b5e042c07340e1812e02440008117033610ac17f812524fa1a4c070419bae322abcaf686c30f2e41ec481412590f200041be83f513d60bfc13994950bc239340ba81f92e66))) (q (q (ReplayFast.packedGroup 6 0x2cc45308a09166a296461588a916ee185c52f8a43072646dc5bc8125989247ba07cc049008201cc07c812480832bc4000804900e6010459a954d157634ac572817700022cd4aa68b21166222046e78a59159630ac85f91332386000459a8a59185622b41e496d1236e0e4c5bc916d0cce03fa020c04900e604940498041068a05de83d8167a4ae05764208aca82b7235c52c4041812601240398041024b00045628ab92ea22b02039c07315e1042e60a84f3007a19bc2f8407380e62c1a081d76716ee42ac636986512c21b3483a81e480e701cc55a80930196010207fd7450a223a041288a292bf101ce000843b0cfe012455a807301fe2cd45988b2d10fa320c63d90b714b2297c6038c2b000e290c51091332386232c00f891f027627fc4d48429005b232c09d802d18920a5c41587210e4a3c5c30f867081ff042c039cb07156a0124039907b24ae21f452c8093000e4f6c257831080e7040c55a404980920262004c37b001101265788b07009201cc1a2843b06b203fc83d80f90013002400a81f306a210cc93940ff80022b1455c8629095e21f4932846514b2297c530839310be2afc6038c2b1d52288450481250b6222b43da9071021a0fac74e91152b8e2af2039c0010092207c07f8b352a9a2c8455d88811a56373c52c8ae515a230acb6888ad11521d9c1e4879500e604b4a3c40ff809203fc081c0930083220452c8c0718d230ac02040ff80022b1455c862911024e6c257926514b2297c53083932ee61ed43d98d2910be162c2c48c07144228246c285b120e2043474e81af157a571c54a40419f36040c02080ff1101040e4408a5910c2218c081404190be1b1c0204145900e233a020c6c512ee0102097c00124ae2b6a024c049013104963188d0e8207319c6038c2b1ece26e47cd9325020501260248af0823b0fa48908d2880930124583411381d23b1409640498092042e55a80f981262c24360887d216e296452f8c67180e271c07c90e7143503fe52c8f6701f321f452c8c2b1f36319c85b84b1122e40247d382ef2282401c97d40e381f221f2063d12f1199025697d93d704de056a024c09915e2024c55a80e3012a201c36e80490142207cae3888314b2001c07f8ad12e8a2f943b680c70a2103fe55a809301c602544418a59000e0124ae3888314b2319c40380a1103e1db407387951d8a3b2c0bb857d07922284af6908481cf225c49284d1212a35f428892d6812b025407180e681f31db452c40e381c6032a073cb0701265dcc02480e7070207cc04483511d9649cc21b94fa81cf5dcc4418a5918ce3792071c08920f5025643e8a5918ce0252070c5e50a0e030a063c1db03f202aa04ac00115762b14bb990c71a49014e1f980e68093012404c8001012a220452c8c67185631a406395c7156a014c56e8af715022c04b6783e1248e2d8c91b974706321ecc176891b245223ea029c0c7156a571c02940c7956a02544408a591856024cbb98b6315bd03060008ae5166a02debb98b6281270004588404980920262044c8e705ba0dec07d83508093000421d881f0092571c0ac8b1110fa296452f8c67185631a44b58ab500a62bdc54d8a812d9e3e6c8e780110ebd014e583815910fa2964070830a8093000400a800916222ad443e8a5918ce012457b8a9b2dba2bea024d77310fa29646338c0702b23b2c1f482a703222c1a004c2dd0e9e340a000c00100a60222000c0990112000467c800880030264024800918620002024c12f000202247b7804880af1aac2394049809202dc15280f901c603642c38057041602243c481b7109a3e0a024c04901f101a60db86c318ce31a40da86f71c620c7425683d51f024dca024c057153a2c1c04492a300ae012457d8abf15aa41ec1758d112539012602480571eb20224361800102f6237c43f8a5918ce31a455a81b703421bdc37a8ac906fa0bac20c80c68093022402b815900922a8c5538a9b0d86161c5aa92a33145012602b815901124a8c0248b2f15f62afc56a8a8d036e0bac4418b971b55012602b815900922a0453d81a11511012604492a300ae056433f8001087601a455d8af715a20bac03585871dea220c310861d14b229846348feb12860c7488290f712a201240498167234901a640f80890cfe015c0ac887f14b2297c6338c07138e06d40608ab30b0e353425780110a7a01a42d640c190fe296463381b514be25ac63486c3000210ec0db80ff0dee34e425680c081ff21fc52c8c67036a297c4b58c690d86000421d88a5036e1bdc37a8bdd1e6612b4251828b058e619c11d897c81c32a740db83ae81771ff44644089825e02ec17b800106e6022400088dd03624bfc0c790a50a6e17da044c001080a2374abe8f370111030648f801112fe461a05dc001025e237406080bb07ea10ac4f582ff01c21edc089837d278a39f41ab912b08e6067c16d825481830004097896d0177566c02bc05700a6000409780570f9e1d5494b82dd0249015e097811d1612051404c80bb025e047400080f915e202bc71c837b01fe55cc02b87f90372030207fc145013202ec097811d0002066c07c8af1015e38e40ae837b160e2c2c56580ff0f2a042c55a81b9880a4df2085c84d0216279c5099064833704bc04c8145017603e408e819b216655cca139804823b00041bd82dd0e9e04720cdc12f1446) (ReplayFast.packedGroup 6 0x2a5c3f4808d1a3e02ae53287e70a0a35c4b024067800221fc52c8c2b2266319c40f80410b3e56b477e96d107d233b4a9b851f213a5df4836406380362ad4020859f0156024c0318067164218643338de880cf393c3d48dd910fe186452c8ae31856495c8bc406390fe335c0608a5918563ad489980630f5261bc186891700ce2a82031c87f14c2282452c80c116422ddc30c86671bea018c45988212fa502ae00d8ab510fe335c52c8c2b0126001c75a9133018202ac0d78ad1122e495c0c88ae4835f02ac00d8093156a21fc52c80071c9e02a456f410ba4ae2b52055c09300362ad402080ab160d03063d786231ba102ae43f8a59185644cc75a8cd70cfe167c3d48dd90c460c3448b8a9d00cf272c43f8a5918ce297c4b589a1036e463c146922910be21848be810b1245006e00080ab00ce010400d84ef156a03045a38aeb07c206bc593887f1a52317c3098b391d96432c56b87952ee6106c43c81f305fe225c92583572ab60aaa0d7c001168e2ad40338aeb07c2010400d84ef0a8621fc52c8c2b000e22ac77e8ad70f2a067e1fe8175912e5052060c0ab00ce2ad404995c70181030e4298ec70f150306bb98ecb07c22b7a00ecacf158e2974ae38b0a803300045778adb2cfa0bac1e58d771b3e316c14a89012402111c147854b12f20b1400c801d23da44a412f40ab8002019c00d8ab50082030c59a8b3115ca02ac0008b35018205ac0af40c180022cd4bb987951546150c060820d15a1030e586800100ce010400d8ab50e32167c061816b0126057c43f81071ba2296452f8a611d9618b43178c6718d225ac50483e107ce2a6448b81b72dba0a348c78a3522fa2014ba38f6882bf1e54bb986dd100e1e343c58ec71b620e5a0a2c78d18ae215414e82de818719fc55a80410b3e024c061810790fe374452c8c6718562d8c7cd88ab1532473c67640c3808213bc3ca97730dba201c49294d88183201c44b892524962d9c0c180c280cf019c0608ab4820305143e08ec5290217440ba88a081830024080887f14b2001c083406780ce2c1a056c795028a5dca033c00108762ad438c8067015a2d1c5548b2710fe06dc52c8a5f14c2319c615896b14125b747cd80b71d6e0a3448b891f146a25fc40280c1230d02b603391150876006c55a87190082167c4408a5914be29846338c2b12d628240498f9b015a22a44558111016e33b448b891f146a25fc54e81b72dba461c1468805018300447b440b7a5ea473c55040ad8f2a5dcc40388cf1595019e00d8ab500ce0004020801b0a8619fc2778ab50b3e2d1cb8d8aa910fe06dc52c8c67185631a41868f9b239e2cfc04687951152043c893408d919e492ca6985830555019e020859f10fe29646158067011a22a443f8a5918563e6c0038c670cfe3b2c07c83c919da1afc28784ad239e5df454b880717ca009c0749478811b1e54bb98069900e039a033c00110fe29646338c6914c2250c52b8a5f12d6005c21d8aad08d648a4033808d1526123c799974700d24db4817937511f612b4134891a811b150c0bb40699e6609ac4b4806880cf00042a1817700ce2a4c6ca80110159006e55a801b011a02dc598888114b230acae380c0816f006c046800916610236440809300362ad452c8c2b02be2c3405b95c7011902de33f8c2b0082167c18695c7016e2ba20afc093156a2964003801b0012041e92b8ad680b7016c01b4101800200245a3401b80362c1a055cd1b16c5023e43f8a5918ce30ac8e78f9b1d6a23fc4a6891b134231a410681b72452004411d85fd182a0c647fd803d914e472a00dcab50082006c01e8092807f420c0dc403d8e32167c54e8dd10c4a21fc52c862318563e6c48f897f12ca2d8c52f896b18d206ba00dcab50082167c0d8801b0f661ed438c887f14b2317c6158c691342001c75a8b77122e251c01e83e12196420c2108b5b0cda23242a28a9d036e365418c89b710c617c201ec7b50f6621fc52c8c2b1d6a247c4bf896514be25ac63481af1531006e00081b1156a01042cf8b47155a11ac577887f011e296452f8a6114c60e746338c69134225ac504890b003602ac0df803f02be043c90f401b8036148429185170dee4b4c42f86c70d8a472c2f7894b007a23ea055c00110f22bbc556879504ba1e8c97e923d03b62d0c20d81dd01561b74403925b25a2096201fc87f2106298c4858a59134231a4633819f037e0f7c9488d9506321bdc01f8101020e218c176884f088e17ac23e84210cda2d720dfd0831fe2245c0dcd1d11cde28ea0cfc10f033d06c621d8ab50e3201042cf887f14b2297c6158c6912d6024c75a87b50f66247c4b2897f153a06be0db828d058e081c0f38f330bf906865178c2480cf000402e80671526173c6dd406998d2319c2cf8ff1123e246c361897f230e48a4008823b30ce01a4497410f821e0444190419fa24a18e20cdc17900a501ce0088072831f37643d4887f14b230ac455811119ae2484311818f07d6245c0c8ce732106248a0c7c87f14be25ac5218a5918ce09b415e86fb1bee20b20bbc8e706fa05ec2e795170eae0dc401b40f982221bd4bca826d224d01ce530894316ee246c4a8893521a600ea020c041013101265ad88b318da435a020c00100920104b5a80010092010403980f9166a55345908abb16622cb443e8a1d216e296461591c30002)) (q (ReplayFast.packedGroup 6 0x537a185c2dd08761d5443f8a5914be001c5108ad3159e30dc1838ad50dae1ef423d82930e5a12ec03f84572d4a037ca3b8a48860f469c6f5833b1a6d0c06277854301190bce2158dc680af239ca2182db07e2015a177c80716e1041601c809880fb13bc03e400180020412175c0010c750b7e0008fba8597000416542d780025272166c00122450b260009450858f000481642c580022232161c0012b110aee0008d968573000445c42b780020c9a159c0010bf50a9e000941e854b000423c429d8002116214ac00121750a3e0009278851b00048ef428b8002223a142c00125bd0a0e00093aa84f30004b88427780024e2a133c0011ce909660009688848b0004ac2424380025b4a11ec0012bf908ee000945284730004aab4215800208520bfc00102fd05ae000816a846f0004577422d80022b1210cc0011525085e0008b00841b00045a3420780022cf20f7c0011655079e000866283cb000420b41df800210520edc001166907160008aac837f000456d41b98f6a243202fc54303620aac28384ff049e017a0dbc001166a3a1c59041b189de150c2f2412990fe23246e88a590bbe58ba085c8e70215043e2778113021e18ac2f9403980722c1a087c19102265204a9383c10492347c01385070ba217ca03ec1910226537a01cc01b008e006c584807d0072000443f8a5f144229646158c670d82043c5628ab91562041c9a892071089043e0008b1110fe297c51086c114b230ac633881f020e043c4228b0526a22b7a087c87f14b231a46158eb707d22b8c694802f036e043a03ec09300fa04a455a41af8f6618b46e8412990fe296400386c118ce30ac0838a5f144200e40209367160a3adc422866b025106462ea87c103d504a66f588cd08761a1c30c84ef161604a456541318cca0bc2096c50505e104a6089843b0d0e184c18394de8073006c01c804680bf347c87940478002559201cc09300720104023807d10fe296440f81ff0cfe167c02f84ef0a8600bc5588007061a2b1c574808d87fa044c2ed85f30cca160428388cd006e347c281402f90fe297c510936714b247343608c671856041c531890b005e04c4211933516ea0ada017c6c121564d9c422802f07ca25fc2a48d2880bf21fc52f8a210d824d9c52c91cd18ce30ac083806715bd011e03e805f00720b744738093008221fc52c804709de150c55a8007011a2b2a023c6c110fe29646338c2b020e297c51090ab016e2ad475a8e9d025219bca3b88cd0836011a085d5a321fa15ec12794811945011e16e88e715960dec023890908e9041e3da88ab04da1bd205bc87f14be288452c808f01570f6ca8a408f9856321c36090ab239a3a747ce9238811b0ff408994770bb617cc350858109fe539a03ec01b1611017e049867f0082167c43f8a59156a0c3458540398002006c0498039156a559400d887f14b230ac531890b14be2884020807d00be30ac7cd8a9d036e02342e78ebd108a2b7c2488a82811b31a46158c67036e413c56f405f95ce2a9402f8d1680fb2a7443f8a5914be25ac6338b09239a1b0451090ab11ce10ec40f800718561d9c2cf81b71b7a1e541a08acb014a48a4046854300f902360db8f9b1d6a245c5bb89cb12f613cc047918680fb0ff409694770bb621542c0977080cf054c48b806387ca545201cc093003619fc020859f00725dcc71c887f231e29641868aa680735dcc00d8abd157e2a549f6887f2a42232403e8a5903c2077c6338c2b144a4f5c50588ab175a232c1d089d08037006c55a804100c6024c03381ff007202340558b2110fe296452f8c2b000e290c8998eb715a246dc2b89339020e37445b18d630c5a3a4a055cab50036024c033803903fe393c3d4887f14b230ac44f87a91c9e45e492b8ae2811b000440f859f2b5a0234590906d105102367278dd910fe02ac3168a590c5e30ac0039133236e007c4e982f3011900e601c80b70082018c2a18067012613bc55a887f14b230ac0038ad107fa05d43ca8b6324ae2b9201cc00100c602dc36e867f00ce07fc049801b103e2ad4020859f1c9e1ea46ec887f14b2297c6338c2b148644cc45580f907d233b4a9b850f0a3e435c41686fb0fd21fdc3fa82b3047206ac53289790a0e1414491917d025200e401b95af188e10c4a7d40b78cfe019c04980630036207c55a80410b3e02ac8368001103e56b443f8dd1213a296428d8c2b226633b477e40ab9c9e21fc52c8007061a02360858ae880cf024c031801b103e2ad496d887f14b2297c5308c2b148628248998067015602dc5518b2115a23adc8db85711f26041c454862d0119041e3ca87af16f204a40ba40b780ce2ad400d809310fe2964615913318ce018c020859f1c9e1ea46ec80b7115633b41f48b77113e20a44ad88b30cd60d22055c00100ce2ad400d809310fe29646158a5f1486319c40f95ad2a9e5b44316954710fe46dc52c8c2b1d6e44cc5308a0914be25ac1aa81b7051a02365bc85710cd65db2033c0010126010403184ef0036207c55a859f0cfe150c03386dd011a141c3e985e50be6160ca6980370f161e4cc1c824f2749023600086dd0cfe21fc52c8c2b2266207c96d808d15a20ff468f94d302ea1e545b18dd111562b94676850f0155023600086dd0cfe21fc52c8c2b2266319c40f92db0f52376408388ab19da143c28d91cf213a) (q (ReplayFast.packedGroup 6 0x35c416a819b0fbe042a0d3c81f02b62bc20ccc3d907b64a4a0c4c7df0eaa115c36b881c82ef21fc6e88d2914be0f6c510880323c9034e49f815b1591007604c8105003a1d1c36a801903a605dc2c180ef01a60ff41788543034d05de3a394d101a605dc2a1857d0eca1f7c0c481bf006d034e3a380d282ef53440cc87470daa15e42c081770bb63d2c0748bbd004d069e2be81a6837f0b3c42a86a910ad0666a6886d50e8e0e1401b41898e8e1b542bc858101a605dc5de876482ef1b542ed85e501d2069a02dc4ef02a9007600e809880a730ac51288a90eea184c34e401d956a0074029805b1612024c5788adf1102296452f8c2b14424c945b18c7f23ca2c2a075c0eb15d105c6209851080b7006408280db00a6024c3de86d7235222043de88e3006e160c02d410f8b2e00dc2c1817101361eaa02dc11314b2317c6158adf30c6345c20d86130826144415540539612041400c80db00b6014c1ce843b021e22020a2ca9b03322bea02dc6d70f7a044c4718d7100b6104ca3b851107fa15340fe876481d71b24855830680a71a3c3aa8053290215f43ef875881b7074c04c40b98f7a1b5cbed847a803b026400e8019020a074c0498ab5060202e42a184ef01b62204531890b14be288452c8c6915be2c245858a9d150657441f08c7f24023004a30911f0d19036e4408a5f1442377436d8d3d0e56071c93790328173150c27783fd060202e43ef80e90aca176c2c0803705fe275205cc7550a8613bc1fe87e105b21cb433285810bb2232401b840d0fd20b4a00ec09901260064082801d017202f60368ab48173005c47380b90a8613bc1fe803705aa066c0bb842b05fe239c3ef80bd0af612ec15492050b9102f6a40802704820e4205cc54309de15e42c08d190bca1f7c27b855a80db0194440401d80320074082405385ba1a3c4739481055e1f7c0bc875700a5019652c80071595007616e87550d1e150c1bd801d02f605e43b1401d91ce1d5ca6a84748033026458280eb017a207c00c801d0cce02e41168237042e220423b861514b229841c9806d00ca26845048a771ade41c406d8949133d02e633387190c3222040c48d2b14b2296c026c76d1565007608280bd1e960064075816b0e8e1b5433388c90fd221e46ae838518a259b200cc093017a0074440801901d605ac08287470daa2ad452c8c2b2a7e1e5402680b90c525d4c52e8adc817334ac56f404d900e051200ec019020a02f400e84ef222a1b54b3981be803b041405e8019059613bc07586d52ce644549ff8ac714ba2b5200cc01901d602f4049888114b20074082888114b230ac3a386d519020bfc5a8824329a2398445680ef23d50076615967f045e18a41494019820a02f40ff80eb103e007411684b30031007608280bd1e961b5422b85d109de03ac00e804d017100764408a59185608bc003801c81d703ac582429199724bc448b415b8c3e161c440815b1b4103ae049843b017a1c6440f80eb03130c4444040eb817a0c2c07581051102296461587470daa21e417f842b048622b41e49479077e03bc0c494d1136a00dcb3684cf0bb103ae1488105017a220452c8c2b05960c2c1878e870f2a03aa188c61914c2282462f8667119245b41c990711a1a24642d7430f89de03ac3ef85d101710c2e148959a85970d0c50890288523002405e410f94be288408740bd81322c1440f8105017a0a4437482cb012622045308a0914b230ac60381050dd2207c314939b072622b4838827106162af4558932718fe3b4c4919293126214849ab85a90b620584910430b94b230ac8f38ade85972204531890b14b231a46158ab3042e2be456e82cb2a7e3adc61b83e114ba31fc9a8862d12464a4c498914704de05849d84293842e001c5644291960a02f40e98af1110229845048a5f14420e7421d81050522024c314907116120c1c58542918856207c3b386d70f7a0a4402d81130fd2537c20988c909fe1444098405b8226104c3c6878b11622494127850507e6016a0ecc11305e2141c2828d1f1035074e5658ab5127e024a0cbcf9d234d02f605e809881871ef436b88c90186233206fceb70542065a05ec0df017a44540828acb160a013456f80931616297455a404d82d643b45b787e91016232446586650cce106c155819102264ab415f804c81bf02f488a8b05020a10ec56580df1102297c51081a19612043e54e86051615037e3de80df09de043c0c881fd0ba2009a0ccc87f0d9e297a072c6670c32068206fc6670f7a1b5c61288c9018757a420d87e917ca013c0e98acd1e5e347c1f983c0817b2ad4049888114c6242c52f8a2114b231a461580e5020a001c565816b0eaa07fc17f80c32baa2b7c0ec841b1a2e2d8c30986190f2a1f84149872d0179030e17f87550dae1ef423d81990e22030c149872d097621a40e69477004e5a9406f422f95622ae41168aaf29f62ce4b3f41d9964642cc0ec8b2515c6232cac9813b2dde0f84305894481cb2ad4072809283331d543de8caf052601fa0cbce69122d0396082830b00f20c34215837b05ba1d5400a80f5045e60943f28199034601fc0cb8705097612e4a40845701ca0f0a0cbc7550b8e39b43ef819725da1c3a03cc2ff08560dec3aa889d05261cb403f973300f24bb4b24870f01ca12ec22b430d8eaa1b5c3de847b05261cb425d845701ca) (ReplayFast.packedGroup 6 0x1940bd8019003600242e7801706e2035c13989b500fe21ea06bc0092c15034600480a900320194b05837d10f205ec625839f04e61784a4081f90a9a5ccc28887d281532ad400c893f0151033e3d882bd115609b479940c79c4e00aa05ec66f018d020e4a8887f14c2250c86988c9119a029c09b88b280cb019404940759d0e01d2032cab510fa0064041907b24ae0192041cab5160a02f4004888114b229845048a5f148630ac5869133236e2a0c041805f0ae24ce2041c029010502f6582888114b2001c56588810876028443b837d003221e400d85e103f214440aa40838cd6055a03ad2e915e9017e8998eb7007b46dc5ad916316ed00b666b80c116f100660498b09156a00f40ae805f06ca41ec03c801900ea2a0c66782ff18563ad48998c0704022c2c43e86d70fde0e7433f843b14be290c51088c91196263433789a71892383c3008795122e23944fb802d15e20d04395887280bf057403c801900be21f201ecab5161202f41ce80390dd201e421d80cf10fe29646158eb5018244cc52f8a2112d6290c4d08c6904021fbc5ff8cd7119204ec5bb8917123e246c4d28b5b128e272c4af8e0f03c60a5c0418ffb0e4206f443086cb06320c74279803c819f01e405e801910fe017e5ff87ef1192080452c8c2b073a19fc21d805f15e202b4044405f8fde2324332841b09de017c58540ada266470c9928b76811304ec4d289f911b210a2041c7ef17fe232433784292672078482b84d90e4901f61fe8893006d006655a807d222a01e4582801908762c240ac887f0fde2ffc52f88c9148619ac3348125134d01f600c883b03fe002421d8079110201f480d804080fb0024ad5843b1612220452f8a43078a31ea00cc09300323d645828ab5110229646158eb7014210ec00c807922662c244408a611412297c52187ef18f615bc3358a9d1ed215c47c9407980122c3200ccab5001207fc21d80192036010443e401980f205741ce8075001207fc050843b10fa21dc02087e90d2656ac00c829b15e218a4343407983fe10ec1038009041a07bc43e82bb05860b7c46a8a5e80eb00240234041ab56297c52188c9161a0f1458240198dae10ac17f8e71049200643e385d5097613fc2928538803304cca6f4009803201e438c8009008203640f8863f20160d743f494d1041608d406b9273086e5af2020c019001201e41ac80cb15be113c7a782ff08ba0b92004c00900f200640448a9d00825a1c1b080d88083006403c80090112239c1ac807502f60104a8b85cf11fa005c06883710106534401b80270af20b6c50786bd2552627a004c01900120d1404c40098132006403c800920f62ae41168a9d06da056421d887906b24454557839f0bc2525440681f92e661b7c267966d00822aec43e807f14b221dc63381010a0202b45ce977c80f3026455a807900320d9483d80cb1506239c16e907f09be05eca6a81950af21d5402085cf2e261af495495a280f3026455a801906ca2a0c03e801920f60d1440f8079019e039417f842b15e22c140498b09199e18a46038c2b144a066c08288ad04660c4c2d585b11616574442f85890956037c3be8c371da9033e00c8359068a41ec03e8079043a03943de86d70eaa0b742158a4928ee026c0b79273019e084c388410598563a3c456407980f203960ae809280fb00641a2804110fa2964049807d160e5dcc71c884280fb21f452c800710fa10ec565807d01ca2c12069c08f00af0f6c91d404f81ca21f2026cc2b22c23ac4422401d8c322bd200cc153003a0064057809901262ad45418af10c3e368a00cc0d30032013c0a981050e8e0074050811f0132207cab88a590126015c026411f8daa32045a883811cc23bb2069c153003a207c04c80d3012500660a981050032013c4738075023e10cc0b9808910f21d1c36a84eb03f20eb47ed9031177627042468f0510e620d419c80fa81a7034c55a411f90f21d1c36a94d1070a59b40788037099e1574a5786b30d76214c08f87de80eb0224473817b06fa545c03a80330866026c07d8471277a0b6c090839f03c901d643c87470daa534401b82892cda15e40fc84cf10a65ccc3ef80752779054e082804f00321d1c7a586d502a6115c64086510fd22034a68881502da25720a9c7470daa21e47a0914910e62a147ed404f809e0262051c6c914b230ac51288a90eea177c6f5404f803a006433f81050dd2207c0278093156a054c0ad8d2b0c3e028c584415396122b7c2cf867f0dd2207c051c3e1110234ac7658a5914be298c0c486230c4a31a44e3890b131a31fc0a989bb13ae245c2b9826f01464d620c4ca5914c630ac4858eb51a2e2d8c8418c7f02a6188c4a78329122d056e0ad8adc821714841f1929281b729fc54c8d9314be288407540a381460c82061d62d002207848988724809f2ad406d801d0032207c049810b11022964027805783362bc2027c1050e92220452f8a2108760e740d0842f0e9205cc47386d70f7a030c02b804f1a61042e00e810b034e024a085c0db003204140c4810508760e744408a5f1442068436b87bd28ee030c0858be50f161994a2184f90ab50626473868f061a0b74a4081bf0ca205e41da8188837f1a3c3ef8027039a08aa0c4c2dd0eaa1a3c4738037031215e476e8d188337301c46b91f4809f15ec41f804f29bd042ea3b88e7006e))))) (q (q (q (ReplayFast.packedGroup 6 0x6165868af12ad2394489c915f02ef3e74175853e82e3001c33f859f09de150c0288ead10fe143c25d8a590b9230ac7de81670f2a22a445583d919d9059e0038a450e2a073c05f4155806210ec4408c5f02aa288c041901a82ab001c018817f159602dc1b981251d5a02e436b9107023e13fc3c592ab295624a478885332b760bd205ccb09161a08040d28b2480632b2c05b80b902ce05c4003816711ce0bdc1b983630062048e0038023004205e420181228063001c43f8a59180e059c1b1837311ce1f7c75680310a66096c33288c90fd2214c3858cc900ba47d45784031800e3ab43ef887f02ce0d8c57986e9255600c458581770c2605520bbca59134202bc12d85390cca139c46485e90c3e6012018c50f103e1d9c01886131a5206646e84031800e0d8c1b9825b0a7213f42ac94d50bba00c404e97c882e302dc0b6c00711ce0bdc1b983631e6e1f7c75684bb0c9a0e8c95585c90a723ef400784f50e2a5354196847108de05ccbb841679102317c21d80831609049e00384bb09721c2c08e4051800e150c27781790806021c09385c9030e014205cc007016e02e4473836302ae05743ef8ead0a9a096c33285810b062324a6a80370fd20b5415682a90561057600388e706e6008c0bc857d22321d5ca6a4157800e0d8c1b982f709de3cdc2a187df1d5a12ec95585391456172205cc00706e602dc5798acb02a6005c10e80b90dfa055c3de8159300e056c0108403287a0824283988e82b7001c08f8eac82b3001c04880071d5a1f7c1b982f7023e13fc3c592ab295651dc299864b10d2393205cc0b702a62b2c05c815795e22c143148b0b02ab05dc58440cd800e0dcc959834b01221f7c756870f096e03320a9c00706e60bdc2778f371d5a12ec0a7c5d504f504e61ec8917252604de24a8ed0826747dc1e4848504110496003837305ee0084201940130365b1208fc0250dae441c27f943c810700e4041411dacba003c5e340d18fde4c6a05bc09301a202dc5968ae515a25a14082cbff10fe53dc52c8a63020a30ac4859311234e4bf4080c523252502de58480d110fe1b0452f8a2126ce29646338c2b020e298c4858acb016e01340804105883e4cd2080cadf160a0f4420f920104ad03460498b0701a22c2207dc00709de150c44994d506e60bdc79b8ec52232001c27785d509fe192c114833281a32b2c07d8047000e21fc52c8c2b18ce1b040838a5f1442013458291cd016e03441b980d705ba2bc48af8a9d000e295c3608a59239a319c6158107122e099458e40fb90fe296463380b7239a1b04615810714be288402680d12ee613bc582854301ca011c003977309de150c449837301ae446416a84ff006e160c0d840e58836535446686651379037e01c91f7104647d206cc3d110fe53dc52c8a63266a18c4615890b190e367c6bb9201202a1112021c5870c3e47d4a3180610085035e003836311ce0dcc07d87952ee651dc42c40d190fe296463386c11856041c52b8dd111564f5c1ed8ced0952245c2d08782819707dc567823d158e5e6488740bdaa9a591a056cb232f365fba054c00703960704a218642811330ac5698acf15a229f49b391cd248e30dc9a881612f32248c5b240838c321a92036c083000e30ac17b837300f25dcc71c96d100da22ac5968b21165e0f6c1ec90ab0c5a065a03cc00705ee01e2041c00705ee2b1c5698a970c0a2b5403cd14f1e12003caf3406d800e30ac633975b166e2c94083804c80d72b9c5728ac715c621f452c8a5f1856288402fcc87009900e618480068033144403e400781322ad4049800700f202241f08019019621fc6948a5914c61894615890b22664804004ce730059001e003806d0032032c004887f14b230ac0448079225a44cc1f08d2916c6148c3ca8a631216297c521861318be00e404190cb240239cc20d805f015202b4be688b318da01ac1759075033e2a740e1851081532bec57a8175033e03bc0b8406d8032032c036400789de020c00c80cb0072016c2cf808907c2002443f8d2914b2298c62f8c2b000e29ac4858ad70f5e1ec43cc90cb1ce64804b3c805f25ae449c174811c814f0d04ba240838132024c00c8345015222040688079010619fc5848a59185644cc531890b14be28845218c6918be1fbc5ff88c901120f8468b8b6318fe148c0539327015a5f3463c80bc81a3002400c8abd15622b048628ab310fe06145ff842114b2297c6158a431442470c9938102817b42ac83a85b30ee502a60498ab50b3e020c33f80190196022403c887f14b2297c5318c2b1442242c8998d1716c6148c58480a787c2480473987ef00ce029c89382c10839029e0339127023a218417687212156426a044c01915bd020e04c8093156a01ae0048b0d00320d144408a59185644cc5828adf1d6e39cc9a8803c80a7153436b87c709fe238c261401b8cca014a00cc09901262ad400d907b02ce0062032c4272471006e55a801b01520344004888114b2298461589431d6a2c3466b80c122662ddc5418a9d002202f406c401b8152034400d807900ca19fc21d8009110229844a18a5918564b6c5418af1015a01ac85b89510106434c04480a7119604e4459401b8152006400d805b01ad036652f896b11662d6c0a788ca81a3002405480d100ca05ec06c888114b230ac06b8273079247dc57840d986fa) (ReplayFast.packedGroup 6 0xa7c157c61f04550a7e09b806901b221fc52c8c2b144a09040de8c672ee6301c6e8861302220f24018827f01662c34003887905ee0dcc253829b000e0dcc17b8209065e299c02e81ab184635a404b429b800e0dcc17b84a70a2221e40b481091d0a222a13fc00703fe05e44b988ca82f300e4bb9906d19ce4a1c0bc40d9800e10ec09b80692ee621fc52c8c671ba2184c0de83c90062036411a898110f20bdc1b981fd145a0824a6394e1001e10cca1441c3800e21e470a40d98b3e04dc03481bd10fe29646338c2b087603641ec97730792374401881c30cfe33b428781fd0b32001a0e1c00709de04dc43f8a5918ce01a4bb98dd10c2609ec24e9544826f01a409b81c3183207c6bb98c67185622ac72581f107a22b949638adc83e32b44361829e8387070c09b80692ee621fc6e88a590c4a30ac4558e4b04fe2b1c01f83e30521070e09b80692ee622047658a591c96319c61596d12f66001c30984ef0b3e1b0c78980f9093a19fc13d4137838601a45ef81f1038601a443f8a5918ce10ec61580d900622f7c3098137045f001c17b837306c6096c2c18581257d04debb9887f14b230ac45583d907b6319caa682790d86349407c97950ce63ac409b89168387070c03497731106296463380311d960f240fec00710f23eac0ab41d5800e1b4473141c380621d3c034977310fe296461588ab032b0f240f04157800e0bdc1b994a1041206ac02e809725ee2a8c6318a88812f001c17b809681b35dccb6888ab02222b5456886c32f2a055a034c1c300d221fc586892101b2065454b40d9806203640a341c381b201a40e1888114b230ac0fe41c381b201a4117887f14c6242c52c8c2b103e1d9c018871905362b2c0e1887f14b230acb2c41c380ca184c31181c315062b7c5838a9d083e0f440ea429b94c22824a3d8a23160a0a6c188861926a241c46864229959246d456841d598b6491c6ac41958072063c56840d9800e00e406c8195016600c443f8a59185610ec03482f706e6129c58680c104523744455862507920cbc0ea825d12420faa0cac0d910fe29646158c6700d207fc157819504610abe0188253800e3cd443c82f731020f1cc3f8811004a13e43c7926704a633840df40d980d20abc3ca80d91106296461592e915e1036600380d9055f01a415780af15e246cc58342af80620a4c1568031103e10ec034871910fe0c4458242ad800e0dcc17b8f37100e239c1cd8363045a5a3450795e704a6009c00784fd0f1d091e1888af4803b187c00e40d98f823b145e2808b810e0822034c069011600c412382a9159621fc52c8c2b04fe183406c8b312d0a317457240d98f522bf4575852b01b1091e0458147006108c69ed82ac828f08c4003408b80d221fc52c8c2b0062091c3ca88ab11520f2430981470166001c36e887905ee0dcc25385110e720cdc325877f0115051e003806910fe296461582470f2a22a430988ab079200c41c38f3500ee08cc0a342ad807222a4455811115ae2b2456891c302f312bc2524147800e0bdca638433028d057ebf8838280d300c440f8179045e21fc52c8a5f18ce301c61589c70556057c33f80690f2a3b144558007079203f41568ac915a20a7c54b8beb250e45cc84286c5216a29f2156c00707920f441ec8ae515ba2a64257928722e6421400f805d0356276c19b924906ee29fa034c0690061057e0b5815f03ed0aae01882a989de09ca0bcc03102f208bc4418a591856091c14bc0070f822f147628795002e0bdc1b9815d043a22a40488613045a144419880e50236116a123c09d006108beae3803082f3001c40384ef052608bc3e08ec50f862f1404385d1289e0ad444985c911ce49d40bc8ee9001a094c9169720845f001c36e822f0f1a24949c0965d178e021c123800e8527001c40386dd1e6a24b204ec00706e60bdc04e8897021108360f8820c85131ea412c42738b4e001a08bc00706e60bdc08b832e845708ac56442658fda35d477183a10a290906b688efd1596553412c97530902474a11bcac927b64ba211acc5f01062b3c4908b268467001c28881c105a108be27786dd004a17541bf409d800e0dcc17b8879112e53541c789b32d664f140fc80370a2202740a682be845b21e450a407989de01e2115c92115f908a649093da8427001c36a90e4841b220452c8c07185616a4b30420b856e187cacc41fdacf607c630f8af083df239c0b98583050d07960038ad52eb62b420f1cc2d00e90786536800683a702741c741cd950e356c54041c7807247dc30f88a904e2161c56393271b4223fc00f893713a6000c03741c3800e173c0428fab2e56172c11c848d097d06fe0038375145906f643f8c2d1df906c656b94f715d5069e0718afc834b264c59341a1aa0e001a0cfc0e31501066e1ed88ae82af00e4568810707d500c60188092820b44dc67240b7ae9a1ae2018cb09006202dc3748acb15be107c08240318062024a0aac15702a500c60aa8031159621fc0cac9211619062625d86d70f8e059a0b8c54d004606220aac00702aa00c456580b706e605c40ca80230042100c2be8beb0412601c5a5988f0a2206660cc85070c950666ab486650bb5065e00385071309065600380b7159600c40aa81711d5a143c2a6887f14b2297c6158a43030a062636b811f09fe06248839398831300cc2c0932b05e9)) (q (ReplayFast.packedGroup 6 0x11b4112940103760b8a0b2ca2d03ae058e00382f7078e28b41e6838e8277296461597730062356c61b8af88263001c5e28c5f0876046432596ab0275046601c861303ce046409885ae8277001c07285f3278a308a09cc00705ee28fcc3f85d501ea09ec0fa88a2826f00e40ff843b001a02841b7898f1322265c43e895514b229846158a0915963ac48b0816318de2d144918b771006321c596412b800e0bdc51f8fab19c261fc1e4840103821754455827b0f2a5dcc88e84b5287a0394b9988671845046e45481391159039e7588c2b22c22a2c5448c371361025e17885e502323c92045caa106da2a1a034c08f164500c6bb991612da222acba9862d07b23ac4018402980520a64107816480a3001c17b8c0718ce0dcc04e8795210a33548b9400d801a024a018c9171f3a3b42006c007006201a4045813711022964615800d0456187c45480510f2a04ac0d887af04361d9c8fb82711342248404b81c6801b00c4034808b026e220452f8a4314b230ac028821503a65e9c0b988a9115619fc30983c9001a392c3f68ee31aea535c09d853f189242c2006c00710f209cc0738511220e00340fc818717d60c5c08d80f10f021af435b85532295074e04581371102298c4858a59133630ac028820b0436074cb0088a70606457ca6d841f088a480412f844681cf001c43c82f704e6039c28894d3089a003495585832eca23a2105c0310f2a0144b8680e6826f022c028813711022964615820d041622a2106c03100d21e546f6849d006201a409b808b00a21b540e18585041905ce0288d1b03ed04de003806901160a3401841338daa070a093c16b054502ae4d58006812f21fc531890b00a224845638a971ce60b04820802da10600b2045c09710fe022c58689211595025e003806900621d1c1098f4b004e021c04b8d1b000e22ac1e4818700b1025e003803100d21e5481881c900b1022e155808b00a2578a045c00709de00c40348747042604dc7a58027010e17442e484b911022964615808b0392061c99490308117175c50f4051811601444408a591856025c3ca88a9055e025c003879501560144045803100d21b5443c82f706e626ac513901310fe1d9452c8c2b11560f241048173065e5fc4c0387090a2209cc142828f25760bd4b4d823f1845025e003808b00d200c4095887f14be290c52c8c2b0156014421d887905ee0dcc08e809d024e22ac45483c90222184c104832f00ba06ac09983d902e6025c11082478222296451282648443001c17b8aa918c62a3a0b9c00706e60bdc19781c90a22074436a81090536524458b870b09ee397a099c03915ae2b2456a986b0fda4c6c1f5412781160baa08ec00714b230ac6038133045502ae04580511102297c5218a59185601a40bf80ab0f2a22a411e8259023a09e40929106823b1fb46ba8ee3099214fc21388508157001c0458069006210ec0288881046a05fc52f8a4314b230ac092809d1d5a143c0558dd111565d4c11e82591aea3b8c29f849481570274175407380722a5c06783ea80a301443ca80690062220c52c8c2b11560f2400386d52942072403f81c280a3001c034803111062964615805111560f241048007010e01cc25d8eac80e7001c36a83a303850146003803900d20474093803101160e6444180510cfe167c21d86d502e6074cb008921167e2aa454787a7015601ca0b9c007024e05cc25c84bb2cba0884a2192bd2549088600384bb178a082400384bb178a12e4b2e80870b7e003c01381c92b6e0cbc2348467232d05ce00392ab0e1e1c541d1903d288617242e1800f1c5a0cac19684fd0441049e00383890b9e2662028c00700d2049c5138007011601a40188399024e1e546e8887f14b230ac45583c9023a014488384ef0a865cac52f896b0cfe167c0b986d519d20b5c0d5850f19da0f641348a971e6629f2093c00709de04742a180690062022c1cc80510daa291409380070b92171438584b91791049e09392ab0976550a093c0070a86003c0938acd25b238b4195832d09f60886357871a83a71ebc3d28b3e823b047443f808b087608d20b9c709294104760038173011601a4018887f03a6296461588ab0792091c003819b0a6a12e4386811c82e7001c0458069006221fc0e98dd114b230ac45583c90c2605cc110824783925282110c00709de049c13d41d3800e1e540b981d3001a0724955965d0976550c5e341d3824e066e003817f09de049475685d50d36172404280f482e7001c0bf86d5024a2912045c039000e21fc52c8c2b011600c4034819b026e10ec158817300ea37444558e8711ce189430f862307922bec5648a9b00ca0f640398291150247441c4817b0442232a0b9c007006201a4158874701165b9c40f843b0daa1c643ca870f093a091c473875b02e6001c1b981d3086611c2123c87f003a3c6412342b1811600c4034829f800e0a363a396e70a22385a0a6c14d071d074e00388790e8e1b543878bc519fe12dcc4e880d03a65342066c19b002e1d1c10e80cc8337001c3a386d50d4d022e003803100d23d2c5e287470426022c01341378e8e084c4038343205211ec851926727421cfa06cc625033501a60349773026e06f443f8dd10222296452f8c2b1486036472581f12f4e1fb46ba859f051a4c6c6b288250bbe54da06cc0692ee604dc6e8887f01b2) (q (ReplayFast.packedGroup 6 0x59a048c031008d01e6003803103fe10ec03c981b15c20f2443e809314b20104615901b227e44da03cc031050604dc049405f901a15dc42b404d800e07b48a94031801a00c41ac804d28fe001c17b874f03e6531ca6193bf259e052c8cd860f285500c600382f7009a21e400683590062239c1b1805f00f21b543a382130246009c3ef80f310a6096c406814d29a101e602f804d001a00c403c8097015a04ec43e8a5914ae301c61580cd012208a41b68c8700862a6a066c079045e034c4f4409780be00341ac8031014204c40498091903e036202fc007009a00341ac803100f20bdc43c816d07363cdc43e8a5918ce30ac02a8ec50559015605682cd147a055a018c007009a01e4006835900be00c4066808b053e385c5ed80070e8e4acc43c8c2300aa123424994291bda59b409f8831106a11d2018c09300be013403c843b10f200341ac8091045a022c43e8a591596026c615809718b600c4069c2970139025e00382f70836299c6114091800e017c026807908760bdc40f800d06b202843078109043a005c406809110fa296462f8c2b01f6034c4668b07012e1444bad87311e4a2c2a04bc0070cca01e400b821d01220bdc084880d10f2393430781150e624cac10f809713d10456003809110f20bdc72681090c1e579c00386651e2a56ec26785012982079c10f40d3800e0bdc00683590212183c43c841b1366308c0fc97330a22034a07dc76d01cf020c57a40d3800e133c615853b05ee00341ac850109361a04262809d0a1e079424a849680f3001c17b88790e9e07cca6e82dd0da222240f08e570931017e00382f7009a00341ac8f3700be3d2c756405f809a0034049805f10f2034c03c808a81a7001c02f82f706b23cdc43c81091c9a02147d58ce12bce0f249c0887d0e622964615893b2ee902b60e2836d043101e6003887d14b204ec21d82f706b2026cbad8079012b480c553405f800e3cd40ea404d80be0034026947e81130da454d404d8126017c04480ad03fe013402f881f001a0d640508095000e0bdc065c34b0341025658480d910fa29640658b07007231fc4cd8c2b18ce1b048e68acb083e0f446cf8af104ae4c9c2578135012a0ea2065c03910fa297c5108a59133630ac6038c67158e2b9456e86c1179a4a1c643915f215621145fb8f9d000a062c4668135075502f6544836b15c902b602f804d000e0bdc2f18088814b2a2c1b58ae681130034035c0a515bd013602f804d28fe0032026c093009a001c044805f1d5e01a6003887d14b2297c5308c5f18562884504806b00d2532c7d5408981a60136003805f10fa296461580ad2e1601343fc80bd195a2c2a026c87d14b230ac0fb8a611412297c51086c10f6a1ecc9b390ab01960134582406b801a01ac1b5808901ce2a1a069c00700be0034757808f00d602961b58a82811f001c0068359147e3eac67082390592072c08a802680bf024c052808f103e003402f811b01b1017e07d808f001a029402f816d0276034c58440fb800e017c052881f01420e6c06c40a5800e023c02f800d06b20d8c0ae887d14b2319c61580fb027202943ef8ead2b4615343f48c3304b50296003836311ce029406b811881f700341ac813102da04ec0b6859f0cfe03ec1668e392da203e4455413b95460db45444139800e04c40ae82f711ce0b5416d80ed0eca009c14381ef08c200dc27b988b05e904c6003836311ce05eca8b80ed0d7215343b28bc505b60812076c5810305034e565887d14b2297c6158a2101a503660718af0811f017c098800715e60b7406b808f000e2bcc16e80d706c60bdc473987f0a1e2b2c43e8a59185622ac06c806507920f6448b80ed1266106c46587e923a21154585413180be001c57982dd01ae0d8c473813110fa296461588a91156184c1e4825b027224ca08cca59185622ac1e4811882731604a6a4131800e2bcc16e80d705ee19fc2cf987f10fa143c52c8c2b115222ac67683d904da2b4cbc88ad08233216c990846e81ab30ec07c408f90fa296452f8c2b144222a4974862515922bdc0478af880d330ac5908acf00ae01a202fcb0500be10ec43e809b98be020a02fc007026210ec40f800d06b2017c374815310fa296461580d50116601c565811916160a8404d811b86da2a7208cc0070a220bdc3de86d702b638542018d890662065cc4740d5800e04c402f815310fa087400b86e90876207c006835901423f3404881591d5a143c5658b050137296461591611d62026c334900f0235026e32a88c90c52601202fc131001a21f452c8a5f1856288404d808b1596039c1b68aa500be2a8a04dcb05026221f452c8a5f144201b462f800d06b22b2c09d80d5004600943e084ff0232219c792895928ee428c04d97a28233001c3e0802505ee3934a3b8151293e00d408c40d5800e0bdc5e280d50a0e141408c8ee11982524208cc00729aa121c1c790112e6503560038bc50876035443496ab0232192a06ac00705ee3934a3b813910da035209cc007178a10ec08c864b01ca179419b89b31e1e0bea036c007185610ec277806d1f56338443383c9178a4e04455879512b20b32098cb05000e2bcc16e800d06b204dc09c8acb10fa04ec0988023004a1f0427f816310ce18f4a1e4163800e0bdc1e381651012527a098c00704660bdc5e281310a0e14140b194d52d56) (ReplayFast.packedGroup 6 0x1466038c2b01bd012e0038041001a5d3c578843b0142012c0d3861f0b0e00341ce887d1bf229642558c071856037c3d892e88097001c01c8041001a5d3c57881ff08760e7443e8a5914be319c6038c2b1486012cbb996d11dfa18cc31883eb02f209b498d90851661012e020800d008e010e00383ef00ee2502020c093000e0034021974f014207a402040438126001c00683ef01425d3c1c4882f008321f452c8c5f1856319c40f843b001a0e7401e80fb006100f601c96d1092e553408897530d86041c6b083ea8063001c00683ef02262da46a7841b0a22233433281d8802b078c43e4013800e0e949a28d7e801b0034009801528fd00860448adc802b001c009800d06b2008417b803d0062073cbf6981b135608e409080a503be4aec13e8015097a089c43e8ff503ba297c0a18180807b001c006801300420d6401881cf2fda606c1338acd010e00540078e9503bd00c6003800d00260084018803503e6531ca6193bf029650a426882612bc500d615c836b0589008600380130042183c43c81f3298e530c9df92330e8a1344aed8493006a024c003800d06b20bdc192887d14b2004c0a381f0806b001c6708fab059253b2010c007002600c40108091039e5fb4c0d834b04ce017411c8715093a584c25e807b10fa296460381052e1216c466386650c26161c2f24021800e0bdc0098ae10bc6024c034808e8027001c018800d06b2004c0258041006a0144c038043004221f405689210a2209cc04a8a59185644e43cc8ea1048e379a010c007006a012c006801300aa010c01e83590082601c0188051015a21f452c8a5f1856290c89c915f2386248401081711ca205dcab4405595360db45404021800e14447568bc5004215f41048b4b0332623a021c00d14fa0db454b403d801a00c4009803500a202b4045887d14b22b2c615916122723ac48cf803c806b024c00380410086008c17b804b002600c40068359006a21e40848e4d00aa05ec02b8059023a21f202cc54d0b0213dc17a4057ab764f649de4055800e0bdc0068359006a042429d8041008600c458680310a1e0104025843b10fa296411a8acb185644e402a8af122be3e7424540558f8e027201ac041008600d402580968087001c17b8ead0042524201ac00700820d2c018817f024a3ab4012850f161a21f401a8acb0172441c49088f0806b004c01880350a760b84018817f009600341ac887d14b230acad5841b08de0f241d288ad0f6208f42138f9d10a2458457a4041800e012c0098031001a0d6402a8041015a04ec03682f710f221f452c8c2b008608b42888065190e01443d48e0b074a184c12380b511262c2a028ca8f06da2aa2021c03110fa29646158c0714ae08dc11592e9190e1ea402180e28083024c0038091001a0d6417b81090a760284018804b10fa29646158051046e08ac02080e280a3001c02580550062004c43e8a5918560244006835905ee042429d80b3094e144402b8059238601948af91391f3a3b8c58380511615019600382f7001a0d6413981e480b300c4586405790fa297c5218a5918ce2bf415280570c26224a02bca9b15ee1ea457d8ce729ae080c6b9404180ae467c032885116b62bdc0dc804080ab00c4009804b0876003402a80ad011601b443e8a59046a30ac5128241013a1e540e68d5b06da2a6a02ac093000e003421d804b0062004c43e82f706b2011c084816914b2289461582350482141440893c7074a0f2408b404b800e004c0068359009602b417b8f3700aa3ab4039887d14b2297c6158a4300f208b402c4079800e00c432684bb0a1e00341ac80bf03124acc5658e512ad201fc5868427084a172489c8fbd05160e9429f83db16f101ce0038055001a0d64009804b05ee3cdc75684bb015a10ec045887d013613bc0a740558026003402580ad087600c409d806d10f221f452c8a5f18ce30ac4b5805505522c343d48e0b074a1894311892100e629f2036c0ad1d220db45f7404b8126001c0068359002600c400b806d0096021465e81d1295610ec43e8235000e0bdc0cd84bb292101b6003817b2665012e04980070062004c006835901660214025800705ee129caf3404b806210ec009887d046a297c510806d14b1010664388a900ae4cba009c093000e004c006835900f221e401880cd008226ac43e8a5918ce531c21982f729c250a40f98353180e07fc61582310836620446688cb0cca2c34490804b2da23bf4673863304fd004e0038039019a01e4a63841b03e626ac43c81ff08760034050860f06de265c48a801310fa297c4e388cb0fd21d142638b07217a2bc2066c00700f2531c21982f729c226ac43c8041006200341ac80cd04a628b4a1482752d360cc4b1383c903560e9414e40cd9136001a03cc093000e01e4048981b178a010404bc50f006221f452c8a5f023a30ac5218171030a2b2a03cc0070122606c5e2840307925fb40188fbd0976059c3ca83a50125012e00388930a0a15f42a6815f05e101060038041006200341ac89ab298e106c025822d01262c34583947b0a223b8c7058b0b0c260392025c007006201044d5843b001a0d6443e8a5901262c345838c2b046a382c09582428083001c03c803102fe07fc21d800d06b20244c0d8125178a03d4025887d300e01041638693046a047a025c0072fda28fc7de84bb0096)))) (q (q (ReplayFast.packedGroup 6 0x6141e480dd02620e94b91879504b21c543cc9613096e5d4c95c8166807300e40c7400792c6001a0f3c679000d0796955800683c71c5c00341e1932a001a0efc38b000d076e4c5800683af606c00341d5908e001a0e9ca3f000d07463c38006839f183c00341cd85fa001a0e5ccad000d07261a58006838f582400340dd81ba001a0e2c9f3000d05060a0800683830c9400341bb9306001a0d8cd1d000d06be5708006835b4c8c003419d9f7e001a0cdcfb5000d06668288006832f089400341898412001a0c3cf8b000d061661780068307178c003417f835a001a0bdd4a1000d05de5b4800682e718d400341719f7a001a0b7cfab000d003e007800682d3338400341679e2a001a0b2c323000d058e1688006807700e401d415f948a001a0aed6e7000d056e79a800682b361fc00341578eba001a0a7c0392dc10536bf6800682974f4c0034147a44a001a0a1c03907d504feb55800682773d94003413984f6001a09bcff5000d04d6173800682634e4c003412fab66001a096d4ab000d04aea618006824f531c0034125b00e001a091c03928e5048695a8006823f3284003411da4c6001a08dd2b7000d046679b8006822f39fc00341159956001a087c373000d021e0438006810b02140034109865e001a082c335000d03ee19b800681eb0cc400340f385f2001a037c03900dd03ae1fb800681d30fe400340e587de001a06fc1d1000d03660e4800681ab073c00340d3870e001a066c375000d02b61bb8006813b0e340034081800e003417c965b163100560498081002a001c006881f01420d2c3c387d101b23eac1e48dc9130d0206003800d05f2005404e8001015a1b543a390e5010240c46f68127039201943b285112c2601c450f883d0ea1020600387bd0fbe0fe40748081030e4262056c015017202b2059c0b3000d02e6003800110fa297c510867f001a1e1c02980b92baa2c24211842110fa297c51080cbaba22c2c46496ef216102e6006839d016b03ac57340b380ae144470240ad800e003417c8015013a005c000837706961e1c011850f0fa202b40598a9d043a0da48b7805d0172015c089859712b202d428883b1009502e643e8a5f1442317c5788b05273618a46d08b0b0f4e217c04740b5800e0be402b811309fe144478a83c10be60cb4a4540b3800e1e1c1a58fab0baa261a056c00115bd0276003838d019502463b28070802b00540494065800e150c277972a802b0054032881f012202240038377001a0be404285cf19c23eac527938105020f2495a94430b96447429a8ca72eed0246003837700ca0054048809790fa29646038c2b18ce19fc00680970c2601c4bb988ab00f62c1c00383c9210a06ac19b805d22e501e603c809790fa29646158097001901e643e8a591856319c33f800d0c2601c4bb98b071c7201e44554097ae465b441e4811300ae165c288804a811f2c2c584808da1561c9a038c0570a22023200ac001103e0284006816b011e025c00a80e30f2a01c4bb9409780ca02560038085001a0be41bb8ce11f56293c9c083c92e460e941a086130f2a5dcc2e4911d194d023e003809510fa29646338c2b001a0be41bb808e812b0194048c007010a003417c83771f56293c1e480572eed023e03f96d12ea64d1caa6407f801a010c02b851080d321f452c8a5f144230ac56e8a9b15ee008457a8af926a231fcbe381af00d22112032c09300ca01fc003800d05f2178c40f808981420362038c2ef00e101fe0008065103e0284006807f0112038c0384089800e3eac1e497230c322c12032c065012501ee57b840b01f101de00382f91eca044c02b87650a2217cc03e84ff19e90196003800d05f201942f1867f00ee01ec03fc007071a1d3c77694c30c1e0cf203dd773074a21f452c8c2b2da2319c71c8b0700f3349406a4077800e3d940898073112a043a02bc0070226015a032c007071a00340328077000e003417c887d14b230acb68954d2eb609e203bc00d00861444039c00703820c12021c00d0226165c021804a80e321f452c8a5f144230ac56e8af715ea30ec57c924725ea42ac9a893671d3a01a6bcc807080cb001c04286351f563ed495a81910baa172450f84b50bb1015e1288d4f0dca4ad43e089588097001c00681131b3a106c21b88cd006e19940964043800e21f452c8c2b001a0f2495a9723092e1f04020c61303d500060038389001a0be41f7804106620174b04974f0096085c021800100c9010e003804b001a5d3c10b804107120be41f7833100ba5824021800183d20002025c007001a0be41f780412c1207a40038057001a0fbc17c80412c12012a032c0070712003417c83ef00820cc46528f15185e1444032817b0a9a0ff43e98d71006e21d48284065800e0e2400682f907de01041988ca51e2a30bc27d9609004a0cbc0ce84b70a22126c0bf96c5296e05bca58803708de133c40b963c80af001c006974f0142207c06c8043800e010400683ef05f20e246178331194a3c5425b87d11bda001c652851107120be41f783312c1230bc012832f033a3c5425b84fb09360bcc3bb84d48083001c021800d03d20104021800d009705fc003838907de10ac2378b1505e5010e003800d2e9e2bc402582a700820e241f7839d10fa29646338c07048a010c159805d066e06ac09782948087076c0218277040d) (ReplayFast.packedGroup 6 0x3534578406580060004274888314be288462f9773074a011c1f18dd11c7209e4034808d04750186000800d073a01540a28af8803700cc71c9773000600042cf84ef005613a44418dd1074a29643098c6700361bcc07c849d0cfe04e200dce392ee62cb45979573003637aa023c003000213a4572888314b2319c6158e392ee600341ce8dd1074a041cbca80438222050a019c0470ece00cc021805d802a2bc2021c00d0226010c038805d0ec9010e00680570a22010a02cc001003a005402c819e80bb03ac12495f6808700cc021405190fa005462f80e680670034015800300660004274887f16122b7c52c8a5f1442271c02e8dd11a5209c41f28c2b0002014401a85210a3a526a02ec00d0056000c019800109d221fc5848adf14b230ac311805198fe019c9238b06808b09ac13793ae806b420c422403381e613bc0c88113024257dc1e0938102120cfc0ef402b8006003400fc0e505e64e040bd40158b0e187c006839d10fa001cb918df914b20f941f18c07185626848fa88a90a42007c47f89d3129a472c23e80c68007000c0ff8001006600acbb98e39002a207c042803500320ae443f81bd1ba2240c1f283e314b2295c318814f18ce30ac0c685a1125d0056019802b2ee6000c1d281ff10fa296400a805107c630acb68863114be288462f8e39011d00ae023803300061d9c0ff881f002a0174000887d14b2297c51089a11856301c006839d15be02bc30f91f523ee2c240cf932707c616a445480610a4250ec949801f11fe00140c986eb13a625340158547008901760668003000200341198077008500560008a8115ba2bdc00a8af8808b13cc022405995ba396457a4033800610ec578803300a338e4bb9800d073a21f41d28a5918ce30ac51296d10c6618c4017403380062bc421d80070066011a003c87d14b230ac30f8007115100ce006800101a60394119811303b24e5c0bb402f8286041c1318b2d165e55cc41c40218c263742009c42d049e0662003c5870c3e00341ce887d2e4637e452c82710a420142001c0031c72001c00680f3019a004c58340038042001c0008003042a00d46e883a50c260f2401786190506000400680f3019a074c0cb80f503b6021c0ea8027096a13f424d84d500663c7c2ba94210d7100be00684ef01e60334039819701ea076c070808703aa009c25a84fd1e3e0932001c003001a04ec00380f3019a00bca2183a5079203d404381d51d8a009c25a84fd1cf100be00680f3005e0e940d583c9021100be43e8a5918ce30ac74381b717962c8a010c00d01e6034c08c817f01ca00042159479278a494c108846f08da39f435880a880332cc45968201165d005e71c8001165e55cc05e8128800f01640038b0c802b0dac017400780020054003806a802b2c240038adf03fe00bc5834007aee6003409d8795000203cc07280d305ba06c40ac81c5000e076c0ea84b509fa054424d8e6128f2035c424400389de003400080f300ee04ec0c881130242056401383c1010e17445f040018126000c00b80210156005400c800115e251fc989403980722a6a010c019002e02245838af10c3e382a00ac00d000621e403781cf0f2a005401081d1110e0baa010c02100b31ea458340218032022400bc017001a03cc0c181bb012900660068003002e03cc05681cf10f201bc00c813303a2144406c812d03f25d0c08480b10766016200cc00d000621e403780150102008402e801900022c1c56f841128fe2a746ec82c114b2297c53186310c6630ac521890b248e363c7158e730fea0d6cbb389ac8043017400c801700ca19fc0008add00422a6c57b88811ba2296452f8c2b148622ac92383dd19d90066001800d01e602740e081ff002e019400a8127083610d421b887d010229641d28c67180e30ac4548613022200640bc88ca803301cc00c400381422bc405c80030c0d02fe58482011615021657c820115f5017600a8b0c8007028402e8085001a074428780b901121e643d8800128fe2bc430f80af110234a452c89a1000502e604280b9002d028604281bb002d01760428795002a0034079809d035e03540c280dd02621c5425b961302ce4ae4b0e4009a1060022011c2892a99005e0118017003a003400a80ad01e621f4b918a5914c20f246038a0901ea51ec511805d118e47d434a4017802e073c43c80ad001a03cc05081330a2203640fc810903520ec41a740a1801a005c43c806f0046005443e8a591856020480788a881031e540ba827480df10dc0a54023802e061c0068017012a073c0b99672800702846d0810d003e246c4e98935000601ba00bc081002a0284042815f153a21f45308a09160a008c00b81a7144620849d94017810a057c0408a9d002e008e000801510fa296452f8c2b148605ba00bc001002a0204056800d010a07440af8169004612dc00b821d017e45bc0ae816682df356c56e8afd226e363a0b4c015001a56ac20d808502be07443ca81e505d614440e480ad23c223c41a688172e65057e040818e810b0054023408182de0f24040808502d200340b780e9079200540e480bf3136057a0b4c01505061864b914085801a05bc09080850baa13bc2e484bb01290206006816f02420f240b48085002a0354040819b02e609d40d297230c2618642e484ff096a1c8a0c7c015001a03cc04e81c701aa)) (q (ReplayFast.packedGroup 6 0x1ef400686d72352015c288804b079204840209722805f005c56f402b92462d6c65c8dd11d9618c4304401183c233bc50f400595e200340018023000a005c43f802f0056018c5848b0b0ff20042017c00d0006008c0028017005e19fc0158b0910fe297c5108c7f1616469c21180ca805f2b7c584802990fe00a45308a631216282452c8c2b18be00bc5824025804a037c08d402f98fe30dc0b09351169900ae000800d073a036c573402381aa1d540f18d470fbe021c097401194be288463f91e501450016578800303961d9c00b881f10fe29844a18a5f1442271c4b58a5918561ba40068adf000a018c58480230cfe26348418c7f123a24dc0148a9d0022030c01d802b119610f41d288ad008a0402015c87f005631fc531890b14be25ac52c8c2b0e3a231c107930d0886019c31188ac8057297c4b588c9119a1c74220820e80530004541402382d6027c5b7400589de044c00280b3032205ac5b797e502ad005e00b859f00430034072800111c2062200dc87f14b230ac603800d073a187c2c391f701c637448718f010a42048a00bc00d000610ec08b801700c205540b68b05013621fa00bc003002b003408b8013801a004c072800102f6043c215947905f64f141a6400f8b0e03da002c09101d603cc08981b30121000e0498001000a003c43e8a591856005c00a96d10006187c01040038006003c43e8a5918560054b6880051dfa0f2400b8a5f148628940068613000221e400c801b10da14440fc802900564f142db89ed004657e42aa8222805703cc062402984f22b7c54e8b0704b21fb4be8401b801a006443c8613000203cc00d8029278a00ac07681fb086a0d5a015c5e53016008a014c0f313aa03b42ed4023842a02da00dc61304f20964064954c802b005c0028001001e1d9c00d80150043015457b803915f9006e0078005001a000c00d83a5079203fa00fc8930bfe01f200dc00d00061e54040924b01de10dc6d984130792144400d972280330034072800110f2043c98a4017802e000c002800f10fa296461582150031006e309807d00450066000800d01e6033443c812b024e06fc9e2843728525a6c00c8efd0792079c07d401983e600340798879000203340958127086e50a41a993cf006e4f1436e826129a659dc07891a30aa24f1c178817d00e9005e00192570019003e001800f002e21e400f4017801e006400b9773000a0004006839d09d221fc6e881bd14b218943118c6700360f8c0048b0c803f000400680e5021e05ec2158c4b27021372007c0172ee6000c000800d01e6033443c812b024e06fc21b9429001e596c07a4019802e006400697730006000400f802b09d2008200cc003002e003427780cd005659cc0b285d50241005e0018007814e0032002c007002e5dcc00c887d074a296461596d10222001431182b70c3e0f8c57d803f122d001600b977300320e9443e8a5918565b440888c6714be271c5128007103e00341ce8005005219fc03d863100360f8c5bb891713b225bc4e58b07000200bc0188f132382144c05d4031800200341ce9085005e1b0c3bd8bad03163482017ca8d072a2a9a014c017003221f452c8c2b201e5b42002c0172ee600641d2887d14b230acb688c67144a07fc00280cd012d0016088977304f2553497b86c304da5e5448b814f139600140c584f08033005cbb98007000200341ce801909d221fc6e88a5918ce30ac4558111005e188c014801b95322b9400d8ae8805f005cbb98007000200642748dd10c26000c006802b89de21e40e1819d035a1b7c2ec852680530f8c48b803f16150066001874f002e5dcc0ca83a4802f001c40f80030e3200043b3801910fa296452f8a61185625ac4e38943002e13a40158059002a067c33f8af715362b7492390830022018c01788a91156188c5bb891b12a224d401d843d0886232c014947c805f1ecc00881b91236276449a924900761bc49d78441252900ae0018019001a1b744038be5012201fa00cc00d0006201c07986dd10f207340a48d7c802f571c0014007801a0e7421d801710fa29646338c2b00325dccb6883a5022200ac01780070c462bdc57d801b153500be0008017003200acbb983a510fa296461596d10222319c52f896b087600341ce802f0cfe01ec318814304d209b48428a891e662a8a017c017003221f452c8c2b18ce10ec006839d007900ae00080032ee60e9443e8a5918565b44088800d01ca10ec1ce874f01a62bc402680070c62050c12e81352fe203bc2ec813f29a21b7c78287130e7a133c63b81988033000c00b800d0ece1b744038be50032017404840198ece005c21d80510061005e00680e50006005c00c887d14b2319c0fe401b836a050a00cc00d01ca0004079874f02b20b740ad805f028235c447388490781005e00680030526007a001c003001a0e7401997731c72005c00c801b037a374443f811114b2297c6338c2b144a290c51081070de65e545bb8143122e272c34995691ca200bc289842308422eb40248b3e803700040364017803600ccbb98003000200ac2748017008e220c6e88ecb14b2297c311862507c6288448b802f806a00fc59b402b803610ec0198e392ee600341ce887d074a29646338c2b144a5b443118625005d006e015801b00f2000c00084e91106296463380332ee6374413c954d00ca) (q (ReplayFast.packedGroup 5 0xf240a68001001a03cc09b80f109960074b91400b80060d6400680f3000213a406a811f0342072c7cc922b03010026000802109d2053400681d701d24aecbf8835901aa058c08d80a50012002c007c181002e08041b58a8e801713fc5af8a330be500260eb80e90fbe072c0084007800a0d640018001001a03cc004800f0026070427480070015004e00283590006000400680150012000c0068117002600a2007c003001a006402d800e80330d640018001001a005627480d5029a075c08d8171079212ec75183a4801f00341ac800101ca045c08a842b28f20bcc00993c52446068a004c00500060004006839d004613a46eb816d0116013c0a94005803e00ac00280150012003a00ac005003200ac00f887f000629646158c070dd2207c00d80630062005457d401b80362b72002c0190056007c43f8003000a29646158c5f004e02ac012800980c621fc52c8c2b001200c459f402590fe297c4b58a5918560004006839d15d229fc54c802515d5009e3a382131e96009c07e8f4110f2003401186d5005a2c2c018c03f052232e4922402d801a03cc0908027010e04140d5800114fe2a640418bdd15c60774a2187411b32576c2e4400f8062030443f8a5f14862964615800d073a003c7508de70fda0444016403180362bf2007c87f14b230ac000800d073a2cfc5468afb018247dc00792e8805f0034072800110f2043c08e8189024a2c6c625402581823a846f380cf0085002e0798e3d01ca21e4087842b023a06240bd802518965acc06c94b12d36095423683c3027a002a015c019000a000c0178031042a003407986d5000204cc28880d903f240cc0d4824b01e200ac3b280ed0d661adcc05974d05e900ae0018005003e21fc017803114be290c582802b161900c614f8002805f016c006402da636050a015c2eb170e2c2a007c00f0245007e00180050032007c015802f005a2c32017cadf0013018c004402d815621e436a8747100e136c23d83670e7500ae003800480134c74004401f801a04cc28881f9028d006600c8004802b187c8fb92e90216438a002c0050052000c00a801f000a2c2443f8a5914be28845218c2b15be4c9c63f8b0d238603443f7810317fd007e002801f005302fc586401f95e22c240028003002a2b7c43f8a5f14862964615800d18fe00a400f8063161a0344016401f89de014c2a18121003d005e5738ae904022baa002c02f000a005c43f800d073a00c45858b0910fe407452c8c2b264e297c51086c9234e42ac211802a8063297c51080b4805f001443f8a59180e30ac01793270062187c8fb92e91612263484190e304e231fc7fb40318006) (ReplayFast.packedGroup 1 0x264049800300020034079800506b2001c00481c1005e13a2004c007000a0d64001800100420294274800900160854007800303ae))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438119 : (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) p2438119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  intro h43 h44 h52 h58 h59 h61 h63 h64 h91 h100 h107 h122 h125 h127 h191
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u36 := (R (R (R Z4103 u43 43) u100 100) u107 107)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z2823 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z956,Z3758,Z956,Z956⟩,Z1518,Z2315⟩,⟨⟨Z459,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z459,Z459⟩,⟨(R u70 Z1100 70),Z4021,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1650 1),Z2437⟩,⟨⟨(R u6 Z638 6),Z3328,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4121,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1889,Z2571⟩,⟨⟨(R Z789 u72 72),Z3555,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u91 Z1409 91),(R (R Z2062 u72 72) u100 100),Z2730⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2862,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z3789,Z992,Z992⟩,(R u63 Z1543 63),Z2336⟩,⟨⟨Z527,(R Z3102 u122 122),Z527,Z527⟩,⟨(R u71 Z1144 71),Z4040,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u36 Z1695 36),Z2471⟩,⟨⟨(R u70 Z676 70),Z3380,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1295 u58 58),Z4140,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1924 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u65 Z832 65),Z3596,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1430,Z2122,Z2759⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2896,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1032,Z3828,Z1032,Z1032⟩,Z1595,Z2359⟩,⟨⟨Z568,(R Z3208 u125 125),Z568,Z568⟩,⟨Z1181,Z4059,Z1181,Z1181⟩,(R (R Z1743 u66 66) u100 100),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z720 71),Z3434,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u91 Z1356 91),Z4159,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u7 Z1968 7),Z2644⟩,⟨⟨Z873,Z3652,Z873,Z873⟩,(R Z1477 u125 125),Z2161,Z2782⟩⟩,⟨⟨⟨Z425,(R u57 Z2927 57),Z425,Z425⟩,⟨(R u6 Z1063 6),Z3863,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1627,Z2379⟩,⟨⟨Z609,Z3307,Z609,Z609⟩,⟨(R Z1212 u72 72),Z4093,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R (R (R u36 Z1823 36) u44 44) u52 52),(R u121 Z2529 121)⟩,⟨⟨Z758,Z3500,Z758,Z758⟩,Z1389,(R u71 Z2004 71),(R Z2697 u100 100)⟩,⟨⟨Z905,Z3708,Z905,Z905⟩,Z1494,Z2280,Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z974 u52 52),Z3762,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1523,Z2324⟩,⟨⟨(R Z468 u66 66),Z3084,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1113 7),Z4025,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1670 65),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3337,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1269,(R (R Z4126 u43 43) u107 107),Z1269,Z1269⟩,(R Z1900 u69 69),Z2580⟩,⟨⟨(R u1 Z795 1),Z3568,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1413,(R u57 Z2072 57),Z2745⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2883 u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z3806,Z999,Z999⟩,(R Z1555 u27 27),Z2341⟩,⟨⟨(R Z551 u44 44),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1152 71),Z4044,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1701,Z2475⟩,⟨⟨Z686,Z3386,Z686,Z686⟩,⟨Z1307,Z4144,Z1307,Z1307⟩,(R u70 Z1940 70),Z2625⟩,⟨⟨Z840,Z3611,Z840,Z840⟩,(R Z1451 u61 61),(R (R Z2138 u44 44) u58 58),Z2764⟩⟩,⟨⟨⟨Z391,Z2900,Z391,Z391⟩,⟨Z1039,Z3832,Z1039,Z1039⟩,(R Z1612 u64 64),Z2363⟩,⟨⟨Z575,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z575,Z575⟩,⟨(R Z1189 u8 8),Z4079,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R u36 Z1749 36),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z727 71),Z3443,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u91 Z1365 91),Z4165,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u7 Z1977 7),Z2675⟩,⟨⟨Z880,Z3658,Z880,Z880⟩,Z1481,(R Z2168 u122 122),Z2786⟩⟩,⟨⟨⟨Z434,(R u121 Z2937 121),Z434,Z434⟩,⟨(R u6 Z1071 6),Z3873,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1631,(R u63 Z2390 63)⟩,⟨⟨Z616,(R Z3311 u127 127),Z616,Z616⟩,⟨Z1216,Z4097,Z1216,Z1216⟩,Z1857,Z2541⟩,⟨⟨Z766,Z3510,Z766,Z766⟩,Z1393,Z2019,Z2703⟩,⟨⟨Z925,Z3715,Z925,Z925⟩,Z1500,(R Z2297 u61 61),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z2844,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z978,Z3773,Z978,Z978⟩,Z1529,(R Z2328 u125 125)⟩,⟨⟨Z474,Z3088,Z474,Z474⟩,⟨(R u7 Z1122 7),Z4029,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),Z2462⟩,⟨⟨(R u6 Z653 6),Z3352,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1280,(R (R Z4130 u43 43) u107 107),Z1280,Z1280⟩,(R u6 Z1909 6),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3582,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1417,(R Z2086 u43 43),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2887,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z3816,Z1003,Z1003⟩,(R u91 Z1565 91),Z2346⟩,⟨⟨Z556,(R (R Z3184 u58 58) u64 64),Z556,Z556⟩,⟨Z1158,Z4050,Z1158,Z1158⟩,Z1710,Z2480⟩,⟨⟨(R u7 Z695 7),Z3412,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1318 u122 122),Z4149,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1947 70),Z2630⟩,⟨⟨Z854,Z3616,Z854,Z854⟩,Z1456,(R (R Z2143 u44 44) u58 58),Z2768⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2904,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1048,Z3839,Z1048,Z1048⟩,Z1617,Z2368⟩,⟨⟨Z579,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z579,Z579⟩,⟨Z1194,Z4083,Z1194,Z1194⟩,(R (R (R Z1794 u67 67) u100 100) u107 107),(R u57 Z2506 57)⟩,⟨⟨Z735,Z3470,Z735,Z735⟩,(R u91 Z1371 91),(R u71 Z1991 71),Z2682⟩,⟨⟨Z889,Z3668,Z889,Z889⟩,Z1485,Z2265,Z2791⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u121 Z2944 121),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1077 6),Z3877,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1636,(R Z2404 u43 43)⟩,⟨⟨Z625,(R Z3315 u127 127),Z625,Z625⟩,⟨(R u57 Z1234 57),(R (R Z4113 u43 43) u107 107),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),Z2560⟩,⟨⟨Z772,Z3519,Z772,Z772⟩,(R Z1400 u27 27),(R u36 Z2028 36),Z2712⟩,⟨⟨Z931,Z3742,Z931,Z931⟩,Z1509,(R Z2302 u61 61),Z2812⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R Z2856 u127 127),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z984,Z3780,Z984,Z984⟩,Z1533,Z2332⟩,⟨⟨(R u91 Z503 91),Z3098,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u7 Z1129 7),Z4035,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1685 65),Z2467⟩,⟨⟨(R u70 Z668 70),Z3373,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1291 u58 58),Z4135,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1918 6),Z2594⟩,⟨⟨(R u65 Z821 65),Z3589,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1421,(R u121 Z2107 121),Z2755⟩⟩,⟨⟨⟨Z368,Z2891,Z368,Z368⟩,⟨Z1019,Z3824,Z1019,Z1019⟩,(R Z1584 u127 127),Z2355⟩,⟨⟨Z562,Z3204,Z562,Z562⟩,⟨Z1172,Z4055,Z1172,Z1172⟩,Z1727,Z2485⟩,⟨⟨(R u7 Z704 7),Z3424,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u91 Z1350 91),Z4154,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z1952,Z2637⟩,⟨⟨Z863,Z3620,Z863,Z863⟩,Z1462,Z2150,Z2777⟩⟩,⟨⟨⟨(R u65 Z412 65),Z2909,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1055 u69 69),Z3859,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1623,Z2374⟩,⟨⟨Z599,Z3303,Z599,Z599⟩,⟨Z1202,Z4087,Z1202,Z1202⟩,(R u36 Z1806 36),(R u121 Z2522 121)⟩,⟨⟨Z749,Z3483,Z749,Z749⟩,Z1375,(R u71 Z1999 71),Z2691⟩,⟨⟨(R Z896 u66 66),Z3690,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1490,(R (R Z2273 u100 100) u107 107),Z2796⟩⟩,⟨⟨⟨Z451,(R u121 (R u91 Z3040 91) 121),Z451,Z451⟩,⟨(R u70 Z1093 70),Z4015,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1640,(R (R Z2431 u107 107) u127 127)⟩,⟨⟨(R Z631 u69 69),Z3320,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u121 Z1249 121),Z4117,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1881,(R Z2566 u58 58)⟩,⟨⟨Z781,Z3545,Z781,Z781⟩,(R u91 Z1405 91),Z2045,(R Z2724 u61 61)⟩,⟨⟨(R u91 Z939 91),Z3752,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1513,Z2307,(R u63 Z2817 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u63 Z2824 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z962,Z3759,Z962,Z962⟩,Z1519,Z2317⟩,⟨⟨Z460,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z460,Z460⟩,⟨(R u70 Z1102 70),(R (R Z4022 u43 43) u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1653 1),Z2439⟩,⟨⟨(R u6 Z641 6),Z3331,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u121 (R u91 Z1258 91) 121),(R (R Z4123 u43 43) u107 107),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1890,Z2573⟩,⟨⟨(R Z790 u72 72),Z3563,(R Z790 u72 72),(R Z790 u72 72)⟩,(R u91 Z1410 91),(R (R Z2063 u72 72) u100 100),Z2733⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2863,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,Z3801,Z993,Z993⟩,(R u63 Z1544 63),Z2337⟩,⟨⟨Z538,(R Z3104 u122 122),Z538,Z538⟩,⟨(R u71 Z1146 71),Z4041,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u36 Z1696 36),Z2472⟩,⟨⟨(R u70 Z677 70),Z3382,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1301,Z4141,Z1301,Z1301⟩,(R u6 Z1925 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u65 Z834 65),Z3602,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1431,Z2124,Z2760⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2897,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1034,Z3829,Z1034,Z1034⟩,Z1601,Z2360⟩,⟨⟨Z569,(R (R Z3209 u122 122) u125 125),Z569,Z569⟩,⟨(R Z1184 u8 8),Z4060,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R Z1744 u66 66),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z721 71),Z3437,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u91 Z1357 91),Z4160,(R u91 Z1357 91),(R u91 Z1357 91)⟩,(R u7 Z1973 7),Z2645⟩,⟨⟨Z875,Z3653,Z875,Z875⟩,(R Z1478 u125 125),(R Z2164 u122 122),Z2783⟩⟩,⟨⟨⟨Z427,(R u57 Z2928 57),Z427,Z427⟩,⟨(R u6 Z1065 6),Z3864,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1628,Z2381⟩,⟨⟨Z610,Z3308,Z610,Z610⟩,⟨(R Z1213 u72 72),Z4094,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R (R (R u36 Z1824 36) u44 44) u52 52),(R u121 Z2531 121)⟩,⟨⟨(R Z760 u8 8),Z3501,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1390,Z2005,(R Z2698 u100 100)⟩,⟨⟨Z911,Z3710,Z911,Z911⟩,Z1496,Z2283,Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2836,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z975 u52 52),Z3763,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1525,(R Z2325 u125 125)⟩,⟨⟨(R Z469 u66 66),Z3085,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1116 7),Z4026,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1673 65),(R Z2459 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3339,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1272,(R (R Z4127 u43 43) u107 107),Z1272,Z1272⟩,(R Z1901 u69 69),Z2583⟩,⟨⟨(R u1 Z798 1),Z3569,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1414,(R u57 Z2074 57),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z2884 u52 52) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z3810,Z1000,Z1000⟩,(R u91 Z1561 91),Z2342⟩,⟨⟨(R Z552 u44 44),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1153 71),Z4045,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u36 Z1704 36),Z2476⟩,⟨⟨(R u7 Z688 7),Z3388,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1309,Z4145,Z1309,Z1309⟩,(R u70 Z1941 70),Z2626⟩,⟨⟨Z845,Z3613,Z845,Z845⟩,(R Z1452 u61 61),(R (R Z2140 u44 44) u58 58),Z2765⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2901,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z3833,Z1041,Z1041⟩,(R Z1613 u64 64),Z2365⟩,⟨⟨Z576,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z576,Z576⟩,⟨Z1190,(R (R Z4080 u43 43) u107 107),Z1190,Z1190⟩,(R u36 Z1752 36),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z729 71),Z3445,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1366 91),(R u7 Z1978 7),Z2677⟩,⟨⟨Z882,Z3661,Z882,Z882⟩,Z1482,(R Z2169 u122 122),Z2787⟩⟩,⟨⟨⟨Z437,(R u121 Z2938 121),Z437,Z437⟩,⟨(R u6 Z1073 6),Z3874,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1632,(R u63 Z2392 63)⟩,⟨⟨Z618,(R Z3312 u127 127),Z618,Z618⟩,⟨(R u57 Z1223 57),Z4098,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1858,Z2547⟩,⟨⟨Z768,Z3512,Z768,Z768⟩,Z1394,(R u36 Z2022 36),Z2704⟩,⟨⟨(R u91 Z926 91),Z3733,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1502,(R Z2299 u61 61),Z2807⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2845,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z980,Z3775,Z980,Z980⟩,Z1530,Z2329⟩,⟨⟨Z475,Z3095,Z475,Z475⟩,⟨(R u7 Z1124 7),Z4030,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1681 65),Z2463⟩,⟨⟨(R u70 Z661 70),Z3353,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1281,Z4132,Z1281,Z1281⟩,(R u6 Z1912 6),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3583,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1418,(R u121 Z2096 121),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2888,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z3817,Z1004,Z1004⟩,(R u91 Z1566 91),Z2348⟩,⟨⟨Z557,Z3198,Z557,Z557⟩,⟨Z1163,Z4052,Z1163,Z1163⟩,(R Z1718 u2 2),Z2482⟩,⟨⟨(R u7 Z700 7),Z3413,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1319 u122 122),Z4150,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1949 70),Z2632⟩,⟨⟨Z856,Z3617,Z856,Z856⟩,Z1457,Z2145,Z2770⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2906,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),Z3840,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1618,Z2369⟩,⟨⟨Z580,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z580,Z580⟩,⟨Z1196,Z4084,Z1196,Z1196⟩,(R (R (R Z1796 u67 67) u100 100) u107 107),Z2511⟩,⟨⟨Z739,Z3472,Z739,Z739⟩,(R u91 Z1372 91),(R u71 Z1993 71),Z2684⟩,⟨⟨(R Z892 u66 66),Z3670,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1486,Z2268,Z2792⟩⟩,⟨⟨⟨(R Z446 u2 2),(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1086 70),Z3878,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1637,Z2410⟩,⟨⟨(R Z627 u69 69),Z3317,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1235 57),Z4114,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1875 u5 5),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z775,Z3521,Z775,Z775⟩,(R u91 Z1402 91),(R Z2035 u8 8),Z2713⟩,⟨⟨(R u91 Z933 91),Z3746,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1510,Z2303,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R Z2857 u127 127),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z3784,Z986,Z986⟩,Z1534,Z2333⟩,⟨⟨(R u91 Z506 91),(R Z3099 u122 122),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u7 Z1130 7),Z4037,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1687,Z2468⟩,⟨⟨(R u70 Z670 70),Z3375,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1292 u58 58),Z4136,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1920 6),Z2607⟩,⟨⟨(R u65 Z824 65),Z3591,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1427,(R u121 Z2109 121),Z2756⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2892,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1022,Z3825,Z1022,Z1022⟩,Z1587,Z2356⟩,⟨⟨Z563,(R (R Z3205 u122 122) u125 125),Z563,Z563⟩,⟨Z1174,Z4056,Z1174,Z1174⟩,Z1736,Z2486⟩,⟨⟨(R u7 Z706 7),Z3425,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u91 Z1353 91),Z4155,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z1958,Z2641⟩,⟨⟨(R Z866 u2 2),Z3632,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1468,Z2154,Z2778⟩⟩,⟨⟨⟨Z417,Z2910,Z417,Z417⟩,⟨(R Z1056 u69 69),Z3860,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1624,Z2376⟩,⟨⟨(R Z601 u5 5),Z3304,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1204,Z4088,Z1204,Z1204⟩,(R u36 Z1812 36),(R u121 Z2523 121)⟩,⟨⟨Z751,Z3488,Z751,Z751⟩,Z1386,(R u71 Z2000 71),(R Z2694 u100 100)⟩,⟨⟨(R Z897 u66 66),Z3696,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1491,(R (R Z2274 u100 100) u107 107),Z2797⟩⟩,⟨⟨⟨Z453,Z3052,Z453,Z453⟩,⟨(R u70 Z1095 70),Z4016,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1644 1),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨(R Z632 u69 69),Z3321,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u121 Z1251 121),Z4118,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1883,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z784,Z3546,Z784,Z784⟩,(R u91 Z1406 91),Z2051,(R Z2725 u61 61)⟩,⟨⟨(R u91 Z942 91),Z3754,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1514,Z2309,Z2819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2829,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z965,Z3760,Z965,Z965⟩,Z1520,Z2320⟩,⟨⟨Z463,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z463,Z463⟩,⟨(R u70 Z1103 70),Z4023,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1655 1),Z2444⟩,⟨⟨(R u6 Z642 6),Z3333,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u121 Z1260 121),(R (R Z4124 u43 43) u107 107),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1892,Z2577⟩,⟨⟨(R Z791 u72 72),Z3564,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u91 Z1411 91),Z2064,Z2736⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z2880 u52 52) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z3803,Z995,Z995⟩,(R u63 Z1549 63),Z2339⟩,⟨⟨(R Z549 u44 44),Z3158,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u71 Z1148 71),Z4042,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1698,Z2473⟩,⟨⟨(R u70 Z679 70),Z3384,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1303,Z4142,Z1303,Z1303⟩,(R u70 Z1935 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u65 Z835 65),Z3608,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1440,Z2126,Z2761⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2898,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1035,Z3830,Z1035,Z1035⟩,(R Z1609 u64 64),Z2361⟩,⟨⟨Z572,(R Z3210 u122 122),Z572,Z572⟩,⟨(R Z1186 u8 8),Z4061,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R (R Z1745 u66 66) u100 100),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z723 71),Z3439,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u91 Z1358 91),Z4162,(R u91 Z1358 91),(R u91 Z1358 91)⟩,(R u7 Z1974 7),Z2646⟩,⟨⟨Z876,Z3654,Z876,Z876⟩,(R Z1479 u125 125),(R Z2166 u122 122),Z2784⟩⟩,⟨⟨⟨Z431,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z431,Z431⟩,⟨(R u6 Z1067 6),Z3866,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1629,Z2382⟩,⟨⟨Z612,Z3309,Z612,Z612⟩,⟨(R Z1214 u72 72),Z4095,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R (R (R u36 Z1825 36) u44 44) u52 52),(R u121 Z2532 121)⟩,⟨⟨(R Z761 u8 8),Z3505,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1391,Z2011,(R Z2699 u100 100)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3712,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1497,Z2287,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2838,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z976 u52 52),Z3764,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1526,(R Z2326 u125 125)⟩,⟨⟨(R Z472 u66 66),Z3086,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1118 7),Z4027,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1675 65),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3341,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1274,(R (R Z4128 u43 43) u107 107),Z1274,Z1274⟩,(R Z1904 u69 69),Z2586⟩,⟨⟨(R u1 Z800 1),Z3570,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1415,(R u57 Z2081 57),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z2885 u52 52) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,Z3811,Z1001,Z1001⟩,Z1562,Z2343⟩,⟨⟨(R Z553 u44 44),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1155 71),Z4046,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u36 Z1705 36),Z2478⟩,⟨⟨(R u7 Z691 7),Z3390,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1312,Z4147,Z1312,Z1312⟩,(R u70 Z1944 70),Z2627⟩,⟨⟨Z847,Z3614,Z847,Z847⟩,(R Z1453 u61 61),(R (R Z2141 u44 44) u58 58),Z2766⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2902,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,Z3835,Z1043,Z1043⟩,Z1614,Z2366⟩,⟨⟨Z577,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z577,Z577⟩,⟨Z1191,Z4081,Z1191,Z1191⟩,(R (R Z1772 u3 3) u43 43),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z730 71),Z3446,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u91 Z1369 91),Z1979,Z2678⟩,⟨⟨Z884,Z3663,Z884,Z884⟩,Z1483,Z2261,Z2788⟩⟩,⟨⟨⟨Z440,(R u121 Z2942 121),Z440,Z440⟩,⟨(R u6 Z1074 6),Z3875,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1634,(R u63 Z2396 63)⟩,⟨⟨Z619,(R Z3313 u127 127),Z619,Z619⟩,⟨(R u57 Z1225 57),Z4099,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1860,Z2548⟩,⟨⟨Z769,Z3514,Z769,Z769⟩,Z1395,(R u36 Z2023 36),Z2706⟩,⟨⟨Z928,Z3735,Z928,Z928⟩,Z1505,(R Z2300 u61 61),(R u63 Z2808 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z2853 u127 127),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z981,Z3776,Z981,Z981⟩,Z1531,Z2330⟩,⟨⟨(R (R (R Z500 u3 3) u27 27) u43 43),Z3096,(R (R (R Z500 u3 3) u27 27) u43 43),(R (R (R Z500 u3 3) u27 27) u43 43)⟩,⟨(R u7 Z1126 7),Z4032,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1682 65),Z2464⟩,⟨⟨(R u70 Z664 70),Z3357,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1283,Z4133,Z1283,Z1283⟩,(R u6 Z1914 6),(R Z2592 u122 122)⟩,⟨⟨(R u1 Z811 1),Z3585,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1419,(R u121 Z2098 121),Z2753⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2889,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1009,Z3818,Z1009,Z1009⟩,(R u91 Z1571 91),Z2351⟩,⟨⟨Z559,Z3199,Z559,Z559⟩,⟨Z1168,(R (R Z4053 u43 43) u107 107),Z1168,Z1168⟩,Z1724,Z2483⟩,⟨⟨(R u7 Z701 7),Z3415,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1320 u122 122),Z4151,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1950 70),Z2633⟩,⟨⟨Z858,Z3618,Z858,Z858⟩,Z1459,Z2147,Z2771⟩⟩,⟨⟨⟨(R u65 Z409 65),Z2907,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1053 u69 69),Z3854,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1621,Z2371⟩,⟨⟨Z590,Z3301,Z590,Z590⟩,⟨Z1198,Z4085,Z1198,Z1198⟩,(R (R (R Z1797 u67 67) u100 100) u107 107),(R u121 Z2516 121)⟩,⟨⟨Z745,Z3473,Z745,Z745⟩,(R u91 Z1373 91),(R u71 Z1994 71),Z2686⟩,⟨⟨(R Z894 u66 66),Z3680,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1487,(R (R Z2270 u100 100) u107 107),Z2793⟩⟩,⟨⟨⟨Z448,(R u121 Z3027 121),Z448,Z448⟩,⟨(R u70 Z1089 70),Z3879,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1638,Z2412⟩,⟨⟨(R Z628 u69 69),Z3318,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1237 u27 27),Z4115,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1879,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z777,Z3522,Z777,Z777⟩,(R u91 Z1403 91),Z2039,(R Z2721 u61 61)⟩,⟨⟨(R u91 Z935 91),Z3749,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1511,Z2304,(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R Z2858 u127 127),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z3786,Z988,Z988⟩,Z1537,Z2334⟩,⟨⟨(R u91 Z512 91),(R Z3100 u122 122),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u71 Z1139 71),(R (R Z4038 u43 43) u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1693,Z2469⟩,⟨⟨(R u70 Z673 70),Z3376,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1293 u58 58),Z4137,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1921 6),Z2613⟩,⟨⟨(R u65 Z828 65),Z3593,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1428,(R Z2112 u107 107),Z2757⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2894,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1025 u5 5),Z3826,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1590,Z2357⟩,⟨⟨Z565,(R (R Z3206 u122 122) u125 125),Z565,Z565⟩,⟨Z1176,Z4057,Z1176,Z1176⟩,(R (R Z1741 u66 66) u100 100),Z2487⟩,⟨⟨(R u71 Z714 71),Z3427,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u91 Z1354 91),Z4156,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u7 Z1965 7),Z2642⟩,⟨⟨(R Z868 u2 2),Z3635,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1471,Z2156,Z2780⟩⟩,⟨⟨⟨Z421,Z2911,Z421,Z421⟩,⟨Z1057,Z3861,Z1057,Z1057⟩,Z1625,Z2377⟩,⟨⟨(R Z602 u5 5),Z3305,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1207,Z4091,Z1207,Z1207⟩,(R (R (R u36 Z1820 36) u44 44) u52 52),(R u121 Z2525 121)⟩,⟨⟨Z752,Z3491,Z752,Z752⟩,Z1387,(R u71 Z2002 71),Z2695⟩,⟨⟨Z898,Z3703,Z898,Z898⟩,Z1492,Z2276,Z2800⟩⟩,⟨⟨⟨Z454,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z454,Z454⟩,⟨(R u70 Z1097 70),Z4018,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1647 1),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z633,Z3323,Z633,Z633⟩,⟨(R u121 Z1252 121),Z4119,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1884,Z2568⟩,⟨⟨(R Z786 u72 72),Z3547,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u91 Z1407 91),(R (R Z2059 u72 72) u100 100),(R Z2726 u61 61)⟩,⟨⟨(R Z947 u67 67),Z3756,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1516,Z2311,(R u63 Z2820 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2833,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z973 u52 52),Z3761,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1522,(R Z2323 u125 125)⟩,⟨⟨Z466,Z3083,Z466,Z466⟩,⟨Z1105,Z4024,Z1105,Z1105⟩,(R u1 Z1659 1),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3335,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u121 Z1261 121),(R (R Z4125 u43 43) u107 107),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1895,Z2579⟩,⟨⟨Z792,Z3566,Z792,Z792⟩,Z1412,(R u57 Z2070 57),Z2739⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z2881 u52 52) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z998,Z3805,Z998,Z998⟩,(R u63 Z1550 63),Z2340⟩,⟨⟨(R Z550 u44 44),Z3178,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1150 71),Z4043,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1699,Z2474⟩,⟨⟨Z682,Z3385,Z682,Z682⟩,⟨Z1306,Z4143,Z1306,Z1306⟩,(R u70 Z1938 70),Z2624⟩,⟨⟨(R u65 Z837 65),Z3610,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1450 u61 61),Z2135,Z2762⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2899,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1037,Z3831,Z1037,Z1037⟩,(R Z1610 u64 64),Z2362⟩,⟨⟨Z574,(R u63 Z3231 63),Z574,Z574⟩,⟨(R Z1187 u8 8),Z4077,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1746,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z726 71),Z3441,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u91 Z1360 91),Z4163,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u7 Z1976 7),Z2674⟩,⟨⟨Z878,Z3656,Z878,Z878⟩,(R Z1480 u125 125),(R Z2167 u122 122),Z2785⟩⟩,⟨⟨⟨Z433,(R u121 Z2936 121),Z433,Z433⟩,⟨(R u6 Z1069 6),Z3868,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1630,(R u63 Z2385 63)⟩,⟨⟨Z613,Z3310,Z613,Z613⟩,⟨(R Z1215 u72 72),Z4096,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1852,Z2537⟩,⟨⟨(R Z763 u8 8),Z3509,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1392,(R u36 Z2016 36),Z2700⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3713,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1499,Z2289,Z2805⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2839,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z977 u52 52),Z3767,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1528,(R Z2327 u125 125)⟩,⟨⟨(R Z473 u66 66),Z3087,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1120 7),Z4028,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1676 65),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3351,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1277,(R (R Z4129 u43 43) u107 107),Z1277,Z1277⟩,Z1905,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z802 1),Z3581,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1416,(R u57 Z2083 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2886,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1002,Z3813,Z1002,Z1002⟩,Z1563,Z2345⟩,⟨⟨Z554,(R (R Z3183 u58 58) u61 61),Z554,Z554⟩,⟨(R u71 Z1156 71),Z4049,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u36 Z1707 36),Z2479⟩,⟨⟨(R u7 Z694 7),Z3408,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1317 u122 122),Z4148,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1946 70),Z2629⟩,⟨⟨Z849,Z3615,Z849,Z849⟩,(R Z1454 u61 61),(R Z2142 u58 58),Z2767⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2903,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1045,Z3837,Z1045,Z1045⟩,Z1615,Z2367⟩,⟨⟨Z578,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z578,Z578⟩,⟨Z1193,Z4082,Z1193,Z1193⟩,Z1784,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z732 71),Z3469,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u91 Z1370 91),(R u71 Z1988 71),Z2680⟩,⟨⟨Z886,Z3666,Z886,Z886⟩,Z1484,Z2262,Z2790⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u121 Z2943 121),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1076 6),Z3876,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1635,(R u63 Z2398 63)⟩,⟨⟨Z622,(R Z3314 u127 127),Z622,Z622⟩,⟨(R u57 Z1226 57),Z4100,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1869,Z2551⟩,⟨⟨Z771,Z3517,Z771,Z771⟩,(R Z1396 u27 27),Z2025,Z2707⟩,⟨⟨(R u91 Z929 91),Z3737,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1508,(R Z2301 u61 61),(R u63 Z2811 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R Z2854 u127 127),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z982,Z3778,Z982,Z982⟩,Z1532,Z2331⟩,⟨⟨Z501,Z3097,Z501,Z501⟩,⟨(R u7 Z1127 7),Z4034,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1684 65),Z2466⟩,⟨⟨(R u70 Z667 70),Z3372,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1286,Z4134,Z1286,Z1286⟩,(R u6 Z1915 6),(R Z2593 u122 122)⟩,⟨⟨Z814,Z3586,Z814,Z814⟩,Z1420,(R u121 Z2100 121),Z2754⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2890,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1013,Z3823,Z1013,Z1013⟩,(R u91 Z1572 91),Z2353⟩,⟨⟨Z560,Z3200,Z560,Z560⟩,⟨Z1170,Z4054,Z1170,Z1170⟩,Z1725,Z2484⟩,⟨⟨(R u7 Z703 7),Z3417,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1321 u122 122),Z4153,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1951 70),Z2636⟩,⟨⟨Z860,Z3619,Z860,Z860⟩,Z1460,Z2148,Z2776⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2908,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1054 u69 69),Z3858,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1622,Z2372⟩,⟨⟨Z596,Z3302,Z596,Z596⟩,⟨Z1200,Z4086,Z1200,Z1200⟩,(R u36 Z1800 36),(R u121 Z2519 121)⟩,⟨⟨Z746,Z3477,Z746,Z746⟩,(R u91 Z1374 91),(R u71 Z1997 71),Z2688⟩,⟨⟨(R Z895 u66 66),Z3689,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1488,(R (R Z2271 u100 100) u107 107),Z2794⟩⟩,⟨⟨⟨Z450,(R u121 (R u91 Z3029 91) 121),Z450,Z450⟩,⟨(R u70 Z1091 70),Z3881,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1639,(R (R Z2429 u107 107) u127 127)⟩,⟨⟨(R Z630 u69 69),Z3319,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4116,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1880,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z778,Z3524,Z778,Z778⟩,(R u91 Z1404 91),Z2040,(R Z2722 u61 61)⟩,⟨⟨Z937,Z3750,Z937,Z937⟩,Z1512,Z2306,(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2859,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z990,Z3787,Z990,Z990⟩,(R u63 Z1538 63),Z2335⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R Z3101 u122 122),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨(R u71 Z1142 71),Z4039,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u36 Z1694 36),Z2470⟩,⟨⟨(R u70 Z674 70),Z3378,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1294 u58 58),Z4138,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1923 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u65 Z830 65),Z3595,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1429,Z2117,Z2758⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2895,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1027 u5 5),Z3827,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1593,Z2358⟩,⟨⟨Z566,(R (R Z3207 u122 122) u125 125),Z566,Z566⟩,⟨Z1178,Z4058,Z1178,Z1178⟩,(R (R Z1742 u66 66) u100 100),Z2488⟩,⟨⟨(R u71 Z717 71),Z3433,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u91 Z1355 91),Z4158,(R u91 Z1355 91),(R u91 Z1355 91)⟩,(R u7 Z1967 7),Z2643⟩,⟨⟨Z872,Z3645,Z872,Z872⟩,(R Z1476 u125 125),Z2158,Z2781⟩⟩,⟨⟨⟨Z424,(R u57 Z2926 57),Z424,Z424⟩,⟨(R u6 Z1060 6),Z3862,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1626,Z2378⟩,⟨⟨Z607,Z3306,Z607,Z607⟩,⟨(R Z1210 u72 72),(R (R Z4092 u43 43) u107 107),(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R (R u36 Z1822 36) u52 52),(R u121 Z2528 121)⟩,⟨⟨Z755,Z3495,Z755,Z755⟩,Z1388,(R u71 Z2003 71),(R Z2696 u100 100)⟩,⟨⟨Z902,Z3707,Z902,Z902⟩,Z1493,Z2278,Z2801⟩⟩,⟨⟨⟨Z457,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z457,Z457⟩,⟨(R u70 Z1099 70),Z4019,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1649 1),Z2435⟩,⟨⟨(R u6 Z635 6),Z3325,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4120,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1886,Z2570⟩,⟨⟨(R Z787 u72 72),Z3550,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u91 Z1408 91),(R (R Z2060 u72 72) u100 100),Z2729⟩,⟨⟨Z951,Z3757,Z951,Z951⟩,Z1517,Z2313,(R u63 Z2821 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438119 ok2438119)
