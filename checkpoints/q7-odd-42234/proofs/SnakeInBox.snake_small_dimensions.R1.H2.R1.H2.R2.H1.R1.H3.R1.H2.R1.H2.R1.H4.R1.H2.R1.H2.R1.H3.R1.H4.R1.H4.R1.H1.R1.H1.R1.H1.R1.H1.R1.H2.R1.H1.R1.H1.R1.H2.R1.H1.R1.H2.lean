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
private def s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408193) (lf 286739) (lf 286739)) (lf 1053937981860438178) (lf 1026937276964839618) (lf 136905372803241)) (node (node (lf 954862087519273109) (lf 3441009) (lf 954862087519273109) (lf 954862087519273109)) (lf 864788446912544936) (lf 14027448519) (lf 7449960495)) (node (node (lf 14832345237) (lf 136351522422836) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 12765570287405265141786) (lf 2072795)) (node (node (lf 10773348923201055662114) (lf 138554169589866) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 12953575599) (lf 123710025179297) (lf 3326223))) (node (node (node (lf 1417373) (lf 3342667) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 58829979623499) (lf 13355938164155175485482)) (node (node (lf 84122774184073) (lf 3539321) (lf 84122774184073) (lf 84122774184073)) (lf 11363464596172608782356) (lf 12396716473473078771788) (lf 62129856946257)) (node (node (lf 10671579287) (lf 123158187999296) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 68725987057749) (lf 16980353213)) (node (lf 56627600613411) (lf 106115691389105) (lf 6778806339) (lf 3277083))) (node (node (node (lf 1812127763) (lf 3277151) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 5436448843) (lf 68726792429645)) (node (node (lf 1269787) (lf 1245208) (lf 1269787) (lf 1269787)) (lf 12752191654) (lf 51132995510293) (lf 132507057856689)) (node (node (lf 88521357631641) (lf 1785946) (lf 88521357631641) (lf 88521357631641)) (lf 68723570810909) (lf 139103053766813) (lf 141303956119745)) (node (lf 31338833158153) (lf 9445602264933595545760) (lf 130307766132933) (lf 3506473))) (node (node (node (lf 10182836931263069331474) (lf 3359079) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 35737416622121) (lf 15906513101) (lf 9298240007368016167116)) (node (node (lf 2214830107) (lf 125355600674856) (lf 2214830107) (lf 2214830107)) (lf 11511056563710483300376) (lf 136903762026649) (lf 2039929)) (node (node (lf 3422871587) (lf 126458870415456) (lf 3422871587) (lf 3422871587)) (lf 139100905971869) (lf 12913153249393756454942) (lf 3482023)) (node (lf 6789194545579406164104) (lf 5704818755) (lf 131407277777063) (lf 3522869)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 127007486173379) (lf 1117024664621465768)) (node (node (lf 10268893331) (lf 3359091) (lf 10268893331) (lf 10268893331)) (lf 3959857203) (lf 14966972619) (lf 132507192090855)) (node (node (lf 2214846491) (lf 1523770) (lf 2214846491) (lf 2214846491)) (lf 136902151184537) (lf 14967070875) (lf 1794235)) (node (lf 99517413499043) (lf 864796144299262110) (lf 123709890896033) (lf 3227925))) (node (node (node (lf 385055) (lf 3342673) (lf 385055) (lf 385055)) (lf 12685025453) (lf 12175328513094859710530) (lf 62129722712165)) (node (node (lf 119307280507017) (lf 3391869) (lf 119307280507017) (lf 119307280507017)) (lf 103916265447589) (lf 123159329751244) (lf 13577312605488510795824)) (node (node (lf 14966841503) (lf 131954281152576) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 68725718556749) (lf 901182)) (node (lf 11342766243) (lf 141300197744817) (lf 6913024035) (lf 3293473))) (node (node (node (lf 10403094675) (lf 3408225) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 5436448837) (lf 132507057873125)) (node (node (lf 10404224882845128286226) (lf 126454038577176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12752044182) (lf 12544200348022960848916) (lf 141303419314353)) (node (node (lf 123708011454623) (lf 1917034) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187757) (lf 139103322218701) (lf 1157563659344150720)) (node (lf 10920724719606218145800) (lf 1597507) (lf 129757943210180) (lf 3260715))) (node (node (node (lf 99516071190675) (lf 3359083) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446957) (lf 8707854109071898132676) (lf 9298226494919463764140)) (node (node (lf 4093911069) (lf 136350717116456) (lf 4093911069) (lf 4093911069)) (lf 12416622745) (lf 136354006204568) (lf 25233924152)) (node (node (lf 11476967587) (lf 138553498501216) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401632412) (lf 123160269373598) (lf 3178761)) (node (lf 8560118009301034123400) (lf 5704884293) (lf 1071984270166769830) (lf 3277113)))) (node (node (node (node (lf 2751668233) (lf 3408201) (lf 2751668233) (lf 2751668233)) (lf 7315234859) (lf 5436383241) (lf 59930565173323)) (node (node (lf 1253401) (lf 3506547) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 16040845519) (lf 132507192058031)) (node (node (lf 4228112411) (lf 126456320278586) (lf 4228112411) (lf 4228112411)) (lf 34638710399019) (lf 53332555817045) (lf 208915598770268)) (node (lf 125905692598437) (lf 11806208975238779568176) (lf 9445746397716005191888) (lf 3277079))) (node (node (node (lf 1433759) (lf 3490133) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 120410282221763) (lf 68726792478821)) (node (node (lf 119309428007061) (lf 3506557) (lf 119309428007061) (lf 119309428007061)) (lf 103366442524820) (lf 5704933443) (lf 141303419363565)) (node (node (lf 53330676293663) (lf 119860995244116) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860077) (lf 123709890978005) (lf 141304224751857)) (node (lf 15503532199) (lf 106115557105825) (lf 1876069) (lf 3309861))) (node (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 7315497029) (lf 130307900350637)) (node (node (lf 102814874558611) (lf 138548666662936) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023605) (lf 119311307415701) (lf 8892402629997261095088)) (node (node (lf 864779649745649816) (lf 123159932829786) (lf 864779649745649816) (lf 864779649745649816)) (lf 103916399665309) (lf 8265136760400524181660) (lf 3195139)) (node (lf 92919941079177) (lf 6644342851) (lf 1062977070777794724) (lf 3211569))) (node (node (node (lf 117110136283283) (lf 3309933) (lf 117110136283283) (lf 117110136283283)) (lf 11216124835161333678124) (lf 7449747535) (lf 7584211047)) (node (node (lf 6241624093) (lf 116560312827956) (lf 6241624093) (lf 6241624093)) (lf 16711688377) (lf 52233044189211) (lf 141303956054201)) (node (node (lf 29139809902627) (lf 136354743648356) (lf 29139809902627) (lf 29139809902627)) (lf 4362592303) (lf 53332690051153) (lf 3260685)) (node (lf 58827831877675) (lf 11953940565911115702338) (lf 136904835916005) (lf 3440955)))) (node (node (node (node (lf 368669) (lf 3162443) (lf 368669) (lf 368669)) (lf 4094009381) (lf 180325276221448) (lf 13355938164705535475786)) (node (node (lf 10330428896601853558792) (lf 3424633) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538930286629) (lf 6510223437) (lf 1080995317913796782)) (node (node (lf 10805829787) (lf 138550948364346) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051482) (lf 68725718605909) (lf 1711436585126035516)) (node (lf 1026915284316102818) (lf 106115691421881) (lf 9445746397715736690848) (lf 3522841))) (node (node (node (lf 1543675923) (lf 3440987) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 981897982156300482) (lf 68726792478765)) (node (node (lf 7969822190145161576596) (lf 98966247473176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819308711) (lf 1744981) (lf 132507192074417)) (node (node (lf 53330676293657) (lf 128657088397396) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311925) (lf 121510733455565) (lf 141304224686273)) (node (lf 1035923583082487970) (lf 141300197695665) (lf 1603340847750594628) (lf 3375401))) (node (node (node (lf 29139004497941) (lf 3391845) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 14832738507) (lf 139104396091597)) (node (node (lf 837756402579759250) (lf 116559507521576) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953443865) (lf 118761551593620) (lf 811091)) (node (node (lf 2885984291) (lf 131956025983066) (lf 2885984291) (lf 2885984291)) (lf 139101174472885) (lf 6510338127) (lf 3293443)) (node (lf 101716705222821) (lf 13624729795) (lf 1612349146651181094) (lf 3391797))) (node (node (node (lf 117110136348821) (lf 3309935) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766697) (lf 7449731143) (lf 7584210991)) (node (node (lf 10805813397) (lf 125356405981236) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 12765570287955625001034) (lf 140754200232120)) (node (node (lf 55528357437477) (lf 136354877866086) (lf 55528357437477) (lf 55528357437477)) (lf 11732417495893935505438) (lf 12986944728738600452128) (lf 3211535)) (node (lf 10994736874783114616866) (lf 125908377247941) (lf 136904835915945) (lf 3277119))))) (node (node (node (node (node (lf 548883) (lf 3440961) (lf 548883) (lf 548883)) (lf 1053944579064430763) (lf 125358554316997) (lf 1117024664621465828)) (node (node (lf 1237015) (lf 3457393) (lf 1237015) (lf 1237015)) (lf 1080961229026328744) (lf 14966989007) (lf 7449927759)) (node (node (lf 14832607389) (lf 138550545711156) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 14967087323) (lf 2072763)) (node (node (lf 10773348927599370608674) (lf 136355548954736) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 12953575583) (lf 123709890961617) (lf 3490067))) (node (node (node (lf 1679517) (lf 3359055) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 58829979639883) (lf 15906726059)) (node (node (lf 101715094462613) (lf 3187075) (lf 101715094462613) (lf 101715094462613)) (lf 11363446580124630417428) (lf 132505178595533) (lf 62129856946225)) (node (node (lf 12819095707) (lf 125357211287616) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 53332555767837) (lf 1153060608667254972)) (node (lf 56628003282983) (lf 106115691389089) (lf 6778806307) (lf 3178785))) (node (node (node (lf 5570256915) (lf 3318163) (lf 5570256915) (lf 5570256915)) (lf 4228243495) (lf 5167996997) (lf 68726792429613)) (node (node (lf 50031738724379) (lf 119856968712216) (lf 50031738724379) (lf 50031738724379)) (lf 12752191638) (lf 1531274456545771588) (lf 141303419347121)) (node (node (lf 123705863954589) (lf 1835104) (lf 123705863954589) (lf 123705863954589)) (lf 95507501207548606221221916) (lf 123709890928845) (lf 141303419248833)) (node (lf 10920724719606218145828) (lf 9445602264933595480224) (lf 130307766132901) (lf 3162411))) (node (node (node (lf 10182981046451145187346) (lf 3408231) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62126769446959) (lf 14832738501) (lf 9298240007368016167084)) (node (node (lf 1946378261) (lf 126455112319016) (lf 1946378261) (lf 1946378261)) (lf 11511308769138242289688) (lf 136904298930329) (lf 3080313)) (node (node (lf 6644129827) (lf 128657893703776) (lf 6644129827) (lf 6644129827)) (lf 7084401006900703232156) (lf 123710025195727) (lf 3514795)) (node (lf 8560118009301034123428) (lf 6778560579) (lf 128108608413863) (lf 3178809)))) (node (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 13826056386) (lf 1117024664621449384)) (node (node (lf 10671562903) (lf 3391859) (lf 10671562903) (lf 10671562903)) (lf 3557187619) (lf 16040714443) (lf 132507192090831)) (node (node (lf 2214846487) (lf 119859250413626) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 14698504347) (lf 138554170359994)) (node (lf 125905692565667) (lf 1581121) (lf 141302345441489) (lf 3277077))) (node (node (node (lf 647199) (lf 3391829) (lf 647199) (lf 647199)) (lf 15906250925) (lf 113813212455107) (lf 68727060930667)) (node (node (lf 101715631349909) (lf 3416479) (lf 101715631349909) (lf 101715631349909)) (lf 101716973625493) (lf 131955422773452) (lf 1657386792661942320)) (node (node (lf 1318945) (lf 136352327729216) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 68725718556701) (lf 770110)) (node (lf 127004935774371) (lf 141300197744801) (lf 7181459523) (lf 3359011))) (node (node (node (lf 10403111059) (lf 3440993) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 6241787981) (lf 132507057873101)) (node (node (lf 10404368998033204142098) (lf 128653061865496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 1531274456545656852) (lf 132506789224625)) (node (node (lf 106113677893785) (lf 1966192) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187741) (lf 139103322218653) (lf 1157563658807279808)) (node (lf 10920724719606218129416) (lf 4765294659) (lf 129757943210148) (lf 3309867))) (node (node (node (lf 117108257235091) (lf 3391851) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446953) (lf 1695823) (lf 1957999)) (node (node (lf 6241394717) (lf 138549740404776) (lf 6241394717) (lf 6241394717)) (lf 16711622837) (lf 136354476007576) (lf 25233924152)) (node (node (lf 11476983971) (lf 126459138850916) (lf 11476983971) (lf 11476983971)) (lf 9298010295745849426076) (lf 123160269275294) (lf 3178765)) (node (lf 8560118009301034107016) (lf 6778626117) (lf 127558852591782) (lf 3309881)))) (node (node (node (node (lf 145138219417609) (lf 3424585) (lf 145138219417609) (lf 145138219417609)) (lf 3288703013) (lf 1477224662940811272) (lf 59930565173291)) (node (node (lf 18143619751945) (lf 3252619) (lf 18143619751945) (lf 18143619751945)) (lf 1482805) (lf 8781650092566125297862) (lf 131407411994831)) (node (node (lf 6375596059) (lf 128655343566906) (lf 6375596059) (lf 6375596059)) (lf 34638710399003) (lf 68725987057755) (lf 208915598770236)) (node (lf 125906229469349) (lf 11806208975238779568160) (lf 8302034753247350751392) (lf 3408153))) (node (node (node (lf 1695903) (lf 3539285) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 129206375243971) (lf 59930565189709)) (node (node (lf 119309428072601) (lf 3539325) (lf 119309428072601) (lf 119309428072601)) (lf 101167217803412) (lf 5704933395) (lf 132507192107217)) (node (node (lf 35736342732825) (lf 123159530176596) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 123709890977997) (lf 141304224751841)) (node (lf 11745419427) (lf 141300197728433) (lf 59930162520101) (lf 3211559))) (node (node (node (lf 46730922074131) (lf 3539297) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 7315628109) (lf 139104396091621)) (node (node (lf 120407060603027) (lf 98967321215016) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 121510330671253) (lf 9445818464107209818288)) (node (node (lf 1008894837821505688) (lf 125358956118106) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139100906021045) (lf 9298167940976408625308) (lf 3219847)) (node (lf 128104447402149) (lf 6644392003) (lf 1892455) (lf 3244337))) (node (node (node (lf 99516339658901) (lf 3342701) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783081) (lf 6375989323) (lf 62129856897103)) (node (node (lf 10805813403) (lf 1474612) (lf 10805813403) (lf 10805813403)) (lf 12416524441) (lf 51133398278171) (lf 136904835801273)) (node (node (lf 55528088969251) (lf 138553766936676) (lf 55528088969251) (lf 55528088969251)) (lf 4362592287) (lf 53332690051105) (lf 3293453)) (node (lf 58827831894059) (lf 117111747289283) (lf 128108608659625) (lf 3506491)))) (node (node (node (node (lf 630813) (lf 3195211) (lf 630813) (lf 630813)) (lf 7315234853) (lf 1663051) (lf 13355938164705535475754)) (node (node (lf 10330428900450345598984) (lf 3449251) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339638464533) (lf 7583965261) (lf 1080995317913600174)) (node (node (lf 10805829783) (lf 116561118134336) (lf 10805829783) (lf 10805829783)) (lf 11584834534455803985946) (lf 51133398294557) (lf 1711436585126035516)) (node (lf 1026919682362613922) (lf 106115691421873) (lf 9445746396616225063072) (lf 3162395))) (node (node (node (lf 1812111379) (lf 3178845) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 1053955576194228418) (lf 68727060930661)) (node (node (lf 7969822186296669536392) (lf 102264782405656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819308695) (lf 51132995625029) (lf 141303419363505)) (node (node (lf 10625612834976808796184) (lf 131955623329876) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723839311917) (lf 139103053766869) (lf 141304224555201)) (node (lf 1384489) (lf 141300197695649) (lf 1603340847750594596) (lf 3408169))) (node (node (node (lf 46731190542357) (lf 3424613) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 15906480331) (lf 139104396091565)) (node (node (lf 981871590655615122) (lf 1376296) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023593) (lf 120960574849172) (lf 811059)) (node (node (lf 3422855203) (lf 136354072559706) (lf 3422855203) (lf 3422855203)) (lf 139101174472877) (lf 6510338079) (lf 3350935)) (node (lf 128104984289445) (lf 111063963566275) (lf 1612345298024710182) (lf 3424565))) (node (node (node (lf 810733705035423890) (lf 3342703) (lf 810733705035423890) (lf 810733705035423890)) (lf 132503030833321) (lf 7449862223) (lf 7449960551)) (node (node (lf 12684894365) (lf 126455917625396) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 12765570287955625000986) (lf 136904768684216)) (node (node (lf 55528894308389) (lf 138553901154406) (lf 55528894308389) (lf 55528894308389)) (lf 12953575611) (lf 1585320401457250336) (lf 3244303)) (node (lf 129204227498147) (lf 116561924366530) (lf 136905372803301) (lf 3309887))))) (node (node (node (node (node (lf 548899) (lf 3473729) (lf 548899) (lf 548899)) (lf 1053944578930204834) (lf 6912794691) (lf 1080992019110461608)) (node (node (lf 17044108140563) (lf 3482023) (lf 17044108140563) (lf 17044108140563)) (lf 1080969475564880044) (lf 16040730831) (lf 7449927727)) (node (node (lf 8117414157133615939732) (lf 105565599039546) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 14832853147) (lf 1925339)) (node (node (lf 99517145063587) (lf 138554572243056) (lf 99517145063587) (lf 99517145063587)) (lf 12819325103) (lf 141302345474265) (lf 3178773))) (node (node (node (lf 1679533) (lf 3178833) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 58829979607107) (lf 1071986469458493610)) (node (node (lf 119307280507029) (lf 3219847) (lf 119307280507029) (lf 119307280507029)) (lf 11363464594523139899412) (lf 132506252353743) (lf 1657386792662171728)) (node (node (lf 12819095703) (lf 126456722931776) (lf 12819095703) (lf 12819095703)) (lf 35738222026805) (lf 68725987057741) (lf 7449862207)) (node (lf 1324083581899038754) (lf 141300197744825) (lf 7181492323) (lf 3211553))) (node (node (node (lf 82814444134824463330082835) (lf 3342687) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468967) (lf 6241755211) (lf 110016382146554406048989228)) (node (node (lf 50031738740763) (lf 123155503644696) (lf 50031738740763) (lf 50031738740763)) (lf 12349390998) (lf 1531274456545771540) (lf 132507057660081)) (node (node (lf 106113677910169) (lf 1867876) (lf 106113677910169) (lf 106113677910169)) (lf 95509714830349899919622172) (lf 139103322218709) (lf 1157563659344281824)) (node (lf 10920688686960707141640) (lf 9445602264933327044768) (lf 128108474179749) (lf 3195179))) (node (node (node (lf 10182981059645553156114) (lf 3424615) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 35737416605737) (lf 15906480325) (lf 8855504637150434525356)) (node (node (lf 6241361947) (lf 128654135607336) (lf 6241361947) (lf 6241361947)) (lf 12953526453) (lf 136354476007636) (lf 25233924152)) (node (node (lf 87650737709102135901454371) (lf 131956428636256) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808194401697964) (lf 123710025195679) (lf 3547567)) (node (lf 8560081976655523119240) (lf 46734412128323) (lf 130857454854342) (lf 3211577)))) (node (node (node (node (lf 1597603) (lf 3227973) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 15436669122) (lf 1925227)) (node (node (lf 10671546515) (lf 3424627) (lf 10671546515) (lf 10671546515)) (lf 3557187603) (lf 14966972615) (lf 132507192090799)) (node (node (lf 4228128799) (lf 123157785346106) (lf 4228128799) (lf 4228128799)) (lf 9150449853405299277976) (lf 999920078253801626) (lf 2072701)) (node (lf 125906229436579) (lf 35738356260897) (lf 123709622460577) (lf 3211543))) (node (node (node (lf 647215) (lf 3424597) (lf 647215) (lf 647215)) (lf 12684992677) (lf 120410416455883) (lf 62129722712141)) (node (node (lf 119307817394325) (lf 3441021) (lf 119307817394325) (lf 119307817394325)) (lf 103915996881045) (lf 131956429430988) (lf 1657386792527724592)) (node (node (lf 35736342749209) (lf 138551351017536) (lf 35736342749209) (lf 35736342749209)) (lf 33539064504349) (lf 105180088500219139439820828) (lf 7382745150)) (node (lf 11745435815) (lf 106115557171377) (lf 7181459491) (lf 3457315))) (node (node (node (lf 84672462880915) (lf 3473761) (lf 84672462880915) (lf 84672462880915)) (lf 12819243183) (lf 7315529805) (lf 132507057873069)) (node (node (lf 87421711769747) (lf 131951596797976) (lf 87421711769747) (lf 87421711769747)) (lf 35737953542185) (lf 121510599237829) (lf 9445818464107210014928)) (node (node (lf 123708011454621) (lf 2031736) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472891) (lf 139103053717709) (lf 3162371)) (node (lf 97318121824421) (lf 5033730115) (lf 127558718357668) (lf 3457325))) (node (node (node (lf 99516339626131) (lf 3441003) (lf 99516339626131) (lf 99516339626131)) (lf 11215908654132681343016) (lf 5436465223) (lf 62129856929895)) (node (node (lf 4093878293) (lf 102266661453876) (lf 4093878293) (lf 4093878293)) (lf 12953526441) (lf 1794139) (lf 141303956185305)) (node (node (lf 93469629776035) (lf 128658162139236) (lf 93469629776035) (lf 93469629776035)) (lf 1564735) (lf 122610177917086) (lf 3195149)) (node (lf 1400875) (lf 6778691653) (lf 130857387475110) (lf 3359035)))) (node (node (node (node (lf 1245321) (lf 3457353) (lf 1245321) (lf 1245321)) (lf 4094042157) (lf 180324605132808) (lf 61030076801099)) (node (node (lf 10330320810210796666888) (lf 3375481) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33538661834789) (lf 1712209) (lf 131407411994799)) (node (node (lf 4228112407) (lf 131953878499386) (lf 4228112407) (lf 4228112407)) (lf 34638576115739) (lf 53332555816989) (lf 208915598639164)) (node (lf 125906229502117) (lf 11806208975238511067168) (lf 9445746397716005191840) (lf 3424537))) (node (node (node (lf 1695919) (lf 3359067) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 120410416439491) (lf 59930565189677)) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366241058964) (lf 6107586627) (lf 132507192107185)) (node (node (lf 53328528777241) (lf 125358553464916) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977645) (lf 139103322218715) (lf 141304224751809)) (node (lf 15503515811) (lf 141300197728417) (lf 55531981545509) (lf 3227943))) (node (node (node (lf 29139004465171) (lf 3195235) (lf 29139004465171) (lf 29139004465171)) (lf 16040452267) (lf 14027432139) (lf 132507057823949)) (node (node (lf 102815008776339) (lf 102265856147496) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 120960776315076) (lf 9445818464106941382832)) (node (node (lf 1008911880453079196) (lf 126458467762266) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557138605) (lf 1826911) (lf 3227907)) (node (lf 128104984289447) (lf 13356277955) (lf 61029808365607) (lf 3309873))) (node (node (node (lf 117108525703317) (lf 3162479) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 7449731147) (lf 62129856897071)) (node (node (lf 10537361557) (lf 119858847760436) (lf 10537361557) (lf 10537361557)) (lf 16711622825) (lf 52232909905995) (lf 140754200363224)) (node (node (lf 55528894275619) (lf 128658296356966) (lf 55528894275619) (lf 55528894275619)) (lf 4228341807) (lf 1585320401457348688) (lf 3326221)) (node (lf 58827831861283) (lf 125907840311491) (lf 136905372803303) (lf 3522875)))) (node (node (node (node (lf 630829) (lf 3260747) (lf 630829) (lf 630829)) (lf 7315365933) (lf 50032947060803) (lf 13355938164705535279146)) (node (node (lf 10330428900450345582600) (lf 3473785) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538661720085) (lf 62128917192781) (lf 1076488969238724782)) (node (node (lf 12819112095) (lf 1572928) (lf 12819112095) (lf 12819112095)) (lf 11584825526706189451290) (lf 68725718605901) (lf 17249050861)) (node (lf 1026919682631049378) (lf 106115691421857) (lf 6913040483) (lf 3195163))) (node (node (node (lf 3422724115) (lf 3277149) (lf 3422724115) (lf 3422724115)) (lf 3154468903) (lf 1053962173263995074) (lf 68727060930637)) (node (node (lf 7969822190145161576584) (lf 105563317338136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416508055) (lf 51132995624981) (lf 141303419347177)) (node (node (lf 10625756950164884652056) (lf 136353669906516) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723839311901) (lf 121510733455517) (lf 141303956250849)) (node (lf 31339370061863) (lf 7121298999747529801888) (lf 1603336999258325028) (lf 3424553))) (node (node (node (lf 46732801155093) (lf 3457381) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 14027432133) (lf 139104127590605)) (node (node (lf 981886983818403986) (lf 119858042454056) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023577) (lf 136904298930389) (lf 679987)) (node (node (lf 6644080675) (lf 138553095848026) (lf 6644080675) (lf 6644080675)) (lf 139101174472861) (lf 6376087631) (lf 3416479)) (node (lf 128105521160357) (lf 1613893) (lf 1612349146650951718) (lf 3473717))) (node (node (node (lf 954848893111279762) (lf 3375473) (lf 954848893111279762) (lf 954848893111279762)) (lf 132504104607917) (lf 100949364644900102929465414) (lf 61030076833839)) (node (node (lf 14832378013) (lf 128654940913716) (lf 14832378013) (lf 14832378013)) (lf 136902151184565) (lf 12765570287955624935450) (lf 1153058409375531192)) (node (node (lf 55528894341157) (lf 131957099724906) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405487) (lf 1585320401323032608) (lf 3260687)) (node (lf 129205167055019) (lf 125358017388738) (lf 132506789388457) (lf 3350935))))) (node (node (node (node (node (lf 141841429446674) (lf 3522881) (lf 141841429446674) (lf 141841429446674)) (lf 1053944579064422562) (lf 6912860231) (lf 1117020816129425576)) (node (node (lf 152834129715218) (lf 3506545) (lf 152834129715218) (lf 152834129715218)) (lf 1080969475564880040) (lf 13893198023) (lf 110620845065368920025317422)) (node (node (lf 1302559) (lf 116560715481146) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 14967070923) (lf 1925307)) (node (node (lf 125905424130211) (lf 138555109113976) (lf 125905424130211) (lf 125905424130211)) (lf 12819325087) (lf 123709890961569) (lf 3195157))) (node (node (node (lf 13691617436) (lf 3211601) (lf 13691617436) (lf 13691617436)) (lf 11879686309) (lf 12175256455500821782594) (lf 1941613)) (node (node (lf 119307817394327) (lf 3375485) (lf 119307817394327) (lf 119307817394327)) (lf 11363464596172608667668) (lf 132506252353741) (lf 1657386792662171696)) (node (node (lf 14966579351) (lf 128655746220096) (lf 14966579351) (lf 14966579351)) (lf 35738222026797) (lf 68725987057693) (lf 901214)) (node (lf 1324114368627269666) (lf 106115691323553) (lf 6913024067) (lf 3277089))) (node (node (node (lf 10134659219) (lf 3375457) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 7315497035) (lf 110016824881924623630434348)) (node (node (lf 50031738707987) (lf 125354526933016) (lf 50031738707987) (lf 50031738707987)) (lf 104465954029718) (lf 1531270608053633044) (lf 141303419314385)) (node (node (lf 123705863954585) (lf 1884262) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187765) (lf 123709890928797) (lf 1157563659344281792)) (node (lf 10920724715757726105608) (lf 9445602263833815416992) (lf 130307497435301) (lf 3244331))) (node (node (node (lf 86321931657363) (lf 3457383) (lf 86321931657363) (lf 86321931657363)) (lf 62125695672361) (lf 15906611405) (lf 9298240007368015970476)) (node (node (lf 2214830101) (lf 131952670539816) (lf 2214830101) (lf 2214830101)) (lf 12416622761) (lf 123159866671256) (lf 25233924152)) (node (node (lf 11208532131) (lf 136354475212896) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401697948) (lf 123160269373646) (lf 3383707)) (node (lf 8560118005452542083208) (lf 55531042021443) (lf 130857454854310) (lf 3227961)))) (node (node (node (node (lf 13020446866) (lf 3375433) (lf 13020446866) (lf 13020446866)) (lf 4094009387) (lf 5436399685) (lf 61030211084331)) (node (node (lf 86871620378770) (lf 3473779) (lf 86871620378770) (lf 86871620378770)) (lf 3959840803) (lf 16040714439) (lf 132507192058063)) (node (node (lf 6375612447) (lf 125356808634426) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 1810525) (lf 68726792364093)) (node (lf 99517413531813) (lf 35738221944865) (lf 141302345441441) (lf 3227927))) (node (node (node (lf 148439304618014) (lf 3473749) (lf 148439304618014) (lf 148439304618014)) (lf 15906218149) (lf 129206509478091) (lf 62129722712109)) (node (node (lf 119307280490633) (lf 3473789) (lf 119307280490633) (lf 119307280490633)) (lf 103366442524836) (lf 6107603027) (lf 132507192107241)) (node (node (lf 53328528793625) (lf 1736788) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860085) (lf 105181121531399715324264476) (lf 7382745150)) (node (lf 127005338443943) (lf 106115557171361) (lf 106993846205060452603936802) (lf 3227941))) (node (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 6241755205) (lf 130307900350669)) (node (node (lf 120407194837147) (lf 136349643374616) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 121510599237781) (lf 9445818464107210014896)) (node (node (lf 123708011454617) (lf 2064508) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665325) (lf 139103053717661) (lf 3187075)) (node (lf 101716168335525) (lf 5570601027) (lf 129757741613220) (lf 3178801))) (node (node (node (lf 117108525670547) (lf 3457387) (lf 117108525670547) (lf 117108525670547)) (lf 11216124826914795126824) (lf 6376005711) (lf 7584211051)) (node (node (lf 6241361941) (lf 105565196386356) (lf 6241361941) (lf 6241361941)) (lf 12953526425) (lf 52233044189259) (lf 141303956185273)) (node (node (lf 1351717) (lf 131956697071716) (lf 1351717) (lf 1351717)) (lf 4362592315) (lf 1843297) (lf 3244301)) (node (lf 32438613270563) (lf 55531042086981) (lf 132506789404901) (lf 3391803)))) (node (node (node (node (lf 1376393) (lf 3490121) (lf 1376393) (lf 1376393)) (lf 7315267629) (lf 180325276237832) (lf 61030076801067)) (node (node (lf 10330428900450345598996) (lf 3408249) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 29140480991253) (lf 62128917192783) (lf 1080995317913796814)) (node (node (lf 6375858207) (lf 136351925076026) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051498) (lf 51133398294605) (lf 1711436585126035516)) (node (lf 810742502202319010) (lf 11806208974138999439392) (lf 9445746397716005126304) (lf 3490073))) (node (node (node (lf 13825851550) (lf 3391835) (lf 13825851550) (lf 13825851550)) (lf 3288719399) (lf 129206509461699) (lf 68726792478797)) (node (node (lf 7969714099905612644488) (lf 92369177608216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 6107586579) (lf 132507192074449)) (node (node (lf 53330676293661) (lf 126458065109076) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977629) (lf 123709890977949) (lf 141304224686305)) (node (lf 15503581351) (lf 106115288670369) (lf 59930162274341) (lf 3309863))) (node (node (node (lf 46732801122323) (lf 3375461) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 13758980293) (lf 132507057823917)) (node (node (lf 120407194820755) (lf 105564391079976) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 120960776315028) (lf 9445818463007429755056)) (node (node (lf 2617548835) (lf 128657491050586) (lf 2617548835) (lf 2617548835)) (lf 106115557138589) (lf 6510338139) (lf 3260675)) (node (lf 128105521160359) (lf 13624713411) (lf 1612349146651181126) (lf 3375413))) (node (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607919) (lf 6375989319) (lf 7584211023)) (node (node (lf 12684861595) (lf 123157382692916) (lf 12684861595) (lf 12684861595)) (lf 16711622809) (lf 52232909905947) (lf 140754200363192)) (node (node (lf 29140078370853) (lf 131956831289446) (lf 29140078370853) (lf 29140078370853)) (lf 4228341791) (lf 1585320401457348640) (lf 3162383)) (node (lf 10994520702001000833058) (lf 125908377182403) (lf 132506789404841) (lf 3277117)))) (node (node (node (node (lf 147339658756124) (lf 3293515) (lf 147339658756124) (lf 147339658756124)) (lf 90673421238059478307651620) (lf 58829040083011) (lf 13355929156955920744490)) (node (node (lf 88520954929301) (lf 3506553) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608782372) (lf 7584096337) (lf 1974385)) (node (node (lf 14966595743) (lf 119859653066816) (lf 14966595743) (lf 14966595743)) (lf 11584834533905444192282) (lf 68725718605853) (lf 16980484285)) (node (lf 1368103) (lf 141300197744829) (lf 7181475939) (lf 3244315))) (node (node (node (lf 5570207763) (lf 3342685) (lf 5570207763) (lf 5570207763)) (lf 4228243499) (lf 1679437) (lf 68727060930605)) (node (node (lf 7969822190145161560200) (lf 116558433779736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819161239) (lf 46734814781461) (lf 132507057856721)) (node (node (lf 10625756967207516225564) (lf 138552693194836) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 68723570810925) (lf 139103053766861) (lf 141303956250817)) (node (lf 31339370061861) (lf 9445602264933595545776) (lf 1603340847750348836) (lf 3457321))) (node (node (node (lf 46732801187861) (lf 3506533) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 14832771277) (lf 139104127590573)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (lf 66524279021593) (lf 123709622493337) (lf 203416228479026)) (node (node (lf 2886000675) (lf 125359358771296) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 6376087583) (lf 3449251)) (node (lf 128105521225897) (lf 5167947843) (lf 131407277777095) (lf 3506485))) (node (node (node (lf 954862087519248530) (lf 3408241) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607913) (lf 14027448523) (lf 7449960527)) (node (node (lf 12684861589) (lf 131953475846196) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 12765561280206010400794) (lf 2072811)) (node (node (lf 10773132750418941878306) (lf 136355146301546) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115691405471) (lf 141302345490649) (lf 3293455)) (node (lf 837765199746654370) (lf 125358554259650) (lf 136904835899561) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p2438119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc52a4a6f8c7629bc5a287109027226c4094b6b81d215da5b4c37b07852d964558b64958718ec5614b6786da0b025b2c8a90e212d8e2ab8b3296c31aac441c88511052d7e2ab8b0496bb0f745adc6e31526130a5acc41103952d5e2ab87269403064c2f985cc906320c450082a096ab18a4581477b8ef600ba5a9c5ef0b912d365a68b2c96a319ac3694b4f8cf61c9a5a6c75f0dd52d2e44f857d109f21444274b498c561c4238dca230e35177e1fb85c90bbe0f6a5a3c32f0e292646372863b13212d164e888a690fb22d443e4b4380ee02fa5a0c9910dc92cfe1978ace967b28844244b3b8cda16942eb4b39809e0f7426c4b3782f6272a59acaa10da52cce596875f0dc52cc609c8576965f01741514b2d893e15d2432c89b10c92cae0bd829f13f62732594c05d164f2b1c3744b2586de1caa591c2f709cd226616e81390dce15dc3afc75f11312c861918714963f05ec1534b1d85be1ba258dc26b0d4d2c661f684c2962f19ac3684b1586460a7a589c2f515612c4654e89cc961f0c0437b4b0d953a16ea4c6c6df131a1ba2585c1b50bd92c260da85ea960f0dbc3944b058cde1c9a42cc13915011d7637388970eba21642dd4b038b3e16ea580c36f1435201e56583ed14091d963b2880695ff16e457ec98f15c52b4e3378ad2931f263c42d4afb85d60aba57cc49f0d492bde24f86ac95eb0fac2dc4af38c621c62578c5210e212bbe39b872295db17841644aeb896212cc4ce4ae98b3e18cc1f785b895cf17d439886f695cb013c1594ae38c621c4a570c7270cd6179256fc59f0c5216e23a8c8a50ea126ae24f866f0d491d4e3a983e713552b7609b89a7934e00ba56dc6210c36111c2134ad980b20a8256bc67b0bb12b561688289064a0a7a3b5c76b003d2b4e1b6872895a30ce41688acf958a1c524c8c99111312b3602e84c495970fb42dc474f85ae1b9a3a6c74f0e992b264c8882c958f227c3b184c4958b292c4564ac38e222a6e54d88a895830ce438a4abf80ba0a8255ec3ed157716e455cc99110b521761f685b910ba130a43cc02f0d0e1dfc4218878956f27ec2dd472d86de1cb240cc05d02f60b4c1514401914620621b3c3d708ae10021b2c36700420d9255ac54f149d29d62538a7495670bb4558c1b103d128461ae8a10955f118422e85c8955b0bb41604aab829a152c2ca4aa988c60fea553c46308012a961698aa38022027229fc5410a7d2a361ac82b08fb32a343ec4aa18cd61c9a54fc27f077d2a764d886e295371d7454cc8970dc52a5e52486e2902b221440a4a9593c617b2549c9ff112d2a4618186f8951f067c1624a8d91561eea3dcc7b9038d2a2e13581ca9513274442b47f9805e0de43be88770ff12a1e0c985fd0b952a160c985fd0c92172a52bc46f14ad285617c8a148f030d1c157475b805e1d6c3c04a83865e0c62540c49f0af520ae41588ab109129fe17586fa94fb19540134a7b8d061c9a3dec89b0f7929e6539871494ef196432d80f9004d29d632a86d6949f19645274a73931e1f6a538c98f105929be338859d0bad176e2ce85da94db167433885d894d70dec1614a698362179a533c6850e512996338872694c7294c3c94a6184ae00da3afc75f1095297e2fa86f494bb0bac37c4a5b94a6200252cc5590af6295e238872694ab0bf437c4a5391561f62528c8ab10b1293e32d8026949b227c3cbc8510f2d292e3728a498ebe22623cdc8a30f35291e44c889b10052916395847b0e51290e01780cb0ef21e76452879c94830db43954a3f8cee1c9a51ec35905ca0f0251dc27f078928e633c8728946f0fe40134a3585d60b0a3dfc3290e291d863b087be94671b7c3eb88b5111128c61f984d48cbf197c0134a2f8bf228b618386f694571a0c514c5590e4d289e0b48200944b15543934a23912e288645588a8943f1d0437a4a1d85fa1bda50dc5570e55286617282c293b7276c0e34a178aaa1caa50ac27f078d1f863b287e09427225c3734a1186b6009a507c6e9112e22ac3ec82a2941b0b9c1624a0b898e1d8e3b1883094131cd437c4a078b7a2816263885d90ba22144174a039062280642887de93ff22ac41549fd86021bea4fdc9ad0fb927e62d2867b0bad27de338872893eb274444a49f39132226c44049f18a261c524f7c4070bad27b62ce85bc93d72054442889c93d3137437a47b591261ed24f3c2f10ded1fb618b87678ece1fb24edc9db0f7d27962f886f4902f1d8c40b49e38cd61ca24f0c2fd13bf1cfc37b49dd8b4a1b7a4edc761113a1ba24ecc6e9135f26bc3ec49d785d60b124eac73d0de91f2643b87c893a70a24197829e93a322d443049cf88c6009a4e6c3ed0b79272e2ce85ba93930fe426889c7856a27161ab835586aa009a4e1c4af0dbd27062e685cb08ca195c01349bf8b9a172c23283fa937b123c4da49bb8b3e18a430d49b98b3e18c430c49b7914e21a645a8868936b096c01b49b38b3e18823dcc861116a1ee24d8c859135f22ac44b4867910a219a4cac995000d26b63b0885c93571d44003453f8a7e009a4d4c45b004d269e3bc89a5803e268e3a9876c934319b42ec474d8e9a001a4cfc05f133b001c00f874d11461daa4cdc63b13330ce43894997886a0f6a4cac02f0ea222943bc49938ef200ba4c8c711131f1d7c456498d911222d444a498b836217aa4c4c07709b1) (ReplayFast.packedGroup 6 0x110c23a8c1498cf145c5f84c658d121792631c37518c31a043944c2f92be30bc39385f10bf6317e4b0867112c9317616a8c118512304262dc2a3097f1b6425f85bc8933126420c4aeb82e205dc5754c59896212cc3a64c57924617c44924c55965a24ea629c05d116d314625b87548c8f191c00f8872989f294452985bd16720a8a626c89702ca2272625c5ab189312d43fa4c47827615f20b2c867051216943fa84b7096a31142ec867d0ef61d540fa817102c931160d181a11329310e5a78960988312642ba4c3f8dfe249a61ec5cd0b9230ee117819698732abc2544c3784d60e42608c32b02ee0a7a41ac26b1069303e25b84b5018a26525f6cc11129e303c5ee892f129a236c4a088f3128612bc28882d50dce225c44f89ff0fde213c26284fb0e5601740628bec986b213c2ba4c0f97ba303a619c5fb0be230c64a58a65128d30be395836f13ce2482616c26b059a0e42615c3090df930a606580630f121e7a613c5f113cd30960b38b090bce308e247840a983b17c42f24c119822253c5ee87270cd61bfc4a48b050cf6252c60e894698430fdc1ed4c1f8fea2a6260ec6530bde172436685e507f2306e24084a898232514608894f17ba253446d88f305aa304c0bd8289112e294452986ff053e1cac3938949065a0cac1bb83750b3e19fc60cc5bb132618cc4d24c1786ee30561ba89a698270b543734c1197ba253c607cb25123a1bfc4a48727160a19ec606c94b05e2251c605c5f50ded0c9e37c82f105ee22f210fc179064e09940f8821e98131384603c2f70df13016063899c97ef13845fb4c038dfe232a600c7890edd2ffe12f812b07892ff620784c297f70a243fa4bf997ba1caa5fbc3090df1087e31a821e97eb0bdc37b4bed86ea0dbc5f64bf382761d643d3481b827610a440d87a697e30fbc2614be78b422f9a5f7c7a302752fb625785110aea15dc52b87710f4e04ec07080e709f613145f5c82d10712fa646d82d511e52f9e2d1899497cb264c3c3806097c72f8c16d82d111a52f8e46b82d511dd2f863958bdf86de247241bc325106d2f764a18557128112764b3851312b5125e24e8497134d2f6e03c835705612dfe16f801103952b5e331802707f2173a485c25504b205b247ac4eb09ad22d62d28ad6915719b430c48a596f6228e31885b8911b167c2dc4569911a25f4318896e8acf15a401985669137049c0474893802e02fa446c62b0c7625b240fc81f111a1c42448c3f7001d223e26c810109a92236389832f11ee144c47a485180122142444c32f0c7621dc5398712910b008c06c482382d2208a43bc17b13a5215617b88c690a301c4421c2b3056208b40cc481f903e1c4241bc289059a05ec14f483582720b641cb48238446065a40fc90d0a26242a3fec1791395007e3fe801e805f210c01740079086001a40ec843103d1ea642187a88ee321dc3b8475990ee1d623abc8770ead206e43b881c8eab224c3aa47e791261f9a3d7c8930f5d1e3e449878e8f13224c3c445af914a16ba404c8a510351f1645287c48f0f22943c347c391461f0a3c1c89b0f051fd64558b7e8fdf22ac41b47cd91561fba3bfc8b50efd11f645a847c8eeb22d43ba47ad916a20d23d5c8090fe91e664048798808b2144022421f910a087a0b2c88502c91b7e44886de8f07223436f477f91121b7a3bec88f0dbd16be42a85ae88fb208c23e421f8f9a087a0b2c7ad02c91dd63d58164808b1e0c022402f8efe00ba3b8c77d005d007e3ba801e8edf1dbc00f47598ee2007a003c759000d1d5e3ab80068eab1d5400349c38b3e270a5bbc59d16ed2f66373896697af0b5c5944a2d8bfe28b25eac2ef17092aae39d8aaa97430be45d04b7988ae2de25e9c5ff0df52f46337872893bb165c2c8814f09d1222e455888b13b92f3e0a683c6979b124424186d497971b3c24286d690df22144374bc7978e1b9a5e4c29f0fb7226c3ed4bbf912e21ae455886a8ef303cc1e0476d978619fc0178779114a1db45df86390c6e007a5e3c8a9112d2f1625385968eef014404b464d8c96193401343f18eee00ba1e5c41708320f2c1f84bc38a4e2f061a08714977f1c4c3888341067e149400f4bbd8ab61caa5ddc05906820a825dcc0ef05411dce00f88430ee52ede36c85b8976b2a5c4404bb38c561c4a5d8c51312612ebe2c686d6975b1b3c23086d4975714943884ba98b3a24d23a8c751000d2e9e13689a3803e268c3e8480d912620325d2c5130e2122a645588a90e252e8e2ab8b4e9743064c3c04b9f823203cc0a94b9d8c021bda5cdc5ff0ded21f6191871290c321f44304b998d4e1c4c53eca2110fd198e32b8a7c8cc319840128662972f06c41604b95836a0b225c9c023004219925b5c8ad1096149c5b587149723102c240848f0da12e3e1c389bc971b153c2a68026971715242a5802686c7008c01283629713127c336862b0d492e1e15982af01fe01f25c2c38301160b0a5c1c9130652249a42ec59d10b92e063008b0e96ff222c36f4b7d830e172a58cc4af1631270e1f689c30b7226b44474b7b8b3a167c4ba477791461dda5bcc3d708752dde2eb8a890b7121d6451887496eb0a2414f4b738c621c425b8c26b0d592c8e37a8b230ded2b2631d8ac896df29c4261482d913620b2564c3ed1592130a5b2c6a516ca21fa42dc89b10b51e5644d879496db)) (q (ReplayFast.packedGroup 6 0x229c3ed876705420c6418b872900a231a2685c5590ab60cbc5a387130a4a1fb44d28773132621c43948289065e1a041208679062e19143f887db10ed1fb614487ec9a1330040314d07927a0b54680c6e705120cbc44b8a2114a61f345a38bc306321cac292855b19d117562ea88da98831494620404186de0dd41bb8289065e34043738897113e288452987cd0f2e2d1c5e1871316ea0a84292821b00a201044d287590ed61dcc39389930f421f0c438876d0cee032c322831d02ea07e2680c32f0dce225c44f8a2114a6213c5a38bc30e262dd4292821b17e5175604a8bed0baa340449782d306de33625f9c9a517e6264a682c5fb13cd33de3b88cf70f1600040314d038cf625e2680cbed012a32bc2ea4cff809e135a67ec177054933e604580368bab175464f4ce585e21be22eac4ed0baa339467ac32f05121f6c150805117762dd40b88c110f7a0dd41bb8cfd115e229c458886f0ece213c20f872719ea33a43b5831d0f8633e41f84cf58e4e0dbc1ba837705120cbc2928c990aee15d401789930126125c3db87d519ea31f220fc37506ee0a2419785590e4a1dec4c98755134a31f420f86370b56186267ec32f05121f6c5dd887718220dd41bb8b470e2614943b5877307e221c42ac87270eda19dc3224ce586de24bc66cc327181b13844604bf38ab2326452b852517e615ea3bbc61303f1175627687f1115a32843ee87d70fbe1d843cb85d5168e14941978713178613b4020872709da16bc53d867706de303448e45af86ea0ddc3b889930f4216ba020c37506ee0a242ac85730ee2264c3d08791134a084418e80cb00821dda2eac4ed19421f743b087d7115a2d1c292832f0e262f0c3f8836f06ea0ddc6728cfd19b21c9c2d7cb470a4a0cbc3898bc306ea0ddc14489a50eda05dc1088643042e0c7406580430002000c3bf85af0baa070a67ec37506ee15644c989a50c7233ee3828948994322b46784c9f9942327c4564cf98cfe07e267bc77113261e2c63e8063007e00ec3c18617063933d633d8271034e0722650cc9f194133ce26b893c994313b46508cf18fe22d1c2928bc306ea0ddc144832f16ea30446748171134a1dcc18e89930f9615640fc876d0e4d33be5ba8c1119db05c44ce4ceb87ee1352674c28918220a843ac803b0f42032a66cc84b0f4a33644c94ce793b23172672c84b0f421e6c3b887a30ab2336652b813b0af502565f6809519b2250a671c289115a229c3ed87830ece0c6418b81630c2e07e400c81770196338602b82a499bf2914667c289065e1dc41f887a1199e2d1c38985290a561dac3f6cc1104221fb43eb4ccf851222b445387db0ece333c18c4cdd91be0a24197896705aa2f6444b8a210f9a1c4c18b87290c1e336e382896299b314845a388a70e5615642ad8729065e0a243b3831704820c6445687db105a13b45ff877113261e84065805f054a13140ac8cb899a7017c1524ccf8512320c1508057019532ae15284c502e232e25ffc4b300ae131204acbed19a602544a1478f90ce1df204ac36f06ea0ddc276832f0a422d1c45688af114e22c441687950fb6220c3b3884f19562ffc370828919320fc44c9877b0fc61e743c782e300ba2b3415284cb096632e40438159063a032c09a857d082202525ffc36f11ae0bc41ba837705122dd464182a100ae2ffc0ba817d199d32ae1b7891d19a20b2c2908b471162213c4578883115a20b442d8bff186705ec6554bff86da279c4a28c330bf61c944a5849f0d562ffc2be4cd399a6237c474852115362d1a669c37506ee13b4669896705aa1b9c66bc2d505120cbc44b88951442294c3e68b470e2631745ba8c830542114c0b88057097a1dac3b787550efe1e6c3e185ab019633560fc831c99a732bc66844718aee1c9c2ba812b08e20f041e283f104521e8c1b580df027533462908b471162213c45687db105a0dd41bb8289065e2dd46418c11054205c402b8ccf87ca32662ac8c9887cb0fc41f28992999b167c47e4ccb91fe19c447d4cc991fa19bc47f4cc7979612a2662c59d13990f963b583e50ea11d4e661877f0b7a0a3c3a94cc38b4616843a84cc192c219ec4b14cbf8eb621142b04cbd889e131a65dc9650cde258a65cc4b109661d42020c041010d32de4c289f712f532d60b581fe99670fa42614cb18546167c519429b85362732657c2d5129932b61f684c699570fb426186d91399091611d8245038532a612089a6994f0f443fa4ca58966015c59343e589620f942614ca394921fc2650c7e11142327264fca49193b1b9c4a64c9b87ba173a64cca570ae9325e1f685be992b252c3378948992719c44924c919246315c2fd86711251323e4b7866f12d932362cf89489917067c45a4c8997be1ca2643c59f02f616ea642c883105d320e144832d00be0a82640c2a101c60c6263fc011039130ee2e685c902ce30ea63ec79d0f8a07e418e803b019531de3248c74912319ac582867b18ee26144bd806f0bde179c2e681b5112131ee32885ce98f3004420c4c77960a19ec4c2897b0cc631d62f785ca8c67167c319861a9833167c3408c1898e705ec4ec8b7498e32c144c14c6f82f616fa5f6cbed18db1c044a74c6b930a19c44bd4c698482290a614c03b1851318e2af855d189616b43a88c631325305625786e7112e27fc3f784c309f613e43958727018a) (ReplayFast.packedGroup 6 0x1c9c582867706ea0ddc14482d31a1e33f43ed8c11092e1fcc2898b3d968e2cf42ba449985120b4c687832f12b2144c50d8b4706ee0dd445688a711621f6c3d6884f0542274c608805102e234ba1efc041012a31b41ef872b06ea0ddc393873f0716252c5828677181a126445688a711621f6c3b3884f06ea0ddc1978bed0f8a30d4293857700320a2407380e1054a33c618e817103f130d66ad85770b5f143c29284d7009e32a44d24499865e2d1c5e18cf087bf31b427687270e560a24169832f002216bc3ed881313a60a8423c817100a22fb43a88cf507be12623f9c2d313a605c4608832f05120a841ba83771a1e2fb424b8cf518fa149461a87f299fb0dd41bb828905a6343c19788ad168e33c638983f10a4a18fc3b545af8fe222b467887dd0fae1d8440a84790b5d337624f857b1ac604ea636cc6d19ba253a423c7ad108d33d61698ad918222692616c36f064a30b266eccdd17f30dbc5fc4cdd812a010439a891c825f04bc4d34ca985120cac67e4bd98c921722020c94d1a76010446f82d519ea13b4654893317b233741bb837519ad33d667a8d2c995312e416a84ed1a2d01060208c9f85aa236a020cd3b193e010469188dc808313b4020872b148a156c3738c81065e225c5108b470e2614946544c9f9a762cfc6808c9f1436341a59fc521167d327e64f8d249a0334ec6b485571a2634ac6804d13993e320425c8c9f1a2535a63958c9f1a4634aa6b3c5ef0ca6172a6a8c5151aa135964bf859f12e1358e24f8b2d01d615ea6b0ca49182534ee69d89429abf126c31686a49abb0044552809b00a2021a6a8c0c309f5351627d84450a0134ee69d894c9a8710a42804d3b9a76253a60cc67f1831224602782a302de05ec44889729a77236c6a180951aa234ec04a8d431a89356e09d8d598ee21e9a6abc57b089615da6a8cd511a89355600884789aa706dc2f64d458e560dbc6a24d5185aa1d3c44b889f109e227440a8ca10e4e1cac33b8a5315b20dd41bb8bed092e26942ba844f18f1353e04180989a770b543728897113e294c4278c5d1a7535360d982c09a9702442754d3d81ea012403d4d3b8e4e19dc395836f06ea0ddc69e877117721e9c69d4d4981a6003a6a3c70117b935164a5873912392ee61448bb89a8731b45ee4c1982f63062634c28905420c6418b8057022631a269ccbed1a72112c4d24d4186ea34fe1bb8cbe9a7b1cac1ba83770e4e19dc3b887a706de0a2469d8bef065a0a825dcc32d177134ee09d84970af534e63928bed0d4a34de22989a49a6b264c699c7c503f134c60b882a295b30a241968ad899cf304c4a64cd985aa1b9c4d78c8299430b546734c47892e311a617c3310e26084418b4bed86ee0dd44c9447994ae11e420b4be78c861ff2238c36f08e1025604a88f290371cac1ba83770e2a1c442ba8c99066211344d34615862e0c6c14880ca862b22b445387ad09f613e4063831508ea2f9c3c1441d952e212c20e4471865204e41c9441d99320fc45f987a3089a311a1e9c41d09f1025646d809517f2328416982d5012a0a245f6837706ea0f4c4a88967118a30245ee89330a3212bc5a388ad114e1e0c3d684f909f61c9c23a80c71326330c61743d399420b2c16682d505a62fb404a8cd906ea0ddc1b6830f0e1a2ec45a388ad114e22c43d6884f1a62155c39383d308e2246a1e9c557105a0ddc14484af0f0613e427d84750c2a0f4c06184c30aee15d4224881a9a63247c5ee8470976314845d84ca191b632844a14d2d92a2259c562832f05122d1c3738d1f912e1f3418c84f10e5533d64b389d912ce2b141978b7502e20a241508c1112ce31cc4a8837506ee0c3c40f8b4708a6147c4d2877313261f2c438855d142633d46778c4b147e191267ac7cd1a3d328604a8bed1942286c4a04ca199421f844598b4719a3144c4a04ca199a234b41b7837506ee0a241978b7518220a840b88ca10a26155c5a388a711621eb44278d31168e22c44278bef993215dc1f880e717dd32866508c0919ea230a696c36f06ea0ddc1b68289065e1c341878d2b0a262d1c45688a711621f6c52487ad109e2dd460882a102e21b9c6968d319a1e0144697c557193215d44c989a50ea2110425a84f89a5b24ac2ab88cf05de11c2695c95b158a27645258cf099a30a241978cd1143624c42908b47114e1d9c18b87290e562914120855b199d33461b78d2519a224c448d85130aae2d1c45687db10ee1c9c49a89e70be217ec694c9370ce224ea693c01f104134966688931127a348e2898b3e822b0454086809a9a4304446744d1f807600fc18e87f5047e1dda04ac09512851fb6144832f168e1c4c22987ed1a3603940778319054234763ed87f094c70a241978b470e26114c3ec8d1b01d603bc5dd8a630139346e2968d198eb220f23ecc1771822085c3ec81ca9a2f2b141978289168e1c4c2ea80ef1a23276415045d588a614b441f8ce7003d025604a8bed0baa344446d4ca98512225c52987cd16ea0c5c394821b195134464978d1105aa0b341698cd999b22532688c4ed05120cbc6408d109a2b1cac685cd0b19030a241978c809a2713b4144832f1a23344445688a70fb61d9c15083190e5600ec2ad80cb0f3e1e2468680629a23342c3954c81978622b445387db0ece3202687cbc314e62eea686c5590ab60a241978d0b115a))) (q (q (ReplayFast.packedGroup 6 0x22843958727160a2d1c3898ca90dca19dc4bf863d182e147c382895a818f031c0618062900b00cc04743df87be236a3b1c7630dbd185e1678abe87bf34941448c351a5e35f430b8985125a0dbc19282cd07bd185e144894b0c2e138c26e891d125e230419282cd1082296c0f7461792961ccc38088050c2e294c4008d0e90830dbc61b4805859a0b4c19346178e66341c30b891d106e251230bc55f0aba30443998555051215bc4f288051b0612bc420836f064a30dc5ba8803100205c43c187cd062e35ac39486171a6921064f28925064e19c437f8841124d360e48d893716c30dbc4fb48058e6627942a28591092a24744a3836f04d630dc3388b611009341e48f8d0706de27944fb89549afb35f44a74d8187aa0ff26bfc53109ad35f6144894b1aee138c26e8d7d128a2304497817b05a6017437f82a312921f744d68b54995b01746564d7d9aee138c46082d30dfe35dc26e84e30e820a242b788c1125e348c4a484af13ce15742af866f0be2251c2d2877f0fae21066b588409af719ec3944d798b2a166c24184aa9a5f252c697894e9aef1d04672481992da232c40c893896ab05ec5aa4d759406131a6b9c727160a19c44ba4d259a4a236a1efc3df186d34964a5894f186a34bc692894c990b264c5f68a388efb26b43be4841932630446418cf5108232146af4d718e021bfc4ab4d6f80ba2a92692c2d50dca225c5298c5d113a220c6b6866f0e5235bc69182d50dca225c5298c5d05122274441892f190612bc6924d6f8a8a19bc14487011282357c2ae8c17065a2b6415088c1009e137c26b4d6d8dfe25226b5c3751471197e32e865e9ad30fb456f4d63917e34ee0a782ef078134e640b87de9a6703e42cd4d2f8dfe2c144a44d2d8b3e1dfa695c35b17150116257828900ae031c0224d258fea15743f786ff129219bc6318729018e34e460b842109fd348e38089409a43151426b4d178396071c11b82709a2b007c4144cd385120cb46694d138dfe25b2687cbdf1a1d21063b889931082158425789a507d2145c26141c182260702687cc371239343652b8477082d342e16a82cd12550f7e40188010fb61f346088b7506320f7c18b4c37864a30da683c91f1a0320dc4a94cfd82be07e2678c5f50df511c616c847099c7149431e871099c3149c66ec3330e2904be24f8b2d188215ec293812e99530cc464dc63f0e253206138821706621c4a636c5a903421762623c3d708ae0ff261ac04111e530a62ba810f0af92fbe15184cb02de326a51fc4af098521be02784da8eef356409e416382c61dda40fc4ed17b91fce3ed82a08f9314a429585af182d1aa60bd8ce11985107e3b987cb065e0a2420f40418082250a1efca450e5205c408982410383264c3378d328083010446d40959162213c596404198da010404a83df0382286c197872b0ab615644978521168e1ca414488a70ece0c5c1208319115a1f6c017877113261f2c3d08ce3096632e4065817119a5125e1fd85ce87a329cc5a341c186de070448e41ef85a62afa0e0c73f0382125c23c892f0aae252c144832f168e22b43ed88a70ece20b42ac837506ee2fb43bd879d1956015c02f80cb063a1aa40f78cb90eaa1e0c1e884c28d532d1c1bb805f0ab20dd43b887a71162213c1b78c468ae329cc150449785120b4c6878557065e15c45a388ad115e229c3ed886f0ece274c1508c11092d15c614482d31a1e1c942ac85250a4215c4354893a83831fcc51f87c91162213c45687db06de0dd41bb81c119522fbc23cc521125d07063e488b1109e1c9c144832f115a1f6c409882d103e3154614805f054a07040b88479098a32e45f64c2986de0dd41bb8c4117e5207e293881e947f1f24458884f115a1f6c608832f05121f6c1508a3f0a4e017c073893b093e15e251fc72706de0dd41bb8bef103f14942908c170cee24ea3e4c32f168e2f0c3e447f386ea0ddc197828905a6343c3f988ad114e22c43ed87670f5a213c4e982a118221c9c0b8805d00a224ec582867717da305c63e851d1a5d1fce14482d31a1e0cbc5a387c98e261494290893b0c7e126651f8c16883f274c6908cf087bf31b4197828909720f7c5f085570ab62f7c20f84991902345445688a70fb61d9c1508c2906311266166891c883f0a241698d0f0aae34321efc04118da02541ef8bdd0e7e107c24c894b0ab2156c2ab838b065e0a243e48b47115a229c3ed876706320c5c39486790cde00bc3b887cb0f421fcc065801901c607e40b882a48fe7000401d8ca903f11f2660685590ab6143c292852709ae013c394832f0cf2264c3e48713115a22c43ed884f19522fca3e4c63f134912666068725129612645a388af11062be43158cfa8b5f099c31f86a6893315c429385250e4a15645f68c17093216ba20fc55b0aae1cfc197828905a6343c4a5841f1a1622b445387db0ece0a844e98c1106320c5c028817101961e843e487290cf219bc0fc441f85a60a24687832f0fe62d1c45688af114e1f6c43787670542274c608805102e2155c20f47f38e4a0a241698d0f0ab214942b886a997da305c67a849984ce18fc3ee88830d51125e0288171083d0f7e24c87270cee1cac0208c6d07be025424b838b0fe622c4427837506ee1dc43d38cdc8fe70c3c5a38bc3103e149431f8c1689330254020873f1295125e39f84990e56) (ReplayFast.packedGroup 6 0x2aac52789530e4612bc2ae850f182e108427f8d6110711e9e16a87a710f7225c60947a78e6e194c391850f06260dbc1b682890fde1e9c3f684af09fe1574195832d06ea0ddc6b688418842269a3ffc7370ca61c8c5c5827d0786162436b47ed8a6a1cdc48f88c31716053c13e83c28f4f294c4ff805d17dd0a76609873706260cac196836f06da225c3f78727053a143c29a87c512a6194c3d347c5895e13ea3d3c7c9123d0a7639187010dfe194c4a9896d095e19fc6a28c16812f0dbc1b683df186a025c4c3893d12561cdc2a284d7053a28441ae84a70b360ebc0a782c30933011c03d429d8e6e1c8c24c8a4e812f0dbc1ef8c3505aa025c2aa829d127e246c39b8aab149e1e9c63989350c3e1c8450884a70b211e9e49f82d506460cb419583110c3e24d4372889710d618ce39287010dfe24c449c855d0c66305a30fc73706de246c16a837706da1bfc380893912621c8c2ae8b8b04fa0f0c2c486d70bde1b946268936853b0a2414e894f05aa1f1214ec36f06ea0ddc1b6832d06560c8c2aa82d50d3e15bc30f86a900221b9444e889f0ec220543cb8d0d0ee200bc3d387d5027e09c404e829d16fd187e39b85451a42165453b8722812f0b541b7836d07be30d404b8c730c3e24fc48d89350e6e194c37f87c906b628445c584a70b3616441d783b1058229d436985e104b2124434e47c98e6e1c8c5c5827d0786162459a461f8c3e30d23e2c54509ae1e360278d108d5324b446887431a75187e60982d50512225c52982a1009e34844a744fd84fa1b4a04bc2d51496025a24cc0f907cb0f0c362859a812f304c1b6836f0646025c3ba872710720c4c195832d05aa0a2444b8a5309320f945f68c170f0e351425b84b500c634c43a843e585aa19fc23a84fd0a1e187c0bd83e48c3f253c39b87230ca6344a24cc89714a629441b6836f0646025c3ba872706560cb416a83770512126430f8c190d521f244484775927e22fc48d87371a75187e6b8894e812f304c393886d10720c44189832b065a0dd41bb869f0512225c44a889f14a61e5c04b878d17da305c3ad887b1a8a1b6425b84b50ea205c43ba8c450d0e108430f845309f91e36393883906260dbc1bb867f08ea140427e84b7096a143c3c6804f09ae24fc37f89388f1b0cb416a82890ade0a8c0b88751010d025e393832d06de0dd41bb856f125e025c3b887a7027e1e343e247c98e6e1c8c380865312a51f1644f879715491e3602786a88e9f069c13881c2812f227440a8d54810f1e343d28087027e025a354c4d709331514298895c87cb33fc15143df80aa236a1e9c05d0e9e26bc150420d82b208340fc431595361c4a0e0c15d030101561ef8c3513ca01544a583e50382138c26e83d305120cbc4978499115a1f6c18a4499865e0a243f687d7062907060e082cd0d5107063e2832f05121f240e087c50fda1ffc3eb884109311fb65a38519199d12663e28889065e1c4c313828903de274c0b787290932248c64885ca8f9300ac016855d19bd1f1619782890ade29143e281c1915a229c3ed876713a6304418b83191ad61ca40b881c08f8b32143f643e59296015419782890ade1c943e284e309ba0f9416988bf181e30dc5f688ad115e20b43ed88830f9216bc5ef8cab0c7a343a1f2c289065e24bc60783e50fc222cc61b43e586ea0ddc19782891906274c1508c1102e2015c55f8c3714e20f92607c47708de230400881ef1a72105a5efc32f0fb620b439286a514ae2fb43e48d41095e2f7c5cc85af037e334c4d24bdf8892130a3e2cd7717bd1aa6169849912391a8e3a08bf689331d0419344119aee246a0e2c7f119ad015602a84e309ba252c39581c507a70b4c46041c585120cbc5928889093222b43ed87270ce2071418ac1ef1181071649a891b126e031e3a08c2680ab1cac66a8c0f00aa1c9c33b8289065e22b43ed885b06ea0ddc4c987c502f618ec35485ba80ab1c9c33b8671160a0f4c169837506ee2c9419786a30c7622b442d817b0b76168436c8c6f0fb60a2415288a70f5a1d9c4578883132601543c38809062a031c2278d4280ab216c0bd85bb0b4631bc3ed8289054a1ef44c9877b19861ed402a81a719ee099c35684110389303e19787130c761f161e98b2514ca1a8e16982cb064e1bec3a08c5687a70dd41bb832f0512126445688a70fb61d9c3d689d3054230443938b0502e219dc4c987c503f20c74071803b134a31f43a8851d181e0f4a24cc32f0e2618ac31e8b47195212641ba837705122ee407287dd0fae1d843b3831d0e4e19dc3518d3502e2057c0e14cd58e560dbc6bb892893cb0f7c61a8cd513c9343e02f8c16990b157c2ae8b471952147428f89a51909333e19782890ece0c646b58a450226333a683c63b0d493356683894d065e0a2416a86e5112e288452987cd168e1c4c654829f1ad62ee431e862b02e2335418c8d1f022633a266acbb905120cbc3b5841f0f8613c466a4d07865e0a242b7898305aa31cc6098ca1112e288452987cd168e1c4c5dc84530ee621c43228caf19af0c5c3078728995f225c5108b47065e1c4c2298a5305aa2ee41bb8375182e157466b85d493cb0f7c4a5872b195e2794393894d0cee304419786e5112e28845a38713177218f460b4c37968e32a455fc52b0a52305a52dc51d0a3e305a3d5c7ab1165279619787e11166)) (q (ReplayFast.packedGroup 6 0xcbc1ba837705121ba444b8ca119b2288452987cd168e1c4c15085190a5212f43fa8ce9083e184c18e4327812e021c197836f06ee0a2461a856f00ba07bc3f088b3168e0c9c3894097810e0f7c61a83af012d104616a8c72875f0dbc1d7892b1236137c18988bc875f0db43a183af1ac6137c46043af86262532195c6890bcd0c4e169832f06ea0ddc6098ca1112e22745108a53102a2d1c3898ad908a6004418987271a1a0cbc609889714422d1c38984531942305a189cd55134d025e043832f06de0f7c61a856f012e342c4958c7312461ba444b8a2114a62d1c38989d318222ee42ea8a5b0c4e05bc6578a7b0655025e1ef8c350e86021c197836f06da025c18987a7075e31cc1f2431387be021c1b783750d3e0c4c169832f05121f743eb87e10ec21d9c45988a1168e1c4c22986e912e200440bd8ae30c86071c0e58c810f9e1f443e189a501ca33f418e431385a621dc4a2409787be30d43a1808706da025c6b183af07ca1ba444b8a2114a62d1c287831287cb34ec46743af85960b541e0814f119d0c4e144832f19fe0a8204bc313012d0c9e16987df0f2e00442298aa501d604fc3d287d913490c4e3f088a119cd025e61a83df05a6021c197836d051215bc4e98c11054205bc0b8804f00a20c4c04b832718ea0b4c1d7889519390ebe16982890efe25344a386e50b4e32bc3a88a7b17d90c9e331854707c90c4e169893d00221b9c44b889d195e288440a8727168e298c6aa8a5a812f1d0c19782891afe135c28785470a862d1c3318027115a229c13e8a490ece0f0c119858903da1b4c18e866b0dca1c9c27b895a810f0f7c61a8087012e253a0b2c4dd19c9025e1b78289012e05943a9891d06da138c191870114221bfc18983270fae1f7c3cb83af118e230c46584af1a590ebe169805d05e200446a782c2864f12e40f78819118e230c2cf817b139a12bc3be43138e7a17ec37b83ad14e9059604b816506de0c4c191873d14be10441d78925064e1bd416985fb124605ec5ba87dd135a27b41ee84d4875f1cf450884a70b360ebc37c409786de025c3a9891d06da1cf43ba86330e451dd639e8a4f029a0bc41e047538e7a0dbc1448a5f0ea6249419386f505a601742fd892302f60fb43b8c2a313f627b23a9c73d19c9025e04b816589ba24ba04bc73d082234842a28723149e1bd407c86bf0b35021e1ef8c35010e025c4a7816512991aa63bf861f90ae273214ec3f916a5059619182d518e625140b2836f123a0b5414483231826225c5298cd9053e22540b7865318ea0c8c37f8a11087e0a24150805715d633bc3bf85ab0b4e25d20b2c32305aa31cc4a2836f06460b541448c13112e294c14f816f113a0ddc3298c750e021bfc14e85cf02ca137c1fc8a111179059649b8931127219ec0b284bf8aba1c9a189c5450a92284448d429d8ca631d440a87010b9e0f7414e8c3f124a247c0b28011080e105214ec35d06b61bfc38082890646294c150805115b2284456b843f126224e46258cee812f253c4a6809706de328466c82d50512304c44b836d053a143c2c38535194a0c4c48f84af182a1bfc3fa8c63124d0c4e39b861e853b1a7c1ba836f194212fc66c82d50512304c44b89ff0e6e0db439187010dfe194c4a9896d0f4e12bc02e83d30fea131414e85ad0aba1d4a04bc73706de025c48d84df0a8a22f437f87230c4e194c18940978e6e0db404b86338b0e187e1e1827d1715025e04b8c13112e294439b836f06da1c8c37f862706261dd43d384df190e300a189c2d5062631cc4a2431385aa304c44b8a5315b221ac5288ca105120c44189894502f616fc31982a307ba21ba189c2d51826225c5298ad90512294465083770e4e25140bd85bf05460f740278c1909b624e204bc73706da194c39185450c3e1f22043c36f06ea0ddc1b683df051230d404b8087130e24ac39b86a914221524253865906251aa639b8d3b119e017416987010dfe256c4bf84af0d5225c40bd8cb08d531c044ad84af0e6e1bfc4bf86530ffe1c8c2f78b8b12f209f45a785a5077e0f0c2ae87f505960bbc09587710f26233c3c88d5c810f0dbc1b68289061e0b54043832307a61aa449688d10e861fb60a782ef078a08a41b580ff11251aa614482d506460f4c639836f0d521cdc49188c706b628440a78b8b0f67129c2cd46a98e421aa23a7c14f05de02fa354c65305120b54191836f0e021bfc354891f124e12bc3a746a98e6e194c50884a7062716442cd855507622cd2043c2d506de0db4144808718e60f4c354873706261e9e4918d3b118d0c4e39b828905aa0f4c1b7836d0ca61c8c3f684af06251d3e43d8a530fea0a7c2d2816f065731d449243138e6e194c391850f0dca225c529829f02de2d742e7408785aa0dbc1ba837706da1a7c144856f065a0cac25f831312e61aa402e8c13112e227c4ff8a530f2e0a8c0b880870a1e1d3a3a9cc1717da113c65c84c6810f01746528b271972021a3a7c36d06de1aa402e8289054605c40b7892d0e860f9463a897b0e9e1c9c2aa859502562a923a7c2890d06305c5f68cb9197a2fba1f2c74307ca198a189c69f06ea0dbc19584bf06250f960a683e4897f0b54144817b0dca225c44e889514a2294c3b082a300ae12fc3a987f50f661f442d1859d0e9d0c4e39b831306560cb41b7829d0aaa1e9c4918d130e02) (q (ReplayFast.packedGroup 6 0x1bea704c5fb0df5381e2f886fa957b167455e4e0582d20662701c07709b52ede4ff8a51176d20665288a5310310e5e1c98397047209ba700c00902ce2e1a55dc3ed0a422aea0abc5a302ae16ea6dcc59f1b7137fe3428729048637a23d3c3310f4d37f617d89a09bf72fdc52a807a9bf3002c03d4bb7976e130a426c01105b204e4135849f0af6212c42687bd1026220c0e58c790b6e2bda6fbc08f1b2d37d62708cf09be7085c10e83969be3114c226857c9bdf08541374ded8ab637ae1b9872a9bd316742ec4de78c62167c57185bb1bcb0c8c0b782ae9bc7059c0cc4de185b61b926efc6790d55377607583929bb7137c5a14dd98a3e375e28e89a49bab002406c4dd38c4e21f26e8c2cb178d373e19e8cb38a561c52134c5291965098e131826883bb17242e781dd0c1137362f886f69b970db44f14dc9867618fc5e34dc78c7e1c4c10a86a69b8b0bb45cb4dc3831a0ad2533c37114cd2a2e00882d9151537065608a7194e232026dfc519168136a66d488969b7b0ca4389446f88de11ec352498b8be6262a6ddc26b072d36e63148b0c9b6f0acc0238b869b6b0a443fa4db3842e0e426d8c2c903ae0b0a4d8c6e3136216f26d7c6310b7527d64fa86e69b5b19043884dab8a3a1c4255dc63b157536a65108da78a321c426d2cb890a4221fc5108b4890df127c1f686a510de16e255ec5211579368e03b84d69b4316f436d82a2944f0dec17280211b3e03d407c8321077a1c1c1248a27055d367e17282b09b3b09fc3674ab782f62adc41b4d9b8c020bd437b4d998c5218626cbc2c519620b0a6cac1011552364e005807c9b170acc15780ff1b1536461578d8f869e0d440134d8d85660abc2e585cd01fe11946c5c231004d28e611c8a3893fb17e44fe4d898e221c5431e83330ed5361e2338103004d314625a8c5081e71434384811901e603626c2c4af13192bd639184db0b8e0ad20d7c5f7035e179a523c64115e915ce2b98a469b071ca4522810d0476264a6bec01f10e619123ffc5b30ffd35d637289b115bd148e09b85230aed35c6092808e9adb03fc03d4d638cda23f2134c269134d358623283fc9abb0ff426d4d5588ae10e26a7c2290509351616e8139148d350e07b80d89a83081c1194d3b844607fa69cc3ed16b50e8e1ac83a301f20ac269ac0f9078534c607e81529a5f0ac415a8301033105ce0bc8173133934b6176837b172d34960ba828b0545344e17682c69a231ba4549ca93098d281602e8a049a1f180437e41658e820592686c60113a90f461e889d29a17004463c846d082933fe3218cfd86761c4a359c6b30b2d33de2fb8a6894970a045c84a0587da28145254cef8a3e1c52676c55f0e5533a61a08059054d339e12583c499bf14645ad4cd987820ef4364874499af0e0c0474a4b82f6292c36d89cc99ab0f8c2d085bc951f020c5474ccf894a1b32661c373134d32f62ab85768bab17e42ea410f83622e5c65e81e0821b0434087872a997b09341424cb184ae06e2657c26b06722e62655c3910e2628844004ca585de053c1de4ca18242023a64ec19f0591326e0dc82c89923090c648416182c2055c14f4c91846e0e42236c46d0941321e1f0899c94070fb45018aca990b146438a4c81895e14642624a5f8e7a297a19ac49f0d55084e19a829f04260e4263ec521168d31ce2908ac098d31ebc0c04c6386720e4262bc17719d9291e3738a47072531362fc86fa986f1cac5228cbe983319bc4dd4c158cfe0fc2609c64118de303e2278710980700ec0644bef867e326a3fbcb4511690d161a287590fed2a7e39c8a9e97bf14a43884bbd98d2346a5b3c3cd084d0d0e3ac87f706852d761bb8bbc87a70b5c1e94b35895e1312575c4af17ad2afe33b8a2895570b540bd8a778b3e1d72537c17b0eb929b63a08a5494c70bdc37d4a578b42168c3a64a4b82f60fb44e682a30db235d2501c6d9098d27ee2cb86ed0b2527b620585ec93cb0fbc1f3899c93b305f458146518ca2193c01349cb8606268603b82b08cd3008c010866886c30d7c1b08026906320c426348938d4a27cc372423d847a057c0fb48918326172a444c339059a05ec41c487b963621be528887e90c30cf409983969073216c3ed88198b761ffe36d829e823f047c0a8477d8efa16e23f6c1930ca2193c15782b30fc303fc01347d98e52067c5b347c9867e1e9e32187128eeb168c14587f4881f18ec2ce86710e521c9c08b8775081e175c5bb8a6f10c621942278a51144222044e587130d4a03c410c876b14ae0fc23c8c2eb0581103e3388727081e19c42ce863b110221fc42d8a21139616e438887130e5208641f580f10eea126e4d28632881f19c42ce863b0d4a1a9c24d840f0b7226b445787290e221c4c3ba863301e208544d247758ce218ec121823914da21843534753865e14641508a03098918ce23b8117132517560d882f503cd107e028828d05410ebe39f8d0486ab135c26c8103146d0c9e5ed8354862716944d040978b8617142344087810e30d404b894d06260ebc46084df125d025e1ef8c35061e021c386809706ca1d0c1b68327083e1fb4467441f864e30d40438097002e0b54187870d06ca276419782d505120a84027874f11810c9e193894c87cb157453d43278626021a04bc09706de0db41ef8c35064e107c495874307c9107e04383af85aa) (ReplayFast.packedGroup 6 0x19c44a34f4791d2245c02a89009e8b1d0c3694f3d8252048c2864f0b9e6601e40c480269e0b03d406c40a180661c2401a83891e160db478285c507f23ccc7398f3d0ac61c140508f438bfe3cfa050c0a10bfa3ce279ec705006600d4739838900123cf40508f418bfe059479fcc35121102863048e8f1d8e0bb41628015014202a426b4f3d806a00cc1c4836d0bfa3ce425287430b2e03cc1d3848b0da53cee61a89189d8f182474782ed02da3b1c0f04f39986a24446bd89129ce700d401980090e0a06d40b68e730406008406c850d1e5b121c2458b0a9e0b00cc384800d00120db41fe802308ae03647824adf92e62b7c4c24a8385122a0a56fcadf13013c2e0068f0b1e590eae2c883ab0b252a4e54986e29e6f16942ec4f359272169449b4f33938a3cc617282ae9e5f00341fd8e8f02da00941014f2d8e1200341fd803300123cae01180d91e530db4782ca170a190e96782893487430e941d086d29e4b225c5248a511e4a3c9e4c08d7b12f53c963948f1b114a3c8e4938c6311f93c864bf8d7b12f13c7e78d87289e3b2dec3948f1b1362340e681897e9e3725b433d896a9e332f8c3754f178dc625e278ac2810e921b4a6b9cd7312953c4e18082ae9e23252c4a78f0f928e103c4a24f0d916a25225bdcb7b12da16944b54f0b885a0fea784c40f12c13c1e4c08db912e53c16290895e9e07167c4d84f01930a2c144c04eff928a252c56f89489dfb2664388891b1df714844904ef988ba0fea77bc7110d4a3bd62258d1a9de739642c9477d8c52167c3be4ef192f614644aa4eef804600941b54eed817e2f4c00b4eeb82f60b340e349f593ea37a2774c1a30cfb19f42ec47b38e861eca773c45d08c6166a3c7c5a50f1d3b9631d8b0c9dc709cc770c38107893b7e13f85f703d11e363c684da9dbb130c76dc4af12813a9601389c51d4939060c28e409db317f47384ed785221dfa76ac5f30bcd30160618c0496df0fb45b74b558c5632ba43dcb550c5221ea769c2bf0bd91eae1978e0f0f560c62768c32f17653b3e26d80a509a93b3604582c69d970bcc00b80b69d9300441e5457b8256227c427857a96130bb475149b583620bb42fb8e2f1b89242e0da8b090bda12444da8b95024e00dc761890b031a182a4dac491025226d2763c27904053b161c18381006d1a5634a8693006d3b0e3478691006d08ae36a86cd04560a02760c7af0edd3afe19189f09d7b0b9c5cb4b9984d62e6275dc2e71d453ae6215849308ba0f6a236c41508da1062142c1e903ce089c1424eb7804e0fe426a4eb5970e01f40108198949b0b7c00886eb149a02624edc2df0022276a759c22705053ac6240840a9d5f137c73084d69d5b06341594eab94461efa6c5c1951b16173a2c7c017017602d42c784e49d53092c1414c158d023052753c2ef14d53a9603982b09d4706c41624ea18a3213fa364c6c90d7a08ca69bc075004d318e19c8803115a318c1c989991582085c6c180eb1a6d3a7e1738d8a9d3b232c16e8926823f166c08f85909d3706a40074af795ee29f46de431f863e0c6c147829106660cc44ce4a33906e16745194dd991b6021c4794a5b912e28846b58dd914b63a6633b84be94b70ddc6548a5b07e236226eccd6b112e2884654872b148a157c1f889931bb2362274bc36d14353a5650d89429d2716944c649ed806a242c4f64e9186de2422747c1b503521822746c681134d1b1e36385949d1719ec4a34e8986960d240134e878bce308c2f54e8585b6236a741c8db05b62472740c729148a21e26d9c21d1b6539fe345868d006d39f610e83429cf714f429c80269cf303ec4d04e6d85d201dc7364daf8b3e36ba73bc22d033939d600a81e09ce712342488b0a9ce3064c44885cd08ca362a737c5950b32117c2554e6d93420acc1938e6b845a39a608183689ccf08c411782b69ccb01cc17d82b09cc714845b946b38d621aca717c2c50bd638bc2f34e618a86151c0134e5f8012275c17580471085343e183873f1a1d10e624383d908713976005808e9cb714442578d389c6304847184e5981f2054272bc62b11f939562f785e69c7704a471d4e538f861daa601c4ff09f2044c6014e518b3e2632727c27d078d393636786cd04fa129c5c58a110e45392e61a88ec9c93103c47f4e4784b60b02722c12702520b0a721c1ad155939060d581e69c7f06dc2f34e3d8cf623f271dc563006d38e60db82f10581228e2cf88a29c6f243c0bd88d49c6b00842a94e33922a18ec4874e31809603626b1c59d0b712ec647f8d6311f52cee5d889330a3225423c7c78f167538be09289bc97fb096401b49d98db22ff2043c293010d01560dd80548ea712bc3a9404185260102452c60d11491a6631a89d88d2f1a5c01a8698810f06ec043475385121d4a1efc29307bd29be16a8a6e9b33167c6cc429d8caa0a720d7c691035d058e1088162996b094465a4d3b82d234ea650c04b194138b647481b112f138ae0cb85ce9c530c8c02782b09c4f00240c68b8695bb1e543de809b151e071a098c13115b938966708c169c47155c28985749c430a7c153828d00c5377e51c8dde9c3f004416c81ca80f7002403d4db7970e36dc0048d969c3b17ec4f04e1b8a422d0270cc5551481385e03b8e1585fe0aca709c2e7055d384603b84ea9c1f0cbc3894e0d85f20aba705c4e10616))))) (q (q (q (ReplayFast.packedGroup 6 0x94e1b683890e9200cc12986030c161a6c0d885ec84a7278c3698227045209ec15a8aaa816f02842318d811e3e14f4266853b1cf6134c298850f06da0f7401a803104b6095c129824d09523e64005800d0bda0e8405b8df71ed73d2c1b3894e9bef1cfc27e40b782aa02dc302874b1ed502de30086d3002e1bbc05b8df687430db430183a11e3a13f40b78f9a9f3302847c0c46307f92a7654e888c9a8b1b8c44b8a210e2a25a44968d4511a13c7e0508463080538ee13e8f5699931b8c4a6436796f61c44456885b0b723c7a069cd8f0569028638287090e02034c1b385c51c760fe466480a09da713747a14cc9864e3d021d5c91712fe261c4c18ed1120102861b380d31c7602847cc836d142e17141fc832706da0eac7908cb70dc6225c524872914422ec47c889750ce225f21d5c5c507f20c9c1c083f71f020db42f98037001e3e741d584d119920304286804d0916121c7694f9d986a244c5e889149f330db450b8f98864f0b9419382ae9f370e7c1194f9986ce17bc0698f810b8a0db47c68f939e421b8c44b8a4914421ca471e89491af625ec7c8cd7b12220a2419781c51c1d3dce7c2894a9edb1c542908939176624ea3d5c2890f553d7e49e897f1eda261a4d5c62b135538ee06983811f020d9c2e280a11ee617c42ff81b91f2a3d7c7c88e3b1e853e4617889d7055e36dc159839f014a301a7afc5f10bfe06e417885c50a1a3c141598f430e8233942718f5e9ee7386406983811f020d9c2e2836d1f1a3e4c7b98f950a1a03047c8894e9ee73e4c2fe8f390e863dcc4ee4f938bde17cc7ca850d018233267c48f930e521b8c44b87cd19922a0c7cbc9130cde24527cac45707ae0fea7c8cf910dc63e4e48b897f13062404144862b0f553e4644b87290f9a2ec45418f8f922219c448a4f8d9e660b9422b82b31e0a14327c5c07100de0d9411980269f1324641ef89029f0f24241ef88f29f0b18ac4a44f6d92ce25e46d2898281a738640694f6180da0132069cf81071200d45bc80a1049a094c12b825b06ce17141b684ed0a1a1c047828f6d09ae12e41fb83f91ec2003c02580d3058a009c165820904660d941748f6309d617b42b78f211e4e0c8c3758bc7112e228451087651642114c68d80eb07262a527c1c9130c5624527c0c03316f23cf27b6c3670b8a02841b68389006a096c12b8b790a1a03047828f6d0016012c1628f630bda3e0424b89d71e861bcc377845d0b213e0616585c51efe0ad47a883fa9eff3c84372889714921f343948a951c7a3df463189189efb0a2419283189edb0e2401a8b790a1a3c1412b825b0b8a003c07980d907aa0fd407b85ed056a3db42fd8f43095627ea7b6c36d1e423d244a7836d0bfa3db205bc0b7057602fa7bdcf3b1ef60f7c4838913122224546d2890c9ef723fc47d88f711fa36944784f6d8dc62f8c52487291c7a318c54ac9271af624921b3c70906cd0e863a486d30c050d9e380836701420e847b68a949ef317e46b94a959c322a527a6ce3711d92a567a68a9502ca0eac26f860b188e14347ae8b090c050eae7a68f6916f211fc1d54a9586da2a547a44f7790b616e44a24f75808e365a54ac3811e9a0db454a8c470a1a3da47b080370bc61784249845d09592a56623850d0c1606c4584804b001e0f5454a4f699ed2143271ece3d11f53db61b68a1706ce0e847b6816507021d0c7a6836d1eea181c13f87290cd63dcc3694f758e863dcc2cb83a7006e1a3c7a24f73894a00da7b8c2e510853db61d0836701420db450b8f6c9edf1cfc6724f6d9e9a3db430085f50e7e311c6588ce51ec214327b6cf4d06da0f747b68f211ede135c27586e31e3a311c177889702de14343e680c10e520acc4a3867b1226260454188fc9edf3c14623850c9edb3d341ee85f7188e143478284d709d60bbc4218c351226243c48b88ed1c6e3c0a7b5c2f50df13da678284d69ecf249c33d892487433d341c48e1907413d360198f4c87430d9c01a803104b6095c5bc850d1e0a135c1d08f610c063d962f68f6387aa102a7b0c4e10de63d7e1628f5d8096023a506c89d115e1b8c6de892a87430d9c0188f0509ae093412b825b006a12e41b683dd09da28341d0856f09ba3d143a1845d0b1a0ff400583d501b217b406f80f70c0e28545bd8f210dc6225c5288a21128a3c742dc821b1e4e2294320891311fa346c5a343a186da12a436983a10dda0e7c1588aab0bee3d6e3948f59928e3c9633d8948955730d4489890f1232245c46a88ed0c622aaa506c36700623c1426b824d04ae096c01a80a106da0f747ac84dd09be28347ad800b07aa023c7924f5b806a003c205804b1e4b17b41628f2105963c943714f53930219ec4bd4a0d80623c1426b84df09ba3d4c00583d5011e17b450686069ea700c4782800f1aba034c0128f511ea53d6625486d30dda1d22794c913121e245c6ba891489531174254419b833608ca1b3c70906ce048c442436786ce3ca27abc7390da53c160248f048ad315a4389488587fe100c00588849eab11742014f5381b238c40248a0d03320ad27a8c023004a0da2050c70901413d3e491833911f13cae0c48232814302847a6803704a6298479585c502d93d3609481230a1a1c145bc4f2b8e0a02845bc8031001a002479583fc9e9715a44b989810c5226126f0c8db1bc224727a4c7291296) (ReplayFast.packedGroup 6 0x8c7ca8609016638c428685550ac63d8c01b81b7154217b2059c025040602cc50c803705063bbc2b18ca5058613a41dd85929f7b3cbc4a540b3840600dc2b185910b2e0b0c05984e8840706dc16440818e0a075c2e280a1010217bc2fe820300662de41fc85ef0bfa2c2c2e280a107ba0b24161819f05963ef41938bd51e7e163c24a894d0dd2227440a8867129222d44718c7911913ef62f7803316f22c2c05082c905860b2c0cf8fa50dd63c5644e8867129222d44a3420380662de41fd845d1616080c2c78a191e7d336648c890d0a42241a2c7c74319b1080e01880250406008c019869d16163d4478a856519b2143406080d70232003c658859302da01fc274819f0b1e0b2c7bf8fa31f2e22d4433889d0dc6245c1b7892a9f2f24441b7892481031c140198b79161602846d880809617049c7ef40818e0a02840eb808107f2171458583270c1200cc018869b16f23d8c7de80d70a1a15542b28727186a3e5a585c1d701421c14040860900660fe4018869b0b8a0a1c019840b00622c2c7de820701ae02347c5804c9fbf04842864f2f929219bc7ec4cd98aca33642864081806217147ef83fb1e5e008c0078bd501ae02340268a1901013f7e0198b7900621714797800f01ae14342aa891d12922c9458289149fbb3ccc79f4fdb8cd63f6648e8fd7960e242266cc1190b2d077e66c81df07853f5603a8eae9f1f1c9c7a48c9306de3e3a649cc9312513a3e26b859b1cb202ac035809f058e3a3c007436b84520daa7e9cbb91a353f4618b811101953f3e35582170d4907e618e8319047e07e26ddc8db129636ec48e4fcd921211e45a34fcb867224123bcc0f70ef13f260ea83bc9a6b03fc69a447988f2250a0bfcec102fd075e38081d69f87011c0074fc18a4225827c0c9351f8624fa0ebc70503ad328e7d78ca29e53035c00742058c76383a0ebc20501423f047c081d69ba3063c15741d78c063d2c1ee8b9703ae0b2c2aa8f291ba23c0274dcdb1155a011c74d4fc7881e24a26e8cb251b8a2e5c75e83991ba224aa7e2ce0f11ed3f0e49d840f126d3c264af8f0912c93f06102860a9f7f122c5bc4fbd9616003a102c70504093eee197831c80df01bc0074fb79e0a0ad27dacb25124906ce160800f036600da102c7011f6a3edc05083fd004a08127dcc69104ee3d12102c5630aca3d9430385551b6200dc13a81ad05820bcc44d8009040a2a8412e4f65806e1a440db8f649f6f3ed405083dd1f6e17dc2aa894d0dc6225c52887271e363d4c45289489f6f181c1ff8fb709a213ac55582e907420b040b388429f6f140c26b8aab1b4601c444d8b95001d3ed67c080a103ad3ece4bf88e9130e24ac480859f0c622ada7d8c50d0b2604647b44faf921e0dbc4914fad91c6244404388fa83af311c1fe850d0046117471882c90586075c3038b950bc617840db800f0926035c01b4fab8a1a38c46d84fa992320dbc4964fa78cf62c1a7d2c91712560dbc7904fa392260dbc4934fa182f6240a553c531154d3e7e00481989947243c4b8892311f23df465186e29f3b26b444e8a0d0dc6245a7cdc7291f333e64338866f12e93e664bb867b12f9028638480a09ed70bf41584f398ac6124a793c5fb07f93c7e493862b12513c764728c791195323664689449d1b18dc7464e6d9af6251a70cc125006d3696315866d195d028638280a09a8313345544c5598aa24ca254c537004d08964a18949128e36944a540b78f7e2472050c0b70142089400583f7095235042f8836d1eb52ec65d889389a831c042e2850f06da35046a28f21153624244a78df7968e23fc5a488fc9a8b17cc7c34d418a1e040c6588cb7929e2c844568a49199132c615a82af05d201f2254c22501421c0405b83f70b8a118c2fe85ef0bf612a25c4c07d05f60aba254c36d095214dc013800b0a1e2e24006836d1e422a6c484894f0e2a0c8c1cc827d070235025c4c36d1e422e2403e82e9055e2a6c590894e976335ec49b4b8985660ad416586e5112e28845908f268953154c79c81038202040c15a4225816e0284231850f176214c4266853b196208942e284a914fb17fc2f88c35122624644868911122a29f45a444a9864e066a112c53b0a62134c2e2850f06da0894304850509522e22282c2e7056508962f9853109a617141b68f9d1cf60acc28282b505720aec026822502da003a658c0a1176202dc2e285fd0bde17ec1b685311e72118c193853109a6118c1b68f211e7214ec298850f06da39b415a83231a892e264bf898712ce25e44c183ab14fb29f45c44bb1955202824f1c90707be23c2254ccb70dc6225c3948a2117622d1c7c743a185d20aca05bc705016d0e66197832911dd0d9e026800e84f7243c3df892284a7271415b40b79c3202da0cdc74b14b902de12980b70142118c6c08f1f099a14ec73d84d30a62143c1b683dd07fa003413d83671ed6081c2fc8ce51ee20ea41cf819a86cf0e243a580330df21a6c15c82f50bda181213dc2070c0217d4658827b04fa1cfc37c8a550732066a13dc36d071204944eb8257986a244c48789190c620d9a129c0a108c6360478f83dd0a7614c405b8e7b09a6143c1b68c4707fa00341038253095212b401986cb0712095c2fb8f211e3a251c371816f112e08cc51083231af61c544c042579ee22aaa129c25306da278c2498383006d)) (q (ReplayFast.packedGroup 6 0x3ce6371889714423c863898f15928a18c44a44f0f8aaa27aa77bcf03111a18c47774ef3960a252a777cfa111d53b8e3a189dc9ce739cc49d4ed390d6186a763c33917653aae38480809aff0d1c6fe40b1856a02c41574afd8a4224e2553c521158529f657e88a488ff37fc4d342539ebe253c371894b112e28845d9894881031c0405180810142094c23f8a7d0bea17e41fe8023004a118c5538eef1afe1bb427086f31a9a0efc1e082830062054a6bfc4d71a9a0bc416182c1036a3f0a6a6c70510f730d42568509121e235447689050cde21ea553cc4707fa118c01285f91a9a13443798aa69a9b135c0388da3155228d253ec47f0102094c05180a114fa180479f8f27004a18046a6873f05fa1be42688aa7954e0aca6a6c0251ea2353426886f30561353652e86ef055e2a9e6f1879094fb028c78848059e1e252a23fc08104a6028c0508aa709ba11fc62383fd004611747d885630aca00dc0b285068d2f0f7c47c45079d56125e0db82c088ff020412984dd1afe028c553847f1e4e1cf4011845d0b361be40558165023d11fe040825309ba028c5538c4707fa181422e8fb10aaa11fc3a083070df111fe3958faf1f523e5c143c40f1295094e1ff80a38e0202042fd85c5092e0fe40518d4109a6094c29885fb0a1e1c1453e4253850e0bf412942878a62066a051c497010220147a080a2836714342c8847f16f1028e402849701023b4c04085fb0bfe125c40285c507f21c141b280a109ae028c2fd85f10d2e3d0c20681b2814701d403582f70146009c0078d4d02d60a1a0d9c4d707f217ec69e85071642143479c85651cb2166c37782c3008e06ca283cb790a0e00cc23f8ef2900b125c04085c501422012590c4ab0066120c7b44805946a0bac159807700e22014554cb0b011d2016382880516f1125e04085c50142125c5548f950046009422e870516423bbc76385ff0bf60bc41608ea9077e1d047a14ec78bf617fc2f88ee30de63b1a771c5fb0be217fc7a18eab1d8f0b0c718850d0aaa1cac2568b4f1f2d3aae37782f7023d2c8655485ff0be217ec2e28eab05fa2c846db4eab9ea22bea74dc4e314d92c865ea8b211f193a3e4b588e3124a20dc47d4287850e08ca0ebc1d7126d3a2e23c894e9ce72614290896483af3f044bd40818102075c29d8aa8964315546b941d7929a075c5908081155214c426985f308c6171473989c71e7d39ce2f7850f129e1b8c44b8a210e0a324a590c08108c6075c2e28e730bfa2aa4269894d0a1e14c47ee86e3112e28844a78d1316420ad2739c94d0102143c0eb85c501422aa43048e7b0a6239ca54dca9b0e2939ce3a286e31ce6225c13c8a21129e2c8417683be9ce71b8c44b8a21129e2c847098d129caf3aac3714d138e2a0e644768ac1120932961cc8fcb11d9324e38a8711170618ac48a87bf125102063808080972b19ac644490b964a324c39348f59f4e24aa040c1d7010217bc2fe87050b8a23d41fc890b1fba2dc64a48e8b1fb1242e27685c50bde17f41fc8b71121617bc2fe84ed0b8a0fe45b8856f0dc6227443389491f263eb433d89f9116a1c9c12184771729028e16080a305912dc62b784b91e663e944f686e3112e22744508a2110ce1d944a48b71193b27e445a867b1af6090c2038727172b045c65f4b719222238c4928f9711920b6c4bd8aa1865236f43df83931b6618dc0998d1a93db137c6d148f583ae02042f7870501423e541fd802313d615544a689470a1a1b8c718889d10ce23d44a449eb9eb21c9a485c91711d23c8404389008bc7178c7d148f58cf6169464e85d8910f15543fbc72712921cac2f1c67b1f2d178637189eb18f1142e4888e0f11f50eae31586a6840739642ca40818e0a075c2e280a1010217cc10183f90a160bb419387f71d36135c1d5874509d6029c04480a91dc63b1c00743ab89da2ab40cf83ab0dc6225c44e8a2110ce253c47985e11c1e0cbc2f1863f0c7225f23fbc1d70142171438280810be6080c1fc850b064e344c0cf83ab1e2a1b8a2f1c4b90ade137c2f143ab92fe25e43fb83aa8bc71b8c44b889d1442294c433894f11e61c5438984530bc23f4c16b88cd0c56232a2f0c913116a2442285cf991fb1080e7ca83fb00463e6439380b38aaa3eaa040c0810e0a075c2e280a101660fe410183271f0d142648a83df11fd12b648983df11f90eee2aa850c8407075c05085c50e0a020405983f90c120eec25682030a1239cc0078fc3011223d2284cb790ad600dc28681b713da012e025800e84072e541018287006e081c00782c91f16178c2f0804d0a16142424943bb8e8e075c05085c50e0a020405983f909721824276856f0776221c2b18e73001e3f0c02580890a1a3efc243847f0bda165c15e81510566037c7c48f471e32225c44e8a211106242c489891511da2fbc337862b1ded242e5f1839907be2f1c72b88fe910f1d1c059860916f23d8c01b84ab036e3a3c2f684df0cd63d74512850c8777075c05085c50e0a020405983f90c120f745ca8203050e00dc1038563001e0b0c1648f8b0596178c2f084d7009a137c2858493092a0eec375897f11d2261c4c1892b119e18ac63c8b71102e221a1ddc89d1106205478e83bb0cde1ca4352862b1f510eee4738c79119902ce3048fbd01663e1c1728a191f1a0acc2b5848d12163f0a059c3fb08ba) (ReplayFast.packedGroup 6 0x3ea47cb8fa319262d1479b415186ca054416482c10dde1bcc17b808f0066046c737415182a206e2103c7010e12171405584630a1e1c14103894d129e3e644848b07123a1b8c7998897144237da103c70504ae1c2405185c5015602842fe850f10f6003423188870a6e009c65b827d0e860f0c1198589040e095427e488788c63cfc0818552910b22b452486e31e2e245c47a897e8ef31de44a7487b929e3e943bcc9091cae2472281c49f1265095e055850304ae14ec78842578ef202ac298853b09a61334231850f07ba17ec3008f27001a1c143848f6f04ae0bac421425784ae178c7ec4779815614ec28785030e0a253c4a686e3112e28842c9cf150e21140e1fb8eaa863717c420141df8bf6100a0a8c2511f2503ce77989488163140c055c0a11d56002c00683d701621c1438080ab0a1a1c240a881df01e60c6c4428b0b110e28d479f431b87ae002c2e2825306362c2c51a40f381e627ec22e84ab1eaa00d42f885ff03720b2416082f71551077e0a883d70e12002c07983f707e6077c44385928d8f03647828d43004234ba2c9c59316160b0c51a82f11a99164e28680d91e0a350c7b486ed0de61de450b41df89ba2c842c9415187ae0034384850d0bf618042fa8151155622120a8c5f50c020f5c0068709001603cc0a88aab0c0217ec28680d91e0a350c0108d2f1e7d054626e86c681571c240a88eab0e0a02c405081df006a00c4055856a84a717c42ff8f7a815702ac0ef85551eba3d542018f7904a5141e5bd8f7684a718140118e390a0e1bcc24b40ab83be00c401a856b03be00d41f984ab07ee00c42aa800b09ba135c05586ef0e823de430284dd0a0e01d412940ab89ba02ac2cd41df8aaa28340ef8f7910f6003400583dd129e3d2c2018f3f004600940cc8cb106461c4c456885b12922c14446896e90f700342ff85f103721e447a141df941a15541eb800b07ee077c7bc874b1812226c51a887a83bf221c17881df05861bb45548da31e7d285e158887a941b158c2b2803691472bf44b148878bf23c423d5c7ab111a23f23d5c88d18de23922c7c2770785077e1788c0904a5054605880a11d5600341eb870502a21c240ef85f5110d077e2fa86010e7e339437982c305822c2c7d881b882a33aac38280a101621c242fa873d0aaa002c0ef858119ca1fda055c00b09ae1be407c8dfb015605420efc73d0bf615540ef8f550b361bcc271825391360b0a0efc73d09ba135c2cd86cb03be17d43fb41df9a6a37ea058ceab0142285c05883d70e02163c3828709001603cc1ee82530c163d2c3a2894d12961b8c44b8f2f14a228840ef887d15bd094e2c783d70e021c14384850d001603cc2e283f707ea1d144a58f2f0f563e1c2f981df0646094a3d5c9c506360ad415780cf05f601f22c7c3d70a1a1c24005858f0c16354c3058f05110a135c26f8aa91b61163e1eb87010e0a1c24286800b01e60fdc1fa858f0f5600cc25585970b261d1c5ea84e88f57171418d8d448b1f1c0428680f30c12354c6a186091f32163c3a38fa50b2a13a4371872905e622747d18f970582219c645458f8c120bb47e48aac81633aac50b80a101621c0438283dd0b1e1b264a686e3129e225c528894911462512307c2e70561163e1eb800d0e12143400585c50bde17f479f8aab0637350c7db40b1942e3aac00583d701e61b1c3808c710a1a030400687050e1202841ee84ed199200c408380cf1616081c6ec85d30bee163c18d840309d200947a881990162328c16182cb0c1e3ecc48b460f8dc6225c5248a511dee3e8c791898086371b1c2b7869f001a0f7425c83f309a2137c01386c906460d9442182cb0636261c4bf89710c62167c57f431b8dc6225c4508a5114421f343b287ab141a1ca4550859f0b722b8c307831b123128367d788a31f511eae7d189271d021ca411d83908d9315bc364816f05920b0c0cf82cb0f56245c4c3897f12e218c46d789ad14191eae3718897114228843b287ab19363c0c550c90f12e6248c55088c6993723944ed88ca8f573ebc7818fa28b1f1b1c28680c107ba163c64d849508ba3d544e284df1e02245c4c3897f12e223a44808631010e1eaa780c6e3112e227452888151e3a3bdc4708c79118d1b1e36385929bb3181c6a9cb0b1b613326286870901e6350c78280d9110a326c0108eaf155233242fb8199056a0c341614cc99b62181a638c0a11d56002c00683d7142e1c1438485c50bde17f4380850d01e62aac66446c984661b246384cc98182350c7828c9b056a3e945f18f7f1bb2242264dc743078631c63658596955700c45858c9a942f1c043848eab01421c1450b8aab07ba1554301860b1e023d2c6e28c7095571c142aa85c507ea35cc2f98fbd0aaa3ccc7d34a179aa61c243828f5f15560f7450b8faf1f523e8c2cf86311f3a16e2555c7051e1e17dc555894505ca332444b8a51144225246f3894e9e1f1c147874d538aca158c38487050aaa354c7b287f69aa73aac3828f5f0142158c2b2803707aa354c721860698e331c4371889714a22884389872b170622347d74fb1806a15aa6a9c563006e1a446a94fad84ee00da7d5c27f05da0ef27d3c509160a12b27d0c8f102f623627c9c24b046531c6638897e9f1b06b412e4f8b82f623a27c4c48309221b4a7afc5ef1e1d3d762aa85f11ae53d06471867b11c9))) (q (q (ReplayFast.packedGroup 6 0x31b463c8cb70882209425041b38a62137435184d714da135469e81b29d0319ec49c4e6f844e08b41e14e67832a173a72bc48b087538e60c985048cdb25144a58d99128e19b44a54e35845a03dc0134afd889e2bf2455c5a51155389648783291245384613d87110e2a38cc31d83291251383648a8dbd125132e62908936957b16742908715115a216c1f788a70ece20b41f689cd157a130c26586430dba12c418c831701c6056465c4e0585aa21da6fdc92f1286398c4a7418989b6210c15981891cf537de45189809bcf248c6de890e9bbb05342cb4dd987321c4a12bc02104ad36d64a78e8b1b6324743df8908985324843df890c8ceb19d43508c29132536b6116822903c1362e7338e7a9aa70b4445c4d4d81f203ec1584d459296103c4a74cdd807e018a664c4b300c1330e39c8723078e052c5274cb98ed632de62c8ed70e9932ce1b6872e99630a243bf4ca38cb60d6c3914c9d9d120df41e14c5b94a2294c62d87f49937002403e4c71852e2a4a051c7010145310619282d107212d16484828911e52b6e486828911ed028e051870513d50e5e07583968c67291c36c82688a170a5c26344778f4e389220ec3471c19028e4a680a3168a06ec276870516f610744b58f1b08ee25b220ec70501462dec5a281bb09da10744bd89811ea611de3718897113a21ac43388b513f235ec12184770c66101408b877b10121ed456d815f034910763828b45083a1b8a1a7c34f1ba1107644b8a210e1231044a48631083a142a620c897144229444a48daf15c605bc1918e12981f1f243b54bbd8e8628525d8c305029e0f1a5ccc113197d2e2648887bf124915e608685788fb30dc43ec4b678fb6318a163c1b9058d2d16051860683f707ec7954b218666305a122c52b19b908e612287290472090c0e14b0b8ab2156c4c989a50a4e0cf438a4aff83461a146f44afd88a616e256fc8a10eca225c510833d1bba1c52555ca2114a219046078d6295430d046594a958a4a36b250bc2231c091f666e78cc287df0fbc32085b88ddf11cc5b3441d912e22745288a2110ce36bc4528b7315c627e46ff8d7b0432113c078849a877729445108de686370d34391420782f636ba059c67b115a21943ec8f36815706346cb841d001d028e4a687010e0a028405180ab040e0c6c17c81930b1e173c15982af0cce361c07f845b0e121c147cd8d7306da02ca18dc0ab040e1c2405182ed12121b8c3808705112e227451088671f360db418d897b12ea23ec7688976840f1824055c5fd01461c0438280a101560b942c786e307763d4c1038bdb1cf6009c56b84db141a063403b8d971f8610762188aa8840f1c1438480a1014617f4055869f05ca163c37183bb110a227c427889d0ec2225c510838b142e238c4ba89370d0219fc20e89610e86081c54a8aa10e561bbc38a87130a5614a431c8c16954325842aa89dc952b1d0c17284a70d9612944e28ec5077d285e38286e31e4a0eea20ec52115e233845ae87150c4e00bc19885cf0faa10740b7827116fd1b2676282c28bc70b7c465458f804a362a1ddc2e50e522274433836d128e0c6e160819f0e0a3c32055c7010e121c14276858f0d9225ea051c7010e12028405580a30c12064c2e782db9d3e3d4470940b185b60b7445b40a3815602842fe80b10b9e195c3318257014502c60ca818d0e121c140518e7b04ae136c01382ab1b2e38c47e1843107761fda051c70506363d9c38087090e0a1b8c44285e3112e2284510876517622914058897b11c625d41948dbd1b9e0b6c31c80a307252216488867b12250c6e384870503ba2c1c46b8925124e246c2d286e3112e22744338ee918da27e439487f7080a18cc65c8db50ea10776384890881571c043848705015617f448481dd0c4e3e644428b0711de383c49641dd8bfa02842e781dd03a60c6c16040ab8e021c2438280ab0b1e3ea2506c07109b5245e4838b07123523d629585290ed5221e1948b988fdb064c3f685ce91030224007487b88de11dc440886513f11d6e20389f884af01e412b44158eb620a420a4779865e0a2418b441785aa0b7c45c4415882a105c22484a08de704cc4d346ef86522494199833106da0ddc3928c17188225843a1832306620ccc15783c1134e06540a6843f004d02862e080a08d93260447589031e760b542b786c90dc9163e276858f11da23f447d8c350ade1b8c364c89d10ce32722c7c6e309da225c44e8a491442294c3e68867121230d45a38e0f0ade114c2c786c9193a2392364c32f010e317416a87290e5629145dc8bbc8b1f238c4ba80871f2112a6191831486cb21ac30c431b86da3e6a12bce7b09b5094e2878a9a84670bec75242078a6612a20efc37d0b1d066e26a8e1109b5054643388b48207009471a40b19af62522055cbe30dca292454a87291c7a02ac6bd8c6312f502ae63189808147043474640818156118c05080810be217d42fc831b07fa1334269853b0a62003438480a31e7e0bf442140a38e12066c79f40818e02028405583dd0e0a1c2404086c90016118c28785c50bde17cc1fb8f87129a040c3bc89c51712271a050c2570156118c2018701040e17fc055846304ae077c38480a3001a002c2e280b101421c14119855302a21d041788ce50582161c67381b8846714dc081825282a3143c013855302a21e440cf8f5b1f32) (ReplayFast.packedGroup 6 0x1792243c48b090e1792247c5e7091e17aa4c7c73d0c02263a79dce7f0c9a1892797cf2711a12aee2d2861a8d1b1cf43008abb131e00522c0c73d1b3503660068c3c80ff141c370870900fe036434685630aca160447940f981f20f1a795c01503d526a678e89a90b913c9e46488cd081e231a351c6a312493c8e08683929e3b173411785c89e2f065415a4f0f86162f4a784c05d05493ba613b83811dd13a067408936973b0c1c39f8b9c998b09d40d681e892f725ec66289729e031b5c366824f05013bee38a87131bee18c41d24ef793ae298451a4b9b85ea2e6a3b1c76311fd3bce17a8bd29dd30f141df80fb02a515c62b887149daf1cfc4f34ecb98721b5a752c1931e253a361c3808d146939de01180210ccd39960108195138101a6034800e9c9317fc1808e709a6b363c6c882b1032a01cc0134ce78b9e02042e54135826a15da5f0c8fb11f2392448148899112238a283c6e10e12141a2c0c2fd0e8235dc76282c10b02339c01b46fd8c9a3d1235ec5fb07311a8e7e389228a0f253434689470a0e3b2c06c45078e020ebc3828507129d1a364848e7701b10a1e6de8efb0e2109ce3a182770c921a34367407f9cca3a3403f82731222169475242738aaa09cc4a3859d1a6a0a1c3a08a2d07bd0a1e2ce8a6512dd09ce2aa8fb50aaa16943828fa30e5501fe4a389090e023994746894f052615942b1855517c201fc14382730d462512139c74103ae0f7c18386fd0b02005401b8273078a29840f4407f85262f84497807f0d7a34d61d7894480ff1d040eb814f0612138c3008017017e02f4044803700fe09dc1c08d348d7b0cbc1448ed70c021af44604ed78b620cbc14482931182005435e8abb860e2aec6874ed19246185c4634ecb8aaa3aaa752c70512253a364a38e650aaa3a347528eab94ca252a752c90905263a8639f8d9b18693a367468e6494fb0c9453e4e8d921239de2aa8be09ccb03644a64e6380be13123b6c6810ed936266548d889c9b15bc0204e3b86ae3992513c4af1d410d461a88a2695771d0c55d422585ca089202ac29300a938d62d28ee881733b2c05c4de98e8639326cac65b1c75328e1448fba8ddf1ce4651444388861bba6c3c2e515193556246840a9a8b134c6ca43d787ae355269fc2311b0d331e01d81f890df18a443740d98e0203625ccccc70dad11061508cb10fad08960c98e13076607aa06cc0a1088203641128741143908964a78b99125e1c141124c2b8326384a5d7c18d1b192e66050844113c203622bec4630b9103664a78441014203644f382f10df61d041d7838b0dc224bc74589091296250c4798fcd115a22c402a87db109e2d746b58c9907e21f8c273809105c6320c24f8d5b0af9263e271898e96ef1cf41cc4a6389c6298a4c7c30b0df911064a38705088106ce0c689be81b3253c05081b301b221563a089e683af1d042718c2a81b3251c0eb80d887330bac37b41d783ae0bc41cc89088fe72af445d4399928e075c1758399131e2ddc491885511f20a247d787f296ef16740eb82eb07320bd453e898f85e2241c49a82eb05ea263a55ec2d314091af635e88da957709fc0f481eb02ce39dc0ce83c7045e2eba0ebc1b301421cf437b41b38366075c784896883af2af40d9897b126e25ac0eb897715761b645644abd83662af23f9c2cf00ba1fcc63141b3928606cc4a349df96560ac41598f511c6906ce4a789df036624224efc2f10142277a595c04901ea01f255bcb99063106ce0d9894481431c04050476391f218a447e41238ec6130a050c9470246028405186a316551bb62ff83de8d4717fc7c3425787820f1c1c0828281b3252c20786a2815719c44b740a196ee028c1758ab7014217fc12b858f1cf6009c50684d50dda138406c836901560aba06cc2eb0b1e39ec26a84e1141a095c0138d3f031a173c22d80d89a7f0bac6cb8d3f011d2ade0518123156d34fe01883831a7b06e43c84ab78e0a2adc4a74c078a62137426a4ab7956e25125bbc94f0e0a048c2768b7712963e647c2856f1212252439387291ad621ec69f4b77929625243158f991d162d9424f894296cf3f0c42146a38ce21a8a572c16f15c92cae0918abd9a8a251255bc2eb081e22944be41238e0a048a544c7d7106d29f646d891d11e60b341448b2a940f138c603498f91b223c448d8837059a0dbc5b346bd85a62caa354c17b0d5111c61f682b1055e013c0b78a06864f059c00741b3923a0ca41b78abd125d048e05186010bf62dec09186ed0e7e1af439e808103662444471896b12c225d44bd89250c620ca455b8dbd14fa23ec45983ed0eca24dc2388989119106ce09180a30e7e1102091c947129e252433d8fd9014617ec30081b3128a263c48440d998120c9c29c850d155203640918a34931f30d417e88a58776218c45a8d7b033e0db43c8485f9cc6263c4464507925e25141f689490c62141c4568e8b0e2106ce05181b30a6213742c884d50d7e02020d9c1b3014617ec42f891112d625d449b897b124a0fb41948a7c90bf06cc22046a39f5e1ca2220c91d12123c9458341b3928e028c0d985fb08820bc41608945033e253c4a4892f1e4a0fb46f48a891149110605185fb036615bc5bd86010d3e339427189451212236c4a78949125e3c9476288c107da18c423588a516ee141c42b885f080a21b44e888171372)) (q (ReplayFast.packedGroup 6 0x2512141c2210505349603c8026823f34cc08f4d098ca62a1a680c07709be3482678c1750002349414f80ed1a1130a639382470e5528ee1828a3a96cb127c2898b648ee305ec2a28d2109aa013c1ee8770980f247c68088dc8d6f1ccc35b8f6694130bf45044bff85d60ac2415cb2d10562c625f2c63b17492dbe2948ae78c6e1c421a2c2a3053e03b410e8344882b004420a4add8be617aa55bcc991ab615da519c28914652aa61808188944f1174231859693c30bf43c88a19036a39a2439c32319091c6e38d86e2869f0be41a74611944227fc2578c850e22130c10e80ed08a21dac3ac801f0f1621cc4ff84af098611443f783ed07c219144f08061007a00ec3fa8611144d27864ff84c308a22ffc7f2874c8007000c01d8a270f8a1d9e23984288d8f3c1c603432785d606260c4892f15522b9c5bb86c7129e17d44f0804d1d16062455b8293064e02444a2855b0ab224746da890916de0fb445688a706de0ca436e84b3105a1d9c5838319062e132c071824117c92ade49089691852243445688a7065220b43b38add09da20b41b78e550dba2c1c522831704822ada56ec93312a212bc72a4aa98d8e2ddc428c70917b91b1e0c4892f0bea27845bb8ae703121b1c41688ad1b6a01345bb8ae7031220b445689451bf61e5638389488d8f17d44f0804d1d162514348870901ad1a4648e8b2512110c9e0c48cf116ee139a0c4ceb516ee250c2fa89e116ee3a2c6788df503122f7448e88db181a177c16c80110272212c3ca8add15ca02720c4ccf11bea17d45bb804d1db606243478691064e003401b88511086133c554432790a23a34007418990a206242f385e5064e355420582af00660acc3848d43099e14320c4c00d0bca0f542048edd0ad621440c484cf0e121b1c2864edd90a22aa426781889db717d476d83d9090e3d9276dc5f513c219ac3848fd89d1701342fa89e10a1e0bac7458df51d6a214476d8edd0e122aa47ed85e70bca06d47ae4aa995523cf451a4edd85d62b9c5bb8cd1928633444a74edb85d601347458eb510a217d46fa808f1dee0b1434781b5001e10242f24eb58bea3e5a745c2eb15ce2ddc7454e8d836a3a1a734c843008e3ad21fec7310e46196c527865900f2136c697800d07f939564998fbb09852dbe4a7894508f224bc5b78db496ef17d45bb49cf9db624ba378cc81098e0fb44b946b1894e3c020a0c07d02021c8a06bc3ed1db9013602685f505d62eba026c5f5009a273c39e86f114fe0bac7cb80d7183a39541ea8409036e139c00b85c9006e050433140d7939e1cf402686b101ad1bc64e7804d0bea399414e83f7004e172444780790de22ff626d8d3f0561273e2fa83988bbf23044a18b31123903de4968519123501362fa8399001e03dc026808d0bbd013607b80330e6217d40078e650cc6009c2e4845708163194746804d0e1503de2fa8e491cca278444880f70cc617247b18b91006a0a02448cfc70d1e2ff207bc00f05d601b401187311c9217d473289e10562363c07b8e690816355401a84870a1a0a0438586491721177e0668f6081af1a242fa85c91f7e1a4434788911cca0fd401b8017004e29fc1758d4d01ae022c2ef4141811605042efc0730169035e2ef84e6809b023406b8a35009a3cf403689ce81f703ec08c81549ba337440134feb832a009a7f4c731049e2e6439186f7044e07641d682809fcf0034612483982f618ec41c4515880a101c4ca41358a2a04d24aecb3b12ba25a4288893e9fcb1dd414586450b5a1fd27f1c5f90ded3f862fc8f968877121c21d46f387220e4c13086f2937b29a44c5838313793f7e2ce8b0c9fbb3b6c2628b3b0a222572765cb97036238ba5b9c2d7051a0144151429594a236bc0ba86991442167c5b98ae315fa0a541a087f50ede314468d4485890a12442cc4e7985fa2f6a61cc0790606138473c80be849f221c01a824f18721b32443cbcb1d951dde6de8887115a2394470885b1ad104262f9889081c3042407087769fa718dc31c876e9f9b235c16f88bc97bf18f45ef4fcb8bf22c3a7e4c6570da13f1e2f785e49b13032c0ac831c91eb32a447a8d889f8b032c18e42238446080217fc19305fe0aba76ac1b11da93f0631782670d4d3eee49983ed12bd3ede4e08191004d2ff62f88bfc94fb29f44794411864a1042281c50312753ed66b489449f1b09f4367427584ea3e327d9c18d0b9d26de30c89b70ad13ec61248d3a98f7065463d4b17892a2c5a7d3c0170169062e0c585ca9e2f271478b436b87820dac1e24b79890e2de42e48e7713513c1e2e080809bcf3c1c4c24d999e9628844358d990ad22e0c4dc8de69b3326144c08d9912e53c3e7e2890c87b30f642f2428583620a126d1c2cd116d362e2708f0e931313846d180770606362c27083031312020437d4e8f9d1e24427d2c40b17f93e764df8c3d032e00941fd4f9783620bd47178b969f27121c1ec8bfc9d6b3ad44214f918dee15fc37d4f7f8c4e17247a5486f8b3e21ba7bdc48d092217927a7c7110e2a18ec7a74f79849e092c2f34f7784a209542f34f6f92de233455e88e69ed30fb43d54f678b061bd27b2c40b0bc93d7e20483da86fb0dfc1be803694c32ff453089bd0bcd3d4e2058f529ebb0f6400749978812265a7aac735145d3d4e2f585e504b21a6a7a1c93b0cde24e25fec5eb17fa) (q (ReplayFast.packedGroup 6 0x128c1cd81b9001a0ffc234841b128625144a0851116322fac27c4123824625042a8c51112850e6e16082c507362d44357445989721aa41ce873109ce3392206c731049e1aa417886c11dc20e7467284b90e021c8c1e083c707061b2c35c80370e3e04042a8845909ce0e7435482f10e623394380824f0bea180405285671b2e124c006840c8e3f1aa4178873107820db412786c10e46143c1ce86ff0e0603e438085f5039e361c5ee872f02472dec71e88851e360fb414481228d831c7c766439d8d520bc41278731073a293c38f86c1179d0e7639886a919ca0bc43ee8e8b0e02093c2fa86010e462844253839d1dc227ec3ef83831ece15b23efc2c305821f7c44d439d87620e740a48f4505860b0404782590fbf00240dc47dd8b0e393a357c0a70d5d1ee65c280368d7f0e0c16146a98e0225043dc86a90d7e12e407c824f0bea18040e782eb1b6e1bfc5bd847106be378c72f8d048f731cc43818a070ee3250c48e8b0112111afe0e789448d531c0c266c24f0bea03e430081cf0fe503e638080f9139d0d6e4aa84af126d099601280210aa21bba0a0cd8706c605045c340f9839e1cc41328ce501f2361c1ac83fc81f3099439886ff05e2302412785f50c02073c4a288db128e23044a488f300223c94169817b01f20e0c160819f0f723cda07cc26505e205943988c09049e17d430084cd0d5228441ad86ef09b61c8c01386c101f10d6e5c68d3106b51aa632c854d0e46136c6b680091ee9133613281650e6230241788a81006e1c04672856717ba093c2fa81cf099a311c354872306ba28440a983f308ba1034249866b0d721abe65983c48d531afc32c86af1b02124a132c7310e061c0412785f504ca297437f84dd17ba1fda132c73118121c0c36c8701049e17d430081cf0ee2137448e89451282236c4a38909118223cc4a182cd002205ec41b81390fba1f7c4d687610f2e16f47758e1f013a0fac0d0826500b21aa23b8c73118121c0c12785f50c02073c37c82cb0dba1b6448e894511b6251c48488c111e61dc40bd88371286313c3ee81390f2626b45528b390b790ff626783fc8fe7251448488f3123a236c5198946849f1cc46cd87310dee0bac39886f5049e13743818f3e849f1cc437b82f7049d1aa6628876e849f1cc46cd8ccd0e02273c37f8703039e25243f988b9117e231c45b824f0b3e1aa23f9c7310dee0bc43f94a059a6623ca3f9c1cf128a236c39886f7059633340e786ff1292167c3818701139e28143f98a7d11e232c45444a7d839e1c0c39886f705961c044e78ccd140a1fcc37f89490b3e29f2502c8ed120e243c50288d4999b1cc41cc4887806600c434e481d91aa0a2446947f3917a23bc55e891a875b333447c424f85121fcc483408d811a003a0eccfa709cd073e2fd87310dea20740e785fb0ca6172c11385c90e62342437b81d9032e093c00683ad1a821c8a40ec1cf0bf6194c2e582270b921cc426e8b8b0e46342437b81d9075a065c780800d1df1073e32985fb0e621b5c36781cf0062096c12c85c90dea221c26e84e31df2002c04782c8839f194c39885fb17961b3c36b86ff1a121bd434e888709ba160c0e7424f910e093c2e544439ad223c20fbc47303ee1f2c40e802f0abe110a774c14f0e860f1a540c0311dd128f61618a3d0236321a1d9c6d107661b323afc3f70b9d0886371875f150102261de8fb100420884190870917aa3a9c04480da9f633aa41604e4f97160d6e1ad8e4e9ecf1c8c1cd8f889dc309dc7704f65829e1ce417d8359078e38ec13e8a4f17162b726b8c3ed117d34163c88d7113ad2bbe2a28aee95bb0d6435bc73b0e4506ce00681b282830ab40a0436386b2293c36080f90561073e68287310bf61bdc32985c90b961c0c39183631fd20fec35b83d5039e2b72682c7311a09093e1278f61844e0a02684cd090ca6387439885fb1cca3cf47aec887049e0a02783c0731e0d3cf639b8b8b1e021c8c25383609e0f0ba4158406d80da003a35bc5f50ca6172c2e4873116ee03640da8f9d032e0f5411682271f8e1c8c35b86d69dbb2cac15843038606138c7034edb8aae35ca766c6c1078d3ade39a8a2c9d6b3fac1574e8d891a049c01b409b85e63b32032c00d1d0d00e604d809d007201921ebc6cd0d9e12941eb8fb10c49036624785eb1d0e3d8c06c4e8b8e66281a1c4c033006a0e22714c84b109220b451086f11c523212415c977105625aa596cb2d129539564998557126137ee26e8a0d09ae33ac0374df5905a250c7ee892e9bbb24cc49885031c4529c65388da69a7b0bac6cb8031024a34f2643cd4d02a509a62578c81098609a402d8053190d1a1634283750e51335e3a18ddc98931c1421c8624946f169c6244a0d9cc23ada38ec5cb0b92065451b4623845e06621cfc5f31ce1078e1cf8ebc813f1c7417c81e306b206c475d8ebd1b0e384c04f8e2f03b60f1a0f1cebb1d7a361c0238cd682db0be46da846508b6119c506816d06b20abc0c28df483571cd450e416d9b6a11942338a0d14020be46fd81ab030a05b40f186230cc1078e2fb827f03c537ee6da846508b637d600783db081237467628ebc9b6b0be45ed89c51ba1115634480250c961b4422a87071b6a18921bfce8906fe0f0a6daccb5065535560d885f70655350e49e851912b5165627485949a67230446d892f157a) (ReplayFast.packedGroup 6 0x147c5674d5b86522b3a6a0c5ef014534ce2fb80a293e71b8c4f986ac8ccf172478e86669a63134c7014af58e462bd403c865e9a5f168c690c28f0efd33e63d8818081d3125c67c82c2813b03a4076809c893718dc24d47e1845a1f8255cc64115720fba4f0c36d13c10d5603b8354991732146458c809a1305241bf4bd38e8228b21d1c30117a5054e39a82fd06b20efc1e3811d0746054a682c0351ec533964a7892f19bf2b244a24ccf85ee120a51eca3d18c20e0c64340958a261c442ab8094999b13745364cc787da2232659c5f10b91322e0278c8a995b3b1424b803699170c8c5ff4c6186b209341574a8f86e2318225fcaa907e2305425f4355856606541aa82b0949b018c0008cc689a72e341af84d28a9f293454789da89a72e340ca82b5171a06542a7865f09a6173a62dc0250cba38aa627cc3503b9313628f876e84b7096c70c4c478c7636f2505c59d07da0ff650583fc8f7f14643df42698a3209a261cc8c300ba24c24e8c5f914d122965ce894511b6252476b85f502ca2e744a382f1114a23cc61a82071212215c1bd89d119160b02308c5190c2130b619e8527159d02ee0348881017530461b98f2293430ba44d04beb8e7e302224dc639169e35ec24d89f89783147c5e04bcf895e2f261f68cde976b03541904b87802a3b7a5c2c6cf17961a725b2c07f064e1c240238f3e8ed31d0c7618ccf0ed11e061788a6a8ed33b0c01b82770d9d05ae78a894e82431d0c4e283c1077e053413e802680970d1c1a882e506f629ac160804b064209440b582230f01012e02581210fe5012e0258121001504c62ba8577089a04c220cce2f0581004e1f686d913622b2c0bd817d02ea31643b4876b08a61134265841900ba004a5a8c10d027d2ce62f980a2961f28845504aff8dc6288c55049ef8d0627ba554c55f1bd52a960a787431475297e19c8c84943f137452f49cb89ba287a0aac2eb0616138460480770742272c00b80bb045a30e45a1808b004e0ed40aa87331ea12a461758a90951b0bac0da8a8c95230b044eb81251cb92a3616089d71513049404749d589c62a42255c5fb13a9120e27086fa840712ac019848304052a062ab8f8e94fb05d441b877494f3053c17783c488f711ec11d83f094ef12bc5ad402b895e13ec27c8003019200ac2144a618e4606445c54a558c5229da519c52b13f7016c59347d99b9e2dbc3b587d9137b3054394447f955611fa4dbc679135b0dc4394489b85a21b94511899a90df2f9448a48418ab604342bb48398be626f46e2461193fe184464048378db21b7462d471b8b961c740ca807909ae153c73d870a831734842a2807519d6197c506818b00d5033604680cd06cd1bce315866f16c91b8616c86f2888718344db42878e1a0a1a06ec6e1010d036e290871a80e3110c051400f80e2003a068c0d1001d0336066800e81ab0354007406780ce003a035c06b001d0126024800e8017002c06d4009801203723f9c00901b5023e004808e8fbf238c4648977151624923eec9db11d51ee645f88c3190a234207bc0f7123d1cc65da8af88e43252c5ee89431282144c04a8ba48e3f138c6bb46df822e1fe2365c04f19011b067788936849b0f1c12683c0850f0a1c66c46b986da0f02143cdbd050e246a357cd6b1ab501b65d7806d05611aa636c8711097616e2126c24d1d651a8e0b68108874301dc1d0469b818a269a343c02900561a1a2bfca79053d133663183391791122e1ab83bc88b304a453044438c0a1c0478883a9808e1c042fc830b07b2137400a844315522c3c180874b15620ea475e4443808e108e185839c80cb17e4032430b89c20c2c626404780fe011c18585f91d95011e023807f073b17e400a806585ea06c42ea8ab100ca089c0ce41e39236241c7a18b06808f01fc02381e309ce27f20f1c30100fe27f42fc8b0f15521c24380857f0b0a1d0400a8e41001e078c4ef850c83c710c41ce4047860201fc4fe85f9161e2aa438487010016011c2bf85850e82277c28684871ea5011e03f84230012078c69780471d75078e380807f155217e458781e30e95108e180807f0bf2063c78982291e5510361e383bf023a34c21ffc94912962514337886f12850f6617a8c4c873b0e741ec843a873b122c34d8e5700623e4a1cdc2cd13360ce441c88ac86c72cec6e0424f8d4624b20e7c8011859072e0e588bd1b4622e20e5c1cb05a60b3c46b41cb91de0b64469414192be258c314896481f323fc22188f8814b108c420407d849e17d44a38731073a01f41278703039e2fdc052838b01f223cc48489450c021a7c46d88c102f6050203ec07d125d05061698011051216745fd877f0f76218c42b87d703962bfc2de8c1115b209c41f589a2814b0e74178873119ca1c041278601039e361c1cd835906c61c8c57d87dd04ca378c4eb8e5f014a05021cec70300fa24bc1ce84cc87fb0a2436f439d8e621c0412785f514ba137437f8bdd13d50e6e39881cf05fa0d6454683fd14a9048e65688b680fb1aa425c8701049e18040e7873119ca0bc41ce82650736048c1ac8d87055e35340568f9f00f9048e1ce86ff0e0603e4380824f0bea073c091839b073a1aa43988ce505e212e43808bdd09ce029c65982c287370e7412785f5039e1aa43988ce505e212e407c87010c023b84360840d14221c8422c87b917ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114c5f78a5305261efc41f81bb05aa30d45dc88778ade346a41fc7bf107e2884707863b065e1c545f78bb30f9a23723dfc30f0526288407b869f1c1e189c31d832f0e2a143c36084b908a62fbc5d987cd14a60a244ad89711e8e2ce42e58ca702de33cc15280ef0eb21dcc68d878b0f9615bc6a58a4c8d83288407b891f0d3e24f447a87c30f362a84360832f0e2a383c3e68a530512015443b87bf0549247e3608a210d3e383c31d8bef065e2ecc38a87cd107e015446ec87701ca328c38f815918d21f1a43bca211c1e18ec197871508a62fbc5d987cd05121d643b981ef0f421ec43e587f503021c7c02181591fa108165108aa1065e1c5470787cd051212f402b87f501960444102483f94420cbc38a8e0f08a62fbc5d987cd14a60a245ba82a505ae03bc3ac87730f421e2c3e58a4d0f7f12f402b87f5040a058e1ba837702c63f12102c779150608140b146c194420cbc07b869f0e2a383c2298bef17661f34529828909da321428f8d430eb21dcc3b7878b0f96015422c8b75054a0b5c526445994420cbc38a851f1c1e114c3e6828908b21b02106c20d0ef11c7e19782890632328c11f820c8d8307bc3fa430994420cbc70787150a3e3f4c22987cd065e0a2418484590fe90c262d6863906111a6e2ce89448d2f17f46ce468d911625e230bc7cd0ef22a0c0f980c30d3517562fe827f05da07aa184c7cd1896184c184445989e631440ac8ca28613301418e41ef84363b040e041ed9ef6116207bc1ed0612059407b41ed81ee07b4529832f03de1754490873f0c2e257c3468b750d2e366c46f469785a63024462468d82de05ec68788de8c2f07bc0f685d5075e24822eac1ef1442383c31385d50bf6185c0b785ca8c2f07bc2ea8a21065e1c542878e0f0c4e03dc0f68a5305120a9402784db07f224742fd873f173209fc02045d594420cbc38a850f1c1e114c3138bc313e207bc34f80f703da294c1448f150c1a175449189530e7e35f410d82a5009e136c04089e68bab28847078f150c1a0cbc38a8453178627c40f780f703da1f24278891f0ee61d6439f87cb0f1617540b7817b1a1e23722eac4b90f9a294c197828916ea0a9452682d31b362372278ca211c1e120e3828f14840b00a406541ef9286252c1978a2113e22ecc0ebccfb128103de510832f01ee0c240eb81ef040a31f424189651766336a241c3af12bd081607b8a210b62075c197870d040907be0eb830901ee2884197870d126607bc2d882058e0a3bea0f7ca21065e383c313807f14a624d42f885cb02de2dd41658dcd0e7e1c147b641d7861203dc03f874103de075c613893483af07bc18480f700fe294c51082930b62081449d85f503ae1a3445f832b05a623620f7c30901ee01fc51081ef040a0bc43a086f70bea252a0f7c3090e8203dc03f8a5305e2373414981ef0bea17e434b41ef8e823734197828903ae231c78481ef002a05bc2ea88e0861307b448e40f783da2884386830901ee2d1a184ca210c2e0bc4184432b865e0a2415089d3052621dc6298fa08613288419583090e820cbc6e684f1040a302c510832f1276273c28c848289e32884642893486131d045298a2109e20c240eb8dcd0bea254c102895889e324c41978289118630e40f782a111ba0b2c7f1432b83da294c510832f05120cac278893112a6247c30b87410e3e230c0f78b9b11b9185e386895d168d13c64978a21065e3212195ca21065e1c34195893712aa1b041ad84838e3218c432086430f9a294c197828917f61dd42d085b3180a07e46698e5286570a242ce89cf0fe907b63e68a21051226641b78ac10c4e1de454181ed09e2120c2d88f150c2e0cac3df893700fe167467389308f7f28844cc84830b623c543828a211582266431387cd06de1de40f684f1090616c478a832b15060e2c3df85b114a60a24149830f180e368c74747bf89e218045fc873d13d10cae1c585f50d120cac6328c49004a11541258d550501185e1c58a5314420cbc14484b918fa185c642870514a62884197870d180e25444c787b8890713c434f8a2115821f341b78a8301ca26642298627051230bc529870d0906274c3b9816f10e219143068f1518ea1efc25c807f1af61b023dfca21133213c434f82890f9a0dbc6178ac108a62a0c0728a5309061dcc438864513a61de430987b102b206040dd801f107e13865108ac10f9a0dbc54180e51332114c14480410fea15bc279852c890713c451089990c4e2b041c5829305960b343df848311b2072c47084e11c11120e5108ac11332189c27887bf059e0b2c38686011846263c241893513362572611c8bf118e303477947bf859e0e2c5298a21065e1c3414484b918fa1efc6118ed1118a1cf45cd4c23931e25744af899b80fe262c76a8cb307aa308a3dfc2cd07160a4c0e588e111be138c25544f194422b043e6836f150603944cc84530ef20a246178a53065e33e401d87730ede1dac3d887cb0f121e6c4a5899b09e22dd416780630f7e12f4065802902c61fd2278c15903022b040728293061e06ec2848ec7041a00a433c80cb09e21cb26e0c63b129533e615082a5059a05644a58773133633e2687cd0f0c020c1c13f84e11e55368e2ce8ce789e61fd2653c04f054a05bc67341c18b6607021e7c3cf194d3606228844f0e3135b60088c7908da113422587189ad3) (ReplayFast.packedGroup 6 0xf4c5dd841f0436114c3ac876f01ba346a028c051018a01040dd817102ee2884197870d0e2a257425c80410376383c229800704361f3452982891186254416b8bbb083e1d643b780dd81ba1e843d78ae302c505c60288041000e05bc27880150ba9058e0c08b5d1b1103765108e0f065e1c542298007043607043e68a5305120b5c5dd87590ee6346c6be87a10f9605d40fc8b5d0195031651080f700a20cbc38a800702de127415280c5030e23a2062c293037630d2028c0f7129a03140b1856f14a62884197871500c60144060cbb9018101463a182cb00a2236a060c289000e288419787151c1e114c0f787f5043615bc52982a1097a05dc68d4063800e2884707821b065e1c5422981c10f9a294c1448e0501ba0b5454182a1177235f403184bd018103162b780070382294c510832f05120314707871508a6086c0b88e0501ba0b545dc86e51afa29240e2417181ee05c445b81771a66230a0bbc0071442383c10d832f0e2a114c22c8c4c82e3001c5108e0f04360cbc38a845314a60a2416b83d31776346c22c876e818b001c07b87cd144229441978289119e0a944ad80c511d217f42fb897112f205f40ba8a370b3a1fd45238c51180a1f1c3b781f90a3e2bca062c0f7000e0a944ad8a5314420cbc144817b05a625c45dd841f0bde08444bc8d810a3a004438c844d088e0314203855d0d0611f44078412818b03dc00382a514a60a24197817b12e228844ad82d31776107c108851d0e3218dc0bb81710bde25e451b87550f8e1f340fc80c50e9a20943a880111b0215bc0e08bed188a26543bc823503921f0440b8d6c854b35046998f8b12e108460bd8c5712e217bc51b897882c71d0c25281630ade0a9407b846b0066001c0e08a21065e383c38a862708a6086c108895b0a3e305c30b897f1afa39fc0bd86d304fe23a2152c46b000e070407b8a21065e383c38a84530436084416784b9054a230c184851f1afa1dbc0bd8458854b001c5108e0f04360cbc38a845314a60a2416b8bbb0dca0a9468d42cf800e2884707821b065e1c542298a530e1a0a243dc82d707a62eec3728931054b305c68f42119a82120a0b1c4a50e86001c0b780f714420cbc70787150c4e143c366868b09223c544ee84a50e86058c5e585d104fa0fe47308cd7004d061e13f82ed1e55058e32b86631cc2335a060c4f31a35014613f8ec5078a052401b8015198900fe2528bcb0daa2f3469f86b2800f294c144832f054a2dd40e087cd1442383c38a845301de001c2d8803f00a21d646be87a10f16030416b87f50c260c5c18e811100761ec406540c1851203dc01f81c114420cbc38a8e0f08a6294c15280070b6203bc0288d7d0d1a174c3608b750596058c49580c1119e0b4c4748e2d170d058e07b81c114420cbc38a8e0f08a6294c14482a5000e16c407780511afa1dac3608b750f9a0dbc1668779150635ec47481f5007625e471685fd0e9a0f2474340c18122288419787151c1e114c5298289054a03bc02889a50fca070400385b11afa00fc5ba82e300c7288470780f70f9a0a243fa80870c261de2028ca5305120cbc1528a210e2a03bc7078b7501ee1f341088c2f063a044401d80510a323c24065879f0fce018c1b7816280c7294c144832f14421c543e68e0f185e014478484b90c721b045ba870d05aa2b5446d806311961c143dc406386da018c552891c80c712e423c405194a60a2419782a50f9a28847078211063a00ec0608c2f02220db431c80070e2a03bc31386c1009e2dd4386805105aa2b5416b88db00c61e143cd80cb09da27c40c388bf12362a944ae42058e8629e20c3c5fd061e172c2e4818707ee0d9c440808d118a232c45e8e7f0e860f5a028ca5305120cbc15287cd1442383c108831d007630bc38a80ef16ea03dc49e836f00a2018c3c387e502c7021c17140518d8228847078627000e03dc31c897f05121f34617836f12560dd4529832f054a084418e803b0182044401f804f16ea0b2c04882d3002a23a42ea85fd1aaa061c2e48cc512f20fdc3fa85a90b4e26541b3846b011a00da01fc00714a60a2419782a514421c54077850f1c1e114c360804f16ea070407b87cd097a00fc0288211185e0c7408884f301961e7c3cd87891076018c296809105ae15bc2758cf280a300fc25e85b101de143c2298627009e0b2c3ac8d7d0f161834031809105ae0b3c169893d125623a413f85fd09ae005441c8cc5170a1d0c275400794a60a2419782a514421c540778b7501ee001c25e803f00a21c7c031405194420cbc38a8e0f08a61f3414487850f161e6c3ac8211185e0c741bb84f30195001e5298289065e0a94510871501de383c2298b7501ee1fd400382d700a225c452b8c0e800f0a243fa8a211c1e3c543068a53065e0a9438a80ef08a61b045ba81c101ee1f3410289711afa0b541088c2f11b6355418e896b007616a42d38757000e1e843c587cb02c61ec66428062840b2884197871501de383c22987cd05121f243ba87590ee61e843c587cb149a07e428c82048d83252c0e0c0f70f9a294c510832f0512383c38a8bb317de114c36084b90f7e147c0e08b75054a1d643b9878b0f96293438fc2d7129907063df87cd14420cbc34f8bb317de1c5470784530a3e1dcc3e5871f09e61ec414487f500aa07023dfc6c10972288419787151c1e)) (q (ReplayFast.packedGroup 6 0x17c417e86fb09ce287438481d90206118c11941d989ce2ebc2868d8d032a08cc01183f51c6201260248283076a07621ffc0b317ba141c7f08bdd0e1224241e483de83bb07741e4c0b30f7202845ee85070e120c9c4848b650e7e0ea65168c3481671ee405080b30752387445243a9816602842aa8bdd03ba1c2417e83a90df6262473c871d0792133c26889a90a1a328435f8f0487930bf47b582b31a7e171c26d43a98be21ed20eec7b903b902ce5ee88f30f7225240508c4f060e2e744a5862b0e1224247078fe10166251a0eec94517ba07744a5840f128e2f741d489490b3e325431d80a1186a0bf435383bb04be21fc2378d0717a22fb41b688090f2228d40da8b6707920ffc28143c98792252c23780a105fa2f7427689891cba046c6af83bd084e0c8c22146a79296028417e8949192a1a9c1dd887e814302845ee460180ae267a050ccfb123a1c24484836f1cda1804384890901421c343a58327186918063008fe10a0d1806050870d0e962474384890906de1c143008e0b002a252473682f50c022ac435d89d0814302841cc87bf189e2f723dfcd9b0f7e183464a88511fb11efe4a487b98e0a2f72050c55512862f743dc894b0f7e18ac31d8949128a17c438380a08f7f252c5ee891d0aaa214448480a10bf2236c1358af68f732f742aa85f50f6b1c24050477985aa1de23d8cd7512c91e1e179888105891de60bd8a0e8eaf0cec6f98bc68cef0bac39e8b770d1a27546db43019e8a12942538d09006d092e31d826b1955089e43f82eb0775065e33b8992815f064c1d1824b002a02bc70a404d8bf6013463a882300c61c2c2c6804d18ea208c0cb822d044e0c041c38bb4860317ec5c888908497064c2ff830103ce07ac1258d4f15f51c7e2f88f96834b1dec3da81a48b1b30942e540638bde018a2c5c58b0b1a093203dc02307f2316c03d84da8d6f3544423813483e7284435b40a583e607c4052422b983608aa360ce59023a046c161469b8aaa14345ee415380fa0bac07a873502a6076c51e469585d606546c8468d89ba1cf452e468b801e34f472e4683801e135a322c03500623e9230bc8c110b22472309c2ad09b50a165898f79050910365278723171a09f4206409f86b2027c391854d1b6913861fc84e08ba319ac76a44ab89ba12aa112cd8b002a089451642bd857a0d9a2d9c0211f92089c4e045a7832627f41808a0109a20aca2a8c5fd05ce39c2296cfeb1e6513ce0d48dac890701e47338026847f08bc0068198837b11942e38f3282bf057c338887b0e4d057e582815f152e21b20afc23f13ee045c3bd87b5132619c44558abb090622b445788651492220c45a86e50d4e057c0de81a489071c4c38880f1041e11144d2423f8b4a19c45e88a39047e120c1d544f18cd63b547cc44e18caa174220ec185083912f60788d1a893b18e431b876a89073b4c43f430990960c2223ecba9126d116634d894688af25bc03e897288730fb44e685b9043605fa143c2870e21104e78a8b4087af0b1454482c086d739846928d5c865f275c3c88a0715110c766c98fc2850701a4158424984920a0a184cc2916d62ada171c4af0a222c9a167c1931c2617f40c9835713810a960c983a084a31544497423583623af41738e2e842318ec04a420d8b9a0f544df42058a522fc20fcc36d1d7907be51286b28393194c5088aee838b09fc3298a75142229842e541c18a861eca0c5c4df0315061e26984db07f20d8415a41818c52224a0bec19301e905de32e8adc82e317f453a416380ee385c0c78eae81eb0d6479840e5895e38a206ecafb17fe1e4451a8167037234f47e1825106421c2407a800a81970bac6c640c58e7e302a060c6e30a2212bc56340879cde065a031c64917b21a24382862508ae10e463240558d2a17b2028c2fb1dd1010e33186571fa90006000804314420cbc028871514a60a4c7268be30082018c06040018086288419780510e2a294c0dd80011772001e168891c80032884707832f0e2a114c003821b0f9a0a243ac81ef0f420002021ca2101ee0144707832f0e2a114c003821b03821f34144892b06de1de4541815901ca1dcc3ac876b10e220f402a87f509e6316402181bb09c1015610d85b30c261912028c1c100aa014400387cd14420cbc70787150436114c06280870ef2056406581bb02f635f430980071442383c197871508a6086c3b5828905260c243fa8c3518b221da065ca211c1e0cbc38a8453000e086c3b7828903de116402187f4810f001c5108e0f065e1c54229821b00a2015406287590fd21e2c07b80910716294c144808703de0b8c15087f5097a3372062c0f70382260c3e68a53065e1c341448293061e037c29380e51772259c18c82cb0e86053c1b6836a80ab01443e68a21065e0a2438a86c100aa149c07280630632236c1b6827f040a250a02aca211c1e0cbc38a8453000e086c3e682890eb21e8402a8041037607bc000c7f502ee010c0008159062e0c741bb80ca8087001c5108e0f04360cbc38a84530ee61f2c3b787af0eb21e843e6828903022b8c0fc8043019600a4088820c80ab001c5108e0f065e1c54229821b0ed61b0402887cd051215bc3a1814f00c607bc3fa88db14760db43bc8a8302b213cc62c8d1a80a3001c0e080f70f9a294c510832f051201444c188cd00aa383c38a817705ae) (ReplayFast.packedGroup 6 0x236a04cc5f105d61c2438289df16f21432041c11105d612e4713808f015e03742b7807f1b6e365c4a0816f01060ae447388cd125225dc16c8011059a1e4c3dd88110132387c0e383e51552014c13081a104d10ae648e84b900fe2504166811109720bac04780af1b6e05bc3dd88630fbe19c43948b0706da24243c8819f057222d438388ca857312e408882eb1c4e0ae2166c11113fe288464542b9822212e41758db702de01fc4a08d971a7a236c72e8a8b1f861eec5ff8a2110e506e608884b9011e02bc06e89d5037217c403f894105d636dc713816f1a7a365c46d8e5d1f862ffc1918c85115a1ef44a5891d151623020dcc3990221023e08880dd0e7a1af404741239eb22c1a047c08f01ba044439e89d517022ddc25c867705d606e44eb832f1cd1040601286b0811f00c401a80dd02221cf44ea8b8109720bac77b808f1cd102f6080859a8117051c04580bc82230374386811105720bdc39e8d9b06562504257851906c6048c46388e10022017416987530de22424419882d0f3222b404c8ac101061e04491412386c60cac4a08519095e0bdc06e873d1b360ae408882cd115a216c4168c3302450b364a08519059a164a1b1c32b1282146425782f701ba1cf46cd869f057204442b788f91172234c1f68011098620bc4168815115a31e42c98da7190a1134321846d104e2694199844286570bdc06e873d1b360ae408884b900fe1c242fa8c0b121221541658705194a3c544a48dd9115a216c3ed832b198e23e2195c4b905120cac76842f785ee0d8c3848f8686c7250428c84af05ee0ae4088836319be3dba1b1c519095e23e456488fe85ef0ae400a811109721c34023806512823c9c5f084af0a32017453886f11e2a20b445682cd968e110a15cc1110e1a03742718a070e7a0ae41ec8f1085730374503873d1296138c6bb80e5022323cc06e83630bfe17ec08889410a321bb448482b91182138c17b8d77123a0ce452f88ad116620b43b284af098a013c776812b11b60b346dd42b992821464257809100ba236c16982b905e229ac04184c510661e64008809886c7037442a8a63022223cc15cc941123a14642578a5f115a20b456688c0822312e406e807f0e1217c44848111018e03640da8c3b1f3a0f545ca8c1c822303742c0870901ba2f4c4848705192a3222072c8f3128a236c1cd891c81bb0ae44a184b90a4203741c58ed7075e2e742fa807f128212bc2ab80e5186a242408888a708b903964a184b90572037476b85f500fe25042ab8b9d0e7e0ebc178870d0a4203942bb812b1dc20d8c0dc8a410f210d8e25c82b91dae17d403f894105e21c3457d82b30646013c6428df51159037615c8943123a10544a08557164a24241b180dd0526155c290872b18522aa426788490aee32641c6877b190a1e2421b44cf8a42124e510845d8e0e164a06ec327052614842ab8b2512121cac6148aa906da03741918c85116210dc427878519320fc206ecea501b910de25788ad114e22c441687ad109e131427d8b310a4600ec03043639286247420a89410aae2c941b188f2882b0ae425c807f0e120c9c4848c35160e174402341118f5a1cac088872686c7155c257852109722b0445387270f5a30a455484f909f611d44c9879d07fa0d8a088cc2909f213ec08884750ff10ae64a18049082a0ae42908d730e4e332c21b8c7d08871c1c48444379162213c59642b9882a1c3421b844308ba17c406c82b9057e1bdc3a58a6b1e7d117622189430a42012420a84370e1a3e1c1bd874b129611745fa8f4f08cf22c442785de8887110c22ec9430be212e43868521082a10dc7c38709139e33944a5444389721c34221874b1645110e25c8415009210dc17882c1036a1bec2738c3512123a9c074888108122b8221bc70d05ea06c47f1874b155a17e40d8848f1d89105620a84370bf208d221bc4b90e1a105417580491286110c395872706da19ac64a8a350f2203a40da8705110225042b384370812124c60e849501ca388a221c2eb0e562a34273836d1c0e39a451a4415809230c2207c9e10e51101e532896a87fb00ec07180c88793017430842698a2a1052101cc6d0b5e09a208fc11f08ba080a07cc10b01f2253c484807d0dfe3254583410b8e06253a07cc94f0e06253c48e870101f205944e740f9929e242448e80f907fa1bfc74587330ade01f44f38165128a2f4c2f888f31292252c5a288c1125e236c4a3801100ba0b4c2d2878f11161dfc203879310c61f5c6b780991c6a320c08583c887fb251417e8a6d0e6601f45e98c610b0e053432f8adc81f303e46668701139e0d6417e86ff0b623234238892e81f30594484892f0e02250437f8e8b00fa12bc07c88b9119623346b882890ef903e63808941095e16c403e86ff192a1ccc1f6840f145e2dec07c805d07f9103e380894100fa1bfc64a84af129603e41448abd11ca18a44e140f9895e16c447e83ad0ec603e44e1880710ae0a4402d81f190d21dfc30c861b051e109421081f113390ffe5548c291325011e38280468793356409f43b5992a1ca20eec6c7139507662af872e8373059c0dc41038caa15f2059c027138a040415840498e1a155405087b901660f240ee8bdd0a0e1c242f88b7907fe23cc17e8a1d175e1bec72484e7020632cc3338e7708ce143471880491c62265c36441038a0e))) (q (q (ReplayFast.packedGroup 6 0x59406e85e10d1a23ca2f0c5d102ca1c1c11380dd0b62137438685e0844f05947f08a1f123a32542d88f151296236c4a48b1b044e039230ac7071e2917ee3468f108bc32f843028a7e8ba31c0c2c2c0af129d1086212842113390b161628e011b2d0b4619c82d115a21b9c5e385270a4a292431c8c63134a37b41b885848b6b1d5c1f885b50b972dac6ab876a8b6b2c2c2d7cdf11755082e1b78d83071e1e744d2820b0c2916ae17483611e0e3ad22b9c36f0ae62c922d4c6d90b6a2a4a2c3c28d0ea916162c085591325160e2ad86870e4d160644b8a210eda1c9a2bfc2430ff115f6614836281b70cfc31f80da8af719cc33a45778c720cc45e345718a1e164a2b3c2e5058115263d3847e8a831b9c44b8a5314421f240bd876b16e6295c772453f832628042f985cb08ca3a7a291cd3b18e90f2e6c783f90c26173a049c0930795141e26f82e906a9113622684510bc105860b081a489c70bbc07444d98e862f140f9417184fe05c2239c867088b38d42d289ef1af61b7c5a744278c3618742d5844508e6349c21344cf8002284a266c27f05f20efa264c64113490c06180814d0c9912563118de305ca0f5a0bbc027171605da025c7070095046e1728ec5077a321c08d86c888bf28c434141c1829e137c0e08b43138a2ef400b445d9ad60fc447a4437973e3eaa20ac59d13de11fa207c24303490a6614c871287ab000454c431784fe3ba2150c0ed068509061928289100620043ed87cd05420c5c7be8241022600ec0718a4287a324fc49e8ad112350f1e19083af9eee08021cdcbaf001e2ff215fc2bf1c5d0e3617c8e7086c7227c427826119321fe2184ca4904c20c220c3c18709a2173a08ec27f077e28546ce811d1d850d6e5608a7306b506e659287270cfe06e21adc3390afe0f4415386dd051613ec27c872701c611d40dc432f909622b45b585750e221c5440d844d1cf90cae1fc8d30860b02c47e642d599420c82136c24305be31fa134c14f05d20d1c1bd83c10e860222132c26d005e1f5203ac65f00ea1362130c89f109e21020aec2e5094e1294762812081473e6439c80a302ba053c195415d81460574134850f1f3201f468187390cd63304130827f060a1b4c1e3849502562d2c37142619f3201f4051815d0cd609a4130832f05aa0bec0598dfd04c90cbe7cc807d1a06028c0ae866b04d20984287854d1d021b8c44b89ff05aa0bec158804f098a0d6c257867b12ad0b5661a8703110905761348f990cd60d64508834d1c7a117c2a488851eae330413f8e4c81473e6403e8d030e7219ac4a3867b05aa1c8c508815d04fe367436980a3092a129c4ab8cc106c6155c2bd86e285ab251c33d8f9900fa340c39c8a4f02960d741b182cd05a63d947408f411c7a0b54197415d9f321ce432c872306b20d3471e88851c9a33040a7815d0f650d8e7cc807d19821ce433583631e8209fc1828a3b19860db45088bad0146286c4ab43639f3201f4681873903760d8c32c872306b20d3471e804111090d8e37787391422009c39186270ca63c6c5bd8a6f1c7623f2197cf9900fa340c0a7815d0dd2225c528832f0f6607cc31386531e362dec565432f829e3e6439c832b85de393a181cd9517150bde4ff86d91e6a130c26283cf07d218042d685a912e905767cc866b02ba2e2c2c18d9482bb3e64166807d1a061ce433582f7087e196425387231bd22b747ab8323069a028c71e827f110a273c7a0828905aa1ba444b8a5317f62dd41508c5d02ba3cd44a485ab0c010bde7cc807d1a061ce450881f30c4e194c78d8b7b1eca38f41698a6f1e810b4e13f8bb0859b053c2a284df03821bbc69b84d685730ef436183c084d33e6403e8d030c4e194c5278ab51e3615042a58cc104d219ec49b83ed153909a649c8e5b12ad098639c80a31f1a14fa101c513039f1c244a041b99582229c3d6872b06e630a419c83ff0ef61e7462884fb07fa15c414680c88223149457340dd923a06e406e80af09ba04440e7873d0df20b2c221836f0512251446d817b0999073e06e88048373037405784dd0e1a06e40e3cd0d1e2106e60dc80dd1e2a2664456885b128a2cdc46d41b981ba3c544cc88ad12d62224088c0dd0b02201206ec0af09ba3bcc05784ab01ba0f7c4848707022225246d288da822302bc255894a81bb02bc255897711c603dc484870701b903de07b81ce81bb32545aa897481af2aa41f283f0815f011c497409991fa0174465408f9b7a2472023c08f0222037425c804705fa3a6c3a08099145a373403f88db128202bc45688af105a2194441894b128e23043388202815f12e4088804705fa03743a080991b9a01fc4a08519145a023c6428da7064608741578195049a0534013843f1296251c5a4867107ca25243948b21088502664a2808f0132250428c80af1b82369a057c8ad105a035a04cc047011e1c1464a84b9022203743a0807f145e3a6c20740838b3e11c2023c083011e044425c82eb129624744a280470c760fb44a089cf1b4e1464456885b105a325c57284c8808f020c04784b90e12011c48487051e2a32543bb408381ba04440418303011e252c25c807f128202bc166891d128e19c4583890911b609ac43f83ab0f29020e08882eb03721c3425c808f015e037404185f11c0e36347c8858502de02644a082cd0f76252c48e88c11516) (ReplayFast.packedGroup 6 0x11e26184c500b62792020c065008e01f437f894f009201fc4a08041009605540388ccd1fc202a4040894b04222512040c04700820194666894280ff1c1403ec07100fe03ca024c94700e201940208047199a174c03e81bb0102181402480470082019439a80a186b202562698af4810301940208047199a06ac024c94f009201c4755407d8ba60194020804700fa3034504808080fb174c048807d010301c4023804100ca236c78885ff044901fe0328041008e33346a380650082011c6668049129d01f60328041008e3334040407180e201f44a78065008238740238705114901c6032804116da011c666807d129e012417e81890e7e2e0470e82930716012c484894100e21b644a3894512863344606809511b501c6032804105fa06244a38065008e010417e818912822db4666807d129e01245f5873f17023874149838b009624244a2894319a2303446d8459065e1adc42d88650f06071c5f38a47051e0a441eb876b033e1d3420285da808f011c03e8584808f02bc032804105fa01fc2c2870103560d644a089cf125e2f7402385f900e211c42ce80e480e3019402085850356011c2fc80af0e022f74497807f01ed011e03280410b0a0d645048735008e0bf4038407f808e1614032804105fa1cd450483591d6e01c60568c60808f02bc032804100e2011c4a784e7141101c6057806500820bf4149838b0096242449988bf00e201f439f8e1d170206244a7847d126a236403f89371676250472a809594f60cbc42d8a4717ce0254458884f0e5604d460b40958096242423b872a80e302bc020806500e2253c040c153035501c60578503127622fc49980410096242403889411bba025442588490c7618fc31e8813144224d4670876f1c92203476488d880e301fc057806500820bf402484e70e5627f470389e08083012c05080f90102011c02080650e8201c451789e2814301c4032804b121203740208081009624244a7804711e224ec00088490092377458287051271010603280710bea2154040807d129e011c478807100ca0314032804b00822422040c08100e2108c02580cb1e7d02060328071018e250c0388065018e020439a894f00921cfc025890911e6252c000849f10fe2cf4668870513562522040c071184e0192038c0650096242408d807f00e22e7404084ab1869020603880650e7e020405086f48103019408d807100fe2e740258909014202042988c348143019408d807f00e22e74025890909ba30d2040c11b00fe0194038873f17ee1c0426b84d50102358438286691bf101c608d87050236028403f806503ba01c44e540a182361c04050416594a2294c40c8699083e2b640ba899c8237059408d807d0dfe3b6c4a0416580ca046c2b7804b1212253c750811b1282144c2ab804b1212252c24f8b3d11e5046e4a1811b00ca0594497411b808e03e44a1894100ca011c4a7873501f2012c484855702360ea407b411b8aae1444023894f00fa2c644ff8849165903de023840708ad03767aa8c34815b02b41584041860e0102065c16500c902a603282f117b603142f881cb0a5a032c38e81b707f23acc5fe845b07360ab46108409023501960dc80dd00962424032807f05b22f744854065844603dc12583d90e3e0194054828481ef06e406e84e707b203da142c2f51d4506e61258285057a348c02582d9150206e2142c30b002a0bd416c85f905090b6603e82bc8497037407bc0f70447092c4a780dd0446012416c804b0fed0b6637f82bd929e0374024804b0d21029630d80a50c31088e111824b80fa247406e804b12121bfc3808c9517ba1cb2111c1b901ba012c484894f008e24bc48e804902aa0c9c19488c11296185c424885314421d946238835128a169c46d41cb8be23a1c54880d8838f210c3458d96837303744a140f780963cfa06ec0dd015f02bc07c40dd81ee1a3407c80f7143e037447940f789ba03dc77980f70372137407c870d13fa0e8c78841b9884606e207bc1c70096142446d804b121203e448e80f711e5071e0258909123a071c26e8a7f129617c45b08946838f24744a581c70096242407c836f0652236c1258944838f247446d804b09ba0b2c37d860505b23e1c0aa88c0837303e438680dd17c10286050894e82d305a4111410b89ea19b2072c9610a2220aa025c7090096042a050c0491ae5012e02581c70e0e01244f5404d94422e92025c1c70e1a25042e8804b0be2333c7cb870701ca06e419380a101b206d461d83f7009a189c32b866300de03444a182bd06ce144c15f83c70646119c38b41b98e1a1d2c64a839905d5039638382f1018a250c4a586f31291012e0e3861500960bc4062872080971c1c4a081c70c2a012c11388b1109e229c2e880e50bea333c1ce80a112861eb40e5891d0a2606e459888b88373144c1ad89450a2605ec0ba88e5116e04d40dc4227974a1c4c47b8339124103962e8804b0e1a071c3a58c09073a03944a5404b838e1c342e8832700961d2c6048fcb014223044a1891d128a236c426894a838f071c11389450ba2059450f84dd07b217c453f8707192a0bae4a588db123a3e1465788f2844f17440b280dd044e23cc2e884dd05d617847308dfb1d5a01e450645e1804a1a52113c5d102ca03740e3870d0bf623e20e3c5d109ba1c342d88707044e071c38385d1044e)) (q (ReplayFast.packedGroup 6 0x1d207dc6ff01f504ae00485450e062d1447981cd123a2424192878c81f71c0c7de403594a23bfa004c91d001200d41a980fb1a4500d668080348253056c0bf4035806a00241a987711a4503ee7488e94806b00241b0854d06a60c8c03e8035025a1bfc39b8d230cb2129c37388a10eca03ec48e83910726097c09586d70da6165c2488423110e04a40938aec825b04b4004835301f504b60048361087e0c8c03e80350dd622843b28d231296230474c891d07220e4c0968132821f207c39340fb9d222472056c6dd09fd00264d080090a8a0e6c287803500fa1bac44f884f1286155c2ef40098dfe348c38189a100fa00d405680dd09ae01e47de8a4f13423ef406e84d700f2013c0c483dd01f633ac1fc871b001e10142f780090d361fda07dc9491d2a3ebc3738f03113e05bc3cb8e13123a0dbc48688d5117604e413a40ad8e063ef404ac73715de025432d8a4f0cb201e41b582b50c1e08fa01ac2cb00fa02b41828035031e153405ac0dd0352117a056c18f0a9a00d416583a100ee2684056818509b60fcc440836701f602d40e88786815b063c2a6807700fa0e840b7832b09b60f7474289231e0630fa01ac54513da00d403e8305015a05bc0c9835f05ba076c15440ad831e008c01282cb00fa0c1400a8259006a043c056865d030e2832056c015015a07ac0f381ad1a9d0d7e03e8035119a0c140b78193118e36e4154c6ff01f1096601a807d0596268415786ff02de03e4182819303b60b744668db9118d076e4948db91245063e03e82cb06c2268415882af00f2009c0c78304806b15141658737006a0d84158872300f2293a01ac54513da1bfc69187370596008c01284a70cb21c8c1c281db06be14d401a41db8e6e1c8c154803503b61a7412c8e4683b71b3436981db00fd07ae00a80ad03d506a60d483d68b0b0e640074263836a0f5a099c13304c515d6465809905ae34422b6c9630f62257a2b2c5cf1a8a0ad229cc54d0e76053c29c4563968a0c64484453d9436348a203c3470642101c0e740e581ca03044b440bd804e08cc15880cb01790e9e0a683a70df914ee6a686628a73137c77384d4832f19e40cb44618a8a137c26a83f903e50f663938b170ae90a662dc85bf0b4608640bf423194a2288414c85be83a7053c330873b0462199423081d28693127c39886e313e619e456188970a4e14945108ba7042a1c4a13cc66302960d2c15c423184f208c45d8430d86920d2c50642658ab6156439286ab1f9e28e413242c18aae144c18441d5957e2d7435741d38e762e2c2cd41cd80fa0b5c4604101931617cc7b185c8814f143c59a830c806b1cdc391870306c20e2401a807f020100d6252803505ce0b0416181cd170a3e240e980a6839b0b9c25281d5039a13a4053c5050b2e164405386c081ab0f6406a84108a0717bc29b80330a0514de7618cf71c7e00dc2528f610da10a062f78ec319ee3f1c71f8f630812292a066c5ef053a11f463a822d0fc2009c7f38e870c8a03340d88281006e3b0c25286d086bf0acc36085971c8a108a154c35f055214dc2fb8de307ae066229bcecb1e7914d601a84a50d1e1b4c36682290bee0a02299c703121114c61748d348a1b348465b450396a63d8c7e344eb8e861b5c5e5858909d513b61858327004d13ae76283c289d3129424886cc89cf33a44d18d1682e31d0c0b844e584ee096436944e38bde1da212ac27704aa1b4a26ec4a506b6165a262c5fd0e8609fc0a48a7506fd033e06781b889570f745a941e58e860b4c2fe827f0d2e00545c2825903c9120614e85ef08fa3a2463a85ef06f619140068169064203540688ec31f4a009c7e384810b6511f61fb85c888ef0cac2d544678c5e18b43b5445b8aae0cba1c2c3f90c262b5a0dbc67f145106be0d78385036e054c160431b8e720c6a22cc94b129218ac4a74457929218a44a242eb85d62342220c5a5192219f221ec33b134910d66d486e288630a242204419836a1062216c28b19e104762fb811c81130dec04442bf895e1bc215dc2bb057d057e315815e884713b42b6441189da1c2a004c4ed0011101e27687f2801713b4005440589da10f21eccf2912810f466a48940875310d44a043a38a7225021cec53d1281033e0678940873714ec4a04399886225021c0c56512810d6e2b18940864f14dc4a0430d8a6a2502185c53312810c1e298894085fb10b44a042f98e0a2502015c5190055047617c811c823f351408f400d801a1632044c2ef0111000e28c800285eb1c3477d42f186622c82175c7dd01c90b66318885e857b379c07242858bfa3eda13ac2df1545092e39d8e4e844f378403e42258702390a111cec509c5070617d81c084230b9436440f99d3a03e20fecec319ed07763718b330442225c44f85270a4a28844278bef185204345f941cb800e23ca0e3c6ff0fed06e62868940808301041e841ab808235920cdc0410b290626020819a82eb01047714155808213920a9c041061904d602087468237010447440f9808225fa07bc0410e8903ce020874881cb01044c340dd808213aa065c04109d1031e020893c818b010448040af80821822056c0410c0502a6020897081030104305407f8082181a03ec041129901c60208987123225cc20888ea80cb3c54113404b96f61b9444b886b0c3623944b68a6f11f901260fe838504e9) (q (ReplayFast.packedGroup 6 0x3065ab80c11d0104ae00483590e7237f45ed840c8187169474986e9096e12d444e886718da175c71a875b0ea214545f681d8817f1dcc00887d51a2d028e3818f3f012b05fc04a817d025502560bf819d128e025403e86ff02fe06740048d23125e02845bd82ed01863c6c051867b034a02fa061c09500fa1bfc0bf819d00120614691892f01422dec0c082ed128a252448481f10c4e030c47981a586b211c2061ccb10186282c42b829a830b05fc03e80950dfe348c0ce818519823c6c72d8e80833b26d40044185821e348a0c0c00905da0d341bd8a9e812b0024176807d02fe09fc37f89b50256151416686ef012a06044a3409580120d6404a4181835223cc0ce8e75033e3c34433889d039a1ba2095c00902fe1bfc4da8d23128e04ac4a1417f806a01f20bec0090e7217f40e240c38dd2225c4ff8185112a12bc0048a7d1962030c0f5831b122102fe05f88fc82cb05241c183c482970df41e140bf87da15d2039c2fb029601cc05f40eb87ee0f4201ac035001203ac0be816508ee361c02786ff1a4624bc08780c1197505966918165129505f64a58d23001206040d28d870e0603ac027817d006a1bfc0bf8b5701823d0a0bfc963118a32ec49988df121a12bc16f8b1d164e1c9c44e851711063f040bf8bd0834b348c01a818104a22d8c46288f715d624ca0c0c0eb006a00240c080f505ca134c5ed818d0a5a037422f41819a4605960c081650aae1bfc01a8009071614f455f821f18520f7c126418182ca155c37f80eb09e21c9a0b2c6ff006a32ec08740eb81d6252a099c8cb0a9e2392075c945001203ac07a86ff02de36e44a440e99d8a03a2075c945045e1bfc09980350012059461a8091076a1b8c44e888303760e2c24f826504422ccc07581d482cb1bfc0b28703095a23b47a6859f0c52327c3ae4165845e1bfc00481411f321c0c0d28912828334b44844133928a00d438186ff0266027c2568c351e9a2952099c0350e061bfc09981411db6348a0a0c0350e061bfc099853d06da3714004413392c6231465d8141121a23dc0998adb05ae1b942b68181112e0f3c224816504b30c445e8424d8ff20434110422f806a250a099c963118a32ec47b89bb05ae04ca0fac49f04c906963148730831725b404c8a0282ef243c5658906813f105c46d4035813e062c381803502ee3e1c0bb86ff1a461c0c0dd822f1296069425786e312922d1444b888b128d06967cc8939126e3cd447886e314ca0a2444b889d0aba157c60f886b10ce13d41898d6b0c4207d40d2422f922a23b44898911120e169453284af0dc6307c2ae855f113a0a2c4338313081e3e6a0bbc17702fa00220e9ca3904d9062e004809f0e0620e47c3817780121cec1ac80f505ca0654126814d02ed042e2dd80a58c4e16dc58a8722814312bc497409f8dfe00d44a586e3112e29444978fb5129100d6004803500ea1cec0508d230dfe1c0c04f8839129623cc7cc89090dc6225c529886b1ae635ac4a488c1128e07342ae855f07e22b642d284670149027e00480350e7602843818f86806b348c37f8703013e00d45bd88f31f3224243718289112e307c43587270216252201ac6e31296027c004873b0a8a1c0c37f88f30316074c39181f306ba14e401a41d3972600d426f81d2806b225c01a83dd09b61264584418b87be12b44878e371b71027e00486ff0e76151456e80f50c4e05bc117809f16f62c344a2409f80120b9407a809f010210640cc40758012118426f8075031502860508008847b18042d482a2835b29440d6869913fe167c53e8c590fea0a344f284c7052e3c0a0bcc59f0c6a05e2113cc4312c5002648e8009164a14ca0bcc1790b7500260048d46835b2ba40d6421f91fa2d7c47b41f1895e16944e183ed10ba16e4148851b03e2215a004c07d0dfe00220e3c3e907c214343b54123851a27940e340e182f612bc2cf86e91ca2225c145828d14a227fc34c85bd01c22792004c009123903ee33d8897113a222c433828f052238d44fc851506ee0762004c0fb0012087c3818122843f247432987031ace140c3358fd6801324743818009024507ae33d84af0dd2225c44e8a5113fe21ac3fa8a7d10ce1a6407081eb051a22d421087c3047a26ca0f5c0e1030a06b634c876a81c312bc28d8e628187143c5c580a7098608241f3860080b7016c68a4009801224746918703035a15bc0e58e91095e23cc6468b4512120c945fd83d30f0620043f88c4107262c1c5228f7d04760382004c0fb123a25143818e9100121c0c69181eb125e12bc4a48c8d11b624241138897113a225452887ef0fea087c6978ae905222c1c5548a450d0230543bd876b0eaa030c28d8425015907ae2fb823483cf045c2bf413d827a37ca0edc3951bde0e4a0e8c4571295071e28589cc835b0024497418f870200da0c3c56f186d06162578c6682ff12bc2ae8c1702b7146c4fd4133977e1b92004c7031a4600243b8412b97462522066c28b0b0d002607d87030dfe033403e800911e6001c0958d230a8a137c26a83dd026504ae07d87030dfe04ac066c65315de03345b8412382462422095c07d001204b409583dd1a4604ce00486e7112a225c3e680fb0e061bfc47981330e561c9c7d78fa30cd63c0c0bd88db19ee071a099c91d12123234192836f196213dc2b1412d923a0b746a940758b82) (ReplayFast.packedGroup 6 0x29403d80a30396030664f80bf9a5a02ae1ea8908814f0f2444b40a380f6011401680a3014b002448188f7154e23fa016c02d125d027e3bc84290076157c280402d928a00b4479807b000e028a016c009071615bc02288f3014a027c4b9896f12d61b8c0558a6515fe225c44e89ff14420004441886717de2f7c394801f0ee6045c42287fb06f21ca408b802d1472090c35585d90bba276428c8560813f027c052c94511e601140528c9f1a5a1b8c44b807b000238cc1f68230814b02fc479404580fa24bc4a28045014a072c1c580a7193e26d400940a78012240c47b852107da1b8c69c82d9112e227444f82610db223f44ff8a21176e219c42780a709961c543218c9901da0d0c23f8c351aaa23ea052c009008a02944b983a512be23e43738b3f112e124c48740a5808a029405fc07b01471b9c44b89ff14a6288405140a58012240c47b85210dce386c1f68d39112e227444f82611e2a190c3208acf0db212cc25889ff10ce213c58884cb193203b423f817311f6355446940a38f92029405f80a30dcd029637388970db61b7405240bf8db2168c2d08205047902a60048d2d12310116022807c814f14a455c40a594a227fc5108a7d0fea1f245508122808b24bc4a28045013f23cc009c07b128e16743718aff112e227452889ff102a027c00987748147225c53e809f8dc6225c51087c914a22bfc1f7876b18b2307c14689e518e226c204dc09f0dc5026608a872a812b26c46b1821b0251011603e892f11e601ec04c8095008a1ba444b80910d3e184417c4095812a026404d409f8c22225a04cc099000d026e4a2807b1e2a011404f81b100ea07f45e3809b070e329204fcf150dd2225c5288f68813301d464f40958dc6225c528800911f2240c78a83ad159501761a5814a808b011403e8009025a1b9c44b8a511442294c04a8d5511e6017448d8935117e24fc7d0833919fe26646748b73053e1904145876f19aa1d5202ec09511e6355402e409591e604b43738897144201ec78a899912390216004892312e6020e78a899880f700244a74045808a01f203ac74304fe0bb40b281fc808b00241c5869f008a355404f894f0dc6225c44e8a511442294c3b088f300ba24d446c88bf1f421f24609801109cd01764a2809f0dc6225c0518a04808b002400a8045129e23cc371889714a2017449a88d9040e24e202ecf150dc6225c52889ff013e2f1c1a0818b035a2512022c27f0bee2aca01ac103016500260bf8009008a0d6404180350ca62b745c5827d032a01442b240458012020c01a804500ba07240bf405d810600d402280750a8a025403d404582fe01f404a8035010600243298d230e761c0c37f8045029e0bbc5ea8ee10496028401b84d909d217bc4798c9f129224241448e93128d011601a80830012194c691873b0e06025404f804511da241c46a88bb095e01743748bd7112e143c28d851713fe294c39184c706460f84153841f18ad011601a80830012194c04a809f1a461cec38186ff008a239446988d9103a22dc257805d010a0c8c391850f17ad021621888310b4a0302022c035010600243298095013e1bfc022850f1a562e2c104827d09d617bc374889713fe021449c8099014d021604a809f1a461bfc04286dd095e24dc74080c2810b025404f86e9112a225c69186ff010a03ec47d408585120bdc6584045806a020c00486531a461cec39181f3094e032c0ba87b302920ec47c48422806b01f40418045006a0294042800915ba1bbc7b28095092a03d2052c00906b202542a28aef0dde293c32c807906d608fc15a40858a9600247b2809502fa361c172815d1d8a326c6c98b6706061a3c6cb404580fa25144798095008a236c04a8009010600d4166809f0a8a1cec0bd80a50db21b740428a12814b02540048083006a0b3404f817b0012020c39d85450e061bfc05289130b3e1b9444b8a5114a616f42dd83dd0c4e136c391804f06462c7a052c6ff051239444a4404582fe1bfc02280a90356348c06380c5095e025408d853302f632c430f4045808a348a042ca5114a6042c2de405b82f6167c5288a5302f216f45ba82a307d60cb46008cdc808b025446d89450e060254022893911fa244c64f8289191a3612022c045012a2fa4041859f0012053c39d86e5112e294452988f302f603842de85bb120e0bbc144824b0149011604a809f008a238447288d90b3e12bc4c687031039011604a809f0e0601144b6893911fa244c465817b05121ba44d78b2e808b025404f8045117e22e407088c6808b020c3818095013e15bc004838b00b623e449a890f051201742578bd70dd2146c28b8897113e294c6258797054633d462b87a5008a021409f8d6e80b71a7c041856f012a027c3728897113a29444ff881502f202fc47884af15d20fb4008846d00b6131a05fc6e5112e29440bc889d0ec2294c2cf8009071605ec09585bd15b20fac05f412b8dca225c5288179113a1d84529859f00120e2c386817b0b7a16ec4ed8b7f07d60f8c11b8271068a03343e940c18956238a051c8db02f620da041c07d02fe028c00482e50256361c02780f50dfe0d6439c8d230106194c0ca87230166118c5a980c11285020e0bf80090146348c172812b01421bfc1ac80831d2e05f600482e501ea0d6439c80950ace0efc13e8de28107257c4b180831265))))) (q (q (q (ReplayFast.packedGroup 6 0x12418083c4813f190c38982190b750276372889d10ce225c0418085866635a2041ca210f4e16744f78aab08fe305c67640718036251a026c07b0ade004c25c86e5112e23cc14a8948807701ec01d804d11e5016e3a18e7f0d9a1b3c2528fac809b1b9444b80010885012e06b876b008b0cf46b4403b80f6006c2b78013097200ec78a8b7b0dca29bc44b829511c900ee78a801b11f623f44698e3d0dca27d4393804b112e068c0d08a51144221ac6b187fd0e2626e4394831103ed006e479803b00f60134479801b00f6011402d81bb113618ec372889714420d2431d889b1e1e34b4490404d8dca225c000804c80b700ec17c856f008a01ec01d801b0d3e23cc00984b900b6323c004869f1e961b945a08893112e112c5108bef097a15a202dc89b0dca225c000829500e2249a022c03b00361a7c47983df008a01360e7890e808b0114479801b00f61b9444b8a2117de294401d80130972226c31d899100b61c4c25e8341134a0d243988541032e156c0ee404580f600ec00d88f30ade0be400486e5112e28845f78a510d3e004c25c8f4b0ad2164c1a084bd1dea113c44987ab191d00ee00d88f3002612e4022807b007601344af85130aae2d32026c89b0c7626443728513112e24845108d2d1e1d00ee3728e9900ca225c5108bc117de013431d8be5052a1dac01d88de809b1b9444f884f112e01944af89a50a26155c5ab804d032e1a842bc4045803623cc3728e99112e288403d800117822fbc03280450106243c3b58d2d0146248a041c045003601ec47986e5112e000444d8141123901c66968912808b01ec00d88f3002601144a240658c7a14745a040458dca225c5108bef17823a642b784b90c76264428e82950ed6236c01dc4010dca225c528889d0ec21fbc0bd8a6f0472335436c86db14ae027c1f8401b807600244c288f3008a24a419c801b0dca225c51082f90ad100ee01d804511e601ec6aa8f15178e0ce448e401d921a24141688d5512910066004892d12323ea41448325160e2c945228241188230441c9823b08f61f3c1378019003a084c68e820a80770024022801b11e601944b989230076002402c897280cb0114009801b11e6174c25c807b00b21b940328b41112e227444f8bc70a4a149c5288a530ec2213c19c833f11ae1dac0bd8207047229bc43a8a570b062dcc5f940658dca2d0444b8a51144226643e4871311ae304c25e4045808a23cc4da80710dca225c00080a4808b2514022838b003623cc2e9801309721b9c44b889d113e29445108761109e01ec3e480590e221c4c078805b097a1dac3b988750faa236c0bd82071a2e08e42c1801117e5016e54a8c1311bd011600d88f3008a006c0e78508808b004c25c86e5112e288402280590e221b9444b8a210f9229442b78bc7097a0fac17c87aa80b30be478a404580121b9444b8a5114a6227c3cb8895113a1d8400b838b11d63bbc66a8059008a23441758b7f16e6016c0ab8c6f10321d541f582150edd0116183804480b72dfc10b844d00b501660048307008a01644688b1f0022027200dc8f300360194041896f0dce225c5108d550109020e00d8065136a25ba032c6e700f6006c4798897144203144a580831aaa0192041c56f1442004c25c82951aaa020c49340c580f623cc44b8001003626d405240ad913e213c44b8a21174a144c31383d8814b34b448a4071801226d44c2401b8036251201dcac51331006e4798013003600ec03d403d9552033201dc5d30972236c5a0851f0dca225c28e8a210f921dcc3ea87b7133222743b08a530189006e47980130972031c00d86410c86174c37288971492288452987ef00022f044d2876b0f3600ec19c8c6315520dc44c9855d0e4e11d446d817b163e0a7c1fe86dd0a0100ee32186410dca225c5108bc10ee61f543db889d0ec2294c06288d68037002406388f3002612e44758eef125a1b940388897113e0c3c5288a530fde213c00d80a501b600f409b80c11979006e00d845108a6111c2de8da10db2168c2d08c0309fe1e7c01d8754814b002431a8707130100f63728aa911421d9444b87ef14a6294405280db066e1ffc58f829f0b7a00f407180e70dba0a2c056839309f60f341b8855d1329036e55486470ed6033660a89ad097d029606080a4818f0e2c47985d3002612e43728897113a2884529876100f62f0432186410ee61edc3ea88db018b05ec11c82710386069c5bf842c818715f450d40598012013c02c88d109be1d3a02dca5314a212e432387730ede167c3ea8d1719aa0044066834500b61dfa060c0ef01e20a9a052cd190a5d01760a6805c805b0044016408b932218ec372889714421c4c0788e9914b6147404583430ed6028e4db8aa907e1022e372889d0ec2220c44b8a510432099c2df8b590d5901163a182ef029e137c77084dd011600da01cc0f10b762bf410c8d1a805b227c3cb89a50ede1e943c48b510071004e03e8009008a028c7c08009008a028c016801312e60e944af88f912de25ac37180db15fe225c5108bdf001225bc44f884f12e6225c5108711134a15ec44e888304c22afc4d38a390669004e02280a3005a004c05240a3925e0024022802d014625cc1d288f915a2248c060800912e60e944af896f0dce2cfc44b890914422c3c5f78bdf157e09844d38c290aae073a051c045005a) (ReplayFast.packedGroup 6 0x102436688810cc6019c7d3400d803a00bc02b85ef00320034021806b070e01bc0a98419058630f41fb808c80df00cc14e85ef050a29a40d881010a8e050c16481270d6501ae00e802f00ae00640068043035e17bc383829d1d8600dc2f38ed51f8e12940da84090b6630f41d7802705020344037862706ce0aec190832300fa2f1c03d4043805e015c00c85ef053a0104021828514d2151c335868f1d8604040a181ee808705cc0a5400d8bde137c021847d18ea0034440853700d6051c05c401d80ae00bc0208019003a05240198743053a17bc03a80d902e6052c0da837f090230f435a8f630bc9007600c8743005e015c14e85ef003a029c74484810cc6151c0a681df16d200dc3628f7b19ad029e0178057003201042f7801d0295015e02b807c8127169444b8a2110d61c4430c84ef169d015e02080190ade00bc2d8869f00ae01ec47980d7014e2b4428c8093128d035e4a3891d097215bc2d8869f01270ce43738ad1178e225c44e88a1027a147428f8a53102a1d941f28a6701ae202c412876b0942086c0498df2827b225c4508a210eca2f0456089991552299c06b851d0f4604f43b540a7814e246a0b3c451067635f20abc8bd11ae2c7444e886700b5024e04982a680af23cc02b801902ce055a0b0c161125d059e01784c502cd055e020816b02ae01ea0b5c057003200bc0b5816787160c3c0b3416b8e8605c4383827f1d1205f42a3814d193a05aa0bec1710cc6009c0c881e482d709fc2fe81710e8600dc14284a5179a335a0b0c9ff079232020abc69f014e24ba06ac331066635f2066c6e516822b3c44e833310ce1a1424d40c9899e029c48340c78bde018c32482730a45016e02d892680bf23640ab893880b716944f780d480af05ac03e404180fa01ec0e788f30dce00ee44b800112110076324805a803301f44a1804100761a7c00c801d0aae058406380cd01821b9c1718511112e227c130805f00ae1fbc42787c516023264064879d07fd05862ab85d30a261b9c0be8ad1112e2264038c61111e10076017803b053a006402080db0bde155c393866b1daa38fc1158fc68033006400e8c35039e01c200ec02f007600640b98041039e30d4725890505a2244a00cc1bb00821a7c00e80c7039e006200ec03b0082073c373889714420584000801c808301044a1417f893a36ac3b540a78a3212bc37380a7164d010603d838b0076174c34f804102fb05ec3734041839e01020bdc513113e213c52485570e4e30a41308c9910f21604197404180823cfa0b9c063104631da020c9b5007701f44a1869f005e00ec0b985b1008201ec373889f109e225c51089ff005e16c434f85211c36098438a8c99043a05ec47d88ef1b9e299c3ec83f11afa1e142288df10986132c09c8cc882f7225c5108c731239010637388a10eca225c5298a2111e2030449b891b00823bf45e18a2b06720b445338ded0a4a0fc46be87850eae086c09c8e2082e7250c01d816b125e1b9c44f884f113a219c187838b0e0e01ec2908c99128e03544a4416b921223cc267807a82d3305c6bd403b80fa05a401d8c351212250c383891d00f6252416888f282d300ec61a838b1212059e38386e7113a219c4a388db088a25220abc6e508e62272061c5570a26030a01dc8f300f61b9c4508765113a219c44b8a53144200ec000890903761c1c48e815704062b020b0c8ef11ee031c4768ca50ae6344a0abc9611982089c4b189210e523cdc08b875b067211040b0403b91e601ec017803b02ae1c1c1bd82ed04fe17f400a80dd03d233142ea816702d205ac1fc83f71d120a14068832082d717f444786630b91055e1bd82ed0bfa09e45be847d110201ac1b385c901a20fe4142403b84fe0e2c2fe86e5112e227400088671222243451580d5122600ec17c40d59af62d3c0f388b4805f00bc03e400980120352072c00901c9052e0048410827f002422c40418012010209bc0090ccd04d6004816a825b0024735412b801231aa094c0091e5d048e004824e8237002415f411580120af2086c00912f5042e0048b78820f00246cc40fb80123dfa07bc0091ced03d60048df681e7002416d40ef801239ca076c00919b1039e0048f5081c7002409a40e1801203da06dc00901e50336004892c818f002448140c580122342060c009127d02b60048552814b00241b440a3801223aa038c0091231013632184c880971b943938b41112e13bc1b2402f805e251201dc557015900be00d80490036251c025803b00121b9444e8867112e2884528859d005e240c47b88ef013e37b46168414805f00244a786e5113a219c2ce88971442294434f809f005e10544a18ded123900be372889714a628845e1834112422b3c017817b0181012e03d807111e61b9444b80010b3a2944510809f113a219c01d8dff12862f0c20a855b169e1cac1c583630a26075a01dc01b007601260048f10807701ec01d804900e21b9444b869f0376012c01788ef0002073c482402f8dca22744338dff112e2aac2ce8a511442027c4508765005e04341b98adf1346076a017c59d13de37fc20a802f067a1f541cb8ace80971b9444e88670b3a37fc44b8aab14a2288404f804b12390126038804d007601ec17c859d0dca225c5288a21013e227443389ef013a23cc5e0847f020e157c73f872b06da09fc3a1890905da)) (q (ReplayFast.packedGroup 6 0x68671980070e221c4c0788915120e243c5ef819d87da0a620cbcd55006106060c08906832319bc5828bd10622109a0c5c5930ad224241d280ef1146096460c4185920e38cc6d341839492015c4868a5b12c9060652d893a82fb296c71941739cca00020b8cdb102d7146449740cf89da0e0406741698e8605241c0819a82cb000448983bb121d05865118028811b08d40004061811a0842001c007190a1464388821d095e24146e78b270eb2007c3c58821000601820a9c9ed0001053600082e70351051e3728a230ad1050e48a8d5b1251050604d893a80873844021851312ca2484623895e827b3b6400040fd86661c6204ec007121e027c1a14031806201ea04ccd29122d00c64a38031013216c4484891d06de0272018c03100f5033607e80d68063033401889090dca04be52d894a81b30fe432780d4819b00040668031013203640a6835718560be4000802105ca3e6c1b6848b1d52159a06cc0010132242401880cd01b214b421f86e5112e2274510888305f204864a5892f1ae63e6c6548245182e04fc23740d9800215bc25c80eb0a5a1b9421f83f9112e288406a86270e221c4c19884bc81ab000438e85cf032602ba066c03107161b9c52480d9021e015c62f403192120264090812f027a0004097874305ca057401880bd8002008c010814d06ae02f2018c0010dca225c4ff812f02ba0b943a186630a5a00c423181750aaa1c9c33586cd0b8a0acc0278c81125d00c6000852d0cc61b94097815d059e16c47d980311292035428780cc81ab225c3f780a102ea11a42aa841b0e4e13e428c8e80806310fc34f860d0062143c56780d5168100c6000815d05ca05d4234843309123b142118031011a0b1a09ec099026300043a182e502ba2f6c331852d07f2150c7d984db08d2003c21585cf1d8a0ab41e083bf02923eb2097c6e714920e2c02b8942820b00041fc83f70b8a02aa075c001060e05341ab8079020a136c6e180ea8243000404c80d90e86057407e81010cc614b418581750aaa0d6c1c087271d8a00dc335827709ca095412e410180021d0c1728023029a0c9c09084dd1d8903f6000815d05ca2f6c18386630a5a0fe47d984690b0a136a06cc09901ae242417c892f128614844a480cd819a251a05dc00105ca2ebc03986630a5a17241fa80ba81af00041728bdb0a5a0fe4068c3a303110326198876b1afa031e17889bc8187321419186cb1b3d02fe00082e500420d5c6a68c2b04ad015e00380568173001c0c18d168157003c4e3409d93ee1b946ad88971142027451087651b7a35ec6d984531af902761b78ade813301ec4a2894712121b9444b8a51013a2aac2ce8a21013e2274433801d00b20262029c007190a0a846404047895e14646408d2f00a6011a053c00102ba1d0c17281650c4e3c5473f86d281331b9444b8a510b3a288404f889516821c4c6b18333097a0f9c3b586a90a19021e143890d01da2414585813080eb0e9413d407192c232e45c4406f94422444486890f117637fc5558cff145637b409c8b0b07e2172a02bc51308b500ee02b800114420b9417c8f1516f6164c01d871312d6257c4b68333066227bc292816880af244446a844505f2244a01dc001144229441dd897512c6027c00e4013924a248c48289210dc6225c44e8a2110ce1e9c00e40078526000603e88f300f6000402b803b0672004c00386e5159e225c450851f14421d945f78c1100bb26dc033400d85f204fa000c013000e073c01d8339001a1b9444b8a49000222a448a862b18c60be47d1403b923a004e03e807b11e6004c64f80bf00b9006e1bb8cec802723cc038806f002600343738897113e28843cb8bc112963a640328bef134a230446d8011007622743b081971326074c3944013801a01bc0388013029e006c3738897144201d40448323190a24ba00dc013029e017400d800d09be01d4186808880eb00347c34071801a01bc0e78f8680df23cc02e84cf028101ae31f82670e2608645bf402b8ece00aa01dc55f0131004e009807a80532e94037401391e61b8c02e8013193e34b401d401391e6250c009800d0dce225c44f884f113a220c510894b17de2afc460802900d6127c6ef4029805201c2009c9430dce225c00089090dce0e2c048801280e3156c097406f9b4e24ca035cbef17862afc4c98ce31349019e74c8065134d017603d894711e602ac02b815f0f29015e006894a8087243c437890c807f3d2444e88830e4e252c0fa894280270b040e7400d80fa23cc021800d05ae327c00388c10e8609fc55282d3029e3b1401f84a50bfa004c26f84850b3634fc7a2404380fa23cc00681cb00f61b8c44b80010dc60e2c48481cf0186250a020c08300670ccc677402f81861b8a00eca2119c22d7420a40198a2624ca006c00d00820064050807d00f623cc460892f0a322ca200cc01d0032015c006802f0bde0104048803300fa1a7c78c889700f60584038403394d2262c1798b8f172d007600680410d3e01f4033807a803300340178057003201ac3a1801d00860e0c0a4803300ea17bc06c81b5010e31d44e0820d00ba1ad42f2406b805e006402b8041018e052a033c0c911e5010e2f78ec31c7e3f1c06580370812123475885910b321b3407e8662803b01d43a1814f05de3b8400e8033044500762f78ec3006e179c7e384a5036a) (ReplayFast.packedGroup 6 0xb4014803100860b940de858f0dca13b444b8a210e260c8c6cf80c3055e2cac71385c305f203dc0858d9303723f0c0f68a1881570004014804300620424372889d1106225c510800d005a0e2c172808505f202ac3898711064603c42878d9f055e013c0b780bf0662030c09980dd01d703c444b886b03210376473854f1199030e00082e5055e06340ca80e902d608cc14185c505fa3d7a05fc007122a241c4898b6f0cde371c1a140ab805204fa042c001112e28844ff80c303010036000802900860e2c01686e70306038444e8883112e288405f82f90a5a10fc0068b410e26228c07680ef160a2f4423782f080c3001c46a806b068500b60168043015600041728bdb0ca2052a016c0ab02960004016804300c200c401486a30dd2225c510809716821c4c287832301d500b600080070086018406e803100521a8c37480ab0ade12e41c580fd018e3e0c52d897d11ce233431c8085005903f600080dd012e0fe407e8e611a8a3c5a07ec00107f22714075cd9f00020fe44e283f700f213440078027031a07ec15783b9076e35e204bc0011f6617242e78c7b1cc2136c26a800f09060aac1568433012d037600082fb09be0d52055c001008603740de80010052010c01886a301ba189c5a086e5112e2884389832300c203ac328830713da22743b0856f097202ac2e6813702de10fc25e8331042a23545bf88ba81bb00040308307008600c401486a301d61c7406e800109b6135c2e289c881bb03747d983f91e1503760008307001e04143af8ceb09060aac1568399012f162c04b40c78c7a18dc4be406180c21b94014838b030502ae2e18f3080c30004030802900861b94063889714421c4c19180fd000202dc23283f70b8e02aa030c0010052010c37280c71682225c51087130646143c03080dd01fb063479840dd800204140c440c78002189c03080c7031a3ecc1fc8f0b138d031e08280b78002038405f852d0746117c26d807701b9018600080e1017e1c72014c00700021b9444b8a21016e00c402180c700c60e2c07e806100522d043898ba50e86147c28c851d064624e448388d900360cc4016817f117e305417d814f0d721ca2030c0010062010c07e85ef016e06cc34f838b0ba6189c2e483dd02e21d0c271814900020b940308383078105c6372801914ee069a07ec031016e03f45a0850f01ea11e207ec0b70062010c2f786270b923e5407e8035800217bc0b982e5006a00042f785c91f2a06cc05d80611b3e2cac0dc8f7b0ad6041e093821080c300042f785c9138a2abc1fa83b30d1e018476140bb818e005c2f78155017503f62f785c902e61d0c27183810292033c5138026818f00042f7838c816f00040188043053a27142f781730346009a031c5ef02e61a240318c7717b232d469d8d050bd1023e28f80fc8087010c78a808f028e1b945a080f1112e22745108883018e2e0c05b8e0d0cde2c1425c81071b8e2be435284ef1de9031e0218f15011e2d0437280c702e205de28c818082e3023c02180c70dca225c510886b0316051c5288f1513fe2d0428780f1064600c40a9808112960004172841902d600041728d9f055e39a4027816f14322b4c099416b80020b940748bd5090e0d6c0dc8f050561054e00081bb02a607e43944153800e3c546478f430c660672063c001011e010c372889714a2051c19180311bfa0b9409781a91b3e3af4584800f0706397204ecdb50001023e021809d011e284c05bcf1514a228843898b83016e0ca44918cc7123502de487859f02ed023e05b809d00863c543728b41112e147c51087131706023c482803d067605fa05bc09d00863c543738bc7112e2e0c5288a210b263894000850f0972167c446803907ba15bc0c4409d816e010c209816b016e010c372889714a20e2c510809d0062104c28780c701eb0004172815d02ea0e041ad8cac818f3c54372889714421c4c198833314a20e9407a859f159600e457e81b716ba031c3b540b7816e010c78a86e9112e29445e38323025f00044d080a0816f00c4046c5f70119028600082e51e62367c0b7804f026636bc470854f118d027678a85930e2603c4489890f0b3e2bf404e4043816e0be4372894b14b6010c09788d48087000401880b70dca225c51082f90142010c708850f0a3206044a5817d0e260c8c0d88ebd05ce3aec0a983d7024a39747e1860e816f028417c80b70dce225c5108170816f028417c81970dca22843b2889714421a7c30680310ba605ec48481990dca225c51080b68333006c287851d02a6230448e894511b60dbc194819882f7227c4278e95021e250c123817b0a2637b464c88788357241c5e7890e8333291467f86e0825f001c045890e8143000400380a1025e020401886e5112e28841c582f905ca10644a5806502fa2d04389851f06460abc0cc820914b60d0a097c0a10dca225c5108a5105f206ec0d5812f034106ae01881a5800205b46e882251b6a1a4c012842f0c4a34ec0ff83a10299028617c80a10c4e069437488971442369c49741a580020694050c2f9035602844978bc9128906ae01881ab035a00c434f838b05f2174c372817b128506b600082e517b61a243a181c102ba098c7dc84fd1ee207fc013800f086618920d5c0010bee09fc22a8db4834f05ec49940198a3200620d2c64b0c9a27140d1c0791b3d))) (q (q (ReplayFast.packedGroup 6 0x23a01ac001000a000c1658009136a04c40e08bdb0dc6225c5288a21003a19340d6401d805a04d443e80a08013001400182cb003a0024031814b000202ec2f78173006a198c32a853b06ae02cc0368d9f05722cac1c181ed1f2606e2004c07b003a00144da838b00060b2c01b826300221b8c44b89090086288402c8a4505f2002202cc00106da39a450c4037803a00141c5869f00060b2c04886e3112e29245108041006e1cac00089b5002e055403980e90d1e2f5402c8f2d1baa1a6c037c2f90ae10166000807317aa03a47b880010aaa01a4782840907523ae4056869a806f000400182cb01d20db42b38a19036a00dc44040418c22015c499403788122884235800305960ea41ed840305f210fc0b282f105e90076000800500060b2c5ed801d053a14b200ec005000601ec4da8037003a004201bc001136a0b2c5ed80e917aa01dc4d083a11ee20c8c50b86e31e5a225c5108f3b1e4100b605182df0189007600086e3112e02ac1c582cb00860eec17c80138bc62392002c02d00063a0c03d802d003a00dc0dd8013005a1a7c00182cb012204f44a3808f0dc6225c0028945000e299c3e68a2114a21674555890906de0ca4592892f030e373c1f68113012a0c62002c0070dc6227443388970f9a28844ff8a51120a248c48d859d139a18cc3d3824513de105421c8c17000a05643958113063d00e646382dd124500de01680130002058c00e402991920b74492401d800600dc48e4013805a004c7418002802701ec00e8001005200b42a8800d80021b8c44b889d113e29245108867109e004c0068ebf134100a601c801d800200b43718897144201c47ec801d0cf601d45428948803b1b8c44b8a21050e227c427889d10ce167432186411bfe27bc043801d1285004e001801305ba01bc01488c48073000401680030aa200c4009803785ba2302018c00113420c8c3718897144200c2016c07b006e016434f8003005a02d4047402d807201640018037005a04c40558041128d00e6000802d006e1a7c04881c1011d00de0008059005a000c165815d02021b8c44b8a51144200e401b807f0cc614b47a2830b0cd628940ba407f800205743a1807f014e020a01cc0030596014409880ab026212e42b782f9026a2dec2c980390e2502ae47082df118d00de000805102021d0c13b827d015613b4013819b02d20ec401b82fd1dba06e2028c00102ba1d0c0a78ee10156165c18584ed138a09f402840ab86b6063a020c9090dc6225c44e8a2110ce0102047c09b125d016601680ab00020b3c13f80a700b20004167827f014e05743a18db5087e2424371889714421c4c047801b06460cc43b58bbd099a0db4394866b182a0e9c4a440ab805a0004167827f014e05743a180ab0dc6225c51087110e26143c191817501721332041c89714421c4c191808281730d6c76240ab80020b3c13f80a70ade12e46da86e3087e225c51087110e2612f4198821912223f7c48740838daa372c1df40598dc6225c44e8a2110ce1c446d3851f120e24d40418936801b28844af890d00660032016c943005a0e2c37180439492015a016c04307161a7c00180590b62035c3718897144202ac008890905f22524088802d016b0b7c46d40ab8002010c02c80d70dc6055400b85b107161a7c048807305f214b421f8909128600b644b8a2119c22d74055855908f200b2055c3090e4e1484740405980861b8c01dc897113a219c1c5803a8087250c00082cf00060b2c021805912121b8c17c889714423c540048af1145624da02cc0011b6a0e8c05a4043800e06ec1c5800301220b843f187e50fd61b8c3d48897113e2884427890916ba338409d8a590b5e0fc44d286850f4e25aa018c0590e2500b638880c90e2900a65ae8a2119c223244638a2b0a91004646f82df11890036041896080133c5467085930e26228c292833116ba0022001c00300f500263b58c171379000e0008031008600a400486e7112e288400881810a321c4400686270212050c31e8c930c1a321410e87ef14b600b4001401180520024373889d1106225c510800d0022383405f87130ade0be45c1866f17a22c141d5811708de28e465f40118052002437388a10eca225c3e68a21001a0be464980c71f061c3c0f182451e3e0dbc1c88c1104160e4a004c0310086018c0a58043005200c4031800d015602fc5e3832300ce004400080091e0e198a008cbc70dce225c510871101e2227c3cb889d102a1d84018804300c600345c18895017e15bc34f85b1018636f42bb88d7117a246c0088529134a1dbc3e888270f5e342c05c84bb0b5a071a061c0f10bde1a7c482890711aa22ec19d8529003e20a468583dd0982173413a816f071e387a004c0010bde06cc5a98f95001102fe0068ac5050d02ae0008043005200c42f781b300c605cc006862702122d4c7ca80ab001317bc0b984ed18ea2d4c29b8381019e06e401383f5001102ae06d8f5c80cf14fc000402d8dca22843b2800d14b6241446a89b704d621845548066805300b437280291296296c484402d8052010c0188063029500a617c8029001a3ef2014c0010062010c2f7817300c60a740138079073a136c1fb86e7112e2884014818d1b86374c63a402987a20d9c21d81b91ef6049c7d2400d805200b43738897144202ac313871102ee02ac0008627001a) (ReplayFast.packedGroup 6 0x2514497851915850036001800d0e0e04fa010c03301220082016c049125e00b402e843480eb251c0af8948805b00b4019404980920244019405d801a000c3838f72809f2aa402e403380ea004c00c800d00661b8c54d8897113e0c8c4ff884f008e3a54087804f0e4a320462a407580060214191806100420fe41298074809300340244007800e022a000ca8700010286615800081330b140004097823a000204ac39f000102462838000811f107400040899b3e0002043cf31000102164d08000801f003c000408382da0002040c34f000101fe71c800080f3001c1a140778c1e000203ac189000101ce3f6800080e3034c000406f9d760002036cebd000101a6713800080c7001c73e40619b1e000202dc351000101666c8800080ab2e84000405385ca0002028c0790001013615a8000808f0ac40004041868e000201fc195000100ee0c68000806f064c000403585ce0002019c2e90001003603d8013001a0004001869f012214c432a808f13420c8c12983ca805b0054371889d10ce15bc0018707005a3d6c4a3837306e21b8c44e886700633c944a487270eb632fa016c003061e008e02d8924801b01ec006869f0026005c0008077074226841168eae801b000c00980210c2a0032010c0010006268419187071e71005e048808e802b000400b80031afe030400a82fb068e0ac402782ff002609a40724015800200840018269002a008400180e100020bec1a3837b06a202241df814504920c8420381cf0562002c03440218002000c6bf892f002e0bec1a3830f0dc6225c52889ff039e046c02782b702de02a4086401b93fe28840294017800200540018d7f125e0e2c0488013028214642578003061e1b8c5ad889707d227fc51080530c7e369a00ac07b0002000c00b8d7f012209a400a401780f600040018347012235fc17d8317002b1b8c44b8a490d3e0e2c0208013839e000a006c1610dc5001600083151bca2c32001c00300263a0c000801300060b2c0068017000a064c71c8c2b0a7e039c07f8029014a364c114801507f6078437187ed033e22740a880f8802f00040018013001a0b2c00281931c7230ac079875f00f2005400784f301490016000800300260034002801703623af475d8389024a397420580551f79005e09182dd025100360008013001a06c475e8ebb0712096c2f68f63002e01ec000800500c5005e00083a1134204b4767400d8002004c002800d006a064c71c80f3009e173c1ee86e301322a4c2578909129601ec01081d6801b000400982a502c601ec0068030802700140018037002e00cc00d86e3005a296c17c80130043225c5108ca90c562ecc0758b48803b236416f88be8037000c45d82df11a9005e03d801b003a008c00b8037000a000c165802101d22f5401d814f007e011c04286e2808f0c2c1ad82fd037100fe7828e311f4d00ee00182cb004203a4235801b003a00144a58005087e005c1c586e3112e060c4848a2119520be44978245182e0ed2010c01b003a005c02c401d800214b401082328037005c01b80050006006c01680ab0dc6225c510801d00761e9c019863b15860c5407581d68067233416f88e6803b00143718897144227fc44a81850302369c3d3863b008e026a00dc07b006a000c16580e908d6024400280170dc6225c510801d030a060400d809a803b005c00280370dc6225c510803500060b2c074846b003a00cc5ef803b048a32a460b803e8077000c16582f902c900ce002894a803b1b8c44e8883112e294449d82f911b224d431d89391e860eac0df8b02803700cc6b5801b08ba264c49a804d00a1005e0008037000a000c1658017005a2f6c00e852d07f200ec2a186e3112e2274510888300c201b40a58651012d01b6000826317b614b41fc84db001e0e6461084091d8a084424b8ca11d1a06e2030c00507f210fc05780d912123e6c6b9894b06ee0dd465480fb062a11bc19989a68077000400e8003059600dc00b8bdb0a5a0fe4016838b00221b8c02180d0803b00dc0018017005a0e2c00280ab0dc6225c44e8a5114421d8400e82f9129618ec56183150a3e147452d80611175005e03d800100060b2c01b8005002e01b401d807705660654756838b0dc6060c00080b707f208ca036c001029e376a01dc07b0002001401b80030596020403b803b000210647b8403b800a0e2c01b86e3030600ea028c7a70e2200cc6eb403780f600040288005006e018e29f86e3112e294475e89ff037628840d0836d0e52252c52d82f90b2615a47a1852b02a500de00080511d7a0e0c584853f006e001400182cb00c606940d48e5d03a23f0c1588505064605bc18a811480c7058c000405180f6000402880351856271402cc43f000a1b8c44b889d010a288444182f902422422028c001006a30ac4e28357064600141fc80d50c4e0c5403d4037800200dc0028ebd06da252c74a803f97a2075a01bc00503760e2c371803f02563e640c182f8806b001402440098d1e128c36840058006002416580051d0600042fb81b11c5e3af2004c001000a000c16580090e86057401a80370bde05cc05e80270cc6040c36681750d1e041c7614037806a00140018009136a014401680ab0dc6225c44a89ff1442016401b81ab05be1e9c02388d880b301bc07a4051806a000c16580090122014403d80378d3e)) (q (ReplayFast.packedGroup 5 0x3acc7e18201077a0c8408c800a804b000c2f7829d02e6016c01340239b8e01e2003c00700c5007e0228dc9009d007628c8c851b4e059c51f40098012006e00a80751295005e492892702be24a2004c015002e00243728003061e00744a489470dca2a3c44b8a211b9e227443385a51af627bc1b9801a803b2274433802280370fc44c9849d16822f1c294843c802f24bc00180050002005400486e5002e00740228947129219ec00d40178006001400080150012005c2b7801d128e1b9444e886714ce25246bd83730061005e48e89470dca005c44f88a10eca213c44b8a211492007c4a14021804a00fc02c401f94ce28ac09c8ded0b6900760068003061e055c4924001806e17f400084e10cc60144038401b913a219c533849b0125005e00688c080130e2c00180090d3e073c007c6e5112e28844ff8003061e14642578c8501362d0451f8a3308a2018a004c003000a0e2c02a801500720334098894300861b92003c4af02b5001603d800d0012003c37188971442001400b8593002614640034017800a0024006800f0c1a004c00b8007803a24d4003893a800b001400486e3112e2884006800300de01b40a683871cba3f0c00a8569064601da007c00f003e003c00980151e2a00240068003061e0c143728b41028e225c28f851d14a2006c19d804f1295007e00680030082014c043837b14d6285c16a400f802a3c54002800d000600d4037806d029a0e1c72e800f0952011a004c0151e2a00240068003061e007c18286e51682225c5288a210e2603c4009851d0042006e46b89230036249a010c33b0ed600f44a4401f811a0012004c02d00060104002801500121b8c44b8a51025d006e0bc80788013000c020800d0bee023c04e808104fe020c004809706fa1d0c21b83c6800b004c00a8f15000a003400d8305004200cc3748b41178e225c44e851d0a3e0cec433876b003e00f44ba401b80260e2c00a8b7b1e2a000c18786e3062a225c5288a2110d6164c28e851f003500e60068003061e007402f893680670014006830512461ba444b8a5114422dec78a8003061e2d0418a809f15fa00ae0788078803f2aa420a4017895e1464001830f0dc6005c54d8b5b112e0cf419d89ff14421fbc640871108a2007c3ac88210f42300c1e6802a805b24bc1c58013002f1b8c44b8a210a32005c388401b80f2027c107896b12da3c6c55d4017895e1464001830f0dc62a6c5ad8897043a114400d4005802a2dec00b8035000a2512010cb7b001a25b478d80390095005e78a80158e0e000a006c07b005a008400b8067001a004c00a892f1d0636fa003c00711b1005e0098021002e) (q (ReplayFast.packedGroup 4 0x340018029060a004c00580e300120014050832300fe003403980cb023e006454d400b800a0b2c006813d0609002607c801702be0b74466400385960034034800300820154023805b1b263f0c04c4001800e0b2c002800d000600040098009012a0c1400a800a8013006c000c007000a0034001830f00020c140588131002200bc06b4007802a004c004800f003e001a007c0090042004c00a86e5000a225c51089ff0b621a7c00780450056007449c400f801e246a004c0210026005437280050012225c5108a490046019c012801f808a1b9444b8a21003e00ac4be40258dca22743b0889714420034001830f124e22f446b80251251008e2f78173053a009c06f80030002008c4a4802b807a05fc24e8cfc8047000c030802700a201340b7800d117a235c02b89db1242067c73085eb091e3d8c26d4021802600541c580210056001e01880650dca227444188971442000c187800717662d2433780f1004500c6007893a800f1b9444b8a21001a000c187897d119624e40328c85000e369a016c00300820034029805b011201a418e8a6a805700840048005002a17bc0b9800300820034029837b011201a459583c6804b01945d98b4900d600aa010c0050012000c0098015004a002e41c804100a60dec02d8089010e008453584970076) (ReplayFast.packedGroup 0 0x1f403d8005001a001c16580010006025401683048007000400382cb000a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u36 := (R (R (R Z4103 u43 43) u100 100) u107 107)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1053 u69 69),(R Z1744 u66 66),Z2691⟩,⟨⟨(R Z473 u66 66),Z3828,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1210 u72 72),(R u71 Z1991 71),(R u63 Z2821 63)⟩,⟨⟨(R u70 Z677 70),Z4060,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,(R Z2302 u61 61),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R Z868 u2 2),Z4160,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u91 Z1565 91),Z2468,Z3390⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3670,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),Z1860,(R Z2726 u61 61)⟩,⟨⟨Z555,Z3864,Z555,Z555⟩,(R Z1292 u58 58),(R Z2035 u8 8),Z2862⟩,⟨⟨(R u71 Z723 71),Z4094,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1475 u89 89),Z2341,(R u125 Z3194 125)⟩,⟨Z902,Z1618,(R u57 Z2496 57),Z3446⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3754,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),(R u6 Z1909 6),Z2770⟩,⟨⟨Z580,(R (R Z4022 u43 43) u107 107),Z580,Z580⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2135,Z2898⟩,⟨⟨Z766,(R (R Z4123 u43 43) u107 107),Z766,Z766⟩,Z1500,Z2365,Z3309⟩,⟨Z965,Z1636,Z2579,Z3514⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3784,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1168,(R u70 Z1947 70),Z2800⟩,⟨⟨(R u6 Z635 6),Z4041,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1396 u27 27),Z2265,Z3052⟩,⟨⟨(R u1 Z806 1),Z4141,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1526,(R Z2404 u43 43),Z3335⟩,⟨Z998,(R u36 Z1695 36),Z2627,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,Z1784,(R Z2698 u100 100)⟩,⟨⟨(R u91 Z503 91),Z3833,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u57 Z1223 57),(R u71 Z1999 71),Z2833⟩,⟨⟨(R u7 Z688 7),(R (R Z4080 u43 43) u107 107),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1420,(R u125 Z2318 125),(R u125 (R u121 Z3150 121) 125)⟩,⟨Z876,(R Z1584 u127 127),Z2476,Z3415⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3696,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),(R Z1875 u5 5),Z2754⟩,⟨⟨Z562,Z3874,Z562,Z562⟩,Z1306,(R (R Z2059 u72 72) u100 100),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z732 71),Z4098,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,Z2346,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u91 Z926 91),Z1622,(R u57 Z2503 57),Z3473⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3759,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R u6 Z1918 6),Z2780⟩,⟨⟨(R Z601 u5 5),Z4026,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R Z2142 u58 58),Z2903⟩,⟨⟨Z775,(R (R Z4127 u43 43) u107 107),Z775,Z775⟩,Z1509,Z2369,(R Z3313 u127 127)⟩,⟨(R Z976 u52 52),Z1640,(R (R Z2588 u113 113) u122 122),Z3522⟩⟩,⟨⟨⟨Z450,Z3801,Z450,Z450⟩,Z1178,Z1952,Z2804⟩,⟨⟨(R u6 Z647 6),Z4045,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1404 91),(R (R Z2273 u100 100) u107 107),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z824 65),Z4145,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1531,(R (R Z2431 u107 107) u127 127),Z3351⟩,⟨Z1002,(R u36 Z1704 36),(R Z2643 u113 113),Z3585⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3653,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u6 Z1067 6),(R u36 Z1812 36),Z2706⟩,⟨⟨Z527,Z3840,Z527,Z527⟩,(R u57 Z1235 57),(R u71 Z2004 71),Z2839⟩,⟨⟨(R u7 Z700 7),Z4084,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1430,Z2330,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z884,(R Z1609 u64 64),Z2482,Z3427⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3713,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),Z1883,Z2758⟩,⟨⟨Z569,Z3878,Z569,Z569⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2072 57),Z2887⟩,⟨⟨Z749,Z4114,Z749,Z749⟩,Z1490,Z2356,Z3301⟩,⟨(R u91 Z933 91),Z1627,Z2541,Z3495⟩⟩,⟨⟨⟨Z424,Z3763,Z424,Z424⟩,(R u71 Z1148 71),(R u6 Z1924 6),Z2786⟩,⟨⟨Z612,Z4030,Z612,Z612⟩,Z1388,Z2158,Z2908⟩,⟨⟨(R Z786 u72 72),Z4132,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1513,Z2377,Z3319⟩,⟨Z980,(R u1 Z1650 1),(R Z2593 u122 122),Z3546⟩⟩,⟨⟨⟨Z457,Z3816,Z457,Z457⟩,(R Z1187 u8 8),(R u7 Z1968 7),(R u63 Z2811 63)⟩,⟨⟨(R u6 Z653 6),Z4052,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1408 91),Z2280,Z3097⟩,⟨⟨Z847,Z4150,Z847,Z847⟩,(R u63 Z1543 63),Z2437,Z3376⟩,⟨Z1013,(R Z1718 u2 2),Z2675,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3661,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1074 6),(R (R (R u36 Z1825 36) u44 44) u52 52),(R Z2721 u61 61)⟩,⟨⟨(R Z551 u44 44),Z3860,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1280,(R u36 Z2022 36),(R Z2854 u127 127)⟩,⟨⟨(R u71 Z714 71),Z4088,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1451 u61 61),Z2335,(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z894 u66 66),Z1614,Z2486,Z3439⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3737,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1118 7),(R Z1900 u69 69),Z2762⟩,⟨⟨Z576,Z4016,Z576,Z576⟩,(R u91 Z1353 91),Z2117,Z2892⟩,⟨⟨Z758,Z4118,Z758,Z758⟩,Z1494,Z2360,Z3305⟩,⟨(R Z947 u67 67),Z1631,(R (R Z2562 u52 52) u58 58),Z3508⟩⟩,⟨⟨⟨Z433,Z3776,Z433,Z433⟩,(R u71 Z1155 71),(R u70 Z1940 70),Z2793⟩,⟨⟨(R Z627 u69 69),Z4037,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1392,(R (R Z2167 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z798 1),Z4136,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1520,(R u63 Z2390 63),Z3325⟩,⟨Z988,(R u65 Z1679 65),(R (R Z2616 u52 52) u59 59),Z3564⟩⟩,⟨⟨⟨Z466,Z3824,Z466,Z466⟩,Z1200,(R u7 Z1977 7),(R u63 Z2815 63)⟩,⟨⟨(R u70 Z670 70),Z4056,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,(R Z2297 u61 61),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z858,Z4155,Z858,Z858⟩,(R Z1555 u27 27),(R Z2459 u64 64),Z3384⟩,⟨(R Z1027 u5 5),Z1736,Z2682,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1054 u69 69),(R (R Z1745 u66 66) u100 100),(R Z2694 u100 100)⟩,⟨⟨Z474,Z3829,Z474,Z474⟩,(R Z1212 u72 72),(R u71 Z1993 71),(R u63 Z2823 63)⟩,⟨⟨(R u70 Z679 70),Z4061,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,(R u125 Z2305 125),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R Z870 u2 2),Z4162,(R Z870 u2 2),(R Z870 u2 2)⟩,(R u91 Z1566 91),Z2472,Z3408⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3680,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),Z1866,(R u125 Z2735 125)⟩,⟨⟨Z556,Z3866,Z556,Z556⟩,(R Z1293 u58 58),Z2040,Z2863⟩,⟨⟨(R u71 Z726 71),Z4095,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2342,(R Z3210 u122 122)⟩,⟨Z905,Z1619,(R u57 Z2497 57),Z3469⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3756,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1127 7),(R u6 Z1912 6),Z2771⟩,⟨⟨Z590,Z4023,Z590,Z590⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R Z2138 u44 44) u58 58),Z2900⟩,⟨⟨Z769,(R (R Z4124 u43 43) u107 107),Z769,Z769⟩,Z1502,Z2366,Z3310⟩,⟨(R Z973 u52 52),Z1637,Z2580,Z3517⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3786,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1172,(R u70 Z1949 70),Z2801⟩,⟨⟨(R u6 Z638 6),Z4042,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1400 u27 27),Z2268,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4142,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1528,Z2410,Z3337⟩,⟨Z999,(R u36 Z1696 36),Z2630,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1060 6),(R (R (R Z1794 u67 67) u100 100) u107 107),(R Z2699 u100 100)⟩,⟨⟨(R u91 Z506 91),Z3835,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 Z1225 57),(R u71 Z2000 71),Z2835⟩,⟨⟨(R u7 Z691 7),Z4081,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,(R u125 Z2322 125),(R (R u125 Z3155 125) u127 127)⟩,⟨Z878,Z1587,Z2478,Z3417⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3708,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1099 70),Z1879,Z2755⟩,⟨⟨Z565,Z3875,Z565,Z565⟩,Z1309,(R (R Z2060 u72 72) u100 100),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z739,Z4099,Z739,Z739⟩,Z1486,Z2348,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z928,Z1623,(R u57 Z2505 57),Z3477⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3760,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),(R u6 Z1920 6),Z2782⟩,⟨⟨(R Z602 u5 5),Z4027,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,(R (R Z2143 u44 44) u58 58),Z2904⟩,⟨⟨Z777,(R (R Z4128 u43 43) u107 107),Z777,Z777⟩,Z1510,Z2371,(R Z3314 u127 127)⟩,⟨(R Z977 u52 52),(R u1 Z1644 1),(R (R Z2589 u113 113) u122 122),Z3524⟩⟩,⟨⟨⟨Z451,Z3803,Z451,Z451⟩,Z1181,Z1958,Z2806⟩,⟨⟨(R u6 Z648 6),Z4046,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1405 91),(R (R Z2274 u100 100) u107 107),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4147,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1532,(R (R Z2433 u107 107) u127 127),Z3372⟩,⟨Z1003,(R u36 Z1705 36),(R (R Z2644 u113 113) u123 123),Z3586⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3654,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1069 6),(R (R u36 Z1822 36) u52 52),Z2707⟩,⟨⟨Z538,Z3854,Z538,Z538⟩,Z1269,Z2005,Z2844⟩,⟨⟨(R u7 Z701 7),Z4085,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1431,Z2332,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z886,(R Z1610 u64 64),Z2483,Z3433⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3715,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,Z1884,Z2759⟩,⟨⟨Z572,Z3879,Z572,Z572⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2074 57),Z2888⟩,⟨⟨Z751,Z4115,Z751,Z751⟩,Z1491,Z2357,Z3302⟩,⟨(R u91 Z935 91),Z1628,Z2548,Z3500⟩⟩,⟨⟨⟨Z425,Z3764,Z425,Z425⟩,(R u71 Z1150 71),(R u6 Z1925 6),Z2790⟩,⟨⟨Z613,Z4032,Z613,Z613⟩,Z1389,Z2161,Z2909⟩,⟨⟨(R Z787 u72 72),Z4133,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1514,Z2381,Z3320⟩,⟨Z981,(R u1 Z1659 1),Z2594,Z3547⟩⟩,⟨⟨⟨Z459,Z3817,Z459,Z459⟩,Z1194,(R u7 Z1973 7),Z2812⟩,⟨⟨(R u70 Z661 70),(R (R Z4053 u43 43) u107 107),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1409 91),Z2283,Z3098⟩,⟨⟨Z849,Z4151,Z849,Z849⟩,(R u63 Z1544 63),Z2439,Z3378⟩,⟨Z1019,Z1724,Z2677,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3663,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1076 6),Z1852,(R Z2722 u61 61)⟩,⟨⟨(R Z552 u44 44),Z3861,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1283,(R u36 Z2023 36),(R Z2856 u127 127)⟩,⟨⟨(R u71 Z717 71),Z4091,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1452 u61 61),Z2336,(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z895 u66 66),Z1615,Z2487,Z3441⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3742,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1120 7),(R Z1901 u69 69),Z2764⟩,⟨⟨Z577,Z4018,Z577,Z577⟩,(R u91 Z1354 91),Z2122,Z2894⟩,⟨⟨(R Z760 u8 8),Z4119,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1496,Z2361,Z3306⟩,⟨Z951,Z1632,(R (R Z2563 u52 52) u58 58),Z3509⟩⟩,⟨⟨⟨Z434,Z3778,Z434,Z434⟩,(R u71 Z1156 71),(R u70 Z1941 70),Z2794⟩,⟨⟨(R Z628 u69 69),(R (R Z4038 u43 43) u107 107),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1393,(R (R Z2168 u105 105) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z800 1),Z4137,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1522,(R u63 Z2392 63),Z3328⟩,⟨Z990,(R (R Z1687 u105 105) u113 113),(R (R Z2618 u52 52) u59 59),Z3566⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3825,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1202,(R u7 Z1978 7),(R u63 Z2817 63)⟩,⟨⟨(R u70 Z673 70),Z4057,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,(R Z2299 u61 61),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z860,Z4156,Z860,Z860⟩,(R u91 Z1561 91),(R (R Z2460 u44 44) u64 64),Z3385⟩,⟨Z1037,(R (R Z1741 u66 66) u100 100),Z2684,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3617,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1055 u69 69),(R u36 Z1749 36),(R Z2696 u100 100)⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,(R Z1213 u72 72),(R u71 Z1994 71),(R u63 Z2824 63)⟩,⟨⟨Z682,Z4077,Z682,Z682⟩,Z1418,(R u125 Z2312 125),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z873,Z4163,Z873,Z873⟩,(R u91 Z1571 91),Z2473,Z3412⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3689,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),Z1869,(R Z2749 u113 113)⟩,⟨⟨Z557,Z3868,Z557,Z557⟩,(R Z1294 u58 58),Z2045,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4096,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1482,Z2343,(R u63 Z3231 63)⟩,⟨(R (R Z919 u3 3) u27 27),Z1620,(R u57 Z2499 57),Z3470⟩⟩,⟨⟨⟨Z391,Z3757,Z391,Z391⟩,(R u7 Z1129 7),(R u6 Z1914 6),Z2776⟩,⟨⟨Z596,Z4024,Z596,Z596⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R Z2140 u44 44) u58 58),Z2901⟩,⟨⟨Z771,(R (R Z4125 u43 43) u107 107),Z771,Z771⟩,Z1505,Z2367,(R Z3311 u127 127)⟩,⟨(R Z974 u52 52),Z1638,Z2583,Z3519⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3787,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1174,(R u70 Z1950 70),Z2802⟩,⟨⟨(R u6 Z642 6),Z4043,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1402 91),(R (R Z2270 u100 100) u107 107),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z814,Z4143,Z814,Z814⟩,Z1529,Z2412,Z3339⟩,⟨Z1000,Z1698,(R (R Z2641 u113 113) u123 123),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3635,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),(R (R (R Z1796 u67 67) u100 100) u107 107),Z2700⟩,⟨⟨(R u91 Z512 91),Z3837,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u57 Z1226 57),(R u71 Z2002 71),Z2836⟩,⟨⟨(R u7 Z694 7),Z4082,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1427,(R Z2324 u105 105),Z3158⟩,⟨Z880,Z1590,Z2479,Z3424⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3710,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1100 70),Z1880,Z2756⟩,⟨⟨Z566,Z3876,Z566,Z566⟩,Z1312,(R (R Z2063 u72 72) u100 100),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z745,Z4100,Z745,Z745⟩,Z1487,Z2351,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨(R u91 Z929 91),Z1624,(R u57 Z2506 57),Z3483⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3761,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1144 71),(R u6 Z1921 6),Z2783⟩,⟨⟨Z607,Z4028,Z607,Z607⟩,Z1386,Z2154,Z2906⟩,⟨⟨Z781,(R (R Z4129 u43 43) u107 107),Z781,Z781⟩,Z1511,Z2372,Z3317⟩,⟨Z978,(R u1 Z1647 1),(R (R Z2591 u113 113) u122 122),Z3531⟩⟩,⟨⟨⟨Z453,Z3805,Z453,Z453⟩,(R Z1184 u8 8),(R u7 Z1965 7),Z2807⟩,⟨⟨(R u6 Z650 6),Z4049,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1406 91),Z2276,Z3095⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4148,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1534,(R (R Z2434 u107 107) u127 127),Z3373⟩,⟨Z1004,(R u36 Z1707 36),(R (R Z2646 u113 113) u123 123),Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3656,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1071 6),(R (R (R u36 Z1823 36) u44 44) u52 52),Z2712⟩,⟨⟨(R Z549 u44 44),Z3858,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1274,Z2011,Z2845⟩,⟨⟨(R u7 Z703 7),Z4086,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1440,Z2333,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z889,(R Z1612 u64 64),Z2484,Z3434⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3733,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),Z1889,Z2760⟩,⟨⟨Z574,Z3881,Z574,Z574⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2081 57),Z2889⟩,⟨⟨Z752,Z4116,Z752,Z752⟩,Z1492,Z2358,Z3303⟩,⟨(R u91 Z939 91),Z1629,Z2551,Z3501⟩⟩,⟨⟨⟨Z427,Z3767,Z427,Z427⟩,(R u71 Z1152 71),(R u70 Z1935 70),Z2791⟩,⟨⟨Z618,Z4034,Z618,Z618⟩,Z1390,(R (R Z2164 u105 105) u122 122),Z2910⟩,⟨⟨(R Z789 u72 72),Z4134,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1518,Z2382,Z3321⟩,⟨Z984,(R u65 Z1670 65),Z2607,Z3550⟩⟩,⟨⟨⟨Z460,Z3818,Z460,Z460⟩,Z1196,(R u7 Z1974 7),Z2813⟩,⟨⟨(R u70 Z664 70),Z4054,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1410 91),Z2287,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z854,Z4153,Z854,Z854⟩,(R u63 Z1549 63),(R (R Z2456 u44 44) u64 64),Z3380⟩,⟨Z1022,Z1725,Z2678,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3666,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),Z1857,(R Z2724 u61 61)⟩,⟨⟨(R Z553 u44 44),Z3862,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1286,Z2025,(R Z2858 u127 127)⟩,⟨⟨(R u71 Z720 71),(R (R Z4092 u43 43) u107 107),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1453 u61 61),Z2337,(R u125 Z3186 125)⟩,⟨(R Z896 u66 66),Z1616,(R u57 Z2490 57),Z3443⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3746,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1122 7),(R Z1903 u69 69),Z2767⟩,⟨⟨Z578,Z4019,Z578,Z578⟩,(R u91 Z1356 91),Z2124,Z2896⟩,⟨⟨(R Z761 u8 8),Z4120,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1497,Z2362,Z3307⟩,⟨Z956,Z1634,(R (R Z2565 u52 52) u58 58),Z3510⟩⟩,⟨⟨⟨Z437,Z3780,Z437,Z437⟩,Z1158,(R u70 Z1944 70),Z2796⟩,⟨⟨(R Z631 u69 69),Z4039,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1394,Z2261,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z802 1),Z4138,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1523,(R u63 Z2396 63),Z3331⟩,⟨Z992,Z1693,(R (R Z2619 u52 52) u59 59),Z3568⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3826,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1204,Z1979,Z2819⟩,⟨⟨(R u70 Z674 70),Z4058,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1414,(R Z2300 u61 61),(R Z3104 u122 122)⟩,⟨⟨Z863,Z4158,Z863,Z863⟩,Z1562,(R (R Z2461 u44 44) u64 64),Z3386⟩,⟨Z1045,(R (R Z1742 u66 66) u100 100),Z2686,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3619,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1056 u69 69),(R u36 Z1752 36),(R Z2697 u100 100)⟩,⟨⟨(R (R (R Z500 u3 3) u27 27) u43 43),Z3831,(R (R (R Z500 u3 3) u27 27) u43 43),(R (R (R Z500 u3 3) u27 27) u43 43)⟩,(R Z1214 u72 72),(R u71 Z1997 71),Z2829⟩,⟨⟨Z686,Z4079,Z686,Z686⟩,Z1419,(R u125 Z2316 125),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z875,Z4165,Z875,Z875⟩,(R u91 Z1572 91),Z2474,Z3413⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3690,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1095 70),(R Z1874 u5 5),Z2753⟩,⟨⟨Z560,Z3873,Z560,Z560⟩,(R Z1295 u58 58),Z2051,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4097,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1483,Z2345,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R (R Z924 u3 3) u27 27),Z1621,(R u57 Z2502 57),Z3472⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3758,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),(R u6 Z1915 6),Z2777⟩,⟨⟨Z599,Z4025,Z599,Z599⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2141 u44 44) u58 58),Z2902⟩,⟨⟨Z772,(R (R Z4126 u43 43) u107 107),Z772,Z772⟩,Z1508,Z2368,(R Z3312 u127 127)⟩,⟨(R Z975 u52 52),Z1639,Z2586,Z3521⟩⟩,⟨⟨⟨Z448,Z3789,Z448,Z448⟩,Z1176,(R u70 Z1951 70),Z2803⟩,⟨⟨(R u6 Z644 6),Z4044,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1403 91),(R (R Z2271 u100 100) u107 107),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4144,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1530,(R (R Z2429 u107 107) u127 127),Z3341⟩,⟨Z1001,Z1701,(R (R Z2642 u113 113) u123 123),Z3583⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3652,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1065 6),(R u36 Z1800 36),Z2704⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3839,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u57 Z1234 57),(R u71 Z2003 71),Z2838⟩,⟨⟨(R u7 Z695 7),Z4083,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,Z2329,Z3178⟩,⟨Z882,Z1601,Z2480,Z3425⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3712,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1102 70),Z1881,Z2757⟩,⟨⟨Z568,Z3877,Z568,Z568⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2070 57),Z2886⟩,⟨⟨Z746,(R (R Z4113 u43 43) u107 107),Z746,Z746⟩,Z1488,Z2355,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨Z931,Z1625,Z2511,Z3491⟩⟩,⟨⟨⟨Z421,Z3762,Z421,Z421⟩,(R u71 Z1146 71),(R u6 Z1923 6),Z2785⟩,⟨⟨Z610,Z4029,Z610,Z610⟩,Z1387,Z2156,Z2907⟩,⟨⟨Z784,(R (R Z4130 u43 43) u107 107),Z784,Z784⟩,Z1512,Z2374,Z3318⟩,⟨Z979,(R u1 Z1649 1),(R (R Z2592 u113 113) u122 122),Z3545⟩⟩,⟨⟨⟨Z454,Z3806,Z454,Z454⟩,(R Z1186 u8 8),(R u7 Z1967 7),(R u63 Z2808 63)⟩,⟨⟨(R u6 Z651 6),Z4050,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1407 91),Z2278,Z3096⟩,⟨⟨Z845,Z4149,Z845,Z845⟩,(R u63 Z1538 63),Z2435,Z3375⟩,⟨Z1009,Z1710,Z2674,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3658,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1073 6),(R (R (R u36 Z1824 36) u44 44) u52 52),Z2713⟩,⟨⟨(R Z550 u44 44),Z3859,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1277,Z2019,(R Z2853 u127 127)⟩,⟨⟨(R u7 Z706 7),Z4087,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1450 u61 61),Z2334,(R (R Z3182 u61 61) u64 64)⟩,⟨(R Z892 u66 66),(R Z1613 u64 64),Z2485,Z3437⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3735,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1116 7),Z1890,Z2761⟩,⟨⟨Z575,Z4015,Z575,Z575⟩,(R Z1321 u122 122),(R u57 Z2083 57),Z2891⟩,⟨⟨Z755,Z4117,Z755,Z755⟩,Z1493,Z2359,Z3304⟩,⟨(R u91 Z942 91),Z1630,Z2560,Z3505⟩⟩,⟨⟨⟨Z431,Z3775,Z431,Z431⟩,(R u71 Z1153 71),(R u70 Z1938 70),Z2792⟩,⟨⟨Z619,Z4035,Z619,Z619⟩,Z1391,(R (R Z2166 u105 105) u122 122),Z2911⟩,⟨⟨(R u1 Z795 1),Z4135,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1519,(R u63 Z2385 63),Z3323⟩,⟨Z986,(R u65 Z1673 65),(R (R Z2615 u52 52) u59 59),Z3563⟩⟩,⟨⟨⟨Z463,Z3823,Z463,Z463⟩,Z1198,(R u7 Z1976 7),(R u63 Z2814 63)⟩,⟨⟨(R u70 Z667 70),Z4055,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1411 91),Z2289,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z856,Z4154,Z856,Z856⟩,(R u63 Z1550 63),(R (R Z2458 u44 44) u64 64),Z3382⟩,⟨(R Z1025 u5 5),Z1727,Z2680,Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3668,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1079,Z1858,(R Z2725 u61 61)⟩,⟨⟨Z554,Z3863,Z554,Z554⟩,(R Z1291 u58 58),(R u36 Z2028 36),Z2859⟩,⟨⟨(R u71 Z721 71),Z4093,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1454 u61 61),Z2339,(R u125 Z3193 125)⟩,⟨Z898,Z1617,(R u57 Z2493 57),Z3445⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3749,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1124 7),Z1905,Z2768⟩,⟨⟨Z579,Z4021,Z579,Z579⟩,(R u91 Z1365 91),Z2126,Z2897⟩,⟨⟨(R Z763 u8 8),Z4121,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1499,Z2363,Z3308⟩,⟨Z962,Z1635,(R (R Z2567 u52 52) u58 58),Z3512⟩⟩,⟨⟨⟨Z440,Z3782,Z440,Z440⟩,Z1163,(R u70 Z1946 70),Z2797⟩,⟨⟨Z633,Z4040,Z633,Z633⟩,Z1395,Z2262,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z804 1),Z4140,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,(R u63 Z2398 63),Z3333⟩,⟨Z995,(R u36 Z1694 36),Z2626,Z3569⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3827,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1207,(R u71 Z1988 71),(R u63 Z2820 63)⟩,⟨⟨(R u70 Z676 70),Z4059,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,(R Z2301 u61 61),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R Z866 u2 2),Z4159,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1563,Z2467,Z3388⟩,⟨(R Z1051 u69 69),(R (R Z1743 u66 66) u100 100),Z2688,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438119 ok2438119)
