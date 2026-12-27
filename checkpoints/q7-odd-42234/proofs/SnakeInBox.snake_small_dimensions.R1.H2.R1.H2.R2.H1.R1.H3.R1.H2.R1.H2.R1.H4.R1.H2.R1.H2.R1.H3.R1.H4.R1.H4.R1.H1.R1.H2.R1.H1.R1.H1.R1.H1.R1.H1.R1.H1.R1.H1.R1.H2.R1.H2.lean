import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2447112 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (lf 7449468971) (lf 1513262256791076940) (lf 1071985919098699946)) (node (node (lf 954862087519273109) (lf 139650460008506) (lf 954862087519273109) (lf 954862087519273109)) (lf 12416622761) (lf 123709622493337) (lf 1859763)) (node (lf 12684861589) (lf 12819341497) (lf 69825498701911) (lf 3244301)) (node (lf 125906229502117) (lf 58829040083011) (lf 1859779) (lf 3424585))) (node (node (node (lf 385055) (lf 119856968712216) (lf 385055) (lf 385055)) (lf 167129056133164) (lf 14698586323) (lf 139104127639757)) (node (node (lf 10330428900450345598996) (lf 123159932829786) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11584834534455804051482) (lf 122610379350171) (lf 136905708339416)) (node (lf 14966595743) (lf 6644342851) (lf 123710025162911) (lf 3227927)) (node (lf 128104447402149) (lf 1053962173263995074) (lf 125909316706469) (lf 3359067))) (node (node (node (lf 10134659219) (lf 136350717116456) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 1531270608053633044) (lf 16040943791)) (node (node (lf 50031738707987) (lf 138554169589866) (lf 50031738707987) (lf 50031738707987)) (lf 68723570810909) (lf 68725987057749) (lf 139104060407996)) (node (lf 123705863938201) (lf 55531042021443) (lf 1843297) (lf 3211559)) (node (lf 129205167038635) (lf 14027432133) (lf 1108016365385072806) (lf 3506533))) (node (node (node (lf 10182836931263069331474) (lf 1753174) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11363464596172608667668) (lf 122610110881991) (lf 15906513073)) (node (lf 1286173) (lf 139100905971885) (lf 123709890928845) (lf 3162371)) (node (lf 1351717) (lf 5839052867) (lf 1013431976714764448) (lf 3522869)) (node (lf 11879686315) (lf 7449862223) (lf 1925227) (lf 3506547)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 123159329751244) (lf 59930565189677)) (node (node (lf 1252017190694215698) (lf 125358553464916) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 136901614280873) (lf 1008925627905638552) (lf 2040055)) (node (lf 1302559) (lf 12819243169) (lf 69825364451415) (lf 3162383)) (node (lf 1026919682631049378) (lf 12175256455500821782594) (lf 1876069) (lf 3342667))) (node (node (node (lf 1695903) (lf 136349643374616) (lf 1695903) (lf 1695903)) (lf 11879702697) (lf 14430134467) (lf 15906676909)) (node (node (lf 119309428007063) (lf 138553095848026) (lf 119309428007063) (lf 119309428007063)) (lf 855787295844221098) (lf 990912328639266970) (lf 2072701)) (node (lf 12819095703) (lf 6644392003) (lf 140202699612375) (lf 3490073)) (node (lf 8560118005452542083208) (lf 5167996997) (lf 1062977070778040516) (lf 3277149))) (node (node (node (lf 10403111059) (lf 102266661453876) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 119311307415701) (lf 17114718415)) (node (node (lf 102815008792731) (lf 139654889193596) (lf 102815008792731) (lf 102815008792731)) (lf 12685107373) (lf 68725718556749) (lf 1720445434923434046)) (node (lf 2885984291) (lf 55531042086981) (lf 12987084341976450695200) (lf 3522857)) (node (lf 129205167022243) (lf 15906480325) (lf 7047258153) (lf 3457387))) (node (node (node (lf 99516071190675) (lf 1917034) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 122609976533143) (lf 1071986469257216176)) (node (lf 6241361947) (lf 69823216705583) (lf 139103322218653) (lf 3227907)) (node (lf 29140078370853) (lf 14430036163) (lf 1859683) (lf 3440955)) (node (lf 11879686309) (lf 16040730831) (lf 59930565173291) (lf 3408249)))) (node (node (node (node (lf 2751668233) (lf 3506559) (lf 2751668233) (lf 2751668233)) (lf 11745452199) (lf 5704933443) (lf 68726792429613)) (node (node (lf 118208171548823) (lf 139652204838996) (lf 118208171548823) (lf 118208171548823)) (lf 136901614182553) (lf 1794139) (lf 2023639)) (node (lf 6375612447) (lf 12416589985) (lf 69825364418639) (lf 3293455)) (node (lf 11745435815) (lf 120410282221763) (lf 57731139018789) (lf 3424597))) (node (node (node (lf 1543675923) (lf 1376296) (lf 1543675923) (lf 1543675923)) (lf 1450157) (lf 8043744303020015894674) (lf 139104127590573)) (node (node (lf 6789122479188201341064) (lf 136354475212896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855786745484361882) (lf 53332555817037) (lf 1711438235534327868)) (node (lf 1318945) (lf 15235326147) (lf 140202699579599) (lf 3244315)) (node (lf 58827831877675) (lf 7315529805) (lf 1062977070777794724) (lf 3440993))) (node (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (lf 33538661834773) (lf 972894631594852500) (lf 16040943791)) (node (lf 120409073885339) (lf 103916399665309) (lf 123709890977997) (lf 140204243271902)) (node (lf 11208532131) (lf 125908377247941) (lf 123710025179345) (lf 3522861)) (node (lf 1417261) (lf 5436465227) (lf 15638241449) (lf 3285391))) (node (node (node (lf 117110136283283) (lf 116560715481146) (lf 117110136283283) (lf 117110136283283)) (lf 846776247694688404) (lf 9076798001593970114710) (lf 811091)) (node (lf 6241361941) (lf 12819325103) (lf 9298154428528259072156) (lf 3416479)) (node (lf 10773348923201055662114) (lf 7047094343) (lf 7181459523) (lf 3162431)) (node (lf 15906218149) (lf 14966972615) (lf 13355938164705535475754) (lf 3506553)))) (node (node (node (node (lf 1417373) (lf 1245208) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 5839151123) (lf 15906726093)) (node (node (lf 117658348617879) (lf 128657222615126) (lf 117658348617879) (lf 117658348617879)) (lf 34638710399003) (lf 12765570287955624935450) (lf 206716776947768)) (node (lf 6375858207) (lf 104466222547104) (lf 140202833862875) (lf 3227925)) (node (lf 89464347826477860678582308) (lf 129207314800843) (lf 13134550210374361710628) (lf 3359063))) (node (node (node (lf 1812127763) (lf 119858042454056) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 46734814781461) (lf 69826438324271)) (node (node (lf 7969822190145161560200) (lf 136354743648356) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570860085) (lf 51133398294557) (lf 16980476092)) (node (lf 10805829785) (lf 1613893) (lf 9371954918371161194654) (lf 3277089)) (node (lf 10994736874783114616866) (lf 14027432139) (lf 1108016365787955366) (lf 3375461))) (node (node (node (lf 29139004497941) (lf 138550545711156) (lf 29139004497941) (lf 29139004497941)) (lf 11363464596172608782372) (lf 1540282755446358086) (lf 16040960209)) (node (lf 120409073868947) (lf 12685058205) (lf 139103053766869) (lf 70927023841401)) (node (lf 12013854883) (lf 1026937276964839618) (lf 123709890961569) (lf 3391797)) (node (lf 4094009381) (lf 5302214727) (lf 16712016101) (lf 3359091))) (node (node (node (lf 117110136348821) (lf 125356808634426) (lf 117110136348821) (lf 117110136348821)) (lf 66524279119913) (lf 136904298930391) (lf 2023651)) (node (lf 12684861595) (lf 17114325151) (lf 53332690034767) (lf 3547567)) (node (lf 125906229436579) (lf 1477237857080344584) (lf 15772459235) (lf 3547567)) (node (lf 3288719399) (lf 1712209) (lf 1071986469458690250) (lf 3375485))))) (node (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (lf 4228243495) (lf 14027448525) (lf 1941613)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 12416622745) (lf 136903762026649) (lf 1728691)) (node (lf 14832345237) (lf 12819341489) (lf 53332690001951) (lf 3260685)) (node (lf 810742502202319010) (lf 58829979623499) (lf 1859747) (lf 3457353))) (node (node (node (lf 647199) (lf 123155503644696) (lf 647199) (lf 647199)) (lf 11879702701) (lf 14295916739) (lf 139104127639725)) (node (node (lf 10330428896601853558792) (lf 125358956118106) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11584825526706189451290) (lf 999920078253867210) (lf 136905708339384)) (node (lf 10671579287) (lf 5033746499) (lf 140202833862863) (lf 3277079)) (node (lf 6789194545579406164104) (lf 1053962173398212802) (lf 130307766132901) (lf 3391835))) (node (node (node (lf 10403094675) (lf 138549740404776) (lf 10403094675) (lf 10403094675)) (lf 12148170915) (lf 1531274456545656852) (lf 2089199)) (node (node (lf 10404224882845128286226) (lf 139653681234026) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11658617006051033448476) (lf 53332555767837) (lf 2089087)) (node (lf 15100813469) (lf 5704884293) (lf 53332690051105) (lf 3309863)) (node (lf 102816082649251) (lf 14832771277) (lf 1908841) (lf 3539301))) (node (node (node (lf 10182981046451145187346) (lf 1785946) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 103915996995749) (lf 135804653084887) (lf 15638077617)) (node (lf 2214830107) (lf 139100905971869) (lf 139103322218709) (lf 3187075)) (node (lf 29139809902627) (lf 5839118407) (lf 1013431976714698912) (lf 3227961)) (node (lf 11611234469) (lf 14027448523) (lf 61030211084387) (lf 3539315)))) (node (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 1728595) (lf 68726792478797)) (node (node (lf 1252047977422446610) (lf 128657088397396) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 12416524441) (lf 1117012018962530456) (lf 16712130775)) (node (lf 2214846491) (lf 12685090993) (lf 52232909938719) (lf 3211535)) (node (lf 25841275035683) (lf 12175328513094859710530) (lf 57731139264549) (lf 3178833))) (node (node (node (lf 1695919) (lf 138548666662936) (lf 1695919) (lf 1695919)) (lf 1450159) (lf 14430134419) (lf 16980484301)) (node (node (lf 88520954912905) (lf 139652607492186) (lf 88520954912905) (lf 88520954912905)) (lf 855787295844221082) (lf 999919527894007962) (lf 68726792364093)) (node (lf 14966579351) (lf 13356277955) (lf 122610245099679) (lf 3522841)) (node (lf 8560118009301034123400) (lf 6241755211) (lf 1062977070778040484) (lf 3318163))) (node (node (node (lf 12013723795) (lf 116560312827956) (lf 12013723795) (lf 12013723795)) (lf 837768498751226002) (lf 121510330671253) (lf 17114718383)) (node (lf 120407194837147) (lf 12685107357) (lf 68725718556701) (lf 1720445434923302974)) (node (lf 6644080675) (lf 117111747289283) (lf 106390194929471084095471648) (lf 3162411)) (node (lf 837765199746654370) (lf 15906611405) (lf 8121032745) (lf 3309933))) (node (node (node (lf 117108257235091) (lf 2031736) (lf 117108257235091) (lf 117108257235091)) (lf 846777897163571364) (lf 9076798002144061571270) (lf 130857723101360)) (node (lf 2214830101) (lf 69823216705567) (lf 139103053717709) (lf 3260675)) (node (lf 55528357437477) (lf 14430101703) (lf 7181475939) (lf 3506491)) (node (lf 12685025453) (lf 13893198023) (lf 61030076801099) (lf 3424633)))) (node (node (node (node (lf 1245321) (lf 3539327) (lf 1245321) (lf 1245321)) (lf 12819226795) (lf 5704933395) (lf 13429720636300764741676)) (node (node (lf 118208171532435) (lf 119861129461846) (lf 118208171532435) (lf 118208171532435)) (lf 1116994424494424216) (lf 51133398278171) (lf 2039929)) (node (lf 2080595991) (lf 855787295642878112) (lf 69825364418591) (lf 3326223)) (node (lf 11745419427) (lf 129206375243971) (lf 59930162274341) (lf 3473749))) (node (node (node (lf 1812111379) (lf 102265856147496) (lf 1812111379) (lf 1812111379)) (lf 1450153) (lf 1744981) (lf 9298226494919463764140)) (node (node (lf 7969714099905612644488) (lf 138553498501216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1548349) (lf 68725987057755) (lf 1711436585126035516)) (node (lf 53328528793625) (lf 13624729795) (lf 140202699579551) (lf 3277083)) (node (lf 58827831894059) (lf 6241755205) (lf 16040878247) (lf 3490145))) (node (node (node (lf 29138736029715) (lf 125356405981236) (lf 29138736029715) (lf 29138736029715)) (lf 29140480991253) (lf 990909030104334484) (lf 140203773485263)) (node (lf 102815008776339) (lf 139100906021037) (lf 139103322218715) (lf 140204243271870)) (node (lf 11476967587) (lf 116561924366530) (lf 123710025179297) (lf 3211569)) (node (lf 3020251173) (lf 5436465223) (lf 2040041) (lf 3309935))) (node (node (node (lf 99516339658901) (lf 117660227125306) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163456660) (lf 123709622509781) (lf 811059)) (node (lf 6241624093) (lf 12819325087) (lf 9298167940976408625308) (lf 3449251)) (node (lf 99517145063587) (lf 5436399625) (lf 7181459491) (lf 3277119)) (node (lf 15906349229) (lf 16040714439) (lf 13355938164705535279146) (lf 3539321)))) (node (node (node (node (lf 1679517) (lf 102264782405656) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 6107586627) (lf 15906726061)) (node (node (lf 117658348609682) (lf 136353804124246) (lf 117658348609682) (lf 117658348609682)) (lf 33539064487963) (lf 12765561280206010400794) (lf 206716307046456)) (node (lf 10805829787) (lf 104465954111648) (lf 123710025195679) (lf 3277077)) (node (lf 89464347826474012186542088) (lf 129207314768067) (lf 13134568226422339960868) (lf 3408215))) (node (node (node (lf 3422740499) (lf 123156577386536) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 51132995510293) (lf 1648378493627121710)) (node (node (lf 1269787) (lf 138553766936676) (lf 1269787) (lf 1269787)) (lf 68723570860077) (lf 68725718605901) (lf 16980345020)) (node (lf 123705863954585) (lf 5704818755) (lf 9371954918371161129118) (lf 3293473)) (node (lf 102816082665643) (lf 13758980293) (lf 1071984269831225510) (lf 3391845))) (node (node (node (lf 46731190542357) (lf 139650057355316) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608782356) (lf 1540282755446358038) (lf 16040960177)) (node (lf 837756402579759250) (lf 16980091061) (lf 121510733455517) (lf 70927023841377)) (node (lf 12013887651) (lf 125358554316997) (lf 123709890896033) (lf 3424565)) (node (lf 7315234853) (lf 6375989323) (lf 15638241449) (lf 3391859))) (node (node (node (lf 810733705035423890) (lf 128655343566906) (lf 810733705035423890) (lf 810733705035423890)) (lf 66524279119897) (lf 123709622509721) (lf 2023635)) (node (lf 14832345243) (lf 140200551866543) (lf 69825498701915) (lf 3383707)) (node (lf 99517413531813) (lf 1477237857751449608) (lf 15369789635) (lf 3162439)) (node (lf 4228259887) (lf 53331750412365) (lf 1071986469458690218) (lf 3391869))))) (node (node (node (node (node (lf 141841429446674) (lf 3539325) (lf 141841429446674) (lf 141841429446674)) (lf 7449468967) (lf 15101206735) (lf 68726792478821)) (node (node (lf 47830433718291) (lf 119860995244116) (lf 47830433718291) (lf 47830433718291)) (lf 16711622837) (lf 136904298930329) (lf 135255098540210)) (node (lf 14832607389) (lf 12819341473) (lf 69825498701903) (lf 3293453)) (node (lf 1026915284316102818) (lf 58829979639883) (lf 15772442819) (lf 3162443))) (node (node (node (lf 148439304618014) (lf 125354526933016) (lf 148439304618014) (lf 148439304618014)) (lf 11879702701) (lf 14295916691) (lf 16980484325)) (node (node (lf 10330428900450345598984) (lf 128657491050586) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105016045559963) (lf 999920078253867162) (lf 136905708208312)) (node (lf 12819095707) (lf 5570617411) (lf 140202833862815) (lf 3408153)) (node (lf 8560118009301034123428) (lf 1679437) (lf 128108474179749) (lf 3440987))) (node (node (node (lf 12013707411) (lf 139649252048936) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 119311307530437) (lf 1958095)) (node (node (lf 10404368998033204142098) (lf 138555109113976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11658900734477227884572) (lf 68725987057741) (lf 69826438225983)) (node (lf 15100813465) (lf 6778626117) (lf 53332555735073) (lf 3424553)) (node (lf 129204361715875) (lf 15906513101) (lf 8121032805) (lf 3391851))) (node (node (node (lf 10182981059645553156114) (lf 1835104) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 103915996995733) (lf 122610110881943) (lf 130857723298000)) (node (lf 1946378261) (lf 9298010295745849426076) (lf 123709890928797) (lf 3195139)) (node (lf 55528088969251) (lf 1468220762757849154) (lf 1013431976446263456) (lf 3359035)) (node (lf 12684992683) (lf 14027448519) (lf 61030211084363) (lf 3252619)))) (node (node (node (node (lf 13020446866) (lf 3441023) (lf 13020446866) (lf 13020446866)) (lf 12819243183) (lf 5839167571) (lf 68726792478765)) (node (node (lf 87421443301523) (lf 136353669906516) (lf 87421443301523) (lf 87421443301523)) (lf 16711622825) (lf 1117015867454570648) (lf 2089207)) (node (lf 2214846487) (lf 12685090977) (lf 69825364451407) (lf 3244303)) (node (lf 161631296610338) (lf 120410416455883) (lf 59930162520101) (lf 3375445))) (node (node (node (lf 13825851550) (lf 139648178307096) (lf 13825851550) (lf 13825851550)) (lf 11879686313) (lf 14698569923) (lf 16980484269)) (node (node (lf 119307280490633) (lf 125359358771296) (lf 119307280490633) (lf 119307280490633)) (lf 855787295844155546) (lf 1810525) (lf 1711438235534458972)) (node (lf 14966841503) (lf 13624713411) (lf 140202699612367) (lf 3162395)) (node (lf 8560118009301034107016) (lf 7315497035) (lf 1044961022799544484) (lf 3375457))) (node (node (node (lf 12013756563) (lf 117659824472116) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 990910679573217476) (lf 17114718443)) (node (lf 102814874558611) (lf 16980091067) (lf 105180088500219139439820828) (lf 1720444884026638398)) (node (lf 6644129827) (lf 125907840311491) (lf 12987084341976450596896) (lf 3195179)) (node (lf 1053937981860438178) (lf 8707854109071898132676) (lf 1908965) (lf 3342701))) (node (node (node (lf 99516339626131) (lf 2064508) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571348) (lf 9076798002144061571222) (lf 130857454665904)) (node (lf 4093911069) (lf 1432179320012783646) (lf 139103053717661) (lf 3326211)) (node (lf 55528894308389) (lf 117661570228418) (lf 6778806339) (lf 3522875)) (node (lf 15906250925) (lf 14966972619) (lf 61030076801067) (lf 3449251)))) (node (node (node (node (lf 1376393) (lf 92369177608216) (lf 1376393) (lf 1376393)) (lf 16040452267) (lf 6107619411) (lf 15906726117)) (node (node (lf 86871620378770) (lf 123159664394326) (lf 86871620378770) (lf 86871620378770)) (lf 1531963) (lf 12765570287955625001034) (lf 206716776947816)) (node (lf 4228112411) (lf 104466222612656) (lf 123710025195735) (lf 3178773)) (node (lf 95668787273890) (lf 129207314784459) (lf 13134568226422340206660) (lf 3490133))) (node (node (node (lf 3422724115) (lf 116559507521576) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 51132995625029) (lf 1957999)) (node (node (lf 7969822190145161576596) (lf 139653010145376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33539064504365) (lf 53332555816989) (lf 139104127525053)) (node (lf 1297054836638056472) (lf 14161600707) (lf 9371954918371161194702) (lf 3178785)) (node (lf 58827831861283) (lf 7315497029) (lf 16040648871) (lf 3514795))) (node (node (node (lf 46730922074131) (lf 128654940913716) (lf 46730922074131) (lf 46730922074131)) (lf 33538930286629) (lf 990910679573102740) (lf 140203773485231)) (node (lf 120407194820755) (lf 139100906021021) (lf 123709890977949) (lf 140204243140798)) (node (lf 15235063971) (lf 125358017388738) (lf 123710025113761) (lf 3309873)) (node (lf 7315234859) (lf 6376005711) (lf 1908905) (lf 3342703))) (node (node (node (lf 117108525703317) (lf 119859250413626) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 136903762043093) (lf 679987)) (node (lf 10805813403) (lf 17114325179) (lf 1826911) (lf 3482023)) (node (lf 125905424130211) (lf 1477237857751449668) (lf 13060772240729089523746) (lf 3309887)) (node (lf 8707709976289488486564) (lf 16040845519) (lf 13355929156955920744490) (lf 3187075)))) (node (node (node (node (lf 1679533) (lf 116558433779736) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 6107586579) (lf 139104127639781)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (lf 34638576115739) (lf 12765570287405265141786) (lf 1693423836756508728)) (node (lf 10805829783) (lf 103366442483872) (lf 123710025162959) (lf 3162391)) (node (lf 89464347826477860678565896) (lf 981897982156300482) (lf 128108474425541) (lf 3424599))) (node (node (node (lf 5570224147) (lf 125355600674856) (lf 5570224147) (lf 5570224147)) (lf 3959840803) (lf 1531274456545771588) (lf 1958123)) (node (node (lf 50031738724379) (lf 139653278580836) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860061) (lf 68725718605853) (lf 139104060407996)) (node (lf 15100813471) (lf 6778560579) (lf 9371954918370892693662) (lf 3457315)) (node (lf 129204361732267) (lf 14832738507) (lf 1108013066850189478) (lf 3424613))) (node (node (node (lf 46732801155093) (lf 1523770) (lf 46732801155093) (lf 46732801155093)) (lf 11363446580124630417428) (lf 1540278906820018198) (lf 16040927409)) (node (lf 981871590655615122) (lf 16980091053) (lf 139103053766861) (lf 70927023808609)) (node (lf 15235113123) (lf 1630279) (lf 123709622460577) (lf 3473717)) (node (lf 7315365933) (lf 7449731147) (lf 136904835899561) (lf 3424627))) (node (node (node (lf 954848893111279762) (lf 136351925076026) (lf 954848893111279762) (lf 954848893111279762)) (lf 66524279021593) (lf 136903762043033) (lf 2023603)) (node (lf 12684894365) (lf 140200551866527) (lf 53332690034719) (lf 3178765)) (node (lf 125905692598437) (lf 1477237857751433224) (lf 15369789603) (lf 3227975)) (node (lf 7449485359) (lf 6510223439) (lf 1071986469458493610) (lf 3416479))))) (node (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 15101206733) (lf 59930565189709)) (node (node (lf 47830836387863) (lf 123159530176596) (lf 47830836387863) (lf 47830836387863)) (lf 101716973658265) (lf 1117015867454570708) (lf 17114800375)) (node (lf 8117414157133615939732) (lf 12819308721) (lf 69825498701855) (lf 3326221)) (node (lf 1026919682362613922) (lf 58829979607107) (lf 15772442787) (lf 3244363))) (node (node (node (lf 1433759) (lf 128653061865496) (lf 1433759) (lf 1433759)) (lf 11879702697) (lf 14698602707) (lf 15906676941)) (node (node (lf 10330428900450345582600) (lf 136354072559706) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 105015911211163) (lf 999920078253801626) (lf 136904768684216)) (node (lf 14966579355) (lf 6644359235) (lf 122610245099727) (lf 3424537)) (node (lf 8560081976655523119240) (lf 5436448843) (lf 130307497435301) (lf 3490139))) (node (node (node (lf 14161191059) (lf 1474612) (lf 14161191059) (lf 14161191059)) (lf 12550824099) (lf 121510599237829) (lf 1958063)) (node (node (lf 87421711769747) (lf 139654620758136) (lf 87421711769747) (lf 87421711769747)) (lf 12685107381) (lf 68725987057693) (lf 1720445434923434078)) (node (lf 1008894837821505688) (lf 6778691653) (lf 12987084341976450695248) (lf 3457321)) (node (lf 129205167055019) (lf 14832738501) (lf 66527500738601) (lf 3441003))) (node (node (node (lf 86321931657363) (lf 1867876) (lf 86321931657363) (lf 86321931657363)) (lf 99517816152213) (lf 119311441649815) (lf 130857723297968)) (node (lf 4093878299) (lf 1564735) (lf 139103322218701) (lf 3219847)) (node (lf 55528894275619) (lf 13893165251) (lf 1013430876934635680) (lf 3391803)) (node (lf 15906218155) (lf 14966989007) (lf 59930565173323) (lf 3375481)))) (node (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 6107603027) (lf 68726792429645)) (node (node (lf 118207768879251) (lf 138552693194836) (lf 118207768879251) (lf 118207768879251)) (lf 16711622809) (lf 1117015867454554264) (lf 17114783959)) (node (lf 4228128799) (lf 12685025441) (lf 69825364451359) (lf 3260687)) (node (lf 11342766243) (lf 129206509478091) (lf 55531981545509) (lf 3391829))) (node (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (lf 11879686313) (lf 14698569875) (lf 139104127590605)) (node (node (lf 119309428007061) (lf 128657893703776) (lf 119309428007061) (lf 119309428007061)) (lf 846779546229620890) (lf 53332555817045) (lf 1711438235534458940)) (node (lf 8191210140627843104918) (lf 14161584323) (lf 140202699612319) (lf 3195163)) (node (lf 1400875) (lf 5436448837) (lf 1062975421309026468) (lf 3408225))) (node (node (node (lf 7748434236364146507923) (lf 119858847760436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661834789) (lf 990910679573217428) (lf 16040943823)) (node (lf 120407060603027) (lf 103916399665325) (lf 123709890978005) (lf 140203773386943)) (node (lf 87650737709102135901454371) (lf 125908377182403) (lf 12987084341976316379168) (lf 3309867)) (node (lf 1053944579064422562) (lf 1695823) (lf 16712016101) (lf 3162479))) (node (node (node (lf 117108525670547) (lf 2080894) (lf 117108525670547) (lf 117108525670547)) (lf 828761849185206420) (lf 9076770979996205891734) (lf 129757943038128)) (node (lf 4093878293) (lf 1432213954964602910) (lf 8265136760400524181660) (lf 3350935)) (node (lf 55528894341157) (lf 5436399685) (lf 6778806307) (lf 3277117)) (node (lf 12684992677) (lf 16040714443) (lf 13355938164705535475786) (lf 3473785)))) (node (node (node (node (lf 147339658756124) (lf 98966247473176) (lf 147339658756124) (lf 147339658756124)) (lf 12819226791) (lf 5839151171) (lf 16980484331)) (node (node (lf 117657945956498) (lf 125358687682646) (lf 117657945956498) (lf 117657945956498)) (lf 34638710399019) (lf 12765570287955625000986) (lf 1693423836756508728)) (node (lf 4228112407) (lf 104466222612640) (lf 123710025195727) (lf 3195157)) (node (lf 1384489) (lf 129206509461699) (lf 13134568226422340206628) (lf 3539285))) (node (node (node (lf 5570207763) (lf 117659019165736) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 51132995624981) (lf 69826438324303)) (node (node (lf 7969822190145161576584) (lf 128658162139236) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064504349) (lf 68725718605909) (lf 16980476124)) (node (lf 1297089471455674396) (lf 8338874188302428700867) (lf 8265145767599913156766) (lf 3211553)) (node (lf 10994520702001000833058) (lf 7315628109) (lf 1108016365787955398) (lf 3195235))) (node (node (node (lf 46732801122323) (lf 136351522422836) (lf 46732801122323) (lf 46732801122323)) (lf 33538661720085) (lf 1761367) (lf 17114718383)) (node (lf 120409073901723) (lf 12685058221) (lf 121510733455565) (lf 140203706269886)) (node (lf 11476983971) (lf 125358554259650) (lf 123709890961617) (lf 3375413)) (node (lf 4094042157) (lf 7449747535) (lf 16712016041) (lf 3482023))) (node (node (node (lf 117110136316053) (lf 123157785346106) (lf 117110136316053) (lf 117110136316053)) (lf 31339638497305) (lf 119311441764505) (lf 203416228479026)) (node (lf 10537361557) (lf 17114325167) (lf 53332690034775) (lf 3514795)) (node (lf 125905692565667) (lf 1477224662940811272) (lf 1876195) (lf 3350935)) (node (lf 1433647) (lf 8781650092566125297862) (lf 13355938164155175485482) (lf 3219847)))) (node (node (node (node (lf 13691617436) (lf 117657945423896) (lf 13691617436) (lf 13691617436)) (lf 26941189365801) (lf 14430150867) (lf 130307900350669)) (node (node (lf 18143619768341) (lf 139652339056726) (lf 18143619768341) (lf 18143619768341)) (lf 11584834534455804051498) (lf 122610379350219) (lf 136904835801273)) (node (lf 12819112095) (lf 5033730115) (lf 140202833862871) (lf 3211543)) (node (lf 92919941079177) (lf 1053955576194228418) (lf 130307497681093) (lf 3490135))) (node (node (node (lf 5570256915) (lf 128654135607336) (lf 5570256915) (lf 5570256915)) (lf 3959840787) (lf 1531274456545771540) (lf 17114718443)) (node (node (lf 50031738740763) (lf 136355146301546) (lf 50031738740763) (lf 50031738740763)) (lf 68723570810925) (lf 53332555767885) (lf 139104060407996)) (node (lf 10805813401) (lf 46734412128323) (lf 9371950412022486253726) (lf 3227941)) (node (lf 129204227498147) (lf 15906480331) (lf 1108016365787725990) (lf 3457381))) (node (node (node (lf 46732801187861) (lf 1736788) (lf 46732801187861) (lf 46732801187861)) (lf 11363464594523139899412) (lf 1540282755446259734) (lf 16040730801)) (node (lf 981886983952629915) (lf 16980091037) (lf 139103053766813) (lf 70926889590881)) (node (lf 8338730055520019054755) (lf 5302181955) (lf 1013431976714764496) (lf 3506485)) (node (lf 90673421238059478307651620) (lf 7449731143) (lf 16712016041) (lf 3473779))) (node (node (node (lf 954862087519248530) (lf 138550948364346) (lf 954862087519248530) (lf 954862087519248530)) (lf 1405189058262794264) (lf 136904298930389) (lf 1859795)) (node (lf 14832378013) (lf 1144019321196232862) (lf 53332690001999) (lf 3195149)) (node (lf 125906229469349) (lf 1663051) (lf 1925347) (lf 3408201)) (node (lf 4228243499) (lf 6510223437) (lf 1062978719843958954) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p2447112 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x103c47647bf82da0d1c3df4a7b8bb216c253cc23710b9243e20f8475089d1f7e1a3890f0b2a23bc3ef4a7787861ada53ac12908e129ce343868f113529c607c84a88e131fd43844a6f865a0e7a536c101130d25e633b897908b11f3e3fa87ce94d708dc12c47bf887a1efc2cc4a698d0e1a82533c6050d59299631e85b68f231fb43c84a638c9a1b423dec7ed0f791c9e3f687268f031fb43c04a618de61ab252fc0ed0a912976038826c94b7190c479404d809a036a52cc28b0625292e3fe8a4a94ab1b7452a4a57926a1b1a52ac9ad0d8d294e344895694a3063c2dc4a4f92b61a5a526c6350d91292e3fd86ac94931a54523c9a908792916347846a948717343374a41883e11aa51fc57702fe17442d64a3d867210f2479c68f0da11e3e479878e8863001c0058430947715ac2cb470d8e1a009251cc95b0d2928de2e685a8946b190c34686d094670dc42a34a31804a1c3c3e88739026928be34686d48f671ed43d949fd801203644fe4a2d85721ac2515c7990f59236600288d90e6928a635686350c0619aa513c68b08ea255a512c2410555288e03b80b89443268c3584a1f8d5a268c3634a1d85ce1b4a50dc0510672114250cc05d04b9285e0b682591276245250ac05d13ce1a6a509c57f0bf1284605780a9009d25e63cd87fd0fb51fae34c854912f21faa507c27d141b172c34d4a0b8c6a19a2504c40d0879281e31a866a85130a243514a05881a10fa501c9b10b2d280647a8596919f19dc467869a93ff134c35d49fd873e12aa4fdc6890d4527e634485d693ef140436349f5868a16524f9c4170dc127c630286ae91d715ac30383490b291b963fb86e48dcf1b9c1a088ea91cb2394012474780ba1d1a37ec6fd002d27be27a856293db09ec34c49eb80ba10fa4f4c5c5068e1652371c7e90d291b8637186e093cf1fc437b843e8de71ffc37987eb0d311f4e3df843c870f009431d87110f561f4a0d8c1b1036a125c24a80bd01820e1c1c188dc8f0b1fd43c249e5865a0eec1ac49e3884212924b1c9e1128e18ac4b149e18d761ae4276898693bf097412f827505660c724c4c4071311012e0258094928f0b7c4a349dd878a0f042d449db884e107c27849d78c8e064c2dc46318c62139c31786b68c6318c44eb49d9828613a42b049d78d6e1ae4274894693ab1b4436a82f911f91d661b5875893a70f2c00f84e90c6527461e38352939f1a440058369139b16dc4e5c5bd0c8e06524e4c8ad08f2225a4e3c3c706b12716323866c9387172445e49c18aee16b24dec9bd0c5a18ac474801f137f0b7c35d49bd8d6e1ae416e88e8937709dc4dcc011014d26de08e8129063123a626f88e8936b0b6c13648f391e61a6a483c647120d1d860a289508df31d8437c86968c4703fc1e58622936708cc18a49b191ea1a524d7c22d035926b640689ab92da1a523c1c7d70f051d6632285b68de31bc43ac49a9927e1fa24d3c1ef003d269635689a3900e1fe24d0c5d30d45267e31f88fa8f3b1fb43ce479990121e623b9c02505da1c3c3e88772933b18b417086b8933715e434249738e3a1fd439a43d587aa25ca4ccc28112a11be637c87f292c30904163826a8e270a044b046ef804a1bbc389499785720a824cac78f0ffa1eba4c9c6750881264606c82b0931f189c00f498d85b61aea3a4c6f90e911d163f687449317201c3dc49898c4e19ba4c3c62b0c452346468875a930b23443c849838a021b2a4c0c3f30cd925fe29888f692fb201c3d6497b842e00b24bcc6f30f6125de36e850512eb15344b9c3d70d8d25c614286a492df1ff43ac47bb8ffa1eea394c7b50e5125b637987ea8e5b1fd439643e18d960f84364496b804a0314385872f8fee1cba4b4c45907be1b1a3a3c40d08811bd637a874692cf0d2c22646318c62007a2ebc5d71291259632186d292c713ac35b496184660c4a4afc23306352576358895b8fd225663fe87fa92af174c350495585ea23524a9c6dd09f61b2a4a8c23306391bc6378894f8fd21a624a6c39b0955252e37c876092930a34351494785ba007a3cac7e90ffa1d6412e46f78dee1e524a2c4410f7f1efc3eb8792928709744a0c7950f6a1d7a49fc7fd0f1d24f612e8599127723bc3ae493988f224de34586a0926b1f9c403c809100d24ce11981a4926312cc358492f8fde1a72496c7830fae1fba37dc8070df61f9c34c492b853e1d9637d87649253189435c49278b9e1a82492c61d0d71248e22c86cd12431e743f6880c923f0a14351477d8fca1df248ec8f30eb1246e16d86b8923308dc15c8258922f1b6434b4915868e1662489c3510892244613882d785b20b5c00f490f881e19da47cc3bd11f124362d685ab079218a400f490b8b5a16ac1e4835291fb0fcc47e490983921802483c6450059241631e860092071a2434249018db21b2247fc56b0c0a17ba47ec21b005923ee34386d091f30efc35b48f78c921b4247ac7bb11e71ff43f448f181b21292477c6f50f7d23b61a3843c91d71b9400248db800a05bc46d48e989ba007a473c6170bf5239638588e3802e238637386fe8dc31b8400248df8b0a0e6c2ff48dd800a236e00b86e10fea1bf246cc7f50dc1188e316801e8c43188c310801e91af0e6429684a291ab090416382aa91a71c2c01248d18de61ffa467c7d910121f9a466c331065a17e2465c18f0b79) (q (ReplayFast.packedGroup 6 0x2bba58bc28f0d4925ce431840d12e622b445e84af0d96203440887910f3a2c563d98b0d887a11641b7854692e710344b9885b10a21b2c577c4af161e20324b9caef0d9622d44b9884495df1034406880b0f222bbc582c4af11d92bbe459883b02da2c1243acaef10ea29fe34386d490eb2bb458680e390ee21c4440887910ea21cc25780e3127e29fa071c87110ee21d420784af0f361ebc405845908b6151c2a486cb0d8e0f4c08682070e061ccc07184970f4a1e4453f40e3821a00e407180c2961b211c586885e87b30f641c585c9068a0eb42cd4b138d6e1aec16f8620961b2c344334b1185d22bda586c86310622bb4430897310c92c1611b87bb127e25bc3d0856d0ade1a2458682750d46170c1a38b04961b08dc12e8a6b00be015c15982b50dd21aec38084ad15e925ce20784af16121e6c3d7845b0a8e15240868b0d04ee25cc24b87a5161f1e444764973821a02f4060813512e60222586c16d081e2c342b6856f11da1e343cb87791296125c24a8a6b017a03041d38afc961b05b420782370e1e1c4433b87a50dee252c24b8495140a29ac05e83a700ba0ad4585c1350dda1ce2584c4af081e2c1e49f88ec960b166c21e8603095a1ada581c237127e25bc3d0825d14d615b42b7805f00ae0ad437086fd097e2bd61a4843c95df28bc4358aff15da2bbc43b8871106621e4424887510e6171c257840f0d2a29543f487e70fe224fc3cf8799100e1ecc5028497092a116c365854700be015c57a4aef95fe2bb45774b0190462bdc4104aff95da231c45e88b5108a220444f8ae3112222ac42d816d082a1a542578279046e1fa4524893f12de1e7c3d08349068210fc12c84970ade00cc0728afd856a237257dc6e1017e2be639a813495ef103c25785470a920f543818739026a038c0758497087e1e443d24af58226030c1e882070e5e234a579c27910962144429884f0b8e12bc207869514aa1fa43f387f1127e1e7c3cc88070f66125c36580bf05d2212c428884f109a12bc2078459087e152424b845b07be03ac019809f11a61c5c0304aef95de20344b6869915e320c413c884695df1b2c42f886110ca20c4423886710c6103413c823702da12bc34c87e912de1e7c12c8299092d2bb65768aef1142142444a4aef89f614044494aed916a227c27b88aa837b06f42fe4aeb80f20b641364ae9906209f440c4ae790d218144334ae584fa00440ce4ae3917a171c42241478242051a570c1c9158217ea56fcac10bf12b7601583ed13ef18043d581ca8ffb1ff44e7c8c30c0a22f2404c12701b51ff646187f511791fde30285948feb15ac2ca45398b0e090c34245358a7200a429a47ed8846161434247e58256026a3f1c5810b6d1f861368273048606123eec8ad0966228a3edc451020611323ecc245084a1a123ebc1e10bf51f4600d80da8f4f054c3d347b782da24623dac26f04da07bc0c247ab8bf2079c30047a783c6060a3d1c581139d1dde36d89f6802f1ddc00b40058eee0012012c7ab00491cee3d5873a8e071f4438146ed8fa21bb2375c7d10dd51ba63f286e88ec71f943b1473f8fca1cfa390c7e50e411c663f287188aeb1fdc2ba474d8fee1d3238bc7f70e2d1dc63fa87708e971fd43a5471d8fea1c72387c7ed0e1d1e863fe87da8f3f1ff43d147678ffa1d9a383c8090e0d1de640487a083bf1de40ef476d8ef21db2395c7790e551d463da87a68e7b1ed43cf414f8fae053a33bc7e30ced1c463f086768e1f1f7433b47078fb219da2bac7b70ae9077e3a881de829f1cf40a740258e220092381c70f0049005e38380168e031c0400b46ed8e06005a002c6ed00091bae37580048dd31ba400249098b0e24223efc56b0fbd285e2e48a16942b1a6445849fd84f628524b2c42f13f9187e2bc861e92931a344b245dd8bba25224ebc58313ad24162bf890495b70a144b04a9d85022a72537c3bb14dd2b661cc84a295af0b344ff4ad586d61702569c5630abe05142454623859a188c18e4ad1827e0c72567c3f507ce19b2566c66707d219ba4bec97d0a991f263eb87c88ff71fec34c47598d221d62565c6fb13ed1d6e3f6875a956f1a4434247c58ffa1f12385c0f5062d1bfe55d8637004a1c2c3fb86ff156e183430580168c3f187c2fc83bb0b511fee3fd87e89593049c1554ac7882a220a562c4070ac52b0e02980a08c471ae431186ba9583186430d801e957f0dac1fb47098e12009255ec38f0bf12aee2638ab985821ac255bc6af0d5a0b0415f84c5002d2ad628386ca80b30164160825a956703c412d4ab182a60aa2382c0170f561c12557c509155b105422c4aab8ce21652554c4b3110915762ae866e878b199c1e2866c954f1a1c3514aa582860c62372c6e50009238600b88e10ea52a8e16686b880ff010c07b807e954305640ab82a8953f12cc35647fb8ffa1fec3574a5589f6295254ec17f12c12a6e08d80f5028d2a6609e80d7025d2a5e20a8884931f18a44c7477b8fea1dea54ac42109b21aec4f18a93894607cc548c0f911f2007a52fc7ff0f62131c52f86b0951f08540e64a8d89da13ac00f44e789ce13a400f44ff89fe15341e98458951709bc135810100f92a261e28408950f177c14447db8fb619da542c68b12fe190c51a8a530ba61b4c299846112f616fa541c64b05f61b4a540c217032929fe438887514fb) (ReplayFast.packedGroup 6 0x1ef440582370ad61e84207895708fa20742e480110b2e181c13b875b0e8a29ac15b82b511c112d62bb85cd0eb2285210ec05d1029053e432814f12c621620c5c41d0dd1053e0a78b3301c62b8c5778a27164a2bcc0b68279046e171c34b87e912de09643f887b30e521f9c40387ef0dea107c36582e705d60ba414c8b1d115208740c541b586fe06d210ec279046e0964159843308ee20ac0088ae5043a0c6409889770a9a1524469870907fe12d20c5c96f04ba01443cf844f031612b43388496963b05b413c896f04b20acc12e85c7083e115c59e8477163a00445728053043a0c640988977014a1c34390808a967b25bc12e80510f76114419c859b164f180c35c4b2591762c8e27688b695e713ec59288a8944f2bcc5138b2695df2b8c577884295c720c40a78b3301c6258c45488bb09f62b8c2e185c7126e2312571cae315e7289c4624ae382da15ac13c86970fd21f9c3dd896f100e165c5918a6a926f11d449b4a1b846219aa0dac4ad0931053e59980e3119222ac42d814f09f213f457981b5117a15ac11b884502da107c57182790d2e1fa43f787bb12de062c37a859704b211dc3038609056e20b437e801115ca1c240fc819a829f216c464814f036b289c463418b8f7625bc2cc8a1b04b9053e11b88bd108a05b42198ae304f21a5c3f487ef0fe21eec4b787b304ba096457982b3056e0ad42b58b3b0b2e1e843018607083a1b0438086fd0dd212b438c81b50a8e1524031814f07fa04cc0c58708967715c420d87a0967304d42a74a5794ae1a5a599c0e3166621b259bc4b1166b0ffc2a34b338b9a15dc31287590b5226541a8866f128e08c454686c0942b265450a4b198b5a16a4588c1f1030528563128664932b27742044973856a05a412c44b58e2e12d42a288e3014a05a458c40e381c62c544368aed166625cc46388b5108a227c44888ab142a216a4b9cb3315da25cc441889b106e224c4268895081e12bc13c86990fd21f9c3f8893f0f3e201c3d9843f092e1b2c02e80bf162125ce4238aed166617344318865132a105440688110f221e744b687b308b22cd434c827912e620d24cac4150d8e18d42bb885f095e189433285a907f20ce42a3899508792cd64468973895e25ca597c5790c3a17e435b86b911f22cba599c5d916592cc62bc861d0d6e1ae42d483c7165f04142774b2d8d121a84351828f09112cae0ca800b02a2242a590c05d095e10fa58ac96310d92bfe14786a6926b251c36043f387e60db2427c5770b9e1a242db482f8b9a16da3a8c41510c50f662bb85a8853b0f9420440e390ce14d414a80e308662bb41ec829d115222cc42c88c5113a210c4648415165205b457f429d95da0a7444d889f106e213413c85c7165205b411b87e90fce1eec4b7880709da096436586c711320adc15a82eb05d215ac31b83238b2e234c30388e2853b2bb43a8885b105e214442b884f0b8e105458a869514aa1fa43f3879f0f421e64403823d047e116422d86cb07be045c174829d0e1a127419186e88ea32bb411b8b21126a1d444558839114e05b413c85c716521fa43f384ed0f7625bc40388a50b2e0964591c6cb0d8e18dc3038609056e25e617582e911c91d4611b84150e0e1f9c3a888c7165221123a8c831086605b411b84150f42202c36587110ea21cf438387570f5a2c8c4bc4b2984f21a6249acb2115da15ac5798935164b13b445249358ad624d45774aff8fd21f9c3f8896f0f3e1e6440387b308b2116c57f86ca926b15ac59382790d3224d45924b2789da22fa592c16d0ad619c421984ed0d9622fc13c86990fd21f9c3f8896f0f3e1e643d9845916472bfc22d4b21846e20ec45088b1082a09e434c84ed0fd222bc2b587a087b32bb41ec886091c3066c470819c87b30f6443148e183f2238411043d990ca0f644234b158ad613b442a43d987b2258c4214aef89da20fa1ecc237082a05b458a8aef164223244c1880d07b21c3a590c237082a2c840b6856b07b21b2c57943d98ad615bc2b68415101a202c3de879d0f3e0f62577c237082a2bbc590c7a110162bf6365886e95df12c425a84ad02da10542b6856f15de23244c18689101a2c7c3ad879d1056116c13b808515fa29aa577c56b15de15bc2b6816d046e10544c1880d10161d6c3ce876708b61aec159825f14d60a840188277017e1b9438f8088963f120c58b4b1d89da209a58ac16d046e10542198b150e0e1c443d089790f5a1d5c39e87511016116c57f886e96371c643804aff822e0ba436383df0e061c2438d87391632125c2a480bd15fd2c6611b84b509621bf415a825f14d600c413b8062962b21b42b584ed10d12bfe14c813504ee29aa579c4ed11852bbe58988c289db2c4c27684eb0c4221d64a386b881c721d41738a3501c5285613c840d095e1a643f487e70fe224fc3cc8b1492e70dbc2a347879072229c0b682790d322c0c3f4436f86de10f2071caed01c61e1c57f86cb101a1e444b6897315de2bcc58c8415160a20d450a888c9633226c50a883695e722e450a883c95df20e44538a1595e61a624b9c83b11622bcc50a40e395da038a3c3caed12e622444448835110a220c425888f0d9605b420a8237101a202c3de879d0e1e1e7c2b6856f0ad6222c58984ad07b3125c24a80c10dd21e1c1ec845892e72bb44b98897113e224c44a86cb081e))) (q (ReplayFast.packedGroup 6 0x15c21f4925800a24944a1886492d314444b4494390620cfc13b84c1145a206440187b30ffe1e743c8893d0a021034586493d81822182492c83105d20bac2488925116209e434c8279046e0ae43f487e712b225bc3b38a2d0d5e1df4535862104b60edc0b18057086e1bf438086e90e0e1cb43a58571018a06e41514925867e23e613c886a87af1524363854702620f5c18b831b0e1207ac39a82e501c204d219fc4c1145a200c3d987f9100e1ffc3ad879105d20bac11b82b914d6188435e825b02c6015c19f872b8a0a1caa19fc709067e234a470c56b10a90cfe37e833f0dc91b9e47087070b3208f437348e18ade15b437247978822104c372475d8072022a2a2c75f0e521bdc3ae878311de01740088347040a26ec2a2837c8f27055c0e547878bb227ea3a6c40d113d1cbe1a38440840b0d1c2e4843d0ce224520fec1fd040a066219fc411067e10f2395c3d50a8d1be61a3859a8dd715ac44c421f884e087a317c40d08b5188611b82b700be096a30ec1210631039612d80e50541152e2d685a902a22c4227ec72f0e9a06e41518033018912d62bb86150969130e008837c897f15dc25ac5cd0b550f462b586070be10c8e2b5863906450ebe0b685c70df229aa1c2c16d0b35001600289bd10d90ca6100896a843f1aec35b8a93094906c631086b8829f136435d86b703e6108454a814f0c3a18bc00f80f9020212a4229816987da29ba0a7c4d90d761adc0f98421152a053c080801f11f212a40218808829f07cc21084d908a60f241aa801f065a29c2002c005108d038e4f38698800b001443240c188fa294a002c237029e038c002884511922244455840f095e030446382790d321fa43f8893f12de1e7c3d087b313d610fc21e877d0ad2017c02b832102d213f40d888bd043e29ac1598925118615cc37586e10e720ebc37e421f8672058431285ae836305b45814169864212542a383a907a21bf43c286e10ae60e2a060c891095e103c42282370d16087c45e8725105a09dc02e81b113d603040b0878d0f2e13d4383872b0ad2004405180830bb216b44858429065611c2060c4af081e08dc0d889eb02c605a43c6893f0ef21c1c3d78497092a151c05e80c106520e9c46e421f8d1608dc0b68385142a20b2002c14f01c620c40028279043e13ec2838505110a22a42a588a30d321fa43f387f1127e25bc40387b3127a234c38687090e6a12d43be84bf13d610f421f805f11c60ebe1d78b38897f130c25f88e28efb09e435ec23712e512d64428279046e104420986e902c60974535805f00ba10dc15a813511c60ffe1ff854e843f20c413c885f0d321f9c3f888070f661b1c10f854b114622a431a84b48a9709e434c87e912de1eec349823702da171c3c3843984ba10d633884390b31087e36582e905d6152c57b41b58bf206d435e400590da08dc22b8005043e13ec2838505110a229c21a88a3127a234c38687090e421df4392882104ee01744a188e1070a27ac0b4878d0f261e5c38387831296096c15b86fd00220d0c1ff8377064e0d92470c05d04ee150c26184bf0dfa0ad40b488e104c1250e28384110826250a392c68b0e49250e3728163046e115c13b805d04ba1d7c39480110116028a49ec2e90d9218d431c8b2f11491c9623e8926886b1a2c27d823702da10d43928385144d1c9621a868b09f6150c513816d04ee01745818725137510d634584fb046e10d4513816d04ee017412e875f0dee0d1c22144358ce205b43458543086e10d44a1882108fa1a8435285c304ea24f24a1c16d04ee0974470c75f0e8b1ca44dd421f90c621ac36386350d960ba417582370d16217c20784af043e152c470847d104a2c0459787b10f5e209c387879f0bd612522a5c4af081e08dc13b805d13d61e343cb87791296125c14c825a843f1a2c0b6821f08fa0e145808b0f0f610e1613b81b0843f1a9413a81b103bf0a3c40c41b180ba250c4f5400590221ecc405879f101a1e4411b82950e8a2234453840f095e13ec38789eb092e12542b480bd018202fc1bf8005117206c445f8b2f0c3a1ae435b85ff020a079410a84ef03960f1c0a985ae83630ca4405879f102606c42b98383070a179c37286e10dfa234c15a8169043e077a002c3290ad615bc37280050e6e1e2409a854b074e0f441c54745901a1d1427d888512ee228c2ec868b0eb61c9c3c882370d421a8c23e82751042017412e825b1376058c0b482b70a8627ac2218aef15c70d0c37e47458e8a22144bb88a30d1620443d9880d0eb61e4411b892708fa208413b805d04ba096c0b0816302d20adc57186fd15de110419c85cf13812bbe20884130dc12b8e25f8b3492ef1a2c406879112ee19c42b588a5162612b44f58a279042285623e8b1692ef05b440687bd12af172448a47458d1620343c8874512ae285420784af13d6238423e882712ee2092470c6a111c21a9250ac889111625de2ec8b3092af20343c8880b046e2cec40887b30f3e217c20784af0e1e125c4f585490ae602f40608afa91c30a3c2e788248e8b1a2c40687910e8a238413a82770d4a11f440e840f160923860b6880d0eb629ac15989570b9223824abc80d0eb629ac15a82b7046e097440887b3101619c42b7856d14a611f4581888b103a2c4c02984ad0dd2151c1ff870091c320343de8b270b2d1d160b6868b101a) (q (ReplayFast.packedGroup 6 0x21bc4188003000a0224432845d10c50226432808904ee09e413a8003000a08041928863096628b440187b30ff2201c17482eb05ce1aa414a83d684030ba417582e7052a1aa40858a2d0ff2200c40387b310c613ec1eb410b89822aa2044c83101122192075c7ff12da03962e589168113000c00280eb01ca11740448699114e042c3ab894b100e20142a686ca82171174072820108661edc451833f10420ca4365880b12b2042a19fc45d067e1fe440389830e4a224a19fc45d0866042a075c0eb1296201451684b310c503ae17482eb046e0ae453586bd04b6058c43184b309f628b43fc88030ef2201c3d980eb0aea014c19f40eb945a200c3d987f9100e1cac2a4870901d62be21d3c41f08a10cfe27d872b0a8e234c47186e5074e106c24a4201846e0ae419f845d110a130451687f90eca201c14f86c90d960f84100850712d5117625984fb145a268c365433f867e217a1ffc0170f11000e001886e822718f42fd4039822e043c052400380062192012c4cd0dda1ea2001c025000a000c41882370572217c089827504f209dc19286cb101a202c3ad879d0ece0a8414f8959092208dc15c8a2d15761abc26281d510d600e434486a4807300e42a143258a0221ac2a186a50d162182089c0e50225042e08580e5846e0ae40724113892208dc15c81130ffe1fe43ad8765100e096c15086cb0066141c06287310e320ca403141138922042e11b82b9145a1abc26283ff0a9a1b2c406880b0e4e1d6c3b3825b05421bb4019845d0e36044c08580630022029201cc6fd0dda1c04396871b0072018c062825f0226058c22f845b064a1ba2072cabb0ffe1fe43ad876501c915d655d88d100b10ca62828507046e0ae42a687ff0ff21d6c3b2880704b60a8414f86c900a60ca22a6c5050a0e08dc15c8a2d0d5e13141ff88e30e0a234c3e5854d0d922034405875b0ece1174150454d846e0ae431c8201053e184c3b4875b0f6d0ffe11b892a86432c6c0314089846e0ae43f487e712b225bc3b38807145a2aec15086cb098a141c22e4003800620c201ec45f08b200f40444003804a0014001832110be09dc40c83818d122c7a1bbc0310832116a1afc8e307fe234a190c005004a23e4001413580a2113a001c35f0922000c09a82b9046e1d6c12d805300b229ac0b186bd05d20bac19088010ff2200c3e48765100e1ecc1c086c709fa117437e82a30e960ddc38444fd898a2cd21c0c2e905d608dc15c85050d8a1c3446986e911c613f41c0860b0ae217ba190c2b9046e1d6c12d805300b201443db86bd14d60ba41758a2d0d5e131422e86fd0e0a1c8438487cb0a0a0c84151876d10261b1c37f861286431d6c02c84c50dfa1d2c256816301821c3c20b885f121e218209ac75b057208dc12d84910642200c3d98135098e03ac2a48501127a20622a1c4750906207a09ac32110061ecc3fc88070eb61af417482eb026a0ffe282872b07aa1314585854c826b1d6c35e870311a61ce44718135098a0ffa190c2b90eb629ac0b1823704b61af417482eb145a2aec35784c508ba1bf447186ed0e961cdc38d813500c600dc384870f0a0a0304151876b0eda1ecc4098974818317a40dc400389221da43ff880d0e6a1d5c3af8729018228b426282b90d5e2aec24883210d8e18d415c86af0c060ba417584910dfe000c1e788690afe174c2fc8665072a1022001c2e905d61c0c469873300050c8617482eb046e141428085430e06234c399872311c6075415180c50eba2b0a060c4910e6a1d5c3ff8a2d098a12b415c86af157620343b482e905d60c8439d80c10d8e000e51684c505721abc55d82e905d608dc47186ff03aa184415180c5007e000400185750e0d1cee17482eb046e0ae427a850511a61cec42f47358ffe1cd21afc35f0ffe25b43ba43778c6e06e21afca2d157612b426287970eb61e043ce896d046e1af4376871b0572096c02888e305d20bac34c888d0842234c282844f08a60ce41fe892500a60044390835f06ed24964468063105200dc018847708b6226a3cbc4910e6a252c3f987758d3221aa39dc8e303aa0a8c05d89e28e6b20343b48a2d098a2aec17482eb046e0ae453586bd08ba058c47187050546234c3a7850503721bfc363472194d61af40b188dc8073106401c845a89ff0d3c226445d846e1af412d86ed00661ccc06240c1901a1ec439b80c111a50dbe378877c864320343d887330e5a1c0c39a850501830f5409a854c804b124411b800505721e5c45a8845098228b43ff87f910061e443ce87650f66249413c8277118e20b4060889f081a282450289430e1e0c8402f802505420a7c0a686e90e620314281810b0a910096012811905df043c2a44025940a017c4a1840d046e00940ff82a3018a1cc439687210e6a022409a845d06de153a012c2ef0eea1cec012813509fd24962608a2d0ffe25b43ad8791046e0ae434c8a6b0c421af412d87b7118e058c02b805d117a20b4392889f081a282438783210dc22b8a3cbc005124a1e5c432496b846e0ae438187090e6625ac51686af0992132c37e892b8d7a0754495875692d708dc3ff87f90eb61d944b582a08f2f130451687f9100e1b2c28285070d920ae411b8765053e080415087ff0eb61e4424889430e06234c39980c500be097c21f81490f2d25ae11b862104b6015c06249438826) (ReplayFast.packedGroup 6 0x147a386c70d0d5d1f7e0e687d58c8e08442dc4711832a170237bc6370e1119de307838507661ab22c8c7110cee1e8437b894b0fd2110412e85910d351dbe2108452817713ec365849705ce02ec15542c5858a1bb43b747c7876e166a3d2c28f0f2f174c4fd431f863e0e223c0c22b06310c8e20783228a0719ec36842ef8a060bba161c6ed0ede0b0a3b4c5250da90c8e02e83228ecb0b1c154475d85d62ad23a9c2b90ff51d160e385fa887710ec12e4741882a125239cc6450b711c7e2e3816d14021a5a38bc12d024e0ab2381c64b05ee1b4a377c56d0ade1b822a2c16d0a8a097228fc347122a09743388768864f19f4341851f064d1b9e33884408c6308cc0d645a386920d0446e455987da12a22a1c4730ec905be0b78a3a899b01dc13642e38036006431942e185c20b8c00f449d8d721adc2d58105134d10d62078b20883b03ec157440b8556079415843df82fe16aa1eac7bd0eb6165c1e8c67304b10ebe11c870e8707059c46d437b8afe29921b7c2bf0c221aba194c56f04721e82193c9d508d50c8e15c84b704b6250421f42e985062582091c12301290ade2c0858300190ad6029823b04b5058e2d185a5079903ae34089f681cb171c34b403d807a0ae415a886710d609e401e80eb04f2058c4a587f301c9058e15c86af0c0609e40b18918856b21ac13c83ae853318f42dc416382c212fa045c161123100f6001803d10da022c16f82dd09ce261c35b414f86721132045c2370116294c173814f05321b020a7c1b1137a24a4301886710c621a42e487de81171d7442f403d8006022c15a886d046e00f416f8963111a18c445c816d137a06c445388bf081e15ac38381358f72255a050c351146d00f615982eb046e09e4594836f075e1fa43f3896f0f32096412d816301420dec02e80570e76209416e894708f6051427383a5080e225c2b186fd09ea00f2050c2b304f208dc59487e912de09640b187e7100e1e641d782950e7622242398481029e225c41288a3026a028436342b590da0b9c35d82998ab20c6411884e6826b222445184730a12225a045c003011621ac09a886d046e09e415988d1075e1cec41282dd128e05142738297880e159a10fc6250d6d04d613c8135075e21b44948866826b21b417482b5026a09e411b816d0b8e1a5c3f487ef0fce1eec4b786f504ba015c21a86e70f421d043a9856f0e3d04d614c82b5056e04d427a89290f0226f44ec898711461b04207850d095a25e41c1849b0a861e9209ac27916520a6417387e90f3e1aec25684d3043e228c3128134843f103c24b408b811623144b1888c8117000c13c808b09ea2c5444789d9130e087c1d786311111087e447827905660adc15a8297043e22242e386970fd21f1436289bd03622214445850d07a225e210fc2e70d82139c11883190ab6290a0dac7e90d2d022e13c82e70006022c1d78b15111e2224312873b026b1b0427382310632156c335866f0c6a170c52b40a1882a116c22c832707be0ca2045c54316520acc045885f101a1b1c3d28299056a0adc13c82370fd225bc0508135065225e438b84cd083a106c03183d50dc904d613c863707ba127424c840b095a06d40b68134836b21b43608625164502863f487bb0566217c40686c7056a0adc17588f901420c8c492886c81430acc3cb886c81172ca440686c70f8e1e9414b8299056a0adc17482eb0fd21f9c3f8896f0f321ca4050821f011625e437787d5099a19c431d83830bea0edc24c408b901a1b1c31a87a505320acc175863707ba127424c840b083a106c256808b00a2113c447888b0c2e15fc0da408b856e09e411b854104ba058c372808a843f105422c849d092e0f7c1d5897881431b1c15b82b305d20bac2a08917043e02843818739026e24743a249258d8226f431288a28e8b1d143f8491d80a2249210fc88f110a220c28a821e8e3f0634110819881431fbc3c1832481171c7c39b808b026e028248bc2b7056609e417482eb046e150448b83290e061ce409b891d00a2249444789bd1109249647c87a90d7622a248ec7f10e521f9c3cc87e912de09740508163064d245e3f78783064a1b1a47cc4e3099e22a209ac13504b9234602e89ed123a096a0e9c14903a606e20a5c14b02e120163fc877909291db63b68804914b1bdc3884813828a1582400c40d10691f2e19583548f531084267844e8e5f01743974797836227fc4524781836222da3bac689124d1dae19983eb06d91da64a0844083632c4c27481b08ecb107c227421f89a6087a0d8cb1303621d7e16e84e68ebb138c35d4757833a066c0fc82208e770b7c3184735898e0af4358472785761aba392c69510ad1c8e196872187760d5238ec339082f103c21e436186c2105a01ec71d0dc20d8401e414d80a2114a060c14d01811c36468825a882f105c22c46bd881a1162352c3eb073d117622e84a28aeb18542d4454d917e15ac45c454392da2ca2266c4970756127222fc01106f10c8e31b832288bb049c25443258b9600441924327810a1b9420b87a1064e11621ebc23707ad0c8e0b685c706450f5e15b8ab287ab058c12e437b84f21a6448e862086df09e41b7433f85761abc0ea829e86530bac17488d2864b0f541ef837a8403172c34a40038006211a044c6cb05d20bac35886ad0a8e1cac15d83b111c900161dc84088007)))) (q (q (ReplayFast.packedGroup 6 0x1ff25e9c00b17a62fb61c6835497d717345f44bdf918e232444888b50dbe2f7a5f4c00b06ad2f4e2968bd297cf1b6c4584be59192227428088b297b32f6444b4be38b06240a5f0c89f116a24744484bdf898229225eec38d06a52f6e44d8501116126b64d686ca97b314044564bd7898222b25eac56b16292f4e2518bd188420d5a5e7c3c106a52f36348846e9797006c00e82e4962f10b458b4bc98a4214740164b3384662cca5e3c4210ab229bc2544b97803e0b5c5cb4b5d82e62d7211fc23f0e0d2f163428bc3848609140064bc18d0209ba5d6c577031e2eb25dfc5770b6e17042e8819482eb15dc2e8817512152ef61228243175d2eee5c4847715f52ee60bd8272874f01dc1d34bb7811e11c25dac5770ba216e2298c5330a612ece49f843c8a6314c40164bb185722cfc3b682a08fb71cb4061407b88a21f6c03d4baf86d200325d6c5d10b792eae1b485c0975308343354ba78e7e1c02200c36b0059040e081807c86f30de4200837c974b007c1a8844c9747256454f4ba187ca0db25cfc48116ea113a0f6c3cb03da0c6418a80ff051e007c0f382ad05522a6c08d824909a603720f6c3cb03da007c07d8a1505560824123861703991bde31c86f6973b175451d4b9b85f21b4a5ccc6dd0b7d2e5e039826c893712dc24d4b95881e12bc0714b91972212925c9c42113c62e4625180d1072a007a520c68b08ea2902275c9e117220b8635c86b709d60b825c8c62b05c10fce2dc83f30b79140e33d85030c961924016876985f21da20e2c1c50059140e33d85030da62e3e096852305ee00b232bc6570da51496292802c971b0fd41f885c097170b2c164801e85a70b544f082d315192e2620f886087c31b241f08386970f07741614b8589b6135c00f4b118ad62c425c1c1ef03112e06296852f00592dfe27a84f714e61b525bec3c90796114a561c17f07be16b41e48ac296f71bec4934b7983e607c413947e180e60a0c3f04b778982299a04ac09508da107c215807c812b010404a4ac9825a2b225bac4e109ca007a5b9c4d709512dc62ff85f9042a072a5b7c097025d2db62fc85fd0b0e2dae10981ca92eb0a344ba4b6987d60ccc1ce4b6780160e5c0e643758b8a0d1c1ba4b65828a1592467c56b119d2d8e118831c87c7024c006400587c60012046c08d00192d8609e856096bf15540a18ac10cd52d760c781a88d9b1e8440586cc96b707bc1544b59900e1de436586c7092a081c1ee83868fef15ac3fb4b57877a0e7a5aac87902da20ca5a9c01909e5042e0858887096e2282329c5310ca61b4232ac6550da52c1610c802c86bf1b6c1af4af7881a23b201ec24d0079151613b85448b7f093457b416f8c1205ba2ddc5bf0b75290e1608a42807b065c01e451f8b92147a2a2c5c90a892bde3618002864708dc191471f84f21c7a050c62701412b761fa8adc95cb172c572497f8d1e25fa538c64714e1279e2c38af6937b19344de40c183aa03023c9c2110f25167e2cf8b048247054c4f340498092048a0a6c14d04b92d461238684969f13ec2598546969b29bc2514b4b800e01ea5a4c6db0d592d1e36f84c114c11c3615c870c968b0d3c2294b4380ee0a1c1374b4180ee123259fc2b90d5d2cf62e685b8967705640ca4b1f8d0e2c7a59cc15303092cd60e485fa947328e4357492f91de24ba555c93f0f762aac21e4b338baa06aa598c45308aa107c2464971963e25c403d4b2f801201ea525ca210d911166280840d0982292c22c4b298ad6280a593c4b314cd2c9600380da96471b2c08bc11708b5292e525879a9643132c3584b1d89920d0c21e49698f32201c4b448f1885e23c258dc17904e12c5e1cd84a2932717141a38b1491a309ec468805d132504ce0998548962b1a5447a8598962703641574b118c0a165a040c0af0101179624a85e50d8d293e52786ac961f12dc356435986620d62586c0d909512c2e1988354960b0cc45004b03884613fa2dfc6790b7d2c0605b80b90082026a57dc077089d2be6119866692af1a344ab4721919a1c8257bc1c90bfd2b0e137826b02022b0a579c24104d60b4616782d1003d2b8e121857d04de09ac2d585ad02020f24561c1f3003d2ad61238ab384920032554c2cb01a2041a20dc3cb020a007a0c5c41b031513a616a84e909ce261c54ac2d30d710b5635d86b705aa261a549c40f119d2a2e22985a704e129c62ea8a65832216e24fac60f13e9290e15c82bf05da1dc437e4a3b846619ba075c2450afe19f4121800d048203ac19985b70b8217540ca4a27802e1f343094559884215644f1404784de011c5454a15820a03ec1564a0187920d524ffc35508a527ee28486c693ef03e406d49e783c6072a4ecc2db01fe1aea4dec57f0d1a17021c1c6910b810d061a48341070526ee0b3823904b9269e4d4844092ef01744a249758bbe1a9a3a2c57f0ca21d124b9c6590ac525162e48347128a147a4b5c41509ee11624b0c50f0d95255e31f86d2928312dc524451f82da147c3398914927b0cf42b685989257101433249278a121b2a492c41509ee116a48ec4c11411245e2e3869491f3128c088c3f50bf1043e08781110d9510061e9840091b70cec46e46e7868e1b9c4f448a38c061fea442c4b70d61144620784b7087d0e9e23b83a686c714441b184588fe711e4529454580ba151228fc16d0b92) (q (ReplayFast.packedGroup 6 0xce41aa83570782175428d85c311f60eec4e3c647054d23ee43587d111f6120457448fb8fa22ba457d8af08fa31f4434b48ef837a1ea619c85c317ae1ea23e8c7e90f761c8443647a990da1c8447787ef0d2a21aa390c86710d22b9c3fa46638e460d541e384a28cbb05b442c438389b2271a153c22b0cd50a9626789c6837b25240afc3830bb206f41c18b0d02be1c845c2844b0016177c16482a5054e061c142826c854b057c3908b85037a0e0c586842d162e2794196832b0cc6133c3e8865d09b6002c0048c010549198e17d8bdd0f5223ec1f4802c8cbb2fe452042a784822ca2152c42d09560a9c15281f50cc619721c1c5cd07052c5e198832d085a17fc5f688cd054e12ac0968b1693171a4423547a985f614b40164383961a0cc419681bd02be1c845c28beb02be1c8426c8339037a2c34196832b099e2e1421689e505ea2f5c198800b078e0b9c2e185d505e20b24118802d032a19141c185c117e22d343d4867d09560fdc15383f903ea05840c3898b17e61a543f7878317ee2f545ec4bf7907e130c4134beb838217fa32ec1f514de19741fb802c97bb0bec17e802d0a5a19241fb49e5825a27925d4c69116db2ad434246eb8dd6225a586c5cd16192ca61238186948b14a45224971848225c250dc12900591b3e26a801e86b3223c206889c838700a45b641bd8b9a057c1ac81c3025a127c0de8b0d162e23321acc15f0e42133c5c286cf06b204b4594853d07ce0fd450d4b9385ae09b2594c3590a4e04b40af8721005a086c2678b7714362e121c1c7cb120e2c2c1c14a6f84362ea21acc7210d9e10841ac89e505fd15465eb800310f621e443f887d0aa21814594435982be1c84210802b14de0d645864b6d80560bfa367c15f0e42133c0e1812d0d9e14b45fb49b193621fd20e1c7210842057c5868009065a070a586c15f15b30f1c1aa49e58052049453784aa91af1a544468a0911351c860af859d878e0d6a1acc009038712ac07d812501b5057e0af81c306b2235c2ce85a517da1c841a78bdd13ca2c3400649e59726278c0e082a50bf619740fa47218e4204b41ac81c311ae16745f6821715b11c861ac81c3042e1c824b8c2d104e1235e46b83590386108439184a9054e15fc2ff48d786b2070c0af89e517d625c439088d715b32b6458bc3f500592b662fc85fd0cfe0a9c25448d78436233400647218946129c33f82a70bfd0d661ac872102be2f740e1859d17da2b6446b4add83c219aa46bcbed13c6235c06d801916d617ec31f82fe8e43070c1ac859d17da057c390812d15b32b74016472183860d642ce815f162e1c8246bc42f15b200b2390c21717fa0d4a1acc72102be070c1ac8bdd05fe057c0e1835917ba1c8421088d700591c860e1821b0e4206f21acc9e517d606f4016855909462b741fa8359003a2db25fec01d16e106f610d81bd16d92ec647887f709452c3601683ed12e310bc58646bf846e2ec20e1c5cd03850eee5fe8bd6842f0eec19683528387057c17385c3038610845ee8217178e036415280d10d7e1fdc25182f105ea2fe45a68c0108fe113c3448970980314f400683f507ce0d2c5ffca1b003d2d365a68bfd8a2e00b25a6c4f516992fe6293802c969b0ce43d447f7865a00322a8cb551091085e0e18bdd042e154417f47d18056086c1068bf88f532f5c5f886cb101a1ef44b687f68aa3086c1068b4d00562fe42a88bc70fa21ea25a6c1c3084200ac5a64bfb86560db25fccb770cd5085e0e18bc7024a085c29686cf0a322fde5bb8ba900592fd6143826c96ef0f0420442178386108439184a283871adc10b81c30ba60bd44f28beb05ce0ce42e18bf516ee00b25fac9e5094610b41ab41c3843608340e1866a842f057c10b89e517d60bfc4f2802d0a5a15642514b7789ea145c5f88be70d962034405896d12b21a5444688b9117e23145bb88b093cf27dc35f421793ca057c2ac821709511f4602189e6842f009c10b4559885a10bc006421786ae0d6c00487d083870f041ad415f8ab2070c5ee802d042e2fd42be85a502bd2fd62ac81c317ba00b4106821b00160d545f4c3c10cd5085e2ac81c317ba00b4109821b0842085c2be83510bf62fa453784a3005a086c1068bf50aa31544335446188c20db25fac4090cd52f76096812513c5085e10b8bdc97d31084003844f13ce2f1a5eec0270386002c00383550036036c5e342178b0e2fb20e1c55900162f745f4857d0b4a057c01680d7025a129c537839506a5057e12382170386057a5eec55917b92fb610d82130bf52f76005835706a615f42d2801b07762f745f5c12d024a129a5eec007005a25ec06d821309521a0c0af49e781ee036a2acc0290ab200ac4f382fe97af2f9c4638bd71191279e4f384210a5a128c1c68bdc932f08dc4cb4bdd801617341aa49e780162f744f349a7934e1a52522c4271489279e01485590056279c17f4bd78dbe22d24f3c5590052002c00389e701b6006c1a94bd397ae22224f3c52d094d15662e685d317d6156415286bf17da0fb44f385c306722f4c28b8bf117ce13d417386cb101a1ef44b686bf0b860ce44f38bf117ce1fde34a88bf11721fdc4624be797ea2f9c4624bf58db21b744594bf3850613324c5c8bf1172231444d88b11622262c4c14bed97d610840058bed09452fc646388c9116a1b7c34a8bef91ea) (ReplayFast.packedGroup 6 0x2c0ba470d8db62d3a116c2370e19068e11681a2870708dc1c14b7388ae2eea5b3c42116e52b862c38ae088c30fc423043a980562d9a18fc3a9063d308e3468702814315dc050441b83e6106a610c0330371307e02e80e2983b19bc566840893e7221c36d8890883310644f94ae382f22b8a60dc3c70b510a4624282910d4d2bfe31485a892ef05e4485455d890a2bfa13bc40d01ef09dc4bb407d846606ac0d681511706062418e81f10ab9010e02180f700f930661e583c30cdd01fe03f80b08f7f216c422874d0f7d305e13b8818942f09dc50b4801900220da0f7c7ff0d5d07a60f481ef06311e3e3c78a04982b227436f8894982721b4608c6df10c9303e20382d6981b0bdc17c802c981706042d74595876616525c9c2811725302632582f70dad060e2178182980f0ef42554a9584f21eda250c2d511d218b454a41bd894206f2602c8091181300e0a1856298030a2c18d48f98b0a0e6c47c4bf58cfa09b2479c67d00e62fd2294c52911e52ff6047800c97f303640064a6d94da1ada5fbc6c1063a04fc4c3423f95de08fc3704be98f7627a25efc247055d1876096861c97bb084c1554b97846e1c1a409c48110252e36206885e96bf2e2c178831888731eec4b784390f41068e140817b03452d6e12989a696a727d43388b1c9683094c2204b3984660a0416b83149653131430786ac8407186c10147278c221c9a590c36f0df92c4e1458add828a0c7253cc13d133129160a1899884070b3c11781c103eb05ec0fa41838492060a0fec64104560bc45af831883f707f448081fb040606622cac3b70b2928961608b2093ef078c59c43498692183c2ca49a582da2c424aec7f11419205e04180a4901f101c00f47c98f92203a3e8c07304e51f2e15c8237053d1ea613c827d102d1c4616481e705511b3e5c289e28a5b14b447b459d84922c4a2a8c9a50d91127e21684a5094603441c8801e83070364478840b055612ac5c283f7020a0ef427941118f4e04440c1444b85062e5a1fbc4d10d9d0d5e23d8b6486632d6c0c1432d85e21e02111c2bf0d6108562268b4108a507961738316837b102c5c24187803a2d4a0afca25055e084c0e6414788f6204a088c1ef0559036e2e9811102be28bc06d411b885a00b406b84aa81b7085406d84d9078e051a06dc111042a057c2e68187037a0d5c1e3842d065a12ac07d800901b6046c19c85c306b6133c5eb85d50aa20b5c3e841878b9a1c8c0f28421022212ac06b8215078e17343e584cf17ae057c5c2844b037612b419c85c306ae1754331800b030e2e2c1188223005a19141fb83f9063204c419888411172231445888bf10ae05b42a78b110f7a1ec2198c6950fd21fc43dd87b30a9e22b45ee88ae83cb17342ce8214837725c412081e3171904462e98215078e04440a3c5cd06b5044610a84cf09b2111c0de834f02220cac0a38a450f51051e088821509b206ec0de84cf09b60f1c0af849f069e0cc4195800b0672170c5eb85d50aa20b5c3e88121028e14f45f9802b07ea19f438841bb82be08542508b85078e07944fb81bb0fcb2e2c15641e5842a133c0f2849f8a5a2f7c5c041e5837a00240af821509422e1420587e504820f1c225844703ca04842ea8b8b093d235e4ae8694893f00540598293062d079610a84cf170a14f40f281eb17d107961fa83e7042a057c2508b8515ba0ab2088c1bd0662002c10a849f078e0ce42e188cd11be044453c863513ce27dc0168bf711ae2dc400c81e50d7213ca46bc52f09ea12b40e088e917ae2ca4363880d0f2225b446b4bf7837a085424f833114f2044401688df170a07840f2812102be0c624fbc5270a5600b24f3c517138f146c016492d90ca130442f4809925a22ba28cc5190fea215228cc7f5070a20fa10ac5d3037a0cb421684a3037a0cb42168009042a1464254845d13cd14665fb8215037a0cb4216800902be12a422e880913ee146407a89c717ad195e346865697ef0ce40af81bd042a10b4196845d066223e4254800913ee202407a85cd0fa30c5c2e187d0938f145c4e347d184ea1f4443549c78f0200b210ac2d504290eee425816d106908560de832d085a11740af82150a322f5c1dd822b138e0f042aa8b8b063114662968519005a2f7e5bb82a6971b0b4415442238376088a10ac1bd065a0cc447c842d0952034422e815f0baa2f7c12082c706620aa45c6820904292e360058b8d03992f7e0de832d0b860cc447c85cd0baa0ce45ef4b8d805a2fa40f082a90cfa2cec5c64be987ce0fd43354215837608545f4801e91f310b422e88f914f200b25f8c24717c52fae3438a8297a3091c5e84bdf90d221ac34a87e90f76219c5eecbd50fea181432e4bdb832600b232ec65d10852f460e482b0969b09041638bf2925b130444541bd8ba606f2261c92d09852ca63a68bde962f2f6c463474d8e9a2242586c55506312bee03a8b9e91f30e6447c4223844607d2088c39902211c2e43b850110e506e615182a103fe06e207cc0f90e1506f62e681bc95370c5418c828b15350a9e32582a680830104006426f850209ba53cc5f9042a17fa520c27b10311d1e44e888f10b21d1c4154a1381aa00324f2c17b04d523ee59f885091df2f5c001438385720a8a0dec1bd06af1c8c31e8a12854b29e442341bd97a206f41c186b6837b06f433188ef054a))) (q (ReplayFast.packedGroup 6 0x19fc5db82b68237271408d8647151111a6348846902562a92370c6890aee272c42746138cfa19ec03c8a8a89370b6c49440618b8e1a6c47a8b10806b256449f840f110a1ab421e81dd01de0ed437e86ed002e1c6c3e6893f081e10f41da879f068e0cec30986e100c200d401987a10bce126a370c93f087a0ed44a18ad70dc12d7e28084f710de0f56250886283df0f540f74b57925a21b24f2c581065627323a6c74d0942224e4f2889311052cf6573886c939f273c4644b2d8a22110456dc34711752a5e2e98689123d27964498a96938b046c4e248a993ca007a2aec5d30ab9042e08588a9116612bc4474ad7865208e430985730f412ace1a9836d0892150a550c9eb073d14f6448874d088114de29b84a10a79068e0d1801e9127103c2068892953306446184a6785ae2ee400f409b8012026a2b2c12905fd093e3dd8b1102ce05bc4ac856b14ce27c42ca824f05821e84380818b00490fa61f483f50ac9299620788aa94c711b4048802c90fb217459f8846845b21f4116885694b315dc55b4a2191220d1c45e47d78c361f5c3334a0b830216aa1efc5d107bd2816346876893cf182c306870093af15dc5e249c7827230024d0c2f512912646199836c92e3035c5ab482f8aee20ba4b2c0c502920a8a4a6c68d14c523f60ab81948f6b160c3da41e383c60732371c7a10dc523ee2c1818f0e7123c62bb8b3c8d7b24340be801e8c5f173c2bb8aa4813f13043f487e70fe225b449f87990f66297c50286bd0c5e151c2a483d3013d0b9618a831b17160b5c0f980fd05c9027e086809f1461205e11886668f9322b436f88ba8d4f1a9c255471f9482211a353c3eb06662d5a2fbc8c10ad622ea104c72306aa17f41e082090cd10dce1ae8373102d08be117817b0359167e1fc8a0a8b3b005405841778afa05dc2d5452f80ee09ca296c8bb10b21c7c42140d581aa2d5a250ca3518462e0224fc8fb10ed11962bb834f16a22acc342442d827229621fbc19117690b3e1208971059e078c15743098d0e2682148c7230bfa1c8c2cf8600851f1944532418786da2a92040c6510c0101fe344807f0a5e01fc3448beb0a5a00b203fc07f030e16042c1857f0102035c09683028103174c0c3867f00fe1a24148891f0d461a8414782b70912149c23280808523174c03f829113cd0c063e485f6830f061c03f851b0a560c02181c027001a09240c143018ba62cb20c3c68900fe174c1078187044b275c01641878ba61a2403f820f154a0c0429e8369061a061c112800c8603083c4e382918c8e08ac4e283c50aaa2d7a123ca210d8d08963ea8990841f0fc41fa85b6830f14f42008aa4830730a4158411b841e082c2dc407f80fe2b5c0c3867f0b02160c2bf85d30306046c0064183801a19141fb8182830f01fc34481870ba6191420289eb052219b20c3c07f0d12174c0c382250016091c4eb802d01ae2d5c21386a306da16f40ab82af06020ac2112c07f030e174c344855902360034612849f09a22e2c1188225005a0bcc4db8a98844b174c3448225138a155c35041878ba61a2431e837b01b22e4424f842706d903660e0861b0bf501fe250807f0cfe160c2bf82b701b223c408d84ab030e00ac1c6859c8237036421688f080ff174c08d8689129a001c005824711fa00a432287590e7216dc0c7815102ae2e8400a809b15b619b4184830706061a9c157807f091125362e986890ab223f432289eb0b6e12ac1b38bf891fb046c34485d305e60c322cec4f3039a04142ce442d980e2592186caa512f623f42dc411b8ba612840c1830d084e0adc3ac8bf102350c3625081830ba61a2415b830d0c8a1ce42db836707ca0034550866d06161a8a186c4a10306174c344811b048e275c01680d705561a8c147830d16dd046e25081830ba61a244a6800d085a30940c3811b005a08ac3238bba984b128c25280d7154a0ccc006494d83063094560800d01a215644a64c25984a1d1401647bf8ad61efa582c889112e22f45ec86bc954b16f458285b693d70fbc1f585b6932309244c843f7880a145c336823106120fdc2b14311954a263a148c23107ee158c251831113d501f62ef807d0522004a13bc89d111e22ec42c884304ee20aa0c4c1f10311127e1fb849e986f002c58c4b8d971a21825c8c3f71721309661280d703062f440064c25804e00a46124c35808609c2619c05d04bd020612480d9005a013c5ee81010101046e014802701ae003408d81cd077a1f925a8c57d16a12f765ee82ae8c0b1ac43578c050c0a2f4a618c22903552d5e2558b570949205e40b8470985f05f42d8435b87920d6a4f5c67b0d45229645289ea83db07b416a4c2d803206044864af384820b44579826d030201cc00f4c2b8b5e036c2d54c2988160732297c52f184f0bf436a4c258736046a2bac5790ae92fb611586150c82199a03ec28d00fa25d25ddc66d15132a243334985930a1ab232ac2f70ca9092e004800b04952e661198b69802606b221fc05f087d022636d80888d6b18e435a4b4f8a822e620f6c1ed15451f8616c87e08937103c24d46538d1e194a4cec64d0a5314a42bf895712fe1a3c3688533005a084c3008bed077e25ec5b485c08e772674273898c8dff1cec49446b58db61bfa22cc6db08b100f6361803c82bf09040af41ed8d6a07b23f0c0190fc106ee00e81ba82eb) (q (ReplayFast.packedGroup 6 0x43c2a44035927e00d428847ab8476015c12e44398ce219d421c476d967e1db43e54693827a158a32ac0c7009d1906240844f160601aa104c6410411194e349803c8c77002c4f244298c9a18ea181c0d3060510962ac8bb081bb10a4561407188460372006c07100190336066800c818f031c00640d381a60032033c067001901ae035800c80d301a40064045808a003206ec425001900be017800c8013002406e40978012025a003c00701b91276140849c81fb2ad44cd40f581fa03d457545338d0e19544cf86530a651d463ec87ed00191cbe4a188b4819f033c00646cd881a25a2351c40d148e1a62345c5c7119d18ee2bf87ab135d155e5d68bbe82070b6c08186b8813f1f9c04f880717710b8603b898d05060b845bc8a8c81db03b407985488a8b09a41ef45358966236a271c0bf11c9008e01080230c750bbe36d8501098224743c6893f0f22201c3d787ff0d962ee427e86b105de290a15bc2f5062d023e04782b688d30da4234449d85b20c4a23ec12d061910c63408a5d056d10be48385ba87e72e8433243a190ca03565af886080f7108406a84ab0fee01ea06ac42f001200a406a433586d21f8a125cc171061092639788148127174c04942198ea221820f6c6510cd507ae4f084e314da2a2a0efc8471062217c07b8818814b3094426404f809e0032049c1eb130e26fc24e81eb0c2e18b44748093151a02942568797152e224c18381ed054a211c43381df10d2092c42f40ff91c2214a049c1eb014a198432d898701fe03ec31688e90c2e18ac34586a30d42175c11583070f46024c23080a98b7602a42db40938f460e8455f802d025e119c04982b70b6d029634485d70149056e07d8a150556056c0e640a58d12247c35186a103d6261c07f80fb0c5a2a34474849d0c2e274c20d84ad014a0c642448219120e0bcc1528248849715ac4524249908e219c418886503be151442f4219977600ac1b587590b7602a62c18194814b1a84351847d0152224c05286810d0608d410c8bf104922734006835d06ce2eec31a8643120e2bb429a812f05ce092c36689230dd5092e42288bd1122230c4e187be814b029400585810d0a0cd44e640a5814a092c33f858314220032125c6850862273210cc681049602941f985b704322cea185ca65112107ae34486b70d720414350830b003e07ac337855718390c2e351830b183112762ec8625093a2d8c33c86a306161ae25b1c6250bb22ed224ec6250bb219bc24e86250bb219bc33c86a10d6e155c60c8c1c893b277424e420b8432082c33341f1879607c4560898f0c651c461e5841b0e210b7616e84e68fa318d452542dd85ba2d8a143c2870fa128de1ae8a3693af0da44eb4977801615f44bb4a378c6a213a4c0c12d0a6d14962bb8a3680db01b400645238a461492370c3f50a6d029e19586e0814b0db45d0898080cb002c2c183f280630294053803100c92ebe39c85bd07e62fec61b4ba588562962157c241055d2b563278ad4885710ac214800c96fb04b40164b6b80ea04142274a1f92fe29fc32b85338a6600b247bc8f70059236e36d84fb143d1c46155871101f6007a037c06f001901562078511087a2c7402d805511b52bae0e48bde900b12cc4028a9e958716041b4898b0a3a11a65e68469131529e65ba8ba494eb16ac2d4818106a2007a51fc07909ca113a4dac20f154909be2e8826e808f1a0c02349af8afe193460089bc84d719f4135493385e60aa2328c64f0ca200b20d0c5b703421702109cb6b04260916179802c8207040c16d82810466261c4cc80ff17ed040e140824505b60a04081898d0796299c07f8998820709a4081898c848b09144da806d130d1336247846c879304b453a426f8aee2b0a134c26f0b6a0f241e584cd050209a4454c18f02e618c62ea8932899b01c4212845284d313341378281001a108c622807704d2004c2ea8630899b09bc140826d04d601c40b9800d0baa0a04137826b02e609b403884cd0b6a0f241e583bf0b02108c19b844d00260d9c5d78a99005a0a043cb8a79091916d61408aeb05ae22a2137c281048609142ea800d04de258c2da834f07920b8c533807704ce2df22dac5d50d060a0411985b50796114c03b826716d116d64b185d504de28fc171828114ce007c03b8013045d09be1378267048601e403b8071050200345be85b5135d2df61e489af803e004c4d745b58cfa15fc1478683077e03ac19b85b5002606a2137c57f0baa09bc622867d051e2df46214c45850209b45c9841b0792114a137c683084a108c13781730019310e5c9863d01d531063798a9e987f175461ec63d15f12f865108be0877318f42bf86190cd20ee42fc4c3b819612a261ccb8b05e60c62618c63d0baa185c57c4c298916158214cc57f0531309640f8837110603dc44b45e58fce201c3f4879f0bc9301e0a881948643256c544425982ce00044dd825901de0c82600c7930c012fae259867112b21e7c5a485e78bce12525dcc6c7040e1b2a4afc28b12bd00e601c8a42976f21bc4fd8860976b1adc2d483c709392e461f983350b792e062e389a4858b097412c80ef03ba0b125b7c72b14621522593c6df164d2b5e23f8a52828301d40a080b29517138c2274a898b8a1a524e5c3c1078e158a27fc48109fd250e44884c1119123d6048808f044a00323e6c6910b6e) (ReplayFast.packedGroup 6 0x124c06287310e320e0a060c037086e03c41db86ed0e360e0a029c96f046e0ae412f89590d6203c4535808b00a610dc01b80c10707018c13d886a8183256415c86b1167e0edc0538767046e1c5438d872d0dda0dbc0ea833f117a0a8c17584930189014e4b782370572097c4ac86b101e22cfc1db8a6b01161e84060827b00a622e43778b20818308dc4ac8b3f15ce17844b782b904be0304433421d910a018a060c95905721ac40788b3f076e1d9c11b836f06521bb438287330e361d3c1fd81b9096e256451282b90d622cfc3b38237086e015c3d080c5022a1f2c4cb821d0181062e4ac82b90d6212f459f83b70ece08dc0c5838283a7074c3e5438382961e82104c68d0c9a02f207bc64301ed029e32180a701ef1a3405ec6d3171e1b42053c6a90116029c05e8c13116102f604584a1014e082407b89590572093436f84b311721acc3018383017a22fc2bc863f0bf61e9c185c5db15f102f64ac82b901161284053820909661acc305860d0616022c25080a704120f3c05e82e7129102f63b387cb132e06cc05e84e28707256415c808b0942029c10484b30d66180c07b86df097e22e2185cc0d1291092e2ed8233077616c2104c8a70dbe2282053c0a707a9062e249818b02920e0a07bc3d50b121e7c3b38959057208dc05380f70dbe12cc359860315ce18fc104837f04961b4c5bf874114e5092e11b82b90ece18fc10484a105ce30343e5897f072e0e3c0d7830b0cf211fa104c5fd0bf206bc33c8a1d053d03de04588b10d52304c053c959057224c4432408b814e25641fa808b05721acc57386030d0e03dc3b3863f0a660c2a053c08b08fa0fd407b87dd0d0e029c4b78b1f0bae092c48c87b7041212cc41c414b83b62e9c0a5430b89061b42053c93f014e022c23e830b12b20ae435480f702161acc57385330572029c045893f08fa0c2c35480f702162564359860315ce1a1c3b3899f0c7e120e36982e7025a1f2c29b81af07da17f2185c8ab11220c2c25b8a210879022e045847d89420fd6053886e87770d4460e408b8116218a146c957133e036e107847c8117029c43780f7011612cc432408b92de0ae4053886f12b21acc30185770bb22a9c2d582750115029e06d8ad7014d08260b0816d090620ea06dc865014e1b6c06d8161090616fa06dc0db12b20ae436d86b1095a2cfc3018931014e25bc11b825f00a2218c3b783510bb2307411985be81b7219c4ac86db057224c443189590db62cfc57382b90d6212b430180a712de08dc14a842111f20a3412f805108a6243c06d83550e460824331801b003a17245b3845d07ea2c940e58290851b029c0b0816d090620c210ec0210189029e4ac80a7043a219426086db1459087605386890d86256415c86a9052a27cc59f8603043a1624302857f0c7a174c3eb85fa843b256415c8b3f0c0625bc44485cf0aee16ac0b08a6b04ea1e1a053c96f0aba1e5c13a828d1232058410e88670b9e15dc4e0890b0016029a10ec2b9046e096c48c824d0f6e08741dd45df947a16a2089c57f0225120e4ba85df051a08cc2418b688cab25f43bb458d8dbe24c20a5c58d029518be115814515ba0c6c20d8a6e82fb05f44c785b0884b156421281690951133634884cc8b93117429b84a2847b08f438345238ab204140808c3b0736013a285c4cf01ae146c4f144fd93462c3a27cc3e30ca907e615c81f8896304f461c447f8bf617fc1f7839c88f319fc21585b70b720dac5ed4285850a2a9a22dc5810b0600321ecc5cf07b10fee031800118410e2e1c58494870315f43fb43098de20982111c4b304450bf627c84b107f6151a17dc5830d090a262918c27005907e603f885c83df079c156419b897a1c020c9c21b143503de07b8a52821b04f401640f7952e121440c830904ea174c049810d03262174361847908fe1d3424286870942217c423819b01ee219a086c10d08f211fc2bb85cf0d0e0bdc4fc819c8327043434382fb05fa148c47b4187975e067401580270326061c317832b163106765958bae80ab12dc02a419b90da2064431885f10620c8c1448846821b195c2918a7e80730e04573886710d22b5c40c88650d12174c4fc8797123e24dc4188275108e21841d080110b9205b44d287b90f821f0c40387290f661d244a5819b033a1edc0fc885d134221bc36d81ef130613f401c4087882a142c043845a806b12dc01a403b89ee12cc3f487e70fe225643cc87b30d6207743cf841508b603b42a487a1092e043401d86fd05361f6a50ac4bd157128465ba881293cb2a0c29186d091b71a4446d465f827a197c2038c3893c3035c46a49d3881e25061a389409387083401649b18db22b2a4d7c07f13f2000c42e492b84622dd2465c9071256241c016822b0ccd11be34888cb08dd023e34888cb179a11ac048808f1369232e348867f119610aa4cdc3c3081123d61b4836b0d2223d2289c5131645248e16b8317062a050c48ec231003d23a629186d691c31a3432185cd097e23c41058c0691b711cc1b5846a821f043c09b48cf8d2a256c51247d785321f5c3c948a58baa2be240ac14512bd10ee2c7843a8d4311fc35047f78af600323f6c16708720ca2273c9890c4a251c25f86c102fa139a3ecc5c51361132e265805b01c51f1e028804e8d471a643f4895909921a8c1da86ac8f7f1f1c21e47af8a0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9400c81e1165e02bc18941af82420bcc06b8b8509ae1f940d4c1e11871057617980ad01ae10841cd845d16ce2e140e087e482232b9c35640ad81ae02b43678ab505e6102a056c0ad156a1084096812b037a07bc22e40ad956a035c014842112e204b4158830302ba240c2108ab5005225c409681bd08ba0e7c00d80d705620c0c0a98157035e2b2429580ad0c6a27841b681110b7502b609689e10942142c130842101ae2f1c226845300a211741bf82b309ea03f45a580af015a075408881a884c30b545eb41d587f609841f48a5703aa216a130c8c7117e153418086c68223175421080d7178e114c02882b301fa142c25083fb059a2f5c43481110ffe098445d8ae70d5d09864f8886c8223170c4b681110e49075646388bd108a05b418441118b861d6c4b682610d3a075207ec0d7005210841798111156a03f420582b10cf22e14367845d025607bc1cf8303077e054c61541ef81ae0aac205839517a2148c00f41118222185446f88f903822e12088c34f0af6002c17980d7004e060c1208111039a1b3a088caff0ba204420e6c00b004e10845c281cd08ba1c5c1c88b8a81fb2d4407e8302822304442d781f303dd11f6306860b0df910de458889b162e13dc25088a687f72bc443543f597fa11b2174c17905d106d617a81b4837f06fc00f40bd8db61ec405e420d863a083417f43e98b8a172c41e43d7881e29221ddcae714c10e4e5ba8542870718fc47343278b02160c1f142b797860ada132c139012202d207cc2f1055900262508283058e09044aa82f504ca03e409c8009000e0ade034826c84cb0b1c15b40bd9772297c5b7409f8dba027a04dc145178619f4141809b017a02d41f482650705026e33e83270ed2026a1c1c67d0ed20c744e18316818f107c28e88da80df01bc0638106867f08cc2ea84e6856b1c0c29842a38502176c0bf8233035a2b8c16c890d0af62f04034801285431b6c2598a9f0d62125424b81dd075a039c513429f8392070406980c90726007a144cbbb07ca19b213fc3a10d8d06ae0d581ad031e2e0a12fc5ad0656242a12dc4c915e9074e34681d2843b0c64336813d0439092e2ed8625147629dc43a421d880a00b20f6c4e1052d076e33f8b9083a727945418649051106e6000894e836b0b3433e82d50e221ae20cdc0cd003d062e25b8a0882e319ec2408b9f00ea29e20a5c5c50d35031607480c4829312b41e58a071495044e2ed898881d32d0c0b98070818b01dc5a1817b173d03062e3869a814f1a544ad89f08117185408940598af2282a01fc00104f206d201ec13d0ab607b201bc28315b900ce4c7862915f500862618a0e8003029c437808b10d61d9c4b78959057208dc36c86b10002131c07483d705420b9c1cb400192b21b6459f82b90d620edc01981db0ece08dc3768733006e16fc0cb814b0f42062c010800102920a7c15182eb018900860198959167e076c15c86b1076e1c143a787010e7e1bb43998767046e05c44f881b9007e0314010811503a500de01989590db22cfc15c86b1076e076c37e80370ece08dc1268541028a00f40a580c10f422bc44af82e70f96265c0a4849315de009201bc08b0d52066c5f383830b7e065c01b818b12b20ae404586a917ce1ac408584330b7e065c59f83b70066076c3b3896f046e2084450827b00b20ad44f686ed0e0208743f387330e7e27c413f40378336022c3548be7070616fc4ac82b90d622cfc301803302c224fc24885d5006e16242d8833904be092c04586a917ce16fc0cb8959167e0ae435883b70066076c3b3896f046e221c40e825b157609ec15a89ed13ce1bb43f3873f0e6609fe40381710eba259201bc4910706256415c808b0d52066c5f386b1167e00cc49f8ae70bc200dc5e9859304b6097e26088d11045096e4b782b9103a09ec15a821c806f256404586a903362f9c59f8ae70bc212441c185bf032e0ae435883b70066076c3b3896f046e10cc520825b07ae1bb4382814b0e361d3c3d083fb006e08764ac8b3f05721ac41db803303b61d9c4b7823704f601643768705004a289c399874f13da059c0dc87e7018a201c3ae419b811621ac2a0896f12b20ae436c86b1007a29041eb80c1846e00cc4ac82b90d622cfc1db814b0f42076c2a0896f04b610dc0c58024807b00cc4ac86d9167e076c15c86b1076e1d9c4b78237152a194c13c899704b60f5c513803d086e03020c5c03312b22cfc0ed82b90d620edc0c5819a83ab07542ea884083ab05b42e688b88067029c045803300c621aa078c14500a62b72060c4930049018e36c886e80a71014566866d159e106c4b9403392de08dc15c825f14d61d9c4ac8b3f0d620edc07880530b12030403186ed144e1ccc38d838304f61e842f4829f05460454019821d018900f64ac8b3f01161d9c11b87a1007a17a43e5406392de08dc15c825f12b21ac40788b3f14d6029c045876703aa0cfc15181150066018c25b8c33018a1cc43b183bb04fe231a1ddc96f046e0ae44ac86b10ece0cfc03184c105ce29ac1cbc24d072e2bc2031c96f046e0ae412f876712b22cfc0ea82a300660cfc08a82e70d6203c4535824d070609ec57880630e2a1cb40628931072f219440a8a4084ff00f413f4383811621aa060c96f046e0ae412f89590d6203c459f8a6b01161d9c21b80370182075419f82a3022a) (q (ReplayFast.packedGroup 6 0xb5c60482f704562c32150c23305020c5214cc1d903ae2b92144c07112ce02ca130c145090207b451182d713320052116c4ad0799086607782c284131b6434c87e712d21a8c47242018d3208b20dec90711e106a614082a0832f18f433440b380e206f2035c06b0165063e3f887b303de1cac3b940bd92da07bc05e40ed8c06263c5a48a9f10fa01d409f84ad1552218a073c233062a266457c811f120d024e32183c4807303dc0178093091a1a3c07688650942218c01c886b12c621b4259864301ce20bc43383210221024e076803910d211dc04940ed805e21ac4b18c128127128410c886110ca218c017886b01261fa43f389590f3225ac1ae868d01da20c42ea8643105e16dc43385690b8a063a076c4a110c600bc43587e912b2172c07688670ad6063e59386e310da13ac16982a481db1a3425088630fce1e640d4403b8fd21e7c4ac84b3153e179c01d4093805e21ac04982011061024e017886b1512219c34686430aee0a2201cc0391062024c240847710ca063c1d080ed09da21b2076c4a1043221842f08863005e21ac07687b10f3a25ac1ae868d0baa0dea076c4b3166e151c1fe80ed0ffe1e744b6896b06e21a52076c4b3153e1ac40ee80ed144e005c54487890fd200ec3cf856d0715063e017886b09da304a06dcbc30ea1024e104802f133a123201cc1970072219c2bc863f0c2a17ec108807b8d1a23c201cc63f0a52128410c88610c7e00bc43585c7032e218c01c8819090221941d0807b0fce1e644b5835d0afe26f410883830c0217ec4368c1306fe180c402407b805e21ac34a869b18260b845784039805e0274104848c805f00bc04985d310da24dc188402f866200e4430886507420eb401389f90d12024c2e9886d152e00bc42f80db10de000c42e807b10c612cc1308a530aee063c1808baf0c6a15242a5819502a2091c09884470892243415980c9020d0986049886d13f200bc14c885e81b70eb43448643173500e643280930ba621b401786db04c2217c43780db00710eb64fc8093120e21b4017885f031e0a6601c86890ba60a64108837b0afe294c23a81df120909862bf88650db60984437418f812621b4017885f0ba627e43448a9714a615dc42788f108ea152c222818f17f50cc6198802f15ae217a188c02f10bd02263d887ff101a297c2a386ad0d6202241d88b86834710142038b3905ae266408f814312f6068a150c17f17310a6e1188c3883f30a2c56841ef8fe21ecc3f388070f5d030e1198b1280ff176c119831115f101f64908aae805f01fc01780c303de01f2061c0c3152e211a061c02f00fe0a6c529848503f2219c12680c283f300bc242807f0a8210cc33a889303f210cc338840d1002272450b881e85371fcc017425f90aa0174413407f805e2a5c03f41df93d626420c3c5830b0201a43da4157949a19aa099c02d080a14741ab40c38866077a03fc5770b9e24e40c3402f8ba61e9421980c300fe00ba073c36b06d2118460686d681872a14017407f891229a202fca99005900be2198865005e218c03f885d10de1b6c02f402f84be20443d9880d0f22202c207815710ca130421e85d9098221bc4ac8b4909f6103c3cf8495075a1b6c35881dd092e039c301858906721bf41508a7b0b521cb45f581550af61c3c017829b018604cc01a425f90ca055c214886f09f6103c36d843309821a242e785770d8e18d442785b906ba097c0a883af0c0628f41ec43af90de13ec36d8bb90d8e1b2c20784c1153e201422c87ff0ff20f743bc8497022a234c31a886f09f6103c3448861066a10f45ac802f06762a5c2f586e5075e211a214c86f09f6103c36d84c10f1a1e443bc87ff16921ac40ee849701ce12541d686cb0d8e2ee408a83dd11c9055e432886f0852218c26081570ffe1e4453e886682af174c36d86891692044430189f90c7a0a64332820b000a06540ab85fc88532a5c219886510de1b6c4d7442580ba00d205dc8070ef202ea1bbc2bd12f10cc6049886c830f1a242ee85cf0d42061a184c0d305550c0e1bb86ee8217223c0858a7c86031ec43d6879d100e2abc51b89fa8423084447e424384862c6a17dc6271835017e54b89f90005015e02b805f11b9016630d8058851308cc2ea82890b6d0b5617c89c685930a0c29740e584f205b43ca80e4851b19ac2028407096200b2142c6db165107be3448a86833b1e9c19840db946a173c2bb868901b6173c14287750aee1a242ee8c23143e07bc0ce81951676152c2228be284c31a2414641ef8d1215dc2e78baf0b7a14c44ea41e784821d920f0c02b004e14da09dc94d12ae0bd460683ed07e210a2059c13b011a02ca0eac24305f507365ba8452837b0034227418f80561a1459d873881d31a0c07440658cf601c40c78064835f22cc44e81a992d6190c1ae882e830701e4488415d80f20e04605801e81fb04ac02540958ac2047404a40af85a22f72056c0f3004901ee056800b01fa142c06b80270842128417989e102ba060c33e80af13c61b3c35384ad09b2135c16487e503ce07840d48139023a01ec2388315026209d40d7869f183906be5eb81af02221ffc401896d0f661a6445884370a9106be5eb88c517ca1fac45941a985e6035c05789e309ae1f940d486ce815f057417989e1015a002c06b8421024206bc22e84250722114c22681cd1716) (ReplayFast.packedGroup 6 0x1c7c13a800f07f608cc56e886502aa2fdc43684b310ce1b7454487e912b20a14423836f15761bf43b880010fce201c3e286350ca224043638869167a04640ff82ec82af22941fd415590ce0ffc38f8275001e0fec1198add10ca1b7454487f10f661f9c40387e912b212b404981310a9e0fe44d983ff0e3e04fc25683fb04660b9c0aa898702ad05564368a290d91024e13a800f12a20fea007c3fb0baa003a029c94705be0b344c3875f080e070c5378b7d05c1003e1ff871f07f609d40078139027e0c141878907114a0f144c382e4801f219c1ff871f07f6003c432823312be0b9c02984e30dba251c049886e80a70fec11982b307fe2a243f487e712b2201c0298c1d128e180c357886c80a70fec11983c50c6a190c364886e801f0ffc1fd8275001e089c0c881a517060554005828b004e00ac10d830d0b761a441b6400f8356003c1ff88670b8a211c38f83fb04ea0a2c119805305ce0914016885d140a04b443782dd0ac6204c1fc840710be251c1a3886d06fa00043bf42dd85660ffc25682dd083621b433386d90fa1040611983570d2211ec203846d0ac204044a389da83570fec13a82330355181609c89068c0308cc51d85fd8c56261c4a381f88be7034425445eb9456249213cc24d04f213322f4c2450555179e26f806e847f13a442e423d847a08fa19bc00b0b020da421583368bc7032c09745dd89a2135400f43ef880a0fbc6018bfe8bb3173446545d781ae146c09e84a5084e12822e9c4050a2e158a2d5c293062d15c62b885aa8ba3173421745cf865a00b22e4c13d119516fe2ed8233027a262461c45bd85ae101c1ab45ad8196129a199c3330d4916ae2b980568af7050c2b04461980e16ea1f9c5770b9a18ec2d442b18d222732156c4ab094a0ef45504229956a00b411287d50561069e40387070bc61b1a0cec32308c1054e11981a70c61034e2e885770c8e064411485bb0cd213642d440c98d221d64122899501a612fc2e6817702a6089400f80c90559034e0ce802701a6078c156419d920e1992066c0a10b9a137c5c584bf019a0bcc1788907180e0fcc21740cd8b9a137c55a84bf1562137c55a8577033a0aac0668a7489bf15ec1a785a889bb137c26e45938a92013a158c549056115e62138a588abb13ec04444dd89ba007a157c2af17ba078a2adc02703c624ca2acc2cd114a2e7436086451335155e29585270059153635c86b709ba251a29fc58317511116257844485171c7c40a83fa80771b7c20a87e90076182c5d1410185160c7408080b4837b25ec0de41878aee061a12cc23904b1039e2ea80e6813f140404f443b8ce610ea082c40f1659006600c810483370ec40cd43f787ee155a0dac2b50369141e348850689ff1a4427f4491892214fa29dc4910a7513c624884f089df124427740078922001a1cec49107390e8e24883a281bf124406f44a98952218a252c4a510c5152e50988628a932fe443140cf819e218a26bc4d710c5136e26d886289bf137c43140cb8196218a068c0d110c5035e06b886287230e4443144dd89ba218a295c52b10c5146e28d88628a2f145c43145158a2a218a26ac4d510c5134e269886289a3134443144cf899e218a1ccc39910c5149e2938862871b0e34431439b8736218a1cac39510c515162ac8862884f109c43144218842218a0a4c3c3029114ce2bb8bae81cf0a04073411b8056046a298c6a90c0906165e1818482171244085437785760dda0adc6d90d450416082815a8a5f0cac559452d8a5a1232294c69113ad148e2ed86bc8a3b09f44dc40218b960082167c01d059d06d627481b484c30a0c1304065883e0192285c5770a89141e2c08baa83b719ec0ed44798cf611e227fc57f15a913b61408a66828312040a04423884613fa147c57f051d02062bf808080f7190c03d43358d220cd20f8c98703e113ae09d886e87bf15dc1ef44e78f921172271cc1307fd138660a848889b30cac5e744cd95e2123a251c4a310c5129e2538862895712ac43143a990da24b43564045808a013a100c57f0751061600f806d12222e4c0c2402f805e08021fdc02f07f510de0178436898f00bc59844c3805e1332258c02f0a9912860178c28842b00bc10a4497805e2b4a24ac02f17ad124e01788ee890f00bc243448f805e2102149c02f0525123601788c4891700bc2464489805e226a242c02f0915120e017848e88ff00bc4464475805e215a230c02f1051117601788b8834f069c145801288b301c400680b315b211420efc1df0b6d01160228684888b17141a38a48885300043f443ff805e21aa1fec05d17290c2655a8308833717ec0cd85f887bb192c01643db80021e6a07ec98b01fa2f320c3c681030d078e0a981e287b3084454082ac80fb01f449343cd957a007a1d8c58716690ebe338858f134d0eb611d86e88047141c01186c6875705b40fd43a98d2216da1c7c7e90fce256440386b50d8d0e2e11985d5159d06d616682f5036a1b5436986e10c3a196c55143839462153a1b8c5f9000a19a2198c2c7048209c4136828103090c4630682bb0ff50ad634782b514b507fe10381fe8603048c25f42e1958a24d2089c23302250a7e28986f711a61b1c36481ff83fe0b820cdc1c703820a7c016838f0752066a170c5f10be615c41d583db07fe0e22122c2f104890b4e2028407005a))) (q (ReplayFast.packedGroup 6 0x258c42f886510c2142436e84af0d322dec37d8bb9031d047e00288610d86040c00783ff03e6219c1528c31082a21a42b587a10fd21a6436e8864820708cc16d828113320a844ec8623023e261c0e240058466040c00286250bb628ec19f8625183a0f0c10f40818dba094a002c96310be07ac1ff85d5001e30c415a83fd010218042ac88a5000a0a9431a8907044e21bc433840f088a15ac3d0845b8fd2052a222c8af0b8a29521fec2b503e621bc0078445115a20941fe8852888b103c22d88510dba111222dc00f10ca20641fec6dd07f907ce2a6862d130e13744df41eb83d6219c1ff8c3107ba07ca224c24506310f76007814b07ba1fa2223c0d10fc910fe141813f00e602e220ec34f019d106e29589b487f7207413d884a87ef109c2ab82d487eb107c22d8ab685ab0b5425280d70059097e45b825f0dcd03f61b480fc872f1ea42664137872e1fa2051c40f158d0216008851d014604dc04288d887db105434543eb80ae09741d7c58b075d0cee58387e884a712bc27d840f0fce07bc5ac41238116034c091416f8f760cec0b7893f0ad61fb457787a10476168c220825317a905ae2b5860902d50d0e58487e882d705ac2cb433b91d60faa11ec343067608f437e43e582da103c2b5869b0d161fa411c823b0f7624fc0b7859907ca168a1f5c16f0df90f9620784b9087d07ce26984270a2a07ca1eec93f0f76003c433885f10d2211c1a3856b0b8a103c220859904a62a4a1e7c6250b9a15dc5da43ad911615ac44443a981ae146c25243a18b8a219a1cfc39f094d0e76213851508d50e5e3dd893f0f422d0448a43838a3600b21bec23907590cbe1f5839c81cb014407243138b8a22b2187c691131611b41b4853f17f90c2e1ca84a9048f091c06b865080eb03440b48453089a01d4245430588a61c8c25441eb883e11cc0f542f78d220752177c92f0b350bb64fd86c709f622520b4c4a902d21292170c953124e225216fc48b098e113c1978a0082332a2443341178232045a16ec4fb14ad07ce35b86bb03e6128c54884a485ab0e6425140f5880a002c55a8ae11212072407a82cb07da10742b1401b80162b84484801b0739041625b8985020900f626885dd05ae08c430d803d06390b362fa85f10c6e0e2215cc3950bfd0a2e121826d00e22d145e1404d8952128c093804c84ab066c46a424781a207fc5708548844f04e4119866f183a257c1e1812d024a129a0ffc39b0b0a17e20fcc2f30859055e2c18a5082030dac0ab40f18baa08cc0a28761102a2be407889070326148408041c5860a070c17f86c1133629ba033c155072a2dc425484a3024e019a0d9c399048903b623d80ec835711ec5e4842b01261a441fa419f8e8a15fc1d885f907320e6c1ca8245005a2e2c184415787ce1f320aac57f0c9e055a089c5f901b20e5400f40ed9792298a05fc6c70b3e151a041c691011e23d42364081846617f2033c02d038a0202029c0d115d6041c2a28067073612a2007c3fb04ea0ffc423871f04f6003c11985db00a621bc1ea813b10d20b5404186030c4a263c31382e501c20b9c17a82f710ba00b41e786490cda0fe405f80f110c902fe436854109c612cc54f88030eda1afc3d981b3017e0e0a041c23315f22b341ee405387f6003c2ed82330226150407681550c6a19a42bb899501da0fec00785db0466055431a866907ca0f9c20180290226150400283f907fe014c436871f108e09d42bb81a50b760fdc430867b0a4a12fc2918339033e04fc1778b0110be111c22484a301621c3404185ea82ab03b41ff811300a621b41fd800f108e1c7c13a81ab02aa0b9c480880b000221741798907114906ae1ff871f027204c407681130a82003c1fd81ab005a176c48380d30cca028420441ab81da0ffc089854100a621b436c83fb001e176c1198645034a19a443083a107f219520abc3990bf105562a0886d0bb608cc423831302ae0e840aa81a58aee1d620abc2b30a820ffc36c86c7048e202c496800110ba02845c541558a8213d41d084fb084e176c2bb869114e200b4048812f08da11c406b80cb08ee0da45e5801f06a630ba076c11307fe014c43683fb001e176c38f8603131e04fc07687f9100e15dc0ab88610eb21a44538802d01220554480853505ce155c2f1415787fe1c7c0078053022603b43fc880710da05543bb40ed8c0615041ff886d0db203b41d4415584ea0fec1ff871f001e176c3618053022615044c786270c6a08cc17281f917760b2c0e1411387fe014c43686d907f6003c2ed8233108e1c7c13a8865072e051456e811305ce2e2c16e82a510ba000440586cb120213d431a856110260c2c23d86030c2a2e3443e876d10d21ffc2f6870e80a71b0c1fd800f0bb608cc1ff88470e3e09d43128601159a05544328397028a014c56e41558a8215dc4ca40a78732145c251409388f60372007c00f07fe219c2e2871f108e0fec13a823315ba024c437813b05aa21a40fc831505ea0bdc42e802d0c92055443684e30572029a0aac3d515ba2fdc4c389630cd60f0c277409381260ffc38f8275001e0fec1198add10ca1b744338a8902aa2fdc43687e912b204e409f81570ca20694088415790ce0ffc38f8275001e0fec1198add10ca1b7454487e902aa2fdc43687bb12b2055c1ff85c5108e180c56086af10d2095458841a587fe) (q (ReplayFast.packedGroup 6 0xfa4002800311762b9c2bf86030c7a20f401f88790bf20dfc34b87e912b2285406c87450fe21ecc3f388070f3e17840cc88ad096613ec16e822312a612645dc8a27022a0bf41c34199800622ec57385e116ea017444b8473018e2f245b0802c808321bc423800503f606c41f484330d2e293c3f487e7095a12cc4ac80010d5e093c1598199107620cc41f863d00ba2e2441b869108e6031c00d81fd131611b42af83690082101c1aa845483fb07f45e44199949e12f434b87e9097625641b7819883f7211c002843307d206c441886110d2e1fa44ac8a150c1e066638287550e861f9c40387ef0dea25bc0c6c16d03f608840cc818d15ca09620f9c3b90cda007c20280a5828602920e2c603187a2b9a018c011006105be403805d0dee27ea054c0f30b2e16540ec802480631fc439487e7100e238c38087370e32043c018405d8f32201c20a892713f6144c1b18207070d00161ff800510bd008e3ab81fb0022008c1af4005801e219c002884700ba0f5409d840f015205bc07fc5d50d1a190c1198bbb0cda0f9c36840a980062b6c2fb80fe80bb000c0028495108e06c42e286990fd224fc4b7895906de017433980a882b7144c3b9405d8d321fa43f6805c815319c42b780a8826f18f40cf40a98ada096c1f5408f81a22b04123405d8d2a1fa44ac836f0f76233c1a486fd15de1b8c11d85a316b62c5202bc1c50d2900161ff80f710be211c007805d000a0274047847b01520fa434d87e900ae000409b88bd10f21b640f5815a826f211c0078005011e017405483e90d361fa402b87ef0f0625bc49f87bb026e2884422816d070a245410286ab07a104de23d8691013a1b640f58515073a0d741ba83f906ad015e001896f127e1eec45d8adb0fda015a054c6910c7a175414781570355015e00188430cba147c1c28915040a24f41e883b703ba015a047c8670362018c0d88847001e017431e800510de023c06188a50566228a047c6990fd22564512836f0fce201c3f786f5127e1eec1f480a90fda096c0478137106e05b44a2893d00ad04de34c87e70f32201c2898208811f0eac418405d80ba003c002809d026e11ec0d88ae7011e22f436c86990ea61fa443c803502b5023e002800f026e06c423d869102de175404788f507ba063a0f5c699038b00d43f4418f8a2a109c236415b8a2a109c1874137826e2b9c02e8005013a063c45b88bd112e1b64206815b0d321fec3f487e7057e0b044ac87c5006a201c3cc86cd11c61bf414f8110831f04dc002816f00c62b9c3fd82b3018505be57383e90d361fa43dd83470a3104de001805d0bee0d64007800311762b6c07fc5c5026e052a02ec85b0006216436c805d001e1a6202ec7e90f7603fa002c3ff000600140e9884700ba222444783fb10e2000422d405d87aa103c0e9813b108e017400782a51032103c191887910f615ac0c7405d800622ec2fb882b10fe09ec02e82370b2100161ff885f10ce00140b7863d0afe211c00786910362071441686d902961fa400080351036109c0cf8b6d06b60e6c19b41c58afe1a44031805d001e1a643f4893f12b225bc288836f144a26ec2138685046a28641d7818f08262bbc1a086fd0992110a0b7c867108e21bc00781b115ce1b6434c87fb0fd20b043dd893f04be17140b740ff8006214c42c8ae701fe27a2002c00507fd02961658448800b217c433886f108e00140e2881900ba1b6400786990fd224fc3dd863d014a229430186e6838b003c0018adb0e8e26a40a54005908e217c0d8886f15ce003c36c87fb0d320afc16087e912b2044426486fd10ce206434c87e912de24fc02e89bb15de110421d80048363000c436413581ae175c20585dc814b000c13b86d907d2233c1cb86950fce1e6440387ef0dea1fa44ac893f015209241b7825b014a05b437e851312d207ec3844005831e132c11c823b0b45000e00186ff000903061f989d10a490016001873b12c6000c0d880c108ba12c40f9847f08ea103c002848f000608fc0b68b970269030606081f2836b03dc45e418f80ba164208fc245005a04f418b40c1800a20c44338869001e171c42383e510bd000e4b183ff00060b6c002811f0d86263448d82b5125212b44c3874d0fc22ba4418886710be0cec060411f8006126c0f98005106221bc432886710be1b742e383430d29000e1ff83cf12c6000c0f940a9900205b421c40818dba141431b8a568007003c00280810146219400181b502760a943468c23146a252432182f90a6e0fc405485c30d361fa408f83ad0f41047e25787e9127e1e843758af710cd000e437800310c9020604082b5001e001408f88bd108a224406084af081e1fa45108bb2823f020415a8003800a1b74001800f10be1b7427d86990fce201c5dc8953095e063a040c2b5001e0014456883b10a2221c08f88af0c2e2a8c040411f8b8e0f92081c85b10921b74001408190de178404088770206000a040c6dd169e21e441988710102245a081c23704f21b74456883b110e171c0b680c10fd21eec49f896f08720ca43d0825d0efa18843d5856d0b461efc02b40058496001408180f710dd0016002811f146a25241c58980823f21bc081c10309d2040c39d800510c207cc61883ff023e21a42b58866823f0a9400784150f421fa41d0869a82070ffc36180050206003c0f9811f052a) (ReplayFast.packedGroup 6 0x1fa44ac80d301ca2e2c03a8a9f0c06033426f80c9097d022625987f10f661f9c403896d09f61b1c5dc81ef0e560e1c1c7808880eb108408180cd131e136c03a41038b9a1e8c55a8a5881cb02fc0da86990472040a069c08b0f4e12d205fc1b5043a21bc00286990fe21ecc3f38807046617342bb80e5024608ec42f84c1168e027c30180d3017e13d443080198eb2109c122802d01ae12ac2528019077a0532091c63d0c2a067c09184b4843b08cc00285cd0aee06d4050852300ca21bc34c8005014217342bb80e509b6087c11d821d01a217cc2268075094a0ccc231841a84771a6442382398fd208de000885c843f17342bb863d043d08d621a8034844f059c00088708447023c255839b07322ad42f44221813e213210fc61506e1087606884db02d1082626d84d7003d081e06c83cc820b15fc34883d90b8213fc2838401048a0c22002c00507fd000e0018104840b000c278410b8006042a0d7c003035d07f60018b3c83f7000c39741f78006250a0f9c00316ad074e00189ce838b000c17241c18006139a0dbc003180906d600184948367000c171418d800612320c4c00310b105b6001882a82cf000c447415b800623220aac0031139053600184f2822b000c319410f800622ea076c00310850376210808f01ba06cc25440dd81ba023c5c587e50556070455a801f0736136c25440e589f6045206ec4d70c320c2a056c08f05562f741228557073212aa029c6110d5e07642cb4049902e007a002c003000a012445d84e70db206d2024c0030092001427586d910d9012602480ad01fe001405680491342217442380dd0dbe22bc029883a81bb000c0248847000a02b44d0885d046e0f544608843056a000c1f684e0815b03dc02440538f6e24ec5c04049800a005e03181b0800b005c09d8003002e0f5400288bb009222b425983ba8093005c09d8003000a22ec00b884715ce000c45d81d30ea621e2002c1b1000a014c00b4005800a005c0d885c50a82012442340538de60f5409d8ae7153e268424f404988661a5c3f48001049e04ec0e9887a807f190c4524017802e21ba012c473021d005e4338017007e211c0d880250baa08cc024819900a61a643f489590d5a12b455d828506de00043e287bb10fa1bf40e285c50e961e1443487210ad62c44040833d063e17bc0b382cd0c7206da029c00508660c4c34b8a4f0fd212b44ac824f093e07144574049804a001421986990fd225640248053050a06244304053804a2192024c2330baa180c57383b902aa10240cb40258362001426784210baa03b401286910a2a031c239810f01ba063c041855f0092101c1cf40258b8a133c2ea8541084210cc34b8a4f0fd21f9c3dd89590002201c1b786af049e02a4056867107660bbc0b08153032221840128bb910fa21a427a82d4804b1a5c3f38799100e144c4b4877307c1005e00b88668047180c09b8ae6802f000c0298493007e211c01181b107d2001434c87e912b2039435684ad0f8a25bc3dd87fb05820afc2108433031a1c1400b80250e9e1e240ad82ef14060ce4339814c82b705b40b38b5502b6071609b83f70c322b0417881c7088d056e28c883f0b1e0cf404082cd071206dc31c88fe81cb180c573813710b9008e0018053092600fc423800508661a643f487ef0fce1fc43dd89590dea201c3d980e506de056c35686af01e617140c680ad0dfa1c140c487cf0eaa20dc0b689a5004506361428677107506262e286990fd2256435786ad01e60dbc3f38799100e25bc3dd80ad0dfa1c04280836106fa06242cb830304b906264d88983040e059c20c85131485056e34c87e912b20dbc3f388070fde1bd44b7896d000a10cc3018ae70c1e18f40cf88770e1620cc52f85c70e0a1d0c3aa818c81cb000c02986990fce1e6440387e912de124c01f88470cba22745f286c717721b2c072852d0ce215ac2898969070d0396001863510fe180c0cf88c10c0e18dc162867502b5014e01f8847000a133c21983e90d2e1fa44ac81b10002039435686970fd225641b780010f7615043fd80a9056602b42b483a5068a19dc28c88330c7a036400f81430ba6014c1968293023d039600284210c062b9c2bf863d0bf2067c391883308a60a94072403f90ce000c01f88c909d62b9c0c480031192310445a41898006211c27588c31192001421985410b8a1a5c12787e8807f00fc34c410f8baa0374348863d06f60a3c0ab840117920f8c236403f8362211c01f85c50466175408787e912b20014219818903322a7c43241998c062b9c0cb863d07720a7410041898fce201c3f482ed05c21b1408a824f00ba225208ac7f10f661f9c40387e912b22a7c2598603017d043e2e285410fd225641b78a150fce00040028433049e201c00285d5046603b435686af09760acc4718065021e1a440638473022a13d4286850f08da234c4db81f70059045611985d514ae1b2c31a82e715f2055c10e81890322054a087c05d113221cc2bf863d01b207ca076c5d5038901063f384150a1217945ac403f908e001402088bd022a0fa4001883d11761a5c01f8a4f0fd21fbc3f387f110f212cc25d84bd12b21bd44038729115a1abc15982bf0e0a238c37e87550e6e043c08b889717121a4406380ed104a004428e82570ead03b60a2832d01d9045e3cc8807082a05bc08b8926822b)))) (q (q (ReplayFast.packedGroup 6 0xe6c5e140b38002108426780e50166263c0698453070203ba069c00106a20d3c2d280d281df000426784210b5e114c0ae800d080e0e440b140e58002133c210814305b201e4083845304861072059c001131e29d426f86810afa0e0405984530b42244a071c6d9120225e4188886881ab1b6404e805710bd0166000898f05ae007c0a6818100b230b42d88681186a05a204bc07f012d034e5e1800d1221030e03f88850432144201ec0010a2a0514141847b007a1582060c00100ee2dcc26d84d709d9027e03f81b5117a22b404bc4b30ab901fe126800080ab04140e380f880930bac4b0403b953e1ab425b8886805f218404f885e801f0ea4053802c8003003c0004017857a12f435840058966221a000c017108e0014017800101ee12240c683d5086e190c34689a1105e21741ae803a8003000407b801680770f6c5564001805e005c1ea800500021a3407f81af01da1cf44ae4001805e005c423813b07aa268407f80010d321a6c36f80338b9620ea017c2b5002d00063f4800110ee21ec439801989ee00ea00bc86f00320a5400b805500fe00bc1ff80e3014600cc34c85090fce201c3cc89690a26249c5dc8772805f01fc00b83ff0362027436c81eb10bd006600b805500fe012404b8019054a028c060869900661fa43f3850900ba256401781a7161e06c2060c6d9023d012603f801710de03bc1ff809d0d321fa401781eb036100ce051848902aa213440f8883096e307a017c227109500660ad80d510b5005e00280a100aa0064017813d0066005c2df82f302a1005e1ff8005003201fc02a802f0066005c149812f0d321f9c40381b10092024e31a8bb6809304f401380290142173402484e500d6180c3fd82b3063a0c5c330812d180501ae2e684df097e0db42304049931e012200bc3ff002e015434c87e70362201c3f4895900fe2edc31a88a50c0621f2019c13d014217342bb8481006601940618b6b0a4500ce24080270b9a00540498c0703b614cc019817109be05dc0354093890217342bb890d012604ac0a0402f8032001405080550b9a15dc03f80c1005e034c5c580cd131e13940a1832d01ca00b43308c0309ea0fc410785d10cfa084415482e70206059c3f3811282cf201c57e40d3805e001402a801900fe030414980d307fe04be08f86d910b6211441688810852283a08fc0e302b5034e00c800501a6044e34c83fe81a717343f489590362232c301898f0d5e050c159820d062d00be0028055003201fc48380a10b9a15dc03282330a46229433684e50286180c202802d092202940c88561054a10bc0a9852f06ba0584229805101a600bc081c86f01df0ffc071c6d9036100be01781b081a71fa43f3896f0f32277c4378aaf1099030648385cd018219ec0b88033102d030648385cd0aee16dc06083f109210306240814516ca28440498405037a07a204bc47502262172049c5cd0aee040c2b0405587fe001400c807f033e06e4049805502b6216c44884b7081e20b419189fd1102172c2df88448127024c0604055800a067c2c480970312212c36c84b7081e1a6407181750fd21f9c077893f12b200d421e8b1d0d5a2e1c0ee823d00aa15cc5134097800a06e4290813d004e067c2e681a5012e09142df812f0f46034c1d18293023e0acc1658b8b080e272c0b3898f0459059e0ba816701da05b420785cb13f905d636c86f30d61024e3138521004e17343488577012611ec5b281ab06a619644e085b902ae301a04bc005033e06c436c80970d3205f443840c18a4204f401385cd0d2211ec0d5856102ea03020dcc19f0b9a06943488577005a2a9411289c514e2136458c419f8b9a069434885770142107c0cf8907005a0c342dc822b14e2082c01982930389067e239841f0d2217342bb813d0a4215842368b75020604a40f4419d89fa1b1a0bec7e9127e10942884151971616aa097c521027a11ec04883570ac204bc20380fb0409048e290813d08e607b42b0892b1871044e23f819d0319040e272890c81cb0a4c18e40d5910220b41918890812f1b640dc407f87fe001400c80d5020601fc08980bf027a146c17980d7026a04bc04b8ab4817f173448380bf02860392089c1030b9a15dc0a280bf0226134414d85dc8227035c28d83a9092e129c33d865f03bd02fe2e68907017e03964c786650cce101c48e40bf89aa0b2c2e985ce80ff040c0508421099e039405f8b8b07520914483802d00fe08ac1498314820717342bb86910a2a109c3ac81030f46048c06b83a9055a135431e86150225048e2e68577037a08a2081c5cd020615dc3ac84270a2a1a44538802d01ae0ea425584d50bba085c0be4103884e1a44267847308ca113206ac86f01aa211a072c4cf084217340a288130066108c32085d30a3612fc1b68151085d03560d886d9046e253a064c5cd011618545f68300817f133c21084050a2e300c251898f071a0fba00cc01907fd01d623e86fd09761ab200cc865036206d403a80190d321fa4044893f112208d442d4019800a02fc07280d300ea17342bb81b50d321fa44ac8019019222440fb885b11861d3407186b10d5a182c12881dd0ae21e82064c6990192088442540c98d32035449681ef01910356445809f1131032606a838e80331a443ac87a3048a08a4013852b003101d60da80bf000a17342bb80a10d32) (q (ReplayFast.packedGroup 6 0x21c0b280848073011401f83e907aa00445738697149e1fa425684b30f76219428180388163190c51788e90aa61e0202fc3e9089e113402883390fea20f428e8824807f0004134803e80bb00042568421086615ac3fa80a90672150410a40458022017402286d9117a28842e28bef0295011602e801115ce017c1f483bb0d2e1fa43f387bb12b2201c06d86af057a0aec071804501aa12dc25d8049110605bc37e408180020a0c01b8145045608c42e98317005a04a428d80b1092e01cc40740458022017c1f486970fd225643dd80db00ba0eec04080d50966011407c40d58022017402f83e90d2e1fa44ac87bb01b6038c06a83ba81c728843fe40d580222b9c34b87e912b21abc3dd80e310ce0d1c39040cb8d221e8c5508407077e17242b1408187760fa404084b701aa2242040c4ad010214540a3408195ce1a5c3f489590d5e0aec15e87bb0fce201c0fd8bd3036e15ac4f480a90b2a02043ae86fd06ee019e37b86c880bf00042ea828100ba004457380670d321fec3f482b312b2044402f80958b8a2f4a033c0010baa0a0402e801115ce1a5c3f489590d5e0acc033805f8ec226641508013027a070c02f406795ce07cc527405d80c602541f4805d00222b9c34b8a4f0fd21f9c25e84bb0f76256440380db0d5e0aec37e806710de0124097886880cf00042568433083e0bdc5b9806708e6150c22c80fd07e9019e3f4895900ce219a04ac0010baa08cc1348095000209a40088ae70ff60acc073408380021a442ea806504d20a041d38b7308ee03c403b83c701060994585820f0a75017602e806307d20044573869b0fd21eec4ac84330ff6036c437801115ce038c527404d8002108403b87e117e6114c391804c80bb00042ea823304d2017404ac1b50cde303c073405d8de6000414080950842004457381110d5e12b4159805d086201dc1308bf305922fd42298bc30e4605a4195804d0946068406586e0812b0004210869101de06d41308515099e11cc2a18a3f012a063a077c6f3000210cc0088ae702221abc2568b7300ba0fa434b87e90f76036c43780e380222b9c434886705761a5c3f388070fd21eec079856b015216543ae80810dfa1bdc07140db95ce044435780f310f621e42b5859501dd017600080130502175411981ad02c21a643f487bb00220e844348b1110cd007643889d310f1004600080110bc204ec00e805d0c06186456082d701b6055c1f4869b0fd21f9c49f895902aa1b64587815082af000427586d9148a044a02ec01d027600442f080db014630fc1f4869b0fd21f9c49f81550db201740a88941112d05564488a210316227a0a8c89100ba220a06dc13b00c600f41f4801d027600442f086970fce21bc02e886080db225402e88b4803b04ec008801d01b6180c03683e902a21b6445e8891108a288450684b715561fa20a8ca4f01d712dc42f406d80022b04348863d0afe1754538875902ae0cd4075802d085601b427c40db803a04ec0088c3f01b61b6444888451442103c50684b7148d036e008801d187e0fa442f84b7081e1a5c3f4893f11da219a022c07f0fd2256425b84bd097622444388889008a20d2053c1b5004b22440448886800b12dc002401d800204ec008801d0c062b0430d826900f20fa41c981b5014e293c25988b4803b18f400e8024814f1a5c044886480cf01fc0da84b3097a12ec41d8823116a01163938030804b000420f86910afe0bdc2fd80db0422141a00ec41f0afe175411980250eb2065c1dc840880230f542f080110016007403386031582056c2428045036a1b640a184d50ace2114510815d105901161f4869b0fd2256435684ad10de121434d804509ea15ec017406780020044005801d07d21a6c3f4893f0c7a0f542bf85e10bf217ec0ff83950ed627dc1088bc305ae05442e0867b04e2014402180670db2011427a84a5095a217c3c7886080cf288429e40458d361f9c42e88070fde1e0c3658a57177220c440c82eb064a0e1a00ec0010022002c14085d5046613ac1dc82d7187e186c00e801316662d743c989050736061200ec0010db21a6411983d5006e00ba005c0010c7a108401e801d0c322b0430d82d700f2136c3f082df014e114c4ff81430522002c0e582130f010076000857f003a17ec0ff89f71786244403c81bf001900f6000863d004309a4452401187aa115c348842700ce01141f48155036a1b7c36c803d0a2a22f44488845144220b4506801100421fa43f787f107f21eec49f87830e522d4c22f837907a60dcc3c581310ef6158c1b284ad082210f20aac04507d2019c0aa86031582293c0ad84ad03e6145442f883110ce2064601834702bb0fe4010415b8fc200020aac001084e1a4431e857f03fe2f120a8c00105ae0a0c139806900e606fa022c001084e1a4431e857f0baa29c40ab837b066a10045e183e30a960112033c001084e1a4431e857f0a72036c2838335073617541088904808f00042a28173008d0076210857f003a135c033414f800215dc61641418bba146c2d6412f8dee2eda08fc13d0a361282089c69912b600ea062c13b0c062b9c01f88e0805f21bc01788648137000424080770506051404d80b9018a0052082c40f0bbd040e0008ae3153e163430182b309be0ada07cc057103900e601c814f0e4103be03f887901cb014c16140d38d0a) (ReplayFast.packedGroup 6 0x9a401e80270cd218d4483800101d206d4014800115ce06d4024834b042a12b426b8045022101260008077178602345f9804f0566152c357804593462eda014c00115ce04e403b82d709da10b41738125020e12b42a8886e804f00040748077004e13b4204813f03861272013c00107860f0410a400d8002004413a800d15d221bc00a81b1004e1b640a2847b00f5009e0008011001a09d401385cd15c60262013c0010022003443281b503622ba413a8187013a21bc42e869107d200a434a87e90fce01140448959100e13d42828427004e18f40698048805300041f48011036209d4574818700ee11dc5b983a70fc2099425683390e46241c56f81110ffe1ef4390400d8002004413a85d5010e08cc014800d0026068c54c81ad0cda19bc5e4863d120e06cc0f88692801b000400880290362021c4338275010608cc2ea81b5002606645998a99035a0584006848310be019c016807508de2ef4025407588560f8c193846880cf1d642b489928097120c21584c308de155c1b484010006049c3e3400d8002019c0068263009604a408e871280cf000421585d50d2200343408bc304c61d641b4802d08e20f240908712801b0004134842b0466175434885b5001a16cc342400d8002019c21583350cd200341e18b7708a5019e32284030cd100a6043801104ea019c0da8075005213ac45e81d30077230c51087d8805300042ea801104ea020c0488087046600a4215869100761a045e18a7106d20cd4016837b079211c431a842d09ea14ac15986c7101a202c3c889590a62042c08740918d22024447a8bfd120e1f8a01dc01104ea020c01d81b0810722a4000403b810e08cc2ea8199005200ec4838bba807710ac348803b06d20cd4238863509ea14ac29a819d110d00ee0008069009e152c01d87ff12da0462014c0010baa1a44014864506d61d6408088fb08f20cd410087cd0d0219a45fe8069009e149c0d980de80eb021c04180c0803b0d3429240178db2007434a87e90fce256400b8035110622240a881170e4e01d2058c035012e221a051c08115ba0c6c15982d705ce052420389ef135902060008261045608c405185dd0102303c24b40a38a2e0e0a049c00105ae2ce44cc81c30436043203dc0b7012204cc115831d06360acc16b82e702920a5a033c00108f6051440a876100ce04b417f82d7080e18bc14b4067800216f43b040498956128c07d8ade808b1f9c40381f30179009e57381b50e6a044435781f71012131415d875d004d0106000828104dd00ce00085cd00f6021c02488e112ee05e40ac898f0c4e060a008c0110361009e37e897900cd004600080110b9a03240438041006625dc024804500de1b6403580270c061a643f48959161e02162e58834804f000400885cd006625dc02480c9008a021c020806f0db201ac2bb85a90bb200a401380d517f606542dd86990c6a1f9c4038bb680df172c422406b800202144c7814305b217340a785dd12ee031404380150102047c2e9802d04560c6417384a109ea1a643f388070d96024a022c001002217340198977009215dc0da86990fd224fc02280050226029c3018104808b000401980110b9a25dc02481b501621a62019c001002217340a7857701420b5c00f8079048601c40198b750286114c1a78bc300de1a1430985d88067000400880a105ae17340a7801f00f2090c0248087007201040da86990fd21f9c4ac8807008a180c54f80328083000400885cd00d625dc02480410db2024e00085cd12ee012443740858b9a15dc2d482170125012600080870b9a15dc042404180fe000434b87e7100e1fa44ac806b0022021c06480b3008200ec52786af153e12f425b84bb0566222c4488871106a012415d803100ea207437b8283028a079448040418002004405986970b9a01ac4bb85770c0616a419c80cf0bb2042407580d50146292444880411105035600080870b9a02662bb842b0131033e34b800507ae029a059c0010d2e1f9c40387e912b200442e6806b12ee021c00a80c90166293c35784ad056607cc0628081090a047c2ec898f028615842b384f50cc20c64065c2e715f9031604385cd0aee14543d180cb0126129c067898e81671a5c03580110b9a15dc30185a9042e024c058c02f000217342bb89770a8a021c04cc5290561024e2e685770b52053c2ec851b027a05044e5801e810f00042e683df035205fc1518287131d01ae00080110b9a053c2bb850b01420b5c00f8079048601ac36c886f010b1a3403d8195004e046c16989c480d7000400880a105ae17340a7801f00f2090c038850b0aee01ac34680c500f6293c0ca8a81095a046c058844e80d7000434b87e7100e004405082d70b9a053c00f8079048601c42bb80450c06293c25684530c260d3c5e24045800200e405082d70b9a053c00f80790486142c26f8bc3089601142ec8b750286179a022c0010b9a137c5e18ba500e2053c050801f00f2122c22780fb009e02640148027012601aa01cc00101420b5c2e6814f003e01e412180710a1615dc05984db08a60a2c227834f05062f0c067848b009e119c1584011807201141ea801100c20fa407b8ae702261a6c36f81c10fd2221c457856b17d1018607b80fe8073011401c80f7182100fe1f4869b0fd21eec3f887290fce1e6439088311032219c430833d00c2))) (q (q (ReplayFast.packedGroup 6 0x28e434a87e912b20444079800300460a542ea801510be020c00984c900c20744026804301ae152402989070b021f8c3ef85b906ce25ec03b400780021a543f380030bc215fc31e80d9000e002c007801302a1002e00086950fd224fc0128010800f001c31e800900021a543f786f50fd22564001800d004a004c2a0800b1122207441a801b0c062b0451c86ad01c212ec14c8030803715fc011819b07620152003c0010d2a1f9c403885f002600da000c0030046009c14a801b15ce00f40008541005a1a5451c87e912b204440798047097601840e8803f00a200cc014807d13ee008c013808d0ab601dc483800705e20c1c0d9828c807f2b9c0048a390d2a1fa44ac811101e62ba401f8868808f1a543f487bb10d20174433402d807a2b9c00180230012107c2398123018e2ba40168697149e0cb43f487f1095a04c43dd87290a86017c02888270a3a20fa000c01b007a2b9c00182950d2a28e43f4896d0f76256408880f3008e006c00084210d2a1fa44ac8111095a1eec02783390e41000600d803d15ce000c14a869514721fa44b687bb12b204440798001008f2a7c25d8047013e22bc032c16b00c1000620f8691004e01fc00080870b021524032403d8006008c033807a8037000c00480270bc215fc31e80d9007a2ba434b87e90fce256403c80810c062b04527803b095a01f406e801b153e03d4036408181b202241d8824500fa00ec10340798afe1a4420f80790101009634a80130049011e42280971075004e34a87e912b212dc00986ac806f000c00480150046011c0478223006e13d40654013881e12dc00182950d2a235c52487e903ba0ed4009406580ca0824210830480ff009c2108684806301fc018400187ea0002046c2af0001022612a8000810f0bdc00040818ea2000203ec331000101ee073800080f30754000407783ce000203ac243000101ce4aa800080d325dc000406784d20002032c2cf0001018603f82c280a72fd4000404f842a0002026c15f0001012e0dd8000809301fc5c34045953a000201dc079000100de46a8000806709c4000402984da0002013c2410001008e1638000802b0a04000400f8bba0004120808f002a003a010c80917a601fc2b586ad01e6000c14a859501c9005e44483ad0151003e2a284a9001e0e5405740158002023c0e48aeb0b0e0b4430c82b88013000400182c7048200241418af304da0ba4034834d0c4e1492009c93f12b2030a004c1b10002000c009800905062d34163809d002a0fa400b8145006e0cb418b886f10be0bcc36c813300ae0202009c1b10002000c16382830ec2004c0da8b4d10be02741208017012a0c4c010840f00462b9c088803b01761fe2011c001081e000c163824109d630fc05d86030ff22c3a010c00100060b1c11981f9013a2d3414187610026005c4838083062602542e181b500461ab43ff88030f3a1ecc010803b004e17145ec8a331609009e000854504820cd404880690b25008600082330482080c1dc844a802f06d434a87e912da256449f87bb00060a5400b8011036a015c0588890802f01fc0da81110a622f4c07988090ad6014c4fa82c28027000411982c712aa0bd454d40118002000c0da82c7011e003446a8aeb17c20b9c2a289ad09ea088a006c001084e0b1c12080ac800700440068ae9002600cc001401383620034009800310be0f5425b840f07d204ec0fe886710d20d1c3e987f48027000c04d800d00060fa41ea88650dbe12cc34a87e912b204ec088400d80c2000a005c83504fa2072001c001002209d4006800315d2061c0058261028a004c2e6814f15c6005c32289070042101c31382fb0a4a125c1a6812b00d21672010c001028a248c00f819300e6167200bc5cd002e101c3138664802f00042e68ae3029e248c2258a810cfa23c2009c001001a00440018ae9001609840a2801510de06c436c809d04ea0fa400b80a280170004001801115d2005443781b10db209d40c3800d10ca002c243843f00261a542e183e9029e2b8c4c7801f0a4a27741a68069017218143324013805e06c2005c0010db2004413a800b0b9a053c01c80a102060b5c00f87f9027e201c18b82e705c1002e36c83e90d2a1fa40448959001604440fe84ad0d5e0acc02640038002003400882750baa08cc00180210026068c336866f120e024c13483cb027a121414b4021800208cc2ea8261102a1d8416b8407078a3064483812d092d000e0008087002209d404182330baa00340da81b1000621bc43388650026122c11781ad0042217c260802702221ab43018c3e804f06d419040218002021c2ea8065007a2b9c01086350a6a009c26b8288804f00042da801f04ce136c227402180420002001c00d010e06c40da8233002209d4013848700522b9c01d80030c6a241c02282e7085a0acc29887f9100e09fa022c6c90aa2203404a89aa8007000c11985d5078900ee0da803b1179000e0008087001a06c40088275004e121c0148ae7036a020c2ea82d7008a06cc08a84ed029a05ec117805100d2054c13580ab0b0206443f1831705fe077c1ae82e7025a04942538003110601f4437404580020b5c1198669081200ac0e181cf0e2604fc0fa801e8053000411985d5187e0ee456082d700e604fc479849d016a0a3c2b240278002003404381b1002209d404182330baa) (ReplayFast.packedGroup 4 0x1c72008c01100250036006801387420002006c04500050006001800d05ea01dc039802300020024013813b056a004c02180750066012c54781e30dae00ac115832d03c21554052898f054d003600681b080270004008c003008a008c00480270b9a02840a7801f002a00ec06680750066169c038845108a61394245400d80c60032003c0090006009c00380be801b0034000800900060114574400d8022004c006885e8023000400980110d2e006c4618003002a005c00c889e80370004009869712da025c00bc003004e010401185cd0142053c00f803b00ea00cc0388015019a21942d381cc802b008c2e6814f0142007c01d8075004e2e92009c0130022000403580010026000c0138579005e1a5a009c039000100460008003001f009c02085770116173430a863d042215d409b85f90b76187c466832e801b1a5c3f48959127e000c14a84b7081e221402b8a4f082e132c005c3b5009100060d880011342000a003c2f3026900060318003052a000434a87e90f7625640038ae7022228e4079800b001a004c25d88891116019441a400d80120004003800b15ce28e434a87e912b2044407987bb0fde1bd40018295001a150400b84c900c2075c0ec86f9104a2b9441e400d8002001c5738a390d2a1fa44ac81110f760082005c00915ce)) (q (ReplayFast.packedGroup 2 0x2ba400880130002000c14a89a100de1b6434c87e9127e25640028007096e103c01a8511161e10f4442805b0015003e008800d010a0002002c0030026003c4d08023002200042e18069029e00240028545009a03442a4898f003a0162002c009001a2ba40088013036a044c00286990c061fa40538525127e) (ReplayFast.packedGroup 0 0xffc0098001000a000c02285cb01d900160078009001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447112 : (runProg 6 (evenMask 217) (s2447112,get4 s2447112 0) p2447112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h51 h58 h59 h61 h91 h96 h100 h115 h120 h122 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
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
  have good : Claims4 f s2447112 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1126 7),(R (R Z2035 u8 8) u56 56),(R Z2752 u125 125)⟩,⟨⟨(R Z473 u66 66),Z4089,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u96 Z1412 96),Z2262,(R u121 Z2943 121)⟩,⟨(R u70 Z676 70),(R u96 Z1614 96),Z2388,Z3375⟩,⟨Z889,Z1858,(R u121 (R u115 Z2528 115) 121),Z3654⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4023,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u121 Z2096 121),Z2787⟩,⟨⟨(R Z550 u44 44),Z4132,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1451 u61 61),Z2306,(R (R Z3099 u122 122) u128 128)⟩,⟨(R u71 Z721 71),(R u1 Z1650 1),Z2415,Z3425⟩,⟨Z981,(R Z1903 u69 69),Z2577,Z3733⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4045,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1249 121),(R (R Z2141 u44 44) u58 58),(R u120 Z2836 120)⟩,⟨⟨Z599,Z4160,Z599,Z599⟩,Z1500,Z2341,(R (R Z3210 u122 122) u128 128)⟩,⟨Z778,Z1701,Z2435,Z3500⟩,⟨Z1039,(R u70 Z1944 70),(R u115 Z2646 115),Z3782⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4067 u27 27) u91 91),(R Z442 u2 2),(R Z442 u2 2)⟩,(R Z1295 u58 58),Z2201,(R u120 Z2901 120)⟩,⟨Z633,Z1525,Z2366,Z3317⟩,⟨Z845,(R u36 Z1748 36),(R Z2484 u128 128),Z3570⟩,⟨(R u70 Z1086 70),(R u7 Z1978 7),Z2700,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1139 71),(R (R Z2059 u72 72) u100 100),Z2760⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z4116,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1416,(R Z2271 u100 100),(R u121 (R u115 Z3027 115) 121)⟩,⟨Z686,(R u96 Z1621 96),Z2394,Z3382⟩,⟨(R Z896 u66 66),(R Z1874 u5 5),Z2541,Z3670⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4029,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u120 Z1196 120),(R u121 Z2104 121),(R u120 Z2792 120)⟩,⟨⟨Z563,Z4138,Z563,Z563⟩,(R Z1476 u125 125),(R Z2327 u125 125),Z3158⟩,⟨(R u71 Z729 71),(R u1 Z1659 1),Z2420,Z3437⟩,⟨Z1001,(R u6 Z1912 6),(R Z2588 u122 122),Z3746⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4049,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1261 121),Z2158,(R u120 Z2840 120)⟩,⟨⟨Z609,Z4167,Z609,Z609⟩,(R u96 Z1509 96),Z2346,(R (R Z3233 u59 59) u61 61)⟩,⟨(R u1 Z798 1),Z1710,(R Z2458 u44 44),Z3515⟩,⟨Z1048,(R u70 Z1950 70),(R u36 Z2663 36),Z3806⟩⟩,⟨⟨⟨Z450,(R (R Z4072 u27 27) u91 91),Z450,Z450⟩,Z1312,Z2214,(R u120 Z2908 120)⟩,⟨(R u6 Z642 6),Z1549,Z2371,Z3321⟩,⟨Z856,(R u115 Z1786 115),Z2488,Z3593⟩,⟨(R u70 Z1095 70),(R u71 Z1994 71),Z2707,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3885,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u71 Z1148 71),(R u57 Z2072 57),Z2771⟩,⟨⟨Z507,Z4122,Z507,Z507⟩,Z1421,Z2276,(R u121 (R u115 Z3039 115) 121)⟩,⟨(R u7 Z695 7),(R u96 Z1630 96),Z2399,Z3388⟩,⟨(R u115 Z931 115),Z1883,Z2557,Z3710⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4033 u27 27) u91 91),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u120 (R u96 Z1204 96) 120),Z2112,Z2797⟩,⟨⟨Z574,Z4144,Z574,Z574⟩,(R Z1480 u125 125),Z2331,(R (R Z3181 u58 58) u61 61)⟩,⟨Z739,(R u65 Z1676 65),Z2425,Z3445⟩,⟨Z1013,(R u6 Z1921 6),(R Z2593 u122 122),Z3760⟩⟩,⟨⟨⟨Z421,Z4055,Z421,Z421⟩,Z1275,(R Z2167 u122 122),(R u115 Z2845 115)⟩,⟨Z616,Z1513,Z2357,(R (R Z3258 u125 125) u128 128)⟩,⟨(R u65 Z821 65),Z1736,Z2466,Z3534⟩,⟨Z1057,(R u7 Z1962 7),(R u115 Z2677 115),Z3823⟩⟩,⟨⟨⟨Z457,Z4079,Z457,Z457⟩,(R Z1320 u122 122),Z2222,(R u57 Z2926 57)⟩,⟨(R u6 Z651 6),(R u96 Z1562 96),Z2380,Z3331⟩,⟨(R Z868 u2 2),(R u36 Z1805 36),(R u57 Z2505 57),Z3606⟩,⟨(R u70 Z1102 70),(R u71 Z2002 71),(R Z2722 u61 61),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4017 u27 27) u91 91),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),(R u57 Z2080 57),(R u120 Z2782 120)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z4127,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1431,(R Z2300 u61 61),(R (R (R Z3075 u44 44) u58 58) u59 59)⟩,⟨(R u7 Z706 7),(R (R u96 Z1637 96) u128 128),Z2411,Z3415⟩,⟨Z973,Z1892,(R Z2565 u58 58),Z3716⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4039,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1225 57),Z2126,Z2821⟩,⟨⟨Z579,Z4150,Z579,Z579⟩,Z1488,Z2336,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u96 Z771 96),Z1693,Z2431,Z3472⟩,⟨(R Z1027 u5 5),(R u70 Z1935 70),(R u115 Z2642 115),Z3775⟩⟩,⟨⟨⟨Z433,Z4061,Z433,Z433⟩,(R Z1291 u58 58),(R (R Z2191 u44 44) u59 59),(R u120 Z2888 120)⟩,⟨Z625,(R u96 Z1519 96),Z2361,Z3265⟩,⟨(R u65 Z832 65),(R Z1744 u66 66),Z2474,Z3564⟩,⟨(R u6 Z1074 6),(R u7 Z1971 7),(R u120 Z2684 120),Z3833⟩⟩,⟨⟨⟨Z466,Z4083,Z466,Z466⟩,Z1390,Z2255,(R u121 Z2936 121)⟩,⟨(R u70 Z667 70),(R u96 Z1570 96),Z2384,Z3339⟩,⟨Z880,(R (R u36 Z1823 36) u44 44),(R u121 Z2519 121),Z3620⟩,⟨(R u7 Z1116 7),Z2011,(R Z2747 u125 125),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1127 7),(R u120 Z2040 120),Z2753⟩,⟨⟨Z474,Z4113,Z474,Z474⟩,(R u96 Z1413 96),Z2265,(R u121 Z2944 121)⟩,⟨(R u70 Z677 70),(R u96 Z1615 96),Z2389,Z3376⟩,⟨(R Z892 u66 66),Z1860,(R u121 (R u115 Z2529 115) 121),Z3656⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4024,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u96 Z1191 96),(R u121 Z2098 121),Z2788⟩,⟨⟨(R Z551 u44 44),Z4133,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1453 u61 61),(R Z2323 u125 125),(R (R Z3100 u122 122) u128 128)⟩,⟨(R u71 Z723 71),(R u1 Z1653 1),Z2416,Z3427⟩,⟨Z998,(R Z1904 u69 69),Z2580,Z3735⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4046,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1251 121),(R (R Z2143 u44 44) u58 58),(R u120 (R u115 Z2837 115) 120)⟩,⟨⟨(R Z601 u5 5),Z4161,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1502 u32 32),Z2342,Z3211⟩,⟨(R u96 Z781 96),(R u36 Z1704 36),Z2439,Z3505⟩,⟨Z1041,(R u70 Z1946 70),Z2647,Z3783⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z4068 u27 27) u91 91),(R Z443 u2 2),(R Z443 u2 2)⟩,Z1300,Z2202,(R u120 Z2904 120)⟩,⟨(R u6 Z635 6),Z1526,Z2367,Z3318⟩,⟨Z847,(R u36 Z1751 36),(R Z2485 u128 128),Z3583⟩,⟨(R u70 Z1089 70),(R u71 Z1988 71),Z2701,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1142 71),Z2064,Z2761⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z4118,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u96 Z1418 96),(R Z2273 u100 100),(R u121 Z3028 121)⟩,⟨(R u7 Z688 7),(R u96 Z1624 96),Z2395,Z3384⟩,⟨Z899,(R Z1875 u5 5),Z2545,Z3689⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4030,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u120 (R u96 Z1198 96) 120),(R u121 Z2106 121),(R u120 Z2793 120)⟩,⟨⟨Z564,Z4139,Z564,Z564⟩,(R Z1477 u125 125),(R Z2328 u125 125),Z3178⟩,⟨(R u71 Z730 71),(R u65 Z1670 65),Z2421,Z3439⟩,⟨Z1002,(R u6 Z1914 6),(R Z2589 u122 122),Z3756⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4052,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1263 u91 91),Z2161,(R u120 Z2841 120)⟩,⟨Z610,(R u96 Z1510 96),Z2348,(R (R Z3234 u59 59) u61 61)⟩,⟨(R u1 Z802 1),Z1724,Z2459,Z3517⟩,⟨(R Z1051 u69 69),(R u70 Z1951 70),(R u36 Z2667 36),Z3816⟩⟩,⟨⟨⟨Z451,(R (R Z4074 u27 27) u91 91),Z451,Z451⟩,(R Z1317 u122 122),Z2217,(R (R u120 Z2909 120) u128 128)⟩,⟨(R u6 Z644 6),Z1550,Z2372,Z3323⟩,⟨Z858,(R u115 Z1789 115),(R u57 Z2493 57),Z3595⟩,⟨(R u70 Z1097 70),(R u71 Z1997 71),Z2712,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3886,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1150 71),(R u57 Z2074 57),(R Z2776 u56 56)⟩,⟨⟨Z513,Z4123,Z513,Z513⟩,(R Z1425 u91 91),Z2283,Z3052⟩,⟨(R u7 Z697 7),(R u96 Z1634 96),Z2401,Z3390⟩,⟨(R u115 Z937 115),Z1884,Z2560,Z3712⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4034,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u120 (R u96 Z1207 96) 120),Z2117,Z2804⟩,⟨⟨Z575,Z4145,Z575,Z575⟩,Z1481,Z2332,(R (R Z3183 u58 58) u61 61)⟩,⟨Z746,(R u65 Z1679 65),Z2427,Z3446⟩,⟨Z1019,(R u6 Z1923 6),(R u115 Z2633 115),Z3762⟩⟩,⟨⟨⟨Z424,Z4056,Z424,Z424⟩,Z1277,(R Z2168 u122 122),Z2846⟩,⟨Z618,Z1516,Z2358,(R (R Z3259 u125 125) u128 128)⟩,⟨(R u65 Z824 65),(R (R Z1741 u66 66) u100 100),Z2468,Z3546⟩,⟨(R u6 Z1063 6),(R u7 Z1965 7),(R u120 (R u115 Z2678 115) 120),Z3824⟩⟩,⟨⟨⟨Z459,Z4080,Z459,Z459⟩,(R Z1321 u122 122),Z2250,(R u57 Z2927 57)⟩,⟨(R u6 Z653 6),(R u96 Z1563 96),Z2381,Z3333⟩,⟨Z873,(R u36 Z1806 36),(R u57 Z2506 57),Z3610⟩,⟨(R u70 Z1103 70),(R u71 Z2003 71),(R Z2724 u61 61),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4018,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),(R u57 Z2081 57),(R u120 Z2783 120)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4129,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1434,(R Z2301 u61 61),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨(R u71 Z714 71),(R (R u96 Z1638 96) u128 128),Z2412,Z3417⟩,⟨Z975,Z1895,(R Z2567 u58 58),Z3718⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4040,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1226 57),Z2135,(R (R Z2829 u51 51) u56 56)⟩,⟨⟨Z580,Z4151,Z580,Z580⟩,Z1490,Z2337,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z772,(R u36 Z1695 36),Z2432,Z3473⟩,⟨Z1032,(R u70 Z1938 70),(R u115 Z2643 115),Z3776⟩⟩,⟨⟨⟨Z434,Z4062,Z434,Z434⟩,(R Z1292 u58 58),(R (R Z2193 u44 44) u59 59),(R u120 Z2889 120)⟩,⟨(R Z627 u69 69),(R u96 Z1520 96),Z2362,Z3267⟩,⟨(R u65 Z835 65),(R (R Z1745 u66 66) u100 100),Z2476,Z3566⟩,⟨(R u6 Z1076 6),(R u7 Z1973 7),(R u120 Z2686 120),Z3835⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4085,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1391,Z2256,(R u121 Z2937 121)⟩,⟨(R u70 Z668 70),Z1575,Z2385,Z3341⟩,⟨Z882,(R (R u36 Z1824 36) u44 44),(R u121 Z2522 121),Z3642⟩,⟨(R u7 Z1118 7),Z2013,(R Z2748 u125 125),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3879,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1129 7),(R u120 Z2045 120),Z2758⟩,⟨⟨Z478,Z4114,Z478,Z478⟩,(R u96 Z1414 96),Z2268,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u70 Z679 70),(R u96 Z1616 96),Z2390,Z3378⟩,⟨(R Z894 u66 66),Z1866,(R u121 Z2531 121),Z3661⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4025,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u120 Z1193 120),(R u121 Z2100 121),(R u120 Z2790 120)⟩,⟨⟨(R Z552 u44 44),Z4135,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1457,(R Z2325 u125 125),(R (R Z3101 u122 122) u128 128)⟩,⟨(R u71 Z726 71),(R u1 Z1655 1),Z2418,Z3433⟩,⟨Z999,Z1905,Z2583,Z3737⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4047,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1252 121),Z2145,(R u120 (R u115 Z2838 115) 120)⟩,⟨⟨(R Z602 u5 5),Z4165,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1505 u32 32),Z2343,Z3231⟩,⟨(R u96 Z784 96),(R u36 Z1705 36),Z2450,Z3510⟩,⟨Z1043,(R u70 Z1947 70),(R u36 Z2661 36),Z3803⟩⟩,⟨⟨⟨(R Z446 u2 2),(R (R Z4069 u27 27) u91 91),(R Z446 u2 2),(R Z446 u2 2)⟩,Z1301,Z2203,(R (R u120 Z2906 120) u128 128)⟩,⟨(R u6 Z638 6),Z1532,Z2368,Z3319⟩,⟨Z849,(R (R Z1772 u3 3) u51 51),(R Z2486 u128 128),Z3589⟩,⟨(R u70 Z1091 70),(R u71 Z1991 71),Z2703,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3883,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1144 71),(R u57 Z2067 57),Z2762⟩,⟨⟨Z501,Z4120,Z501,Z501⟩,(R u96 Z1419 96),(R Z2274 u100 100),(R u121 (R u115 Z3036 115) 121)⟩,⟨(R u7 Z691 7),(R u96 Z1625 96),Z2396,Z3385⟩,⟨(R (R (R Z924 u3 3) u27 27) u51 51),Z1880,Z2548,Z3707⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4031,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u96 Z1200 96),(R u121 Z2107 121),(R u120 Z2794 120)⟩,⟨⟨Z568,Z4140,Z568,Z568⟩,(R Z1478 u125 125),Z2329,(R (R Z3179 u58 58) u61 61)⟩,⟨(R u71 Z732 71),(R u65 Z1673 65),Z2422,Z3441⟩,⟨Z1003,(R u6 Z1915 6),(R Z2591 u122 122),Z3758⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4053,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1269,(R Z2164 u122 122),(R u115 Z2843 115)⟩,⟨Z612,(R u96 Z1511 96),Z2351,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u1 Z811 1),Z1725,(R Z2460 u44 44),Z3519⟩,⟨(R Z1053 u69 69),Z1952,(R u120 (R u115 Z2674 115) 120),Z3817⟩⟩,⟨⟨⟨Z453,(R (R Z4075 u27 27) u91 91),Z453,Z453⟩,(R Z1318 u122 122),Z2219,(R (R u120 Z2910 120) u128 128)⟩,⟨(R u6 Z647 6),(R (R Z1555 u27 27) u32 32),Z2374,Z3327⟩,⟨Z860,(R (R Z1794 u67 67) u100 100),(R u57 Z2496 57),Z3596⟩,⟨(R u70 Z1099 70),(R u71 Z1999 71),Z2713,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4015,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1152 71),(R u57 Z2076 57),(R u120 Z2780 120)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4124,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1428,(R Z2297 u61 61),(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨(R u7 Z700 7),(R (R u96 Z1635 96) u128 128),Z2409,Z3412⟩,⟨(R (R Z945 u67 67) u91 91),Z1886,(R Z2562 u58 58),Z3713⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4037,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1216,Z2122,Z2806⟩,⟨⟨Z576,Z4146,Z576,Z576⟩,Z1486,Z2333,Z3204⟩,⟨(R (R Z760 u8 8) u32 32),(R u65 Z1681 65),Z2429,Z3469⟩,⟨Z1022,(R u6 Z1924 6),(R u115 Z2639 115),Z3763⟩⟩,⟨⟨⟨Z425,Z4058,Z425,Z425⟩,Z1280,(R Z2169 u122 122),Z2847⟩,⟨Z619,Z1517,Z2359,(R (R Z3260 u125 125) u128 128)⟩,⟨(R u65 Z828 65),(R (R Z1742 u66 66) u100 100),Z2470,Z3550⟩,⟨(R u6 Z1067 6),(R u7 Z1967 7),(R u120 (R u115 Z2680 115) 120),Z3825⟩⟩,⟨⟨⟨Z460,Z4081,Z460,Z460⟩,Z1375,Z2252,(R u57 Z2928 57)⟩,⟨(R u70 Z661 70),(R u96 Z1564 96),Z2382,Z3335⟩,⟨Z875,(R (R u36 Z1820 36) u44 44),(R Z2511 u51 51),Z3611⟩,⟨Z1105,(R u71 Z2004 71),(R Z2725 u61 61),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4021,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,(R u57 Z2083 57),Z2784⟩,⟨⟨Z527,Z4130,Z527,Z527⟩,Z1440,(R Z2302 u61 61),(R (R Z3078 u44 44) u58 58)⟩,⟨(R u71 Z717 71),(R (R u96 Z1639 96) u128 128),Z2413,Z3422⟩,⟨Z977,(R Z1900 u69 69),Z2570,Z3719⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4041,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1234 57),(R (R Z2138 u44 44) u58 58),(R u120 (R u115 Z2833 115) 120)⟩,⟨⟨Z590,Z4152,Z590,Z590⟩,Z1491,Z2339,(R (R Z3208 u125 125) u128 128)⟩,⟨(R u96 Z775 96),(R u36 Z1696 36),Z2433,Z3483⟩,⟨Z1034,(R u70 Z1940 70),(R u115 Z2644 115),Z3778⟩⟩,⟨⟨⟨Z437,(R (R Z4063 u27 27) u91 91),Z437,Z437⟩,(R Z1293 u58 58),(R (R Z2194 u44 44) u59 59),(R u120 Z2892 120)⟩,⟨(R Z628 u69 69),(R u96 Z1522 96),Z2363,Z3270⟩,⟨(R u65 Z837 65),Z1746,Z2479,Z3568⟩,⟨(R u6 Z1077 6),(R u7 Z1974 7),Z2688,Z3837⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4087,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1395,Z2259,(R u121 Z2938 121)⟩,⟨(R u70 Z673 70),Z1576,Z2386,Z3372⟩,⟨Z884,(R (R u36 Z1825 36) u44 44),(R u121 Z2523 121),Z3645⟩,⟨(R u7 Z1120 7),(R u36 Z2016 36),(R Z2750 u125 125),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1130 7),(R u120 Z2051 120),Z2759⟩,⟨⟨Z481,Z4115,Z481,Z481⟩,Z1415,(R Z2270 u100 100),(R u121 Z3026 121)⟩,⟨Z682,(R u96 Z1618 96),Z2392,Z3380⟩,⟨(R Z895 u66 66),Z1869,(R u121 Z2532 121),Z3665⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4027,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 Z1194 96),(R u121 Z2102 121),(R u120 Z2791 120)⟩,⟨⟨(R Z553 u44 44),Z4137,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1468,(R Z2326 u125 125),(R (R Z3104 u122 122) u128 128)⟩,⟨(R u71 Z727 71),(R u1 Z1656 1),Z2419,Z3434⟩,⟨Z1000,(R u6 Z1909 6),Z2586,Z3739⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R Z4048 u27 27) u91 91),(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1260 121),Z2154,(R u120 (R u115 Z2839 115) 120)⟩,⟨⟨Z607,Z4166,Z607,Z607⟩,(R u96 Z1508 96),Z2345,(R (R Z3232 u59 59) u61 61)⟩,⟨(R Z787 u72 72),(R u36 Z1707 36),(R Z2456 u44 44),Z3512⟩,⟨Z1045,(R u70 Z1949 70),Z2662,Z3805⟩⟩,⟨⟨⟨Z448,(R (R Z4070 u27 27) u91 91),Z448,Z448⟩,Z1303,Z2205,(R (R u120 Z2907 120) u128 128)⟩,⟨(R u6 Z641 6),Z1534,Z2369,Z3320⟩,⟨Z854,(R u115 Z1784 115),(R Z2487 u128 128),Z3591⟩,⟨(R u70 Z1093 70),(R u71 Z1993 71),Z2706,Z3858⟩⟩⟩,⟨⟨⟨⟨Z141,Z3884,Z141,Z141⟩,(R u71 Z1146 71),(R u57 Z2070 57),Z2770⟩,⟨⟨Z504,Z4121,Z504,Z504⟩,(R u96 Z1420 96),(R Z2275 u100 100),(R u121 Z3037 121)⟩,⟨(R u7 Z694 7),(R u96 Z1627 96),Z2398,Z3386⟩,⟨(R u115 Z928 115),Z1881,Z2551,Z3708⟩⟩,⟨⟨⟨Z368,Z4032,Z368,Z368⟩,(R u120 Z1202 120),(R u121 Z2109 121),Z2796⟩,⟨⟨Z569,Z4142,Z569,Z569⟩,(R Z1479 u125 125),Z2330,(R (R Z3180 u58 58) u61 61)⟩,⟨Z735,(R u65 Z1675 65),Z2424,Z3443⟩,⟨Z1004,(R u6 Z1918 6),(R Z2592 u122 122),Z3759⟩⟩,⟨⟨⟨Z417,Z4054,Z417,Z417⟩,Z1274,(R Z2166 u122 122),(R u115 Z2844 115)⟩,⟨Z613,Z1512,Z2356,Z3257⟩,⟨Z814,Z1727,(R Z2461 u44 44),Z3524⟩,⟨(R Z1056 u69 69),Z1958,(R u115 Z2675 115),Z3818⟩⟩,⟨⟨⟨Z454,(R (R Z4076 u27 27) u91 91),Z454,Z454⟩,(R Z1319 u122 122),Z2220,(R (R u120 Z2911 120) u128 128)⟩,⟨(R u6 Z650 6),(R (R Z1559 u27 27) u32 32),Z2377,Z3328⟩,⟨Z863,(R u36 Z1800 36),(R u57 Z2497 57),Z3602⟩,⟨(R u70 Z1100 70),(R u71 Z2000 71),(R Z2721 u61 61),Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4016,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1153 71),(R u57 Z2078 57),(R u120 Z2781 120)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z4125,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1430,(R Z2299 u61 61),(R (R Z3074 u58 58) u59 59)⟩,⟨(R u7 Z703 7),(R (R u96 Z1636 96) u128 128),Z2410,Z3413⟩,⟨Z951,Z1890,(R Z2563 u58 58),Z3715⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4038,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1223 57),Z2124,Z2820⟩,⟨⟨Z578,Z4148,Z578,Z578⟩,Z1487,Z2335,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R (R Z763 u8 8) u32 32),Z1687,Z2430,Z3470⟩,⟨(R Z1025 u5 5),(R u6 Z1925 6),(R u115 Z2641 115),Z3767⟩⟩,⟨⟨⟨Z431,Z4060,Z431,Z431⟩,Z1286,Z2170,(R u115 Z2850 115)⟩,⟨Z622,(R u96 Z1518 96),Z2360,(R (R Z3261 u125 125) u128 128)⟩,⟨(R u65 Z830 65),(R (R Z1743 u66 66) u100 100),Z2472,Z3563⟩,⟨(R u6 Z1071 6),(R u7 Z1968 7),(R u115 Z2682 115),Z3830⟩⟩,⟨⟨⟨Z463,Z4082,Z463,Z463⟩,Z1389,Z2253,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u70 Z664 70),(R u96 Z1569 96),Z2383,Z3337⟩,⟨Z878,(R (R u36 Z1821 36) u44 44),(R u121 (R u115 Z2516 115) 121),Z3613⟩,⟨Z1110,Z2005,(R Z2726 u61 61),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4022,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1164,(R u121 Z2093 121),Z2785⟩,⟨⟨Z528,Z4131,Z528,Z528⟩,(R Z1450 u61 61),Z2304,Z3098⟩,⟨(R u71 Z720 71),(R u1 Z1647 1),Z2414,Z3424⟩,⟨Z980,(R Z1901 u69 69),Z2573,Z3722⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4043,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1235 57),(R (R Z2140 u44 44) u58 58),(R u120 Z2834 120)⟩,⟨⟨Z596,Z4159,Z596,Z596⟩,Z1499,Z2340,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u96 Z777 96),Z1698,Z2434,Z3491⟩,⟨Z1037,(R u70 Z1941 70),(R u115 Z2645 115),Z3780⟩⟩,⟨⟨⟨Z440,(R (R Z4066 u27 27) u91 91),Z440,Z440⟩,(R Z1294 u58 58),(R (R Z2195 u44 44) u59 59),(R u120 Z2895 120)⟩,⟨(R Z630 u69 69),(R u96 Z1523 96),Z2365,Z3276⟩,⟨Z840,(R u36 Z1747 36),(R Z2482 u128 128),Z3569⟩,⟨Z1079,(R u7 Z1977 7),(R u120 Z2691 120),Z3839⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4088,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1400 u27 27) u32 32),Z2261,(R u121 Z2942 121)⟩,⟨(R u70 Z674 70),(R Z1586 u91 91),Z2387,Z3373⟩,⟨Z886,Z1852,(R u121 (R u115 Z2525 115) 121),Z3653⟩,⟨(R u7 Z1124 7),(R u36 Z2022 36),(R Z2751 u125 125),Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447112 ok2447112)
