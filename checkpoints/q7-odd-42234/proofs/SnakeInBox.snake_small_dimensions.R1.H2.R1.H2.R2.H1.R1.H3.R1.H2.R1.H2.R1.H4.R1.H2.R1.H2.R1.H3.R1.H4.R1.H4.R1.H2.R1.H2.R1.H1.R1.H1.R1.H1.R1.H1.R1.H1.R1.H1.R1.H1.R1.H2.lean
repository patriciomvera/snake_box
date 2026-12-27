import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3326223) (lf 286739) (lf 286739)) (node (lf 8560118005452542083208) (lf 138553498501216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377182403) (lf 123710025113761)) (node (node (lf 954848893111279762) (lf 3342663) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751766697) (lf 7449862223) (lf 136904835916005)) (node (node (lf 12684894365) (lf 3539315) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 990909030104334484) (lf 1657386792662138928)) (node (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 139103322218701) (lf 14093884496544365527102))) (node (node (node (lf 1417373) (lf 3195163) (lf 1417373) (lf 1417373)) (node (lf 3288703013) (lf 139654889193596) (lf 3288703013) (lf 3288703013)) (lf 127007486173379) (lf 1876069)) (node (node (lf 18143619768341) (lf 3424597) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 6510223437) (lf 15973564586)) (node (node (lf 6375858207) (lf 3506557) (lf 6375858207) (lf 6375858207)) (lf 846779546229620890) (lf 999917878962176150) (lf 811091)) (node (node (lf 99517413531813) (lf 116560715481146) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779568160) (lf 69825498701911) (lf 141304358969537))) (node (node (node (lf 82814444134824463330082835) (lf 3260715) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449485359) (lf 50032947060803) (lf 13208337187768711561254)) (node (node (lf 7969822190145161576584) (lf 3342687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447589) (lf 5839151171) (lf 16980418733)) (node (node (lf 35736342732825) (lf 119856968712216) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810925) (lf 1117012018962530456) (lf 140754200363224)) (node (node (lf 127005338427555) (lf 131954281152576) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933595545776) (lf 123710025195679) (lf 9482770506746634698944))) (node (node (node (lf 29139004497941) (lf 3522875) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 14832738507) (lf 66528037642343)) (node (node (lf 120409073868947) (lf 3424615) (lf 120409073868947) (lf 120409073868947)) (lf 66524279021593) (lf 186922681647172) (lf 132507192058063)) (node (node (lf 864779649745649816) (lf 125355600674856) (lf 864779649745649816) (lf 864779649745649816)) (lf 139101174472877) (lf 999920078253867162) (lf 25502392380)) (node (node (lf 89464347826477860678565896) (lf 126458199326806) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14161584323) (lf 9371954918371161129118) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3178773) (lf 1597587) (lf 1597587)) (node (lf 32438613270563) (lf 136354743648356) (lf 32438613270563) (lf 32438613270563)) (lf 1026937276964839618) (lf 9445746397716005191888)) (node (node (lf 47830433718291) (lf 3457353) (lf 47830433718291) (lf 47830433718291)) (lf 1080961229026328744) (lf 16040730831) (lf 136904835915945)) (node (node (lf 14832607389) (lf 3424633) (lf 14832607389) (lf 14832607389)) (lf 94905178124558541550665770) (lf 1540282755446358086) (lf 17248952559)) (node (node (lf 29140078370853) (lf 1572928) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 9298167940976811344076) (lf 140203773386943))) (node (node (node (lf 148439304618014) (lf 3211553) (lf 148439304618014) (lf 148439304618014)) (lf 12684992683) (lf 126457663250626) (lf 1603336999258325028)) (node (node (lf 10330428900450345598984) (lf 3359063) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 29140480991253) (lf 12396716473473078771788) (lf 1974445)) (node (node (lf 14966595743) (lf 3408255) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 123709622509781) (lf 1728691)) (node (node (lf 810742502202319010) (lf 125356808634426) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115691421881) (lf 52232909938767) (lf 141304224751857))) (node (node (node (lf 14161191059) (lf 3309873) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 120410282221763) (lf 128108608413863)) (node (node (lf 50031738740763) (lf 3473761) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 14430150867) (lf 62129856897103)) (node (node (lf 10625612834976808796184) (lf 131951596797976) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115557187765) (lf 52232909905947) (lf 1153058409375531192)) (node (node (lf 1384489) (lf 117661971955796) (lf 1384489) (lf 1384489)) (lf 9445602263833815416992) (lf 140202833862863) (lf 3187075))) (node (node (node (lf 10182836931263069331474) (lf 3350935) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 35737416605737) (lf 1712333) (lf 7047274537)) (node (node (lf 981886983952621714) (lf 3309935) (lf 981886983952621714) (lf 981886983952621714)) (lf 136902151184565) (lf 186922681532436) (lf 17114718439)) (node (node (lf 1335331) (lf 138549740404776) (lf 1335331) (lf 1335331)) (lf 7084401006900703232156) (lf 123709890978005) (lf 16980353213)) (node (node (lf 101716705222823) (lf 139652339056726) (lf 101716705222823) (lf 101716705222823)) (lf 945866985711370435) (lf 53332689952801) (lf 3211529)))) (node (node (node (node (lf 2751668233) (lf 3162391) (lf 2751668233) (lf 2751668233)) (node (lf 102816082649251) (lf 136354877866086) (lf 102816082649251) (lf 102816082649251)) (lf 6912794691) (lf 9445746397715736690848)) (node (node (lf 118207768879251) (lf 3195211) (lf 118207768879251) (lf 118207768879251)) (lf 3557187619) (lf 14966972615) (lf 136905372803241)) (node (node (lf 2214846487) (lf 3539321) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 12617996332616565440534) (lf 16175145169)) (node (node (lf 10773132750418941878306) (lf 1835104) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 140200551866543) (lf 9298154428528259072156) (lf 1153061708313116862))) (node (node (node (lf 13825851550) (lf 3227941) (lf 13825851550) (lf 13825851550)) (lf 1450157) (lf 7047012421) (lf 15369543845)) (node (node (lf 101715631349911) (lf 3490135) (lf 101715631349911) (lf 101715631349911)) (lf 11363464596172608782372) (lf 131955422773452) (lf 2072781)) (node (node (lf 12819095703) (lf 3539327) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 123709622509721) (lf 206716307046456)) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (lf 141300197744825) (lf 69825364451359) (lf 141304224686273))) (node (node (node (lf 12013756563) (lf 3473717) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 14698537163) (lf 1071984270166769830)) (node (node (lf 87421711769747) (lf 3195235) (lf 87421711769747) (lf 87421711769747)) (lf 35737953542169) (lf 14698602707) (lf 69826438291535)) (node (node (lf 123705863954589) (lf 98967321215016) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665325) (lf 104576584825607806998102042) (lf 8523833435)) (node (node (lf 57727649128485) (lf 126458065109076) (lf 57727649128485) (lf 57727649128485)) (lf 5570601027) (lf 122610245099679) (lf 3260675))) (node (node (node (lf 99516339626131) (lf 3473729) (lf 99516339626131) (lf 99516339626131)) (lf 11215908654132681343016) (lf 5436465227) (lf 8121032805)) (node (node (lf 2214830101) (lf 3457393) (lf 2214830101) (lf 2214830101)) (lf 106115288604825) (lf 121510599237829) (lf 17114718383)) (node (node (lf 6644129827) (lf 105565196386356) (lf 6644129827) (lf 6644129827)) (lf 9298010295745849426076) (lf 121510733455565) (lf 69827243663423)) (node (node (lf 128104447402121) (lf 131956025983066) (lf 128104447402121) (lf 128104447402121)) (lf 46734412128323) (lf 1585320401457250336) (lf 3244301)))) (node (node (node (node (lf 368669) (lf 3473689) (lf 368669) (lf 368669)) (node (lf 837765199746654370) (lf 138554572243056) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687883331) (lf 6778806307)) (node (node (lf 117657945956498) (lf 3211601) (lf 117657945956498) (lf 117657945956498)) (lf 12550840499) (lf 1712209) (lf 1117024664621449384)) (node (node (lf 4228112411) (lf 3391869) (lf 4228112411) (lf 4228112411)) (lf 102816351084699) (lf 119311441649815) (lf 9445818464106941382832)) (node (node (lf 125905424130211) (lf 2031736) (lf 125905424130211) (lf 125905424130211)) (lf 1144019321196232862) (lf 53332690034767) (lf 141304359002337))) (node (node (node (lf 1812127763) (lf 3457321) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 1477237857080344584) (lf 61029808365639)) (node (node (lf 119307817394313) (lf 3490139) (lf 119307817394313) (lf 119307817394313)) (lf 11363464596172608667668) (lf 6107603027) (lf 16175112365)) (node (node (lf 1318945) (lf 102264782405656) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 136903762026649) (lf 141303956185305)) (node (node (lf 1324114368627269666) (lf 119859653066816) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 141300197728433) (lf 105785658228184424664121374) (lf 141303956119745))) (node (node (node (lf 29138736029715) (lf 3359035) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 5436448843) (lf 62129454243941)) (node (node (lf 120407060603027) (lf 3457381) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119897) (lf 14698569875) (lf 17114734831)) (node (node (lf 106113677893785) (lf 116559507521576) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021021) (lf 122610245066907) (lf 25502392442)) (node (node (lf 57728186064937) (lf 139652204838996) (lf 57728186064937) (lf 57728186064937)) (lf 6644392003) (lf 140202699579551) (lf 3350935))) (node (node (node (lf 117108525703317) (lf 3391811) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783085) (lf 5302214727) (lf 66528037642281)) (node (node (lf 10537361557) (lf 3391859) (lf 10537361557) (lf 10537361557)) (lf 864792845361676440) (lf 990910679573217476) (lf 1974385)) (node (node (lf 11476983971) (lf 123157382692916) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 139103053766813) (lf 1720444884832075838)) (node (node (lf 128104447385737) (lf 125359358771296) (lf 128104447385737) (lf 128104447385737)) (lf 6778691653) (lf 123710025179345) (lf 3211535))))) (node (node (node (node (node (lf 548883) (lf 3358995) (lf 548883) (lf 548883)) (node (lf 8560118009301034123400) (lf 139653010145376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377247941) (lf 123709890961569)) (node (node (lf 954862087250813074) (lf 3375433) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607917) (lf 14027448523) (lf 128108608659625)) (node (node (lf 14832378013) (lf 3252619) (lf 14832378013) (lf 14832378013)) (lf 34638710399003) (lf 990910679573102740) (lf 1657386792661942320)) (node (node (lf 29139809902627) (lf 138550545711156) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 139103322218653) (lf 141304358887647))) (node (node (node (lf 1679517) (lf 3244315) (lf 1679517) (lf 1679517)) (lf 4094009381) (lf 127008023044291) (lf 1603338648727339076)) (node (node (lf 13745439023113) (lf 3473749) (lf 13745439023113) (lf 13745439023113)) (lf 837768498751226002) (lf 7583965261) (lf 1974501)) (node (node (lf 10805829787) (lf 3539325) (lf 10805829787) (lf 10805829787)) (lf 855786745484361882) (lf 972895731106496662) (lf 811059)) (node (node (lf 125905692598437) (lf 117660227125306) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779502624) (lf 53332690001951) (lf 141304358904033))) (node (node (node (lf 10134659219) (lf 3309867) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 1486230763086635074) (lf 13208364209916567142438)) (node (node (lf 7969822190145161560200) (lf 3375457) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571364) (lf 5839151123) (lf 1135039062795190444)) (node (node (lf 53328528777241) (lf 123155503644696) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810909) (lf 1117015867454570648) (lf 140754200363192)) (node (node (lf 95668787273890) (lf 136352327729216) (lf 95668787273890) (lf 95668787273890)) (lf 9445602264933595545760) (lf 123710025162959) (lf 9482770504547611443392))) (node (node (node (lf 46731190542357) (lf 3277117) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 1679563) (lf 7584161895)) (node (node (lf 837756402579759250) (lf 3457383) (lf 837756402579759250) (lf 837756402579759250)) (lf 11511308769138242289688) (lf 186922681647124) (lf 132507192058031)) (node (node (lf 1008894837821505688) (lf 126455112319016) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139101174472861) (lf 999920078253801626) (lf 17249050845)) (node (node (lf 97318121824421) (lf 131955757547606) (lf 97318121824421) (lf 97318121824421)) (lf 13624729795) (lf 9371954918370892693662) (lf 3547567)))) (node (node (node (node (lf 1597603) (lf 3227925) (lf 1597603) (lf 1597603)) (node (lf 1342097980676988962) (lf 138553766936676) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125358554316997) (lf 8302034753247350751392)) (node (node (lf 47830836387863) (lf 3490121) (lf 47830836387863) (lf 47830836387863)) (lf 1080969475564880044) (lf 13893198023) (lf 136905372803301)) (node (node (lf 8117414157133615939732) (lf 3449251) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124558541550665754) (lf 1540282755446358038) (lf 16175194321)) (node (node (lf 55528357437477) (lf 1736788) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117051) (lf 8265136760400524181660) (lf 140754603065566))) (node (node (node (lf 1433759) (lf 3244321) (lf 1433759) (lf 1433759)) (lf 1417387) (lf 126458200121538) (lf 1603338648727093284)) (node (node (lf 10330428900450345582600) (lf 3408215) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538930286629) (lf 132506252353743) (lf 2072805)) (node (node (lf 10671579287) (lf 3441023) (lf 10671579287) (lf 10671579287)) (lf 68723839311931) (lf 136903762043093) (lf 1720498)) (node (node (lf 1026915284316102818) (lf 126456320278586) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115691421873) (lf 69825364451415) (lf 141304224751841))) (node (node (node (lf 10403111059) (lf 3375413) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 14698520779) (lf 131407143297191)) (node (node (lf 50031738707987) (lf 3490145) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 14698586323) (lf 62129856897071)) (node (node (lf 10625756950164884652056) (lf 136349643374616) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115557187757) (lf 12765696389844703002698) (lf 8523849851)) (node (node (lf 26940786663461) (lf 119860995244116) (lf 26940786663461) (lf 26940786663461)) (lf 1597507) (lf 140202833862815) (lf 3195139))) (node (node (node (lf 10182981046451145187346) (lf 3375425) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62125695672361) (lf 14832738501) (lf 66528037642341)) (node (node (lf 1286173) (lf 3375473) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 119311307530437) (lf 16040911055)) (node (node (lf 2617548835) (lf 139649252048936) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401697964) (lf 123709890977997) (lf 140754468700348)) (node (node (lf 97318121824393) (lf 123159932829786) (lf 97318121824393) (lf 97318121824393)) (lf 1613893) (lf 193520556818512) (lf 3227913)))) (node (node (node (node (lf 145138219417609) (lf 3211543) (lf 145138219417609) (lf 145138219417609)) (node (lf 11745452195) (lf 138553901154406) (lf 11745452195) (lf 11745452195)) (lf 5839118407) (lf 9445746396616225063072)) (node (node (lf 118208171548823) (lf 3244363) (lf 118208171548823) (lf 118208171548823)) (lf 3557187603) (lf 16040714439) (lf 1117024664621465828)) (node (node (lf 4228128799) (lf 3187075) (lf 4228128799) (lf 4228128799)) (lf 105015911276715) (lf 122610110882003) (lf 17248952497)) (node (node (lf 10773348923201055662114) (lf 1867876) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 140200551866527) (lf 9298167940976408625308) (lf 140203706269886))) (node (node (node (lf 1204243) (lf 3211559) (lf 1204243) (lf 1204243)) (lf 12684992677) (lf 7047094341) (lf 127558718357668)) (node (node (lf 119307280507017) (lf 3359067) (lf 119307280507017) (lf 119307280507017)) (lf 11363464596172608782356) (lf 131956429430988) (lf 2072749)) (node (node (lf 14966579351) (lf 92369177608216) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 136903762043033) (lf 25233924152)) (node (node (lf 56627600613411) (lf 139650460008506) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744817) (lf 69825364418639) (lf 141304224555201))) (node (node (node (lf 14161240211) (lf 3506485) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 14698504387) (lf 127558852591782)) (node (node (lf 102815008792731) (lf 3375461) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023605) (lf 14430134467) (lf 69826438291503)) (node (node (lf 106113677910169) (lf 1376296) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665309) (lf 122610379350219) (lf 8523833403)) (node (node (lf 31338833158153) (lf 131955623329876) (lf 31338833158153) (lf 31338833158153)) (lf 6644342851) (lf 140202699612367) (lf 3285391))) (node (node (node (lf 117108525670547) (lf 3506497) (lf 117108525670547) (lf 117108525670547)) (lf 11216124826914795126824) (lf 5436465223) (lf 66527500738601)) (node (node (lf 4093911069) (lf 3482023) (lf 4093911069) (lf 4093911069)) (lf 136902151184553) (lf 121510599237781) (lf 140203773452495)) (node (node (lf 11208532131) (lf 116560312827956) (lf 11208532131) (lf 11208532131)) (lf 9298023808193998979228) (lf 139103053766869) (lf 69827243532351)) (node (node (lf 97318121808009) (lf 136354072559706) (lf 97318121808009) (lf 97318121808009)) (lf 55531042021443) (lf 193520556703776) (lf 3260685)))) (node (node (node (node (lf 630813) (lf 3490073) (lf 630813) (lf 630813)) (node (lf 1417261) (lf 139654083887216) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 6913024067)) (node (node (lf 117658348617879) (lf 3342673) (lf 117658348617879) (lf 117658348617879)) (lf 12148170915) (lf 53331750412365) (lf 1958091)) (node (node (lf 6375596059) (lf 3416479) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 122609976631495) (lf 1007715)) (node (node (lf 99517413499043) (lf 2064508) (lf 99517413499043) (lf 99517413499043)) (lf 1581121) (lf 69825498701915) (lf 141304359002305))) (node (node (node (lf 3422740499) (lf 3162411) (lf 3422740499) (lf 3422740499)) (lf 3288719403) (lf 1477237857751449608) (lf 61029808136231)) (node (node (lf 6789122479188201341064) (lf 3211615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973740181) (lf 5704933443) (lf 16980517069)) (node (node (lf 35736342749209) (lf 105563317338136) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311925) (lf 136904298930329) (lf 141303956185273)) (node (node (lf 96218610196643) (lf 123158187999296) (lf 96218610196643) (lf 96218610196643)) (lf 141300197695649) (lf 123710025195735) (lf 141303419248833))) (node (node (node (lf 46730922074131) (lf 3391803) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 5167996997) (lf 66527500755045)) (node (node (lf 120409073885339) (lf 3506533) (lf 120409073885339) (lf 120409073885339)) (lf 35737953443865) (lf 8043744303020015894674) (lf 16175194319)) (node (node (lf 123705863938201) (lf 117659019165736) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138605) (lf 122610245001371) (lf 208915598884924)) (node (node (lf 89464347826477860678582308) (lf 119861129461846) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 97322144410151951708749891) (lf 9371954918371161194702) (lf 3416479))) (node (node (node (lf 117110136316053) (lf 3162439) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783081) (lf 7449731147) (lf 7584161833)) (node (node (lf 12684861595) (lf 3424627) (lf 12684861595) (lf 12684861595)) (lf 1116998273120764072) (lf 8117540287063797563540) (lf 62129856913489)) (node (node (lf 12013854883) (lf 125356405981236) (lf 12013854883) (lf 12013854883)) (lf 69823350956091) (lf 123709890928845) (lf 1720444884831944766)) (node (node (lf 6789194545579406164104) (lf 126458870415456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042086981) (lf 141302345490649) (lf 3244303))))) (node (node (node (node (node (lf 141841429446674) (lf 3391763) (lf 141841429446674) (lf 141841429446674)) (node (lf 8560118009301034107016) (lf 126459138850916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 116561924366530) (lf 141302345474209)) (node (node (lf 954862087519248530) (lf 3408201) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607913) (lf 14027448519) (lf 136905372803303)) (node (node (lf 12684861589) (lf 3375481) (lf 12684861589) (lf 12684861589)) (lf 34638576115739) (lf 1761367) (lf 13577312605488242360368)) (node (node (lf 55528088969251) (lf 139650057355316) (lf 55528088969251) (lf 55528088969251)) (lf 11732417495893935505438) (lf 139103053717709) (lf 141304358887615))) (node (node (node (lf 1679533) (lf 3277083) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 127008023109831) (lf 1603338648727339044)) (node (node (lf 10330428900450345598996) (lf 3490133) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1482805) (lf 62128917192781) (lf 2072817)) (node (node (lf 10805829783) (lf 3359103) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 999917878962077846) (lf 679987)) (node (node (lf 125906229469349) (lf 119859250413626) (lf 125906229469349) (lf 125906229469349)) (lf 11806208975238511067168) (lf 69825498701903) (lf 141304358904001))) (node (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 1486237360290627659) (lf 131407277777095)) (node (node (lf 1269787) (lf 3408225) (lf 1269787) (lf 1269787)) (lf 846777897163571348) (lf 6107586627) (lf 1957999)) (node (node (lf 53330676293661) (lf 125354526933016) (lf 53330676293661) (lf 53330676293661)) (lf 95507501207548606221221916) (lf 1117015867454554264) (lf 140754200232120)) (node (node (lf 126455515512999) (lf 138551351017536) (lf 126455515512999) (lf 126455515512999)) (lf 9445602264933595480224) (lf 140202833862871) (lf 9482761497348356702400))) (node (node (node (lf 46732801155093) (lf 3162431) (lf 46732801155093) (lf 46732801155093)) (lf 62125695688745) (lf 14027432133) (lf 62129454243881)) (node (node (lf 981871590655615122) (lf 3506535) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 1531270608053633044) (lf 140203907735759)) (node (node (lf 1008911880453079196) (lf 131952670539816) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139100905971885) (lf 990912328639266970) (lf 17249050813)) (node (node (lf 101716168335525) (lf 136353804124246) (lf 101716168335525) (lf 101716168335525)) (lf 14161600707) (lf 9371950412022486253726) (lf 3383707)))) (node (node (node (node (lf 13020446866) (lf 3277077) (lf 13020446866) (lf 13020446866)) (node (lf 96218878664867) (lf 139653278580836) (lf 96218878664867) (lf 96218878664867)) (lf 1630279) (lf 9445746397716005191840)) (node (node (lf 1252017190694215698) (lf 3539273) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1466419) (lf 14966972619) (lf 132506789388457)) (node (node (lf 1302559) (lf 3473785) (lf 1302559) (lf 1302559)) (lf 94905178115550791936065562) (lf 1540278906820018198) (lf 132507192074449)) (node (node (lf 55528894308389) (lf 1753174) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117039) (lf 9298167940976811344028) (lf 140754603065534))) (node (node (node (lf 1695903) (lf 3277089) (lf 1695903) (lf 1695903)) (lf 11879686309) (lf 126458200178887) (lf 15638241477)) (node (node (lf 88520954929301) (lf 3424599) (lf 88520954929301) (lf 88520954929301)) (lf 33538930286613) (lf 132506252353741) (lf 1876173)) (node (node (lf 12819095707) (lf 3473791) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 119311441764505) (lf 2039929)) (node (node (lf 1026919682631049378) (lf 131953878499386) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 141300197744829) (lf 52232909938719) (lf 141304224751809))) (node (node (node (lf 12013723795) (lf 3391797) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 120410416439491) (lf 130857454854342)) (node (node (lf 10404224882845128286226) (lf 3514795) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 14295916739) (lf 69826572574799)) (node (node (lf 10625756967207516225564) (lf 138548666662936) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115557187741) (lf 12765696389844703002650) (lf 8389615707)) (node (node (lf 31339370061861) (lf 123159530176596) (lf 31339370061861) (lf 31339370061861)) (lf 4765294659) (lf 122610245099727) (lf 3219847))) (node (node (node (lf 99516071190675) (lf 3408193) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446957) (lf 1679557) (lf 7584161893)) (node (node (lf 2214830107) (lf 3408241) (lf 2214830107) (lf 2214830107)) (lf 136901614280873) (lf 121510330785989) (lf 16040911023)) (node (node (lf 2885984291) (lf 1474612) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401697948) (lf 139103322218715) (lf 2089087)) (node (node (lf 128104984289447) (lf 125358956118106) (lf 128104984289447) (lf 128104984289447)) (lf 5704818755) (lf 193520556818464) (lf 3178765)))) (node (node (node (node (lf 1245321) (lf 3277079) (lf 1245321) (lf 1245321)) (node (lf 12550791339) (lf 139653412798566) (lf 12550791339) (lf 12550791339)) (lf 6912860231) (lf 6913040483)) (node (node (lf 118208171532435) (lf 3260747) (lf 118208171532435) (lf 118208171532435)) (lf 3959840803) (lf 16040845519) (lf 1080992019110461608)) (node (node (lf 6375612447) (lf 3219847) (lf 6375612447) (lf 6375612447)) (lf 105015911276699) (lf 119311441748167) (lf 141303419314385)) (node (node (lf 95119098552483) (lf 1884262) (lf 95119098552483) (lf 95119098552483)) (lf 864796144299262110) (lf 1826911) (lf 141304359002361))) (node (node (node (lf 1543675923) (lf 3227943) (lf 1543675923) (lf 1543675923)) (lf 1417381) (lf 5436383241) (lf 1892455)) (node (node (lf 88520954912905) (lf 3391835) (lf 88520954912905) (lf 88520954912905)) (lf 11363446580124630417428) (lf 1728595) (lf 16980517093)) (node (node (lf 14966841503) (lf 98966247473176) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 136904298930389) (lf 206716307046456)) (node (node (lf 56628003282983) (lf 116561118134336) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744801) (lf 69825364418591) (lf 141303956250849))) (node (node (node (lf 7748434236364146507923) (lf 3522869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 981897982156300482) (lf 130857387475110)) (node (node (lf 120407194837147) (lf 3391845) (lf 120407194837147) (lf 120407194837147)) (lf 31339638497305) (lf 14430134419) (lf 13503521126143398363182)) (node (node (lf 123705863954585) (lf 102265856147496) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021045) (lf 122610379350171) (lf 8255135803)) (node (node (lf 57728185999397) (lf 136353669906516) (lf 57728185999397) (lf 57728185999397)) (lf 5033746499) (lf 140202699612319) (lf 3293443))) (node (node (node (lf 117110136283283) (lf 3522881) (lf 117110136283283) (lf 117110136283283)) (lf 11216124835161333678124) (lf 6376005711) (lf 7047258153)) (node (node (lf 4093878293) (lf 3506545) (lf 4093878293) (lf 4093878293)) (lf 136902151184537) (lf 119311307415701) (lf 140203773452463)) (node (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 121510733455517) (lf 69826438225983)) (node (node (lf 128104984289445) (lf 138553095848026) (lf 128104984289445) (lf 128104984289445)) (lf 5704884293) (lf 141302345490653) (lf 3293453)))) (node (node (node (node (lf 630829) (lf 3522841) (lf 630829) (lf 630829)) (node (lf 3288703019) (lf 138555109113976) (lf 3288703019) (lf 3288703019)) (lf 12027736550504854511682) (lf 6913024035)) (node (node (lf 117658348609682) (lf 3375445) (lf 117658348609682) (lf 117658348609682)) (lf 12148170899) (lf 6510223439) (lf 1958059)) (node (node (lf 4228112407) (lf 3441021) (lf 4228112407) (lf 4228112407)) (lf 855787295844221082) (lf 122609976533143) (lf 1007699)) (node (node (lf 125905692565667) (lf 2080894) (lf 125905692565667) (lf 125905692565667)) (lf 35738356162593) (lf 53332690034719) (lf 141304358969585))) (node (node (node (lf 5570224147) (lf 3195179) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 1477237857751433224) (lf 13208364209916567371846)) (node (node (lf 7969714099905612644488) (lf 3277151) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996995749) (lf 5704933395) (lf 16980517037)) (node (node (lf 53328528793625) (lf 116558433779736) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311917) (lf 1117015867454570708) (lf 141303956054201)) (node (node (lf 127004935774371) (lf 125357211287616) (lf 127004935774371) (lf 127004935774371)) (lf 141300197630113) (lf 123710025195727) (lf 9482770506747171700960))) (node (node (node (lf 29139004465171) (lf 3440955) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 5436448837) (lf 7047274597)) (node (node (lf 120407194820755) (lf 3359079) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023593) (lf 1744981) (lf 16175194287)) (node (node (lf 123708011454621) (lf 119858042454056) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 120410684874907) (lf 208915598884924)) (node (node (lf 89464347790445215167578120) (lf 123159664394326) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 13356277955) (lf 8265145767599913156766) (lf 3449251))) (node (node (node (lf 117110136348821) (lf 3211591) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849705) (lf 6375989319) (lf 8121032745)) (node (node (lf 14832345243) (lf 3473779) (lf 14832345243) (lf 14832345243)) (lf 1116998273120764056) (lf 990910679573217428) (lf 62129856716849)) (node (node (lf 12013887651) (lf 126455917625396) (lf 12013887651) (lf 12013887651)) (lf 69823350956079) (lf 139103322218709) (lf 14093884496544365527102)) (node (node (lf 8560118009301034123428) (lf 131956428636256) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111747289283) (lf 123710025179297) (lf 3260687))))) (node (node (node (node (node (lf 1335443) (lf 3490067) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 131956697071716) (lf 1400875) (lf 1400875)) (lf 125358017388738) (lf 141302345441441)) (node (node (lf 1237015) (lf 3424585) (lf 1237015) (lf 1237015)) (lf 864788446912544936) (lf 14966989007) (lf 132506789404841)) (node (node (lf 14832345237) (lf 3408249) (lf 14832345237) (lf 14832345237)) (lf 94902964506261946789871642) (lf 52232641372183) (lf 1657386792259289136)) (node (node (lf 55528894275619) (lf 1523770) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405487) (lf 139103053717661) (lf 141304358756543))) (node (node (node (lf 13691617436) (lf 3178785) (lf 13691617436) (lf 13691617436)) (lf 11611234469) (lf 117661570228418) (lf 13134550210374361710628)) (node (node (lf 10330428896601853558792) (lf 3539285) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538930286643) (lf 7584096337) (lf 1974477)) (node (node (lf 12819112095) (lf 3383707) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 999917328870719638) (lf 1666398938913718322)) (node (node (lf 125906229502117) (lf 123157785346106) (lf 125906229502117) (lf 125906229502117)) (lf 11806208974138999439392) (lf 69825498701855) (lf 141304358772929))) (node (node (node (lf 12013707411) (lf 3211569) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 120410416455883) (lf 131407277777063)) (node (node (lf 50031738724379) (lf 3440993) (lf 50031738724379) (lf 50031738724379)) (lf 828761849185206420) (lf 6107586579) (lf 69826572574823)) (node (node (lf 53330676293657) (lf 126454038577176) (lf 53330676293657) (lf 53330676293657)) (lf 95509714830349899919622172) (lf 1794139) (lf 136904768684216)) (node (node (lf 126455515504802) (lf 139650862661696) (lf 126455515504802) (lf 126455515504802)) (lf 9445602264933327044768) (lf 123710025162911) (lf 3162371))) (node (node (node (lf 46732801187861) (lf 3277119) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446959) (lf 14832771277) (lf 8121032807)) (node (node (lf 981886983952629915) (lf 3285391) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703129) (lf 1531270608053633044) (lf 140203907735727)) (node (node (lf 1008911880453079192) (lf 136350717116456) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139100905971869) (lf 999919527894007962) (lf 141304224522429)) (node (node (lf 128104447402149) (lf 138552827412566) (lf 128104447402149) (lf 128104447402149)) (lf 14161633475) (lf 1843297) (lf 3178761)))) (node (node (node (node (lf 1122313) (lf 3293461) (lf 1122313) (lf 1122313)) (node (lf 12550774955) (lf 131956831289446) (lf 12550774955) (lf 12550774955)) (lf 5839052867) (lf 9445746397716005126304)) (node (node (lf 1252047977422446610) (lf 3162443) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 3959857203) (lf 16040714443) (lf 136904835899561)) (node (node (lf 2214846491) (lf 3506553) (lf 2214846491) (lf 2214846491)) (lf 94905178124557991190806554) (lf 1540282755446259734) (lf 17248952553)) (node (node (lf 55528894341157) (lf 1785946) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117023) (lf 9298167940976811278492) (lf 140754602934462))) (node (node (node (lf 1695919) (lf 3195173) (lf 1695919) (lf 1695919)) (lf 12685025453) (lf 5436399685) (lf 15638241445)) (node (node (lf 101715094462613) (lf 3473751) (lf 101715094462613) (lf 101715094462613)) (lf 33538661720085) (lf 123159329751244) (lf 1876141)) (node (node (lf 14966579355) (lf 3506559) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 136904298930391) (lf 25233924200)) (node (node (lf 1026919682631073957) (lf 136351925076026) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115691389089) (lf 69825364451407) (lf 141304224686305))) (node (node (node (lf 14161207443) (lf 3424565) (lf 14161207443) (lf 14161207443)) (lf 12819243183) (lf 13893198019) (lf 130857454854310)) (node (node (lf 10404368998033204142098) (lf 3539297) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542185) (lf 14295916691) (lf 69826572574767)) (node (node (lf 106113677910173) (lf 139648178307096) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472891) (lf 12765696388194831515674) (lf 8389615675)) (node (node (lf 26940786647049) (lf 125358553464916) (lf 26940786647049) (lf 26940786647049)) (lf 5033730115) (lf 140202699612375) (lf 3227907))) (node (node (node (lf 117108257235091) (lf 3440961) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446953) (lf 1810637) (lf 62129454227497)) (node (node (lf 1946378261) (lf 3441009) (lf 1946378261) (lf 1946378261)) (lf 136901614280857) (lf 117112149942421) (lf 17114718415)) (node (node (lf 6644097059) (lf 102266661453876) (lf 6644097059) (lf 6644097059)) (lf 9298023808194401632412) (lf 123709890977949) (lf 69827243663455)) (node (node (lf 128105521160359) (lf 126458467762266) (lf 128105521160359) (lf 128105521160359)) (lf 6778560579) (lf 1585320401457250336) (lf 3195149)))) (node (node (node (node (lf 1376393) (lf 3424537) (lf 1376393) (lf 1376393)) (node (lf 12550758563) (lf 136355548954736) (lf 12550758563) (lf 12550758563)) (lf 6912925767) (lf 6778806339)) (node (node (lf 86871620378770) (lf 3342667) (lf 86871620378770) (lf 86871620378770)) (lf 3959840787) (lf 8781650092566125297862) (lf 1117020816129425576)) (node (node (lf 2080595991) (lf 3375485) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 122610110881991) (lf 132506789224625)) (node (node (lf 99517145063587) (lf 1966192) (lf 99517145063587) (lf 99517145063587)) (lf 1144019871287591070) (lf 53332690034775) (lf 141304359002353))) (node (node (node (lf 1812111379) (lf 3424553) (lf 1812111379) (lf 1812111379)) (lf 1548461) (lf 1477237857751449668) (lf 57731273482311)) (node (node (lf 119307280490633) (lf 3440987) (lf 119307280490633) (lf 119307280490633)) (lf 11363464594523139899412) (lf 5839167571) (lf 16175112397)) (node (node (lf 8191210140627843104918) (lf 1245208) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977645) (lf 123709622493337) (lf 206716307046456)) (node (node (lf 56628003266595) (lf 117660629778496) (lf 56628003266595) (lf 56628003266595)) (lf 106115557171361) (lf 105784551419033653416149022) (lf 141303956250817))) (node (node (node (lf 1220629) (lf 3227961) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 1679437) (lf 1908841)) (node (node (lf 102814874558611) (lf 3424613) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119913) (lf 14698569923) (lf 16175194343)) (node (node (lf 123708011454623) (lf 105564391079976) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021037) (lf 122610245066955) (lf 2072701)) (node (node (lf 57727112224777) (lf 138552693194836) (lf 57727112224777) (lf 57727112224777)) (lf 6644359235) (lf 140202699579599) (lf 3326211))) (node (node (node (lf 99516339658901) (lf 3547567) (lf 99516339658901) (lf 99516339658901)) (lf 11216124835161333661736) (lf 7449747535) (lf 8121098345)) (node (node (lf 10805813403) (lf 3359091) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 121510330671253) (lf 9372026984762097385646)) (node (node (lf 12013838499) (lf 119858847760436) (lf 12013838499) (lf 12013838499)) (lf 35738356244527) (lf 139103053766861) (lf 1720444884832075870)) (node (node (lf 128105521160357) (lf 139652607492186) (lf 128105521160357) (lf 128105521160357)) (lf 6778626117) (lf 123710025212065) (lf 3162383)))) (node (node (node (node (lf 147339658756124) (lf 3162395) (lf 147339658756124) (lf 147339658756124)) (node (lf 4094009387) (lf 139654620758136) (lf 4094009387) (lf 4094009387)) (lf 118211393151171) (lf 13060754226330580041762)) (node (node (lf 1253401) (lf 3391829) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 62128917192783) (lf 1663147)) (node (node (lf 6375596055) (lf 3473789) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 999917878962176198) (lf 1007667)) (node (node (lf 125906229436579) (lf 105565599039546) (lf 125906229436579) (lf 125906229436579)) (lf 11806208975238779568176) (lf 53332690001999) (lf 141304358969569))) (node (node (node (lf 3422773267) (lf 3244331) (lf 3422773267) (lf 3422773267)) (lf 4228259887) (lf 1663051) (lf 13208364209916567371814)) (node (node (lf 7969822186296669536392) (lf 3318163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99517816152213) (lf 6107619411) (lf 16980418765)) (node (node (lf 53330676293663) (lf 117657945423896) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311901) (lf 1008925627905638552) (lf 136904835801273)) (node (node (lf 127005338443943) (lf 126456722931776) (lf 127005338443943) (lf 127005338443943)) (lf 7121298999747529801888) (lf 140202833862875) (lf 9482770506747171700928))) (node (node (node (lf 46732801122323) (lf 3506491) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 13758980293) (lf 57731273498665)) (node (node (lf 120409073901723) (lf 3408231) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023577) (lf 46734814781461) (lf 140203907735783)) (node (node (lf 123708011454617) (lf 123156577386536) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472885) (lf 999920078253867210) (lf 208915598884924)) (node (node (lf 89464347826477860678582280) (lf 125358687682646) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13624713411) (lf 9371954918371161194654) (lf 3482023))) (node (node (node (lf 810733705035423890) (lf 3227975) (lf 810733705035423890) (lf 810733705035423890)) (lf 132504104607919) (lf 7449731143) (lf 132506789404901)) (node (node (lf 10805813397) (lf 3506547) (lf 10805813397) (lf 10805813397)) (lf 1116998273120665752) (lf 972894631594852500) (lf 1657386792662138960)) (node (node (lf 801734203301724323) (lf 131953475846196) (lf 801734203301724323) (lf 801734203301724323)) (lf 69823350956063) (lf 123709890928797) (lf 1720444884026638398)) (node (node (lf 8560081976655523119240) (lf 136354475212896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 141302345490641) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1902605c3f70c4530261f7840f0871301e26087c694fb1a143d487428f9724543e547cd8f9a0fcc53e4c05828a296e52d802894a3105c25386ff11d6249c5284c0380c20aca598c065166130060d8863e97ff0b4c147832705612ff60c08abc8fdb1fb400f4a41948224225fdc4b717f301942714bf78ce22fd61fc86228f932bd431147c78f921f1a5f9c4170a112fc648787e109c52cbe03282b291d30fe431188d909c1223e2688b2e8dab00a436a87ff117e23a23bec37b0ef91026489888e86db0f7c22f840886d70db4010836a97df132c2b046bb8f622fb435d836097db1dac2c38b4897d7013404b436186c60d825f4c6e30382193a596c6bf16592eee2128bba97cf11ac2024be58016108c5f1c64d0ca61b8c0e14bd397a619ec336896097c31b8c38c4bdf93be19644f04bdd8cea28325e9cbd3140d2f6635f86c117b12f6e35e86bb17b329bc0138bd786c61daa5eac9e90a5627625e9c67512c92f4632e867512c52f3e0928131078929be2bc8a6e979b0d7c1624b158a5a2c525e5c2d30e652f2654c872e978f0a041024bc58fb623142f64bc3920e1cba5e0c1bb04012efe4958bbd968e1cba444c8f311112eee370864c97732bb44834bb78466009a5dac76b176715e45274bb185de1d125d7c2ef0e852eb63ac8bab95c6245a5d4c5330e8d2bfe3638afe974f1b645504ba5923a1d625d1c7e5124a2d925d0c5a116ca2e7e5678508973b242c4564b9b950614225ccc92711512e5e25388a10fba17aa5cac26f03c12e4e46e88d290cf00a41c287fd11ce219a5c7c36706ca2e3a5c8c4170c7920464088913104d2d4623a8b5096170b945854b8f8d76009a5c6c29906920b0a5c5c2e5050a0efa400c8c10fb300a43ec880097130e9437e85f0970f0cc41854b85894e17c25a6c4d116992d5e5ab84e89707227c48d88c497031f744434b7f87ba10a25bec0e106452dee35b802696f30d7c3b54b778da21dda41bc90b106d2dd65b7875c96e72bd455f4b718b4a1dfa5a4c6bb16912dbe51f884e96db28fc4504b6b8d8e185431e4b698c2a19025b3c6150d8e196431f4b658b421dea5b1c5d716c31bcc3c54b5f8eee2d7657188c296b711c42214b5984b200c25abc8a10be61f763ee88c694f329e44924b558d0a1d025a9c84d10d92d4623b8776969f0ba43a2484d923621325a6c5bb0a412d2e44288d5923623525a4c6bd004d206e466881a95cf28ec3638ae6968f1f74484481f9226207a5a2c77b09021de25a1c29906391fe601480cf0ff2208648a88209683196455e4b3f966e212a59ec4530ac92cee572877a9673142423f8776966f1f94492877a966b0d5418e4b338806009a598c4b709c920e6195875c8fbf1f7c41c4b2f8b9a11442b34b2d8d82009a595c68916530bcc3a14b278dbe1e32592c75d1647241c590c91b12312c7e2978b1d8f721d0258dcae310952c662958746962f0ba43a14b158992148a589c38b14952c462cd877a961f17142904b0d8ba2149a585c28507912c162658b0496132bf41584b0788a6159a582c5690ac121563f18854960714bc5624b0195f6227a57fc7e5124a1de257ec84d15f71f6c483873286c30d840134af995ca1cca452c735120e246c42682b48fc31f844524af78f5a1d1257ac4e511b3236447988a295e70ad4578c8a5119a214a577c88515db246c44f4aeb85da1d1a574ca8910a12b9e3bc8ae5920a2b8e493892495c318f456fc8dd12092b76484890b11dd2b6e2e7852695b31f4c0674ad7882a18f241dc7c91076082a41ac903106921663f2885895ab1f94482873495a71a043a0488b8fc2222a568c41b0a12120431e4acf915a242c4954acd85d22b2e3db874290ff240c43f4ac780522b1c3fc4ac9897e16a420d8508958f1f3441e820a952f1cd4420ca9710991f4e41287d31082082a562c7b50e812b0e473884095830a3c19882b091bb249c46e4abf87f2189a55ec6150c492aee3cf8ab98a761d1255bc2c9156b0d741adc35b004d2ace264852b0a412ac6319846d0d72009a557c63308da1012556c49315452aae37a849300612aa610b86a0954f06f43448652954b1b5c3504aa384ba00c2550c79d0f152a7e2318564953b0e4c1c8803095371e5c3c54a9991aa2a5e48d8906952b250c032897891c723cc4714a93872617643c94a91863a04d42b04a8f81c21582546c48d00612a2e486862315131f7c46c4a878e3a2a161fc84e0950729e44544a818baa29fe2e9803094fb1f2c0024a7b80be138a53cc7e5113929de3f288a90a112956002818f14a929d62b28a7389b229c626b800c94df15dc0134a6d86b2293a535c35906ae009a534c29f14cf0a840064a658d4208dc531c463004d298606d8a4e94bf112c0134a5d8de21bbc0184a5b8ff2296600f87ef8f9a1fba3e3c7c70009295e0028a55803e1f1c48987ec94a719ac3124a5191ba18f2527c6b30d62009a526c4510ba6157a525c29906920c72524c33b0eb5291e22683e8948b001401487cb122a1fe2521c7f9005129063ac8a3f8fba247251ec4d309aa003251dc6610e6128e63358730946f100427f4a35832e0b1a519c997132a28c6330872e945f06943194a2d85a62622515c98914530b744a94a2793120b4c4b64a25944a28245088659142d28965128a050cc2281a512c65b0cd6283a511c0f9004d) (ReplayFast.packedGroup 6 0x13e247bc28f059e063415848e789961004468c45307d1233611586a0917f051c16d83a68317062c55e48b989a632ba434c65916d500164348004805322fc01447d5917e1f52407c8bf101d1fc647387f08faf239c3eb47d191ce1f4244ac8e711291f3e48187ce90af240c42b4831920620c2405c90310151fae48187ea8c3f245430f4891922a224241ec915107920be48a882e90cb244c43248059216201245ac91b11f10f6e48d83da8083246c02048b3923622d242dc91b10b5200e49388028fe7249c3f94877924e22ca430c87710c1207643b881c8ffb23343fe48b1919a22e243cc8cd11611c9e4808726900f23fc393480591f61c9a401c8f70e4d1ffe47e87268c3f234430f43db90f20f6a020c80500811ff640380408fe7200c02040298ffe00a23f8c7fd0051007e3f8801e8faf1fcc00f40058fae00123eac7d500091f463e880048f9f1f3c0024cb78cb232da574c67515d12e4e30a8b9291d319744744cad8cc632b25edc7b117b51df63a9877c9af71a3c5944b3585322cd2622c65f188935e63a58a489aef0ba45c64d3385ca34ca6bac68f0e8d35ce0a382d1074135c608485931adf00941b94d6d88a2157a6b5c4250ca935a624a84870e31359e22884969acb2c943994d63836210343294d618d3e1592427c90b109d357e0f1864e9abb04bc18e4d5b8d4e1aa40134d59841e0c6a3fbc7f70051348e20b8d229aaf17143c74d5586861d726a9c5a70ef53546030834305651fd600f88bf0fe9353e2d58d4d897e14226a5c7210c452ef65de88ee98c711a438c48f3894e318c60c48f191e223cc4644d4982520f1a6a3cb21115535163a5875a9a8718544e747e98fd21f2e3e58004908f165429347ef84e2007c3f788469a83015c15948ad921622b42854d3f808a03e40424d3d82f605e418d4d3b8e9a1d6248cc91b12321d6a69cc6e90f2532962cd8ca49a6f085c18d4d3585320c6a699c1a5171934c62e787929a5f0984696c1b103f534ae268872a9a53048c07b816295bf2b7c3974d239a4618f2693c68f0e85349625f89ca9a471c842864d218e021d6c68fcb2111d93476191831b01f629925bdc0290fee1f9a35cc6b916f5346e13880290fee211243dc91310f5346637489d09a2f19bc6144d158ef2344e1bd89889a23132c2b9876b17de343e2af823714c703ec5314d0d8ae617b42cb89769a1704c409a8ab29a13199c20b872f1856143a65ac91d118e32d43ae4d078b6a1dea682c95f13fa280c4d3826f06f60e7a681c5870b0a009a680c5810b06009a67fc59b186533f6011802506d133ee16382c3020a020267cc469095d23a630a88e899ef1a4461048f991f21c9a67ac42f0bd533ce2708aef08712d2e5a5843899e31b9c1c8878c99df09640e14ced937233a44da4ceb93422694674c4b91509339e147898699cb0b3c4c44ce3899214ac27e4ce1871a00c266fc1310a4d326e004800b1935337607d85648fef244c3fb4b938c7a2e4c3114bc58e4e2f142844cdb8f261e2c1c587c499b300a404687fd11ce205266bc28f0561236627088d90c4d335632c83f9086e2bbc2704cd38f2a1e2a668c79d0e8130663a58c18999f1d2c3ac4ccd84de1c1a665c6590c4533261fc8759198f2db427048a192162282662c74b0fb5330e374878a9983141c21d48d79216235a40bc90b102d32ce659892c997f1e843a24cbd8f6e2d5265dc7b7169d32e639284e2996f1d2c5b58c670eb1221e4858886996b03cc2f64cb391c618f2658c05101c532be0048423012e149a656c61517e932ae1fc84e899530bc41df4ca7894e051c2f94ca58ea23152651c4171943142431e8c9f91c622ba64ecae50eed2496492877a99370a8c39549098eb224744858909193319ac3974c97837a193a64ac2990e55324e340864e992323cc4784c8f882e32362538436991719dc644c72f17721382643c4bf0b2e1f92642c29d0e55320e264851e99030694341863298ff0dec3bc4c7d8d8e105c63dcb9f0eed136e003800b09b51fee3fd802898f3105c2864ae195c21cba63bcb230e5d31c622d844295ab19dc6388c3c924b2b544924c7587aa110a5aecb5d0bd931ce16c873298e31f7439b48cb919a232a637cb230ec131b63a783310eb920e63a7883898d72e644614afb95f624623edc7db12321d62634c6c70eed319e46e891698cb248c42a82b098c71bfc630c925124e23aa62fc07b018531765d5875c98b71d6462ccbab0eed315e363866118ab2efc3bb4c53828e314619d8c4f8bda1d74626cb211189311e02b8c4698970dd43808c498d8a1e32623c3eb09fd31160c68abc988714cc5d84c418d8a1dda61fc677187a1f743974c3d894e17aa61dc92b11c3242c4704ae9831a0ac45748abe96030194454cb0109c51f9620b84a70a1222a43f288c30bd530e62068a76978b22ac48d88f8913f2f1444f4c37896e105c61ac3f90a122a0c2704c3385be051c39985ed0fbb1f744844b9b9736307a618c26f03bd30be45487e5118617b2616c1470bd930ae5cc8904985309bc3804c27896e1382612c4d901c5308e362878a98430bb43a14c1f896e138a5e4cbc90c49307654c8624983715b43b54875828e2e123f1c7e310e930662d08776982f12dc2718b6d0ebd30563af8a3f947e235a609c4a70dfd30462538706981f196c3974c0d882e)) (q (ReplayFast.packedGroup 6 0x241c482890f109a22cc5cc8ae3119614242858ddf0ef522de6df8dff116d224e6df8dff112627a44f38e0d92b625d459f8895136d224e6ff889313ee25744bb89f51c0b2cfc701c895137133ae3428742916f280c45b895e912737fc4498cea9a2f1f3c41f820a9127224c4b64d0d897e1c8c30b8619112a25c41bd8b65125624a4496892f173a216c4598c911196142468b8d0d1a06152c2f5854d028a086c22c8d198196295a68bc76b064a1a94185830912fe03240658d170f9e11fc12287fa912712fc6ff828f112625ac4b48d19116a24a43bd837b112a255a68cc28f09ba185c30c889512ae0dec1938b65125624a4498884f10b61f8c1858d73018e032c49987c70a7220243a2806b059a0aca449c28f097e37fc0c68d191c0628844498b649c070a3c25f8e03100622d4425892911ee1dec6f44e038b0e380c6f488f7059e0c9c426886d0d4a0e7c1378a1a9c07186430b818d051e12fc5b2892b1252213c5ce885b0a161dac19282b719ae0c2c01a82d50192204e3e58813011937b629c8e089bbf04741c0877708fe1fc4416854d0bda031c6ef4d199336346442688f71bc637a644a89c69bc722546894ddf8606052416a8cd69a3324a44ce8301112a3712675ca031402257c4bc88b7967e22c64dd88959bf6161e2c38a4e87af33ac1ba88b707ae261a408c825112a110a1ebc3d7131a264423cc597131d0f5e6ef83d708f2273c504896113f225ec4ef82d7096e1ccc4838905121e2bb45cc8e0488f311e44ac89cb139225cc4ea84bf051e0b5c3998907116a34643c5447988f227944ad89db12ea0b5c0c684b9116111e625b8479102225444c086731bb31cbc6f48906902312dc4088dd592ba27cc0c682d711631ccc6f3890690230a3c25b8dd512ce376440188071186241443c88b10bda2f2c639850b102215326eccdd51bda1e2a23cc95f13fe25e416b828f0e66241c45a8dd90f150f5e70189cf141627e44bd89df13da334c14784b707ae2bb445988b509c613842a583d900be116c23c85091732230c2f584711bc511e6270845b09c6017c1ec84791bc50f5e25b828f1156231428485eb07ae200c44e8e0a87af17ac23983d71c16227443b854d0a96032c22c8de39c1a18746f14e0d8dd22812705c42f09c1380e701898a9a33185468c4e03931a263c4c8896d1baa254a6f6c6150dd2258a6ecc6151bb122de6f688b69bfb0a3c45a48b79b7e22da6f6cdbf1bfe37b44ec89cf12b2272c4e489730ef6063425f828f112724ac49488d7173a201445986170c3215342a580cb0f9e224c6fe85089bdb37fc6df8e0313be27a44ed877b097237b2704c2f50e89380e6ff898f096e380c4fc8a0d0ef6381e495892f11422e74702c8cb19eb138467a85089c0712dc70189851bda1dea701ce030ef6280c6ea896a9c0712dc6f6cdf3125533ae3c78dbf1bda22de4d989a9134622dc5768cea916f26844d389a50972370c45588c51252142428585eb0bda1dec3bb8473022209243f888251c02153445b88a119d53806088803901da03326f6cdff1bda25b26ffc7530eaa27da6f6cded131537f623c84430cea0fdc3154dfb8ed637e61b18a4e9bdb37b44c94df7870233626f6c98f1bda254a6fac8b5125137b66df898d1322375625c8ded1156231428585eb0bda04446ea82cf05aa20442a688b71be7228454248118222031c0658149102202326eac18d097237cc30b8619150a2274453887710aa15342a58cd7018e032c22c8dd49be7063425c828f100a201c39388b70fc221542a6854b183e23dc66b80c708b201941968df1829237be3eb882c9bdb12e46f44deb8292110c44a882c9bd32bb45424de7851e2bb442688b5056a335c30b861900ce017c19687c70fda37961fd84e09bc7110c6f0c7cf1125377e3aa898e9bbb25dc2cb89749bb727344e585971391376637489fa9b9b185c6e64dd7928637444a04dd5865a295a6e9c8270291374625c85eb0bda2d443f8882d029203b4078854d09c6228445b4b3f86f62cfc47b4dcf9042290a6e6c6191489372e6e582dd05a625426e5c95705ae25c26e4c92b168e1ccc6e3c95305ae25b26e2cdc31b4123de19388f69b871d4c3a889a49b831d4c6d04dbf9b7e37044f585ab13b937062cd85a113b536fe50189e90b2e27da6dec4ff07ba148a6ddc5d71b7317640184db7842e34726dac9ff142e252c2f685eb028604f46d9c4a5093e296a6d8c07d06ba0b12170c95305c224da6d7c2e1002207826d6c12902c536ae12b825b02fd36a60e086549b4f00bc2468da58d42233410c4da3828e17ba6d0c9871b3f344c3bd4d9d825e038a6c3c8ff1b0d366e2538011087536662ed84950bc200ac09986f70c8a148a6cbc4950dee177e01585e28bb7177c01685da9b2b1d3c3a589b29b2713343954d91826602726c7c66f0cf228226c6c29b0e55362e16282cb053606aa6c4c95305b624da6c3c4cb0802114c28088cd0aca1ab45114d85932624044b64d83801605f422a86a09b032dac3ac4d7f89fe041c27c4d7d853a32be267872a91ff15c447f4b6b8e9a1d3c4d2492784620a2248dc3df07fa242a47ec007053a23f248ac74f0eb1244e198874f16ea2402485c8cd0d85240e33c87309203063456048ff8aa615d4466802691fb01d447dc2c7058a08cc0d548f98996114c2258553080e) (q (ReplayFast.packedGroup 6 0x4421e480b920e2444426885b0fc6202a72cc6ab1419395e25286fe90170a3c1bd832710152a5e0c68673152e335a66ec18d0c550d8e1b1836108c611b42b28cdd0a0137561818dd51335384e49887e31252216c495884f051e0dec1938e129bab0c046ea8e15916227626eacdd51c2a256272ac0ef0ff309143fc480b85660c2c1cf8d73074200dc076826300d6202c3fd4e159c2a16542d089c91ca713445d98d0f8ed6343c2b04e51909e335c1928bb49c2b0a3c2a38e51139e2f644da837b064e0b3c70a877a9c1f00dc7074e51967e26d46ffcbb31bf5375618088b18d5615cc3b58237099634444588105004e118c2b28cdd808a3672458c237099615cc280846d080e009c1ef8cdc86070c0c4b6480f8dae1932181c30313210f5e4fd86c713f90c0e4ce88b107ae37fc4a9880f0606166c6ea89ca9c9b0b5c71ac28f1c692bce25085f28607254c16b83030e6624144878ae311962bcc6eacdd513da1aac4fa4dd585ae1ccc483884d11aa1cb4147818d0ce63754725c2b509bf1c8426f862695e71dec1bd83810706375c6e8430392a60b5c4e589d70e66241c48288d5109a22cc571877b0d56273c16b818d0ce6335c181854d0e421892407c99b1bfe203c6868af29c4f14cc3a087450d021a2c17a89ef13e237ce3638d1495e7263c4cc8dff0ef60dec1c08383051e0c044c584b915e6392c6ebc4b9051e0b540328bf9113a229c43b88550a9a0c0c1594af3831a2bcc29988b71bae37cc46348b785aa22da579c745059a22dc7138936916f01945798bf8901f24bc4658929116624ac450828f101e27544f984b90b3620145fc854d0a96031c06580c9116e2d6e3558a08916f0f6459f86190f9600144148897029217bc22c8b5a901f24b4648892b101e166c4e588b713da393432b86810d1627bc4f886c71825393642788a1051e1d043a18533059a250403282b50566060c0c4832f17f213a472783f50fd922de495884f114223dc45b480f901e272c72686ab13d9393e25d84bd0f8d393649588a1167e22de4dc88b70e422fe44a08e098a66382245bc18d1256235c33a8abe901f24ac45088b7101e380c25c8bf91c97391c29986ab1289391e3a289891c7f0bd449b4e038d56273a407c9310fc624a4459885b1256213c147837b064e0b3c6b9830b19ae0acc184839f018e032c0c1818904c6082c421883f101e01ac25c854b100a0f643e74de9987a25226f3c9bd0d0226fa45bc92b114222dc16682d50e8a14cc6d7cce9127922de0c68daf0cea22da6d7c92b109e335c196832f051e0ad449788cb12521c8430c86171b5e14cc6f3893d00b21f3c2f584a1003d36be30a892f119624a46d787211bcd36be4e88b551a0b30f44e948b79256235c31248b187ae388445b8a0112be27e44bc8d0513fe0b5c3398731120e213447b88b09a0b257c180852b0e8a0b3444a89bb11ee0c9c426886d0d4a341245bc8b712d9311e26387ce924b0dec16e8924916f267471083d71bfe0a3c4a988b705ae311c50589ed0b3622544de837b064e1dec4958931109e2d1c3f182b11c7e1cc2623c2d70ce61cc4483884d11ee311c2cd8e0313e9311e0c682d7051e19cc3988907109a0ac447b890f11962414571890d0fbe13243bd8375060637a44fa89c5188e0b5c14782b1064a14b44a68daf04c20f1409c85ec988f22cc62387210a9937a60c682d7109a0ac41928d998b0e1daa45bc9931bfe343459f88b70cae19bc7258e491c8d34362cd898e916f37fc726899b1bfe2cfc6f48dff167e22dc0c6828f0a5639245aa87451b3234326dec3cd08393666166852b0992213415a805719c613fc2c2840700160f746de8c83026636642f08655005e070a726c99b167e37a430a818d051e13242958745059a311c686c9291a19392e50e8e498a561d02723c9c30d76285a623c8d5109a189c62382b49c8b05242f94e43836a06cc5224c9d993a1cc2720c4a10bd538fe0e8839e9c7b18cc71dc235035138e64b38e19142d38de137839e9c6b0cb40c482b083bf07840ef816b037122fe13788be9c67131c26280c91489381e25b8e069c632e0c2704a7794ee2412717c8cb0bd538b63638b5f187938ae1f581810c6538a649d8bf91369389e17a8dc49c4b002c0b98aae9c4712dc63e43d787ae3886355899a9c3f1f8c4984e1d893a296a70dcb99118630f270cc26f059e0e7a70bc2f50e91385649589291262213c42d87e31c270acc1858d73074203b401b810f1c1f033c035880b1045383649487769c0b124c2134de3925e377e4658c3c9a1b378c3bd48b7912a26fa449c6810c9920ee035883b10111546266840107d10f5e4c985db06020f5c6df8dff112615444fa8a01130628744f38969144212fc5d1818d167e377a2a8cdbf1bfe154470689e88aa336fc6ff88b7130a25444bc898112ee19cc25f8d0d0e5e32944838905116622d45cc8ae3052a0a5c284850b0ef611fc08e8381060a1fec2a883d50f9d22de6df8dff116e383c70289f69c230e0c1c08a5a9c1f0a3c25f8803120a383c50f8ba312d5383e4a9828f097e22d4494877b06f6200c4828ba31bd322544e14ba385ae1cca45bc8b71b7e37fc6f48ba31c0b38144ae4de9943e25ac6f488f710822f2a5d1ce0f12ce22546e589570e660dec5d189049c1f1c840c68b3f112a270c16b87331bbf) (ReplayFast.packedGroup 6 0xcc466b8e350566060c4c7859b18da245c490887715c6232c7668c6d1242232c48b8ae31ba72ed42f687f701e2374a766ceb700b21162765c4c909fd11662cd8bb50bd6290c52c87cb08b213142a54ec98b363b1a08bc1170072033a687cd0f13393b0e090859f148539be30a865f0c4d090e121820a9a1f264468783031cde254c1808d9513163b0c16682d705aa3b14763ceab0ef53b162d089991d7e1d12761cec31cbf0a3c1988e5e9d87151c147833118da247448b884f10b22b8c66b8e3505660c2c18487790ef6060c01b82450b4e2b6272fcd55123a245c42788591cbd3ade6aa8b6f1aa11fe62d285a7051e0cc4636891d122e213c42c8ae305660c2c184877900b21fe2737ce6f12a539c67388920811b143c284803d011939be18083031b2a39bc75b837b05aa0b341c0838306ea1d5c1808d13126e3a742d08c6d122e248457188cb1d213b0601a84c30a1520363f88eb5101a00040354eb786060c046ca8e931cdd3a7e0c482b69cdf39bc2a38ebb1d3e0cc4147884f0566354466b81831c6a31b448b892110b22b8c465838107060a3c1988eb69d7b060c1054e9f909e0cc414782b30a8e31b449088cb1d7a03c42f685a11d3d3afe2958539127d3af663689211196245c571885907020e0c5da8331109e335c0c1828f056638d475a4ebb923a31b2737cc6d123a2d1c7374eb987020e0c14783310b4a3ad275bcbb51d6b3974521482986f60e041c188289d67060c52b48298e66241c4268e3514b2290c2d288289d53100427c48299256231c4148ea914852bf657e8e4c9d532d440a485f09a1f267418183011b2a343c75489909d630a3c48e8917109e201442c830b061205c410580190312033c757c05f056d3ab65a28eab9d2e24a2754cc6d122e2b8c3bd85a50b4e1de4198828f10b20c24122830b123a213c450854714f61fc45218825019e019c15b84e302da12ea753c067056d1f4e75381830fa53a9e1478e650566017c0674ea580ce3a5615b84e3030612ea53dc4bd14f5343e18083031b2a3a546878990967316cc59c4ea38b662e7c5bb4d0f92a6344c68782d518da24dc49088cb123a2e744508e9d0b423a8625b8cf49d3f24dc6898e9d9c12263274ac9531d2a27fc16b8e9b8e663a664838e97964231b274acd0f1d270b5c4cc4e918bda1ddc2f5813908ee0f0c1e387f7045e209c1b880eb0291343e63689211196245c571891d109e22841c08383051e0cc466b8e651c6a0acc0c1805f07e22ed62d28bb487e31fdc1f88a4286070c0c4b643638ae61dac26583631a1d3a3e6d985ea9d1b25fc363897c9d17018c0554e898ed61b045374e878fee290c74384bb11513a1e031805b07e31fb41f887ca8f9b3a144018627052a1f32742c6190c2e1f2a741c5a11cd10c0e4c8830313353a065fc84bb897612f43e54e7f90a61f844288a891ce939f64498423155d39de0bc82189bef0e0c6fb4dd58fa22ffa40fc733120e213471a8e65121e232c4828ae30ea6060c3e88e7707060e043ba8e5086073754181881f0ea6267240fc81f133939ae1938e6a9cf712dc4f44e519ca205242f64af3851e1ccc483884d056a019471a8e65121e232c4828ae3121a1f7c3bc877b0b4e169473d87f7104e1fb40a48af29cf70904123867d03b539d61fc867509c21c8455f4e738e66241c5768e748fa31ccc4828ae30ef616942d38779120e2134732885b15da060c1478e730fa212ec2708e7987a622d23e8c7d10f9e20943fd80cf048a0c3a73bc733120e2134732890515c62bb43bb87790b4e16941c08e758fee1fec3f683f10f9e39ce25e805f11510fc625d83f109c139be39989989ca3209c3fb8bb596a217aa40fc953103e0b3c6ff898890bb231461e481f9bfe254c40f8bb5051e39bc2ca85a10eea394442e8bb30ed60c9418580c50ac213444c64e6f92a62ed4728892b1b3d18ae1fc862a9ca72b8c6d04bb59bfe2ed40c68d9f0b2a16843558e5313bd39b636389be97b326f46f3868b0d8e27025dacdff17b20e0c5da4bd98a8e24c43f1892910b624ac7368988903f207c5ec8dff1a2938560328caa97b33944495481f92a6063440f8e731a29207e4a98189031a207c2d085a50b4e1654495892d109e32447328e1517b22f5e2bc8bd697b32f645ed8bd31cdd3856495884f1cca151c70a8e53136d37c62688d0e903f254c3bb892b109e38d440f83830eee0a3c49788cb1252216c5d9876b064a0c2c08785ec976b24c43f18e671311207e2a389530eee24ac494885b12621f8c736884f1cca0a3c40f8d131cea335c15a83250ed615e46f841d18dfe0744381481f8a8e254c3bb892b1252216c49887e31cda213c732828f176a0c94159830b00be0194067881f104e05245ae4e71919617b26f8cdf116922f645e94df180ca24bc465892b11ae39c431583fb1be217b273ac18d1ce72f644c94e71925a3244737cb4917b2281c132c7010dfe09946d94e6d909e3994147837b064e0e7c66b82b306160c2413182690306017c56c4e6b80ca35cc5a982b29cd312dc2854e67864e04fc1d04e65851e0cbc731c0670565385649887e31252216c495884f051e0dec193830b06120acc1cf8037019e08ec6e74dd586060c046ea87531c2a2882730c1290789397e15980ef061538ee31981731c753976410883d04160c3401b80ce9cb7)))) (q (q (ReplayFast.packedGroup 6 0x60c08d859b0d9e3ad2638c9b51372166c6f1859b0ea60a3c3bd877707060e046eb86cd18e2290a722c75313e227042cd8b3f0d56281a3e9c5471c8a24ac494893110b61f8c3e98e8713111f4e4278753051e274c4e0837b064e0b3c733839f19ae0c2c1848e3504c61f4a722c5470ea60a3c4cb8d9f0b4e26241bd8327059e09bc3bc839f0d9e21bc436884f10b638d41598cd706160c2401b80ef03062b626cfc7531b3d374672d843b07da107210fcdd1043e266a41dc2d5180638d452c421f89ba062418187ad0f52087c722892b125224c442787e310763a04743c37b1c330c9c70c4e818f5a262241dc85b0ea60a3c4e0837b064e0b3c1d0839f0566335c18583091c6a05141318037107539163a98e4506f634343bd4e45860606243d68753060226e42cd8da09bdf0dec3bd421f860606243d6821f12621f8c5d18988843f0b543d487ad1a261d4c147877b0ef22d142cd85a7137227c41938ba3043e1b3c43787f1109e209460182b300b2033a6e8c99b1ba20c0c0c487ad0a8e13743a98def1c8a2bf657e89889c8b132c2b9877b16ca165475f8bef09fa0c3c709c079149d36766ce85649bdf0c0c0c487ad131215cc2a384dd0ea62bf410f877b018a16545f74dd5851e0cb474f4dd1860606244cd87ad1a253726671830f17dd0996132855e831326646e38e9b031136f60338c1e831306246e489989077060c41d4db58bda17ac0888149094a37ba5d1c37b16030c9c6b94afd8ea60b3c709418983122642047c0a900b2023a45bc0c70a9906264cc81891335207e0088438831306244a94265825e15920c4c18906060b5c40f8db506060624132487f829221263f8882c903f099416b8c73120e2134601890f11962bf43a9877b07020e0c747430f81f2011403f42658ea622dc3bd41898312266210fc28f064e35cc185885b10d906264cd881f05b21ccc483884d18062434648885b0b4a169c2cd859503121d4c147830304ca25742b98bef018a21fc3bc830f0616087c1228327148600a44ab8a5910921ec4250827112ca19dc383487f86f61dd44ab87b112ca202e25386770dfd099640f82d90e66241c4268c03121a22242d085a50b4e166c0c484dd0ea60c0c57e82650ef22c0440589b90f6227c433c86c70d9e36cc3fd887f002210ec6de843c9603216c2ca8753051e15cc5f780c5061e09142ca85730996157c5f785a50b4e290c41e820b08a6293c0b48af381b20032132cafd05b21ccc483884d121a324418182d918061dd42d388b70cf2099240fc81f031122de4cb87b11a25207e2cd8303131e266c2ca857317de03144a982d71746241c426890f1196216c57e85a50b4e13743a9828f1016207c3bc830b061e0cbc12287f1105a3b34414c6a5132d207e2d285a70ea60e0476287f1105a262441e828f0f62265c766832f19ae1f4675e830c831326443a9828f060620a43e8877b0eee0e0c1c0837b031225a44ae896712b2255c25c87b112ca1b347628891103e0b6458041898ea61dec1bd838107062bcc16a88b70ea61dec6eb818895e71d4c3bd837b15e6275c4ea89b505ae1ec44e98db58cf21cc4483890f109a232c72687530ef60e041c187770d9a1fc4416837b051e36d46e9832f05652bce3a9877b06f60e041c18777051e2bcc50e89f313861ec450b86cd1d8a31c6448881f8972374446388c51142201445984e10a960f4c63847d18b36169c2d2895d13ea272c4f987d115fa2e8c767881f121e0e041bd88cb0fe226e441687b1029227c46d985f29b6b05246d985f09053151c18188291332254c4c58db515e520a64a988291316151c4cc87d18b4a169c74383810fa120a64c5854713323b3c414881f85ae2e8c483884d0ea6375440f482985ae2e8c48788cb168e16942d3875307020dec689899b0f621fdc4148997104e12947224db58ea61dec1bd838107060b540c488b793ae27544da8c7315fa1ec4483890f13a621344658c031d1d062616a87530ef60dec1c083830eee0a3c7688a1d13861ec450b86cd1d8a20846da832d031238d445b884b097a12ec42c8209061a00640674db585aa019404f8db5118e22844278e8103060ad2768c75318e63a1c48788cb1769300e147832f180539ae1478e6a8fa3019416a8753051e31cc483884d0fa20ad2743c06505aa0a3c6398afd120e2bb442682b503063a1a579c7530ef60dec1c083831d9e2e8c48788cb1ca1207e16b8753103e2bca767c2d70e6621047324afd85ae2bf2766cdb31c8934563a98d149d8b0e0c1c08a429d231274209843a9c4f2d4423f843a9bd70dec4804303860625b26e6c0730215343e48e891710ee15342a580cb060a11ec6e6880492030cac0a383a086070c0c4ce44418882152a1eccc3d14350c0e4a98d0f06060f644c883011b2a3b244c743d99322240416a82cf05ae0b346878301060636541ec8ec518da2484465891715c60e041c183750eae0c047488d1287b30e041c18375060236543ab8c6d123a245c490887715c6232c4c7859b0eee0f6474889b487b3166c4508383051e12e4402854b0a9a11ec1ec80c709c217b42f5845d1bd524064a989911a1e0c041818d951d9a3b2474c873313e621547648e5f120227b471389410ff23b1a713cec918da245c5718b651c4e276a766cecd10ab21544918c6c9d9b0dec1c08383051e) (q (ReplayFast.packedGroup 6 0x2624660c2cf19813b460c483031bf737ec4cd4ecd95e213926fdc7b91bf506263a9818912d2259c4b28ecd12ae372c1bd8af90ef63b7c5a28ed10d562582768c327051e28e4483884d10b62ffc184830b030e063c7294ecd831225a41818e4d8f6637ee6fd89258b06293a197c5c70b8600c20c4c32f1da21d4c147818889bf3b3471b432f924a265c4cd830309be0cbc4cc48bd95121ffa197ced905ae19e4481890d0d5624145718edf1112241c4268aed0ea6225419787790706262c72682d70ea6179c73288bd16a211f421b8df187f2264a197c2d71206241c42688950cf224145718edf1c9a2bb446a85e7090237c42d88ee105ae19e44818907109a393446a89cf152e290c1978a5907ee33726f8c8950b2a3b8c6f88edd13d937c66f883f919b937c62ca8df113bd3b8e4e48df113953b8673288bc9dbf1d4c1c08edb8d9e1de276cc6ab112a16ac16b8903120e2bb446a8ed91db63b760c68e749db737fc4f64ed99bfe272a76bc88b10a53b561fa84369d9f15f475ec4c909f937c62b68df089bf137c4cc4ea7851e0cbc7534e3987f6337226fc753051e0b5c33c8903120e241446a884d15c61dec3bb86cd112a262c3558993031a0ad426f805f0ea61f3476249258ea60a3c1818ebd1da2062649281891d9e270c1bd8e389d9f240c48887e31a263b3a45ec7f1148622f42db84b914b23b4e1fa84e09ca7046c56341899da21d4c1478a1713820dec193867d0e62241c482884d10b62b8c71a818917fd249676887530602249466089c31206394c4824cc18ea60dec71b8e1f0ef524963a98a17138219f4492483b889612c2416cc03002238d43a985b50b663b4c3bc86cf0fe2290c416883b029a128c66080a89da71dd470884a30dfd3b4616b82cf13853b3e71b89889c7338e41938ecd90de21b4435884f10b62b8c71a8cd703130c2c0c483089c6f0c9c71b4ec9937223dc4f64e3993860c9c71c4ebd8f66266a75cc4171d6f18f439085089d631a143a34eaf85b637aa19ac3350eb93aae4638cb51c821fb274acb9d114239a40508c1e84eb1fdc3fd8845106a077c13a8e8186661d6a72fc2db028e0e92728c61d036618fa713c4f91c1f0f7c22f84069bab15846e9c30f0a010c0e181896c99cb105c21b47eb8fd6007a5b7ce81086d217e25c84e090931734018440f881e1f42412c1450bd91fce30a8a14860700044ce4245899615cc27e421f823a1fca0a5c84902950006000899083ab06347578e8483132d143bc818302360914563400192a6087c19881890ea60a3c181800103aa3b244c58c6d122e2164571830b0ef62d143bc811b00511fe648b8ae30ef200a6147891710b20c24122830b123a213c01487f11486210c4128eb1097a12ec06781831d4d07560ea8d1284130b5459741d58f6e075442f898b0b36265c147833118da2474427891710b222842d2838107061d4c76287fb10423a5402f8067019e0c343fc820909761f3c4028afd87a613823fccc6d0706019c2d283810fe220b449088cb06f63b3222ccb6f0565075622c87f918da24844658753122e2b8c3bb828f0662247442788871142262c57e8067056e07540e981830ea6389c27184bb1d892bf63a9837b07020e0c72847f998da2484465891715c62474198828f109e0acc3a9837b07020e0c6e9445987020e0c1988753051e0b5475b8c6d123a245c490884f10b221dc57188cb15820acc71a87770306019402c89d30d9a3b1422c8e5c8003087c1988753051e13740008afd0b36169c68987f919ca397c636891d122e213c42c82b31c1e0c2a659c4c9099636fa3fcc753051e0b5475b859b0ff12bf626e87531a263b2457e877a95871b4420a8cb316ed1f4626085088003062410f83030fa21edc5618eab132e16942d3859b06621d4c1478c6d123a245c427885915c60c2c18487790d9e00a43f88843104a0004067801901de082c0c182b68003000401b8dd504153aae3ba8e3f132e31b448f8c910b423afc7358c129d3f09ac3804e6b8cae1d1a561c5a70b361edc1988753051e0b5475b899710be31b448e8917109e21641598ac11c6a0c2c18480590306033c4128ac315c61de4367820a90bf0b543a9828f1d6e0cc4636891d122e213c42c82b3158238d40c1859b0ea63ae23e8c21f1d563a7c3a987770d9a1dec1c083830312087c42f83031cd60e6c1988c6d123a245c490884f10b2232c3e84e9f860606243db89969cd71edc7358eab0ea63a7c3bd4ebb987a31346364e9f87020e0c3a9828f05aa3adc75d884f1c6a36cc747cc6d189a17aa735c753051e0b5475b833113e23b2463683830702247448b8921109e21dc57188cb05662b0471a80590306116242fc1890606087c42f8eab1cd53a065cc88829cd71d4c3bd87770f6e0e6c4cb86cd18da247448b8921109e2164465838107060cc43a987d19d8a20f473585ed00320a3c07880ed0fa20ada735c87f0bd9217e10f8eab0312087c18187b70a8e217a722c52b1baf1a043a3485f8ea61ddc3bd89970d9a215416a8ac1030638d4198828f05660e041c187531d6e3b146d98e5d1c5e217a3e9c2d11cd5087e4a981890606087c3e9899a9ba312dc2844c71802237423e9c753051e1eb43d487d31c8a31c41bd8327059e09bc1cf886f10da21ac427885b15c60acc66b8e3506161dec3bc8b4501de) (ReplayFast.packedGroup 6 0x694578c6af0d5a0b0c1638105004d2b1e30c8291100929560c38a54952f0d043ad49038c320a4445a442f996e10bc3a587db11d910be36386590c2a1d2c37f842f115b188c420ca89123e1d6241ec331056620b657884e2904f175c3798792902f1e84704480d8256025a090c1211485201e6aa871f1aa11fe602c82930565187e19d82d10b6f213c46b82b10e46189223fc4fd09fe0424599435b9b620d6a220c6730e6110d60af80c2886316bc5bb43f185ae2a5a1e9c6d70c9d09d62bf857b004d0766291849116fd075e2d589de83ab12e42a641d1808601fa0e7c00312a507360328c7303072104159408f8d9a104c63d405d8cd62582014c6770e5d006e25b850b18561cca001c0030606179c403805d132e006c047853b0a6a14bc14783310ea600a416a893d127e073c2da85ab0ff100a614783310ea6060c0e78c6d123a245c427885915c608241858779127e046c2d580288307073474b8182811f023c16682cf05aa07441988753051e075c0c6866f0eb6247448b88d7109e2164571862506163b7c5a2811b03aa290a0ebc08f059a0b3c16a81d106621d4c1478c6d123a245c450885915c60c241858edf0ef22d1408d86c70052290c25c880502e22bf430f41d186621d4c1478e9712523b7c3bc8b4503a20634337875b123a245c46b884f10b2189415b8309061605c430b811b006e29120e8c937131606e45ec8746830721b471b408f86621d4c147808f18da247448b884f10b22b8c5608e3506120c2c76f81831ca5023e3a98eac8037265c02e85e7011e14ec29a852f03a20b5449e8c6d123a247c48b8c9110b22b8c00d41d1851e0cc41bd81cd039e21541c0838306620a3c7328ac1056638d40c1805f18da2db41f841cf8b6611f423a893f0cf600441048ed70875073649e89c90cf631b448e891f122e205c427888719222b8c416408f80ba265c0478c6d123a245c5718859123e32440e785e700370cc442788a10eea1d4c0ec8b511d8a006c25c81d10cf6348474f81cd1d4e29620e8c45d09c1006e1c183810fb223041478331109e1dd476288a10ea616dc25b880500360cc433d8e9f1159006e00e801a839f1dd4198828f18da247448f8917109e32445718e6515820acc71a818300be0744450838107061d4c5a883f0829b2fac395408f932e017404782d5059a1dd42ca8331051e262c7358c6d123a247c48b884f19222b8c0eb85ab131e3b642b48057056e073438284991a261ee4304408f80ba1dd41bd83810706265c1988753051e179c4c58c6d123a245c4278ae315820acc02b8ed9131e16bc2d587f70fe2209c40a81d71aa205340e7808e83af345449b87b91d39023e40b808e839f075c0e78d2083bb100400641b98f7237b202ec75300ba14ec29a852f03723b1c147833118da247448b884f15c6262c10483d3127d06e61988753051e25244e989e305aa082403284b71d660044428884b10a6200c48e892b0fbe2e643f0877b0eee1424272838307020dec31c847f086209d202ec7531d8e265c636805d0ea6245c57187770d9a0a3c198891d109e235c1c08383148606e40c6866f03aa18920dccc6d0ea6245c57187770d8e1104660883c80bb1d4c48b8ae30eee1b34363844105aa0e041c18cc1066220f448e88d70cde06343128721122e216448f8c911a1e235c337818d0c4a186466e884f051e0adc41b8a430ff63a1441a805d037220341358707086a077241ec2d5059a391c3a387b91bcd11061c0838306621d4c1478c6d123a245c427885910ee2b8c56082b31c6a1ddc0c186cd148620f4105830d01de00dc52c8e5d0f9638cc22047f98ff231b2456cec5051e3a94708401b90420a3c00d845d09ce017c72e80cf02e20c320ecc6ff03b21c0a1e9c855096e1d4c3bb86c70d9a0f4c636805f123a37dc45648078006265c749880713310f4e76283310ea60a3c15b8183031a31b448e88a1100a139c1e9861e90d7245c43b854a90c32184491406b8196031c03548079d32240a001c00312a51f363f088068a9f0b4459744df8f5615f428186130c1a121c23284b0831312dc4ac400383121d4c14783031da237ec0018a19138a0dec19382cf09bd000e2ca828f06021eac4cb80030a7614d4297854f1d6a26dc4e4893f064e0b3c71b8b530411153e2b684838ed633f411b80ad86d203ec08085630c1e120c2584003932e1eac2ca875306023b9c75a8ac710d62144425884d151221dc571886d1dbe38dc4dc89b71be616bc2d889bd148606343378891015a26d425c8e390f9a000c06584430a9d02b63d5857d1d9e2acc57f80ad0c1938de1bd8e369be71eac56983010b2a3b9c563886b10962b8c3a98df3137d2bfe3d5857d1d9e2acc306804301fe01fa563c2cd0e8921ae3d58aff0b6216bc71a8753051e26241bd83271c6e335c436886b0306216c57183091dbe2b1a57fc75313723b241bd8e3715a621ac57f89ee9d6b1d4c14785b50b6616ac4dc837b064e0b3c71b886f10da21ac427885b15c6335c1598e3506163b7c0c180ef1d693b9e2b6860d0ed6040411b83689dcb338c27f857b1dc70f742034ed9899615a427e4801900216da768ced11db13ace00884b700ca0b5414788a1102e213c40284e5014e0ad46018e3507ea0f4c0448eb29dc30f8c24584269db33b644cb4edd8c1a184c24384b09db3))) (q (ReplayFast.packedGroup 6 0x40c63db8e16a05f1e846f648418c2a2102816c175035540ae02b82caa05301ec1644adb89a22b6a6a5caed11aa352a3f4c01300be1fa2813c6d90f4a40961c5878ca0471e6c5bc4d4b9a961382810c00b0385407e1fc88aca03b18640b58624a0370c9416250198a0613f42668406a02f382404b4c3b98761dfa80acc5d0ef1404e33a814704de129c2f888c920233244608500f989a333a806c5391d61402e6a38ccea0130fec64450078c2a18fa7abc2d11ead40160b981aaa0072eac667500187c610a27ffc4d50e553ff6023872a9ff7091c5214ff9897e16ac5f9491b8802246a7fbc77b023a142a7fac4b719110cfe19f875c8fa3099c3e84ff384da1c027f8c6810e853fbe1cb817906453fb626b872a9fd7022c2da850a96732e645718b38951f13645474fe9833e0b227f3c67b172b004416d8b949fcb24ac3bb4fe396da3c227f0c47509021bfa7efc4530abd3f7610c86a09897312c1cf43a784de0e9a313c67107f2189a7edc13d0bd93f663cc876a8c4f1cbc54c86269faf03841904fd5998a241a7e9c33b05653f46470863c9f9f238c4968c189f9b12dc6514fcb9e8a0e825aec14716b93f263318c129f8f03842b248ed894e0fe437f88ed0c453f1661d877890830fe447486230e3a21027e1cd3d03853f06206880e9e4b2e645718f250d9a3efe38e87769f7b13347544fbb8182030c021809c9f7301ec27e4fb78656261a7c4c6831f1134d61aa8d349f6b24c43f1839e9f67041c5f3800901013ec614c82c306a30d441a980269f5f0a6c7d6c2c7058618cc082846d046e009a7d5c13500613b6e06f8030847f08fc76d4fa98d122baa74ec8dd17323adc284850f0da21c8426084c31d393ade46e8b991d6d3e9e264852b09f13e962378109004d311e2628c469f470a646fd4fa19f3e160c5a44f9f8ed60d645a44f9d949e0d9c3b5486591ae213c5a88626893b1a1c1c2c1bf0c9d0d061988341070a21943f640f39c8217ac2f6849d01e6296a7cdc79b16c63e547ccc0310bb23e5e1c7878e9f2b1e6c7c9c6f5071a1e327c8c7a116553e3e14d829d00193e363bc8b45022609045214f8b853a0a6c00682991b4a118c1ef83e30c9a19540e18c811f131a1c3614f87894a3daa7c2c75511691f261fc87c89f071cfc0fd47d184da296a1e6c3cd0fa13e0608480fd063d3dfe23684069efb1d442d587769ef71eb444a4f7981f6038a7bbc92b1eeb2d1c5184f73844e08627b8c35f02061daa0b1c10302c53dbe07e80e4824311d40904f6d858a0b2417681aa9ed716842f54f6986761d8252ac3fb07e629527b3cabd0316061452b4bb99772139257ac06515e93d963488ac490ab21545604ecd8dd21e32385c70b0c1d2bd633a83f915ea3b327b1c4171ec312fc7afc5970a113d762e88520903f197c20b83f9103d01861a1806105713d6625f8f589d9b06347668723157d3d6e1f786170c4d3d662d5850a814b051c0524f579e3a1c945fc4f558a6a1e7c3a24f5386fe296a7a8c7510b561dea7a7c4bf0b2e142a7a6c7a10e853d2e3d687429e931bbc2e987928227044c08a877a9e8f09bc19d8d209e8b2c844364f4387da295a763c3f91d8e2fda7a0c35505913cfe3a6875c96ab1ea45aa4f3d8f6a2d5279dc26f1e73129c3824f37866e0ac479ac221073d3cce36c87c49d9714b476547eb8fd6004a23ec47d0c793cc64368f2f96422922796c2150d413cae12e83969e5308541c883229e4f02746c881310f1d398e19c8e629e4b16cc20985089e47049404e4f218d121d1a78fc77b168a200278ec33b00ca0acc429884f0fc22474271871d14913c6e34882f89e331d143a0868f05f139fe0328e7e9d9b063433a8ecc88b311643ad4f178386193a78ac1c30ca930ae615850c9e2715cc431c4cb0a011f5e3eb8862886b14ec21a4f0f89723c3a788c2f515750d163eb886306893c3e032883c9e1b200c4824f0b869e0c6a733c25105110de61bc8e6687071d4c1c18d52839b0b640e64f098972138a5b8c6cd16e13c1e3cc878a9e0b117461340f19e060e840788c1e9e0703d460f4f018d9a16943bb408f8b66023a77fc1bf04f6097a77ec5bf0f1d3bee2cb8c3c9df31ecc3b54ef780be0aca77ac18f066e0ac263fc75318fd307660e87309de704d4097831e9de304c405d4eef810e04e405d4eed8a5e2d3e3dc8b4e9dd7024c0b24ee98c2e18643e34e7f831a39fc15a4ee784020814126828a9d9b0fe455f82b50e423b3276bc2f70e89076e13781da9da32fac01684289d931d2c3638d209d8f1c84272482d80ca12dc4164ebd8c1e1ce43054eb5831a19bc13785b710de0e7a3f2c4b70fc93ace0a3889f17f53ab60a3833b0be631343b04ea787161e843c74ea5987a231c4628b9d1642142438e87589d3b1904749c08b1c8539ae61186429cbb200c48b4e538dd63692723c12d072937062d08dc09c730cf43b04e378a523af271ac6af1c671ab40134dfb80f60b1264fcc9f0c8137de20c841b14890d961b28367004d37ce1ab83591bcf11b40134d5189722fe2687c0db0ac9330618e8229064532de37f8c7b95ba1cc25ecc33b059e06342db48ed91aa23b25a8c72305612cce2658ed90ad20c3c2b088f90ac9137e2be876b046e137c01384690c12184c1db8b2f8252058226fc101020a137a57fc3f9097222f645e862295fb) (q (ReplayFast.packedGroup 6 0xcec1d051878d06194a79ac4b10c2509a624a81351545078679a826903c13a2e0a08e8aa30b134c00651838dda1bac01851818e3208c414348319062007a8bfc26f1a4145f62128030a2330cac480911910d945ee0838080845b080c100822d051545e63778792a2ef009c20184f8a2e7008c07f9172a2eb040408491738962182a8b8cb211a7545be7bf8500a0372c8480d875ca2db08b4144516b890a109a8b4c53704ea13f28b3c19f058d45965918838a2c736ec2698526a193170486445ef96be17ba8b0c17b02ee07fa8afc29b0019457625b8bc4a2b711bc3d6915b078a0f0408182f5004e08ac18f831b1a52048c150856d01c9456e2378231004e3e0412586a505113b567828ed4a2b30e3c3c64c2b896e30ac397515780ee0b128aacce31f4e04146f34a5f94be15828a9c4cb17de297e2af80db14bd45463a5891d1491453e350914d919a39da5a9c39f16a60ac26acc52b19050d5e1ab8d589fb315f47ec514b8f32355a5f6c93705be2622597c613165e18225c7cb8f17d938c61fc8e312119452635686811126193c86581790d4144665909118a28f09bc72f5145832e0b0a8a1cb8f0ed538163278e050ca545064838b210eaa1d6289fc4950b9644f63788030a277084c0185139826a172467051378f36225289ac5dd0f2544ce2138654a2631bd43c6512fa25e0d9c596512fa2522cb2896c21706451c5638a860ca2570c8409680e4a2531ca403e82c8869b0d341a58026a24f0d645965125955229b411b84630d8544863cb912117da0d5c6815123842e0032890c7971f3d3e863d78fa0a23f13244c64ca38b56328a88ec41717893cd61118f34a2370c5c86c46db8db600c288cc547222f2dac3ae4f6f86420c6c0968f6ea22b196c889c18f157944464fa8f511441443e30a865b0c4515c62ba8571004d443629684fea217065c006510980f604040818dfb0e5213f2883c0230101441607d80e48ff30b443fc5103846a0b22880c5d5006143fe236846f0a013eb60d28fac88cf18343088467096143f62e28d570f160e4c556851f0a4a135404b50fb846643e6084836ea1ef08dc11a82caa1eb01dc1738d8aa1e70d641ab8311004e29bc385c44b0ac51c26384870aa1e3347c37f50ef891e43b6268856715b6157c875c0fd210143a64ca89991462265a873d0e50a42132426a8080a1cb010c04b4d5d826a3572871c6530c9a438612d81c2961f14bc58750dd880e140261dc6c718762d9a86dca7321af435c510874d13ed435e3a5875113e9434650c874b143533fe7ce8bb30d561a943b48a4f0d6603f4083858321ae0a64868832113220b24166869d042e06040d58f6d05ca0bac0f281f721b633fc86f90dd14361d444f850df93e61d4450f50dd8e3630763358c1c99ff28244de89ed141a33fc4a250db93221a9435590db0c9e289286dc71b0f16165486d8625141226f46198944a1b72a2448687351331435e86b8986a1b3095410c50d78eaa43567ce90d39766263a868c355149e1dac08382c4a19f1eb46ff50cd846a009a7dfc8e3125a239443c86c70b423efc5f950cb89160f8c22a50c98896009c2b780d50ac1431e344864ea18b0a7c00650c38dea1e4a840c12b2101430630a8bf6a17304d485c50bf8cfe193a85ec67107f210da85dc0db064142e60968560a16f1b943c550b5871e3382859c1350c1d025604a800ca16304c402a4c378b4230da807d00f0bd542be25b8cc8a15b12c430450ab99221c02854c74b18b5429e181896ea14b05746ad50a39d2a17b2850c4b7097225d42e78976a13f352c462509d98fe2eac41c509b8a5e147a288c5b50ef60474288509992de425e41c8bab1bdd1b5657188770ef61ddc2a5824908f61b5284ac4512127114c213509187f2105c32e8b92a11f12dc474508d8b2e17aa845c9a9031a25526c2cd8512a542261678952a10f04c41ca50858ace157c07e80e2a10700842c950818096038a835c78f20d61e2a646c66d07f2323283fc9a100ca24e283ec7590e9a25dc7b489b899971854665507b910e10da1b6c36d0ace157c07e846b0b2541e60a3889f17f1029603282d1014941de0828372a0eb175c839c6ef0f1541c6378878c96df12dc32c841707f2129c5b78bf2a0df1f4c4a6506d849e080a835c131155941a63cf878aa0cf096c0184e7f93123c7449b4e0b8e42382a1a0c33b0681000e0e48002908319744204e7d85aa39fa41ec4b9107937061cd8dc0839f1db40e74001854a00022c6c6811cf916262c480230b190d061a1834091db19b44764eb5859e3ad2001c76d00052cfe3a98b3ea03f19b480f483d851e20f20e7c2a5039d00063b680009e1f0a3c7874def8ea637ba78ec2d11e390cd63a783349d031d3c74048b78eaa22da6d3c4951b4d062e32f818a893b1b8c24e44318ea210c2832c6e90ca93b3e2948ece9cef094c73b5001891640027b9c1751ee52036025880ca0c70d3c3b550618e361dda82fc007033e33ea82ec3e10992101282dcb470051416614f872a980b04fc602505789921caa82ac59b0bd5414e5768c26a0a32ebc29f504f857e1caa826c3e708a9412e003807ea0932bec66750478d162b32822c4db0e55410e3a7833108b141062008500a07f16945bb503d80f60bac163503b85ca0b0a81cc17b038540de0e1903582f61caa819d021084d) (ReplayFast.packedGroup 6 0x25a45058e7d12994a0614c834905d20c6c12583c09b3b008c6ce4f799ef24a0238ac7150c154c7e94c8698a63b0d4418d531b896e2fca98cc79d19e134de14f8d36a62f29a418e512d853e44b2914c5d5054203847949228a62b00c406f8322a6270a8439553118b8200c2533ca670e554c3e24884950ca94c3614f9203038200c2985d2ad13194c2606f85c10ac5480e90180308bbf00bc2ef5307885e26a2982ca0d1442285430a8d9511594c0e3f19301932e254c70c8988a5ff073c4c352fd92da4bee4c381cf13394be629d8b4ea27b44f43c652f782ee1caa21bc9a7135626844d6843713454bd616482c305de0202658c7290aca09946584efd8f3e3bf2979cb2125d54bc62148524a5df1b1c63f52eda5862612975cd950eba490c4d9896f1af2267a974c75d248625bc524899ea5cf490c959896ea5cb26b441c89c0a5c7003426c91aaa5c334544c352df8ea637bc7368776a5bb1c5c1e352db8a6e3ee296cc49108514b5e26885bb0abd4b5647989a6a5a726b40e7897ea5a30c0c4d34b0d89a22c32967c9ab06f626fa966c1330256158a73dce7b13b14b2e9358776a59318041e252c78dda00c2962c9872587073c4b652c18b82158c091860ea57f132c39552bda27605fa736ce6d13814aee6ca875c95df11442de855e94671c6c90e43a7946624344448ce5132d0c364df83a712c5090e1868243061510de2538417184e2bbc21b52b998da268a95bc987256b1d3c921875ca5670cec4cf52b18db21e42672c991131a129c67248318f1e20c43c652af8e5e105c75b8904a55b2fcc4ca4ce599ca2652955c9d117e62722954c071156d4a9e89e879290631bc4540419190620642786cf0d0e5d481e9038960a54b00c46d4800c8307060c39852a39c1e4a12950c2e5058d4a3e4e7928f13ad4a7e16c8936a4d7265436389968fe728343f9926aa53b06ec0bf529b832a05fa94cc6f5037e195294bc1a105854a564c99293885e265a948cc6d12f14a3e4e9842f13a14a364c685a113214a2e7078264a513010c0065287853a0152942c55f24f21592941c04700194a068fa82c8a4ff01cc006527d93ce2fcc509527b99ce25b293cc12f23e928b6516896c9e47030c47e8f23017d49de2948b4ca4eb26a41bd89bca4e7383c203846b0abd49c64d8837b138921264248d5894ff0e4453f526f892e00c2936c74b133549ae3118a0ca4d329a43955267901a14926b3c5d30dde359a932c0e1001948ce14c9232a4c704c40185221a44227a237bc4950ded498616182cb053a020292fccb124b5497626591aaa46b135c91a525b8ace114401852358012114c91a525992d62614104894e9a0b34144e652578ade009a92ac9d7096e279a929c10702120b2291cc02d2471494655a91b4a49f09743c5524d9962159a1d7c3af07621842925c9a113b2073c4b952498606261a923c74f121149166be800ca4870cc41958970a4830154006523f8e9e261a91ec9a9107226f291dcab5058948e60178398a46f1eb470452358ace03f409680e2a4670d441645231951e0032916ca8f245935b626c8d6d006148be096800d09b21582916cfdf001948ae2658e0f0abd48a6018848d1f8f13647e34861851e2182913c5270a3e14cc406445f88be0f7c2025225935e287c0e78980a44726c451081cf130548864d181cf12e9487e8378982a43b0a3c193830aa4370c0c4d95219805e0e52845d08b12dd2e4e20b8b92a42f01d40065215a3ea13f2757ceaf1bdd484e1ee8426a423243448f872f1072270a75ac33b1d69483e17582c49e2b1a2478a4a2d945a2662906c5d314e6157a8fac04523e9482e51f8838a413145c213520784de26f2757ce1f1d5d481614f8259240708440bf5201872600c28ffcbed0e6147f66ca8753136147ee3bd877923aa1b1c8eb51f98fc6451a8fbc135025a158a8fac0f901c530364f48c0d142947ce31189a8970f0a3c5c351f1a06a19525dccbb90e5d47be05f80c101fe02128f6c9fb135626fc4be8b01128d47ae4d689c112fe27f43e98948a3d312dc4c651e793a612dc4f151d1a3a227a28f2c9a3096e26828f1c92b0ef547866e38730a3bf0b9c6fd51dd85da45128edc2ed0585476651089e70b4228028e4d1c913bd475e4fd85a113c1475650d89e30b4227f28e9ce1f228d474650189d90fca28528e7c417141d47364f48c2713b1472e5df877aa39316844fc51c78e5e26628e2c359004d470e2e88030a3830a643538d5b21770d4485d51bf84b20e5a025c12b009602728dec57519c546ee011802506e146e60618d75002d46de15083229fbf135c7ef51b5834a0b9416540a9827a17b408f80a89e830a647a051b39f1e0b228d8cc2709c212e44ed51af804e2ad48ab51ad990626328d5cf8f0e5546a602b80c2a30f06f48c351a78c9a195434181c2a34b1a0c63dc199155d0b7633b82dd04de31ea8d1cc910dfd46866c6800ca33f14b48cc807b09fa11ac6818365233b068416547eb828a051c3f5519ba23e14b47dc519980f63b2a63dcc7b182144364c482d317da44344b651978d06193a68cc0c71a3144361f583f91316447c03d910c971f1e5c5c7519581220152663c3f9198d21861988c6d10c20c2a8c9c4ff1afe01fa8c8c5fb0bea13e28c7c5c91e0d46363e98946907b01944cf883d1389462e211800ca313))))) (q (q (q (ReplayFast.packedGroup 6 0x4c409693530acd07e619986d90e1e33840fc527d8b7e15bc0ae860e99c30ccca06878b0ba63382684c761133507e6199870f03f233c436c8a810f15295e1c887f083f3356c07583330db21c3ca0886a503f2195c3c585950e5e241c48288d5173234245098a0b130649f44f386151792443c88a84c10986061c1fb8a569a13241c59092b5120a2e644838b21135625bc4cf89a31a122922915d22b2627132c2b091f50a01430613e8030a00f1b643c54d098e3a2fca3cbc00d0d2f136498941f986661b640fc84cb0e1e356c35486a70aea154c6b08e0f080e1a8400594128aa700849ad41f98666195c353872f120e2c840fc85530f2e503a2a9c38b273907e632b83330f2e401c36c870f28221cbc4828b99120e2c8446a86a70d52356c38886970a7a501c2a990c10ec20c940fc800b0536065c2158d670f1a1e2c2ea8b59257907e69f2941128121e343c590d90b2a1754684808703f2059c085855b0d4107e617581f9017d34266848e6913a14f960388a7127c9154e354870f0db21e343c593610baa154c350913b21b107e60fc82caa80f0a6406d939d1e52501aa0ac5ed2809504e86c878ca823173c3c5540f933648fe91f8758a81b0e3c2ea879091a3135c468540ba2b23386670878ca813279c4db883913451e5e3cb93daa80f4d849005405937620e44d354038f0e446c2b3500786661b642df87a30f1508f64718c910d96401c11e87009b6b36d47344a5580be2952a00d28510c54ffe196822119ad4dc630a9370a7fb293c2bc93fb94da1daa9b8cabd14aa188a60ec731120e2bb446a8c1d27f6188a199d37106661a4a9fdca7b14a94fe69fa800ca7ef25bc16c8938a7eb083c7eb53f394de1d8c14083c09c1b1d4c7068dfd8ea637f29f8c09100194fbe119822f03f54fb630a8bc8a7d701e476c53e985861ca49f3c35f05860b2c14d86b1149e1acc6b093e580e24f8e99f92849ac3036c6b090baa7c30b941af857314de15e4930c1a124c14f7e90793dd80ee293a9edcbb31f394f6607093ad111e4e9a9ebc8cd22a5465626580e105424652157c72f12122f24483871d15da2c8427182af0ec14f5687b8570a7a734dc00653d1885e27f29e7c21702fd4f36571936ca5df28644e292ef13614f2e07f810105894f2649c893b107225329e3c9d3085e275a9e2c9e3085e279a3d7c7af18350cce199899ca7870a7c19053598e224d645a44e61826a39829e0c255063930962af8c250ac54efe1a683870789392e46a884d1c9622d29c3c0070101205617281a103f51fc66db800c86671a949c34143864e0b4c1cf40f3934e0a3c4bc408d882e15c410d808d125624a44978b9d11c22c844658eb90a1e4aec2f686d3022203ca046c4170e96185456187770ef60e0c36983330fe222ac46288151c8217b404681431c210cce46a8b2118160cca9decdb7099600343548d5b08a615c46875387a70e26629cfc96f1bde25c29ccc6a90ae1393e20b843a88230d349cc440987f2185446a8b21157e0fec54b8d55030e1fb400f84091c9e111445a82930f9e10441ed4e999d321cba154c2a909c90cce199939ea777044c2f6519580de46529dcc4cb09f10cce1998d44a76f18544ca502b830240aa948d291134d47a68f4898aa76b0bc40af83c8a767114c46653b1935620e44df50c19416284c86089d6a6e7036c92b937326b3040430750b185424d648588030a75f036c2b350bb853242ec01353ad89a203841509359111e0c8c2e88215006136de14f8db6a7570a849ac4f5386fa3d4a9d4c84f22a14e9e1c39354a74b062c51f939aa2a715c48a953a380de00329d0c303135147169cc835723894e7e19a8e10a73b0d4414c9399863a0c6c06d9398a7370cf46a241b5836a1b4c8035399841e009a19fcb21067d4e5e5378a5ea05b195c1f58622844f089c8164f53867e3d4a1fdc3fb0c454e5603a8862a727268463f89b4a7230b349c582e0a6e31aac9b8538f88a63f7c2b380fd1c6945fe195917e95e318bc578538d8c5e1ab471a8ab5271701dc16553898c3618f29c3c65713364e167ea872ea70731b44b6538188a64b8a9bfc4d919094d6e265807d26b54df606c8560a6f31344642800c91371f6444d9378a6f70cc41478308a6f310e421d845d09511e062da87808283050452d5377899615a496d50c59fae43129b8d37113314dd61c38030a6e7297c2b187290d3e0c829b8c6570e5e241c590899d26df333c4cd536da4da4b2a9b5c6c713294da62b88beea6cf2fcc9b2c4b713154d8e6a38a48a6c3174c85b535f862a11342b34fd785423f5a9aecbad0ef14d6e2b885008893135c2b0855f01b61124013535981c22a3c660831d0ace15c492b810908c2164a8d7c2e7235d4d5e14c8a730e55495e2b59256a6ab0e240185353a002149a9a8c4f90a0201ec2a1534f998215c2841c02521050dce1198372a69b135c01880df0acd22e628f853111714d2e235840aa69300b40928466a68f03f42b353459a2626729a1c4a713994d062b3933f88a6003299ec1a1058d4c769198299044e4c7299dc61517214ce6340840aa66f1a2c2055335894e2802999c34d063d4cc64d389a10fca26aa997cc3d14314cb61e2873b077d4cae12b82530ca94ca605a83bea64f2f6448e5321a642260a992c5350e29470e2e691c2a64716f4988532193ae) (q (ReplayFast.packedGroup 6 0x10ae4cd8d1315b21444316842b28ae3bf43cf878b0de21bbc21688d11e224c16a1f83949e230e6c7889304885714447578d13011a144421586c5132e195c4c39325132110ae56c878b0e7610aa992c74f260f129c761442b8c5a10ac2168af111a23e3a689c5111d5e344c4cd4eaf89a23aba689c08d0a22344c4ce8ad91c6a265c35792571fbe261c36392d5213a4c164c492e305d2417e14d905ea5ab0bbc29d807702b646e2689c511011a267456c8d95132e1b1c32b8d1325aa268a689c6c7213a344c757d38f1b1a4b8a689c4b50e522bc417489b71a262e844dd4511933614445518eaf13252a8e2688ad928aa1ce43c7878b26b641d455152dda51223ea757c08d0cae265c217930507f22762288c99b1326144456c808d0cae3abc3cf878b0d8a1bc4377920b132e319c949945113454a4e65683f915122e4c48f8839136d319e4d089b5280e319c41c520ba88600c2878c9971a5f10bc4ec8d2f138d3c8e04686949d8743c43ac4eaf811a34a2114c229136534a6949899c99ab28044f384b714322dce20b84a719a914464cd8511011a2b6432b8b731a5226844d483f9086d34a6176899d1a52281c4e789f913be105c25b84a712b248f448e89211142221c5ce88cb09c610ec28685f300ae003c04380a3027202ec4a24d298e9e0bb44ac9461215e34a271fc91d11ae32b2697d20b195934a64e689d3136a129c20b8839123a247c46b888711c232445a0843b16d230440c0800f1a5d2dce4c389930e9e02342888ad90cae18544ce89591316265c4c4832b1072512c48e89211246235c46587e307f6263430a88d70c460fcc25b8805052e0a544a989911ece1f2c1378825028a3b0c1d149598f421e3c40fd44f0f151446046929484534c1c4d6408d932a2b645d3899d13362b645d38229264a0d6c04686910d16261c00b8303081226344a98937131226442d08eae881301ec17785391e45023656c868b13262b64114808d06b714aca2a408d930e2b643db8229264a2e9c348868b06060ba46f6898d11fa132c32b89910b4202347ef8bef2456157c0068d29025a112c14d835b078508a656c945b15b24d9ca2b868b174e47f434886570c2a102411485111342479484583f911b114463488511248618545d3881f096e49ec402891d25d5207e4ad89b712ea0b3c1478ae88a2325644b989b5275223da114c98715b21a449b39457174e47f42048657131a344c30a87b5174e47f44c5936528a61b141148953082b105c6898615126e207c4428883111a262446a8aed15c623745cc87e31b124e9460580f10a221052114c2ef0a76519c114856f02b61832204c61515b2515c3538691002e195c2a392dd134625544d091e5082e3a8c5b9896f08122214455881f0a1a24e40438e3f02be14ec0604b7385d22ad45b952dd95b2515c353865728d649ec96e898d0c2a1a4432b898b07f212dca36880328de22745988950a5bb1ed4348801705ea057c29d80c10c223eec09892dca8df0fe440f9053110951b649a8933051e063440188d3157d02162b78084a8d70ba455a9467131951a60af853b01823eec09883c2a8cf4d9430a898b16e70fe45b9828d1006234c44e8abf205613925b9c3f9058a0b0c02b818116e551960b9800ca8c726f48e49096a8bb51741bd8ba128c321044e44ba1882e2e82a2ec9b5186e26da9b3d45d28c24d9aa2fc9a3134230dc4d353679322333c48e8b9d131a16849b341898312256a20ac615036a517c20a8a5aa8c32b643458ba70d22195ca3094550e7e14cc8758303133e25bc845893925d6187c48e50eb89a243aaa2ac4d128aa1482a30cad90d162e9c3489461060621044d0546189a20ba4875d0eb2002159c2af80fd1ab543ae2688d8d06da149c91388d121d61584944844b2106164c0848d8aa8bf18f43688a5aa8bb2b64a2dc68b132502ae0a380aaa8b324746a2541b8012025a992c4cb0ad22c1429a9325283613f2a2bc52f09a22d34a2ac51f200243aaa29cfc5172151461fc8b92a89f1bbc85a50eb8abe43ac2b347278fc61c9aa26c61d10252956271806714a92b6656c8998a897099c3658d20a87715cc989542f805a002422680e30acd2b66a1d86ab285d08ee1cf83a10476043c56c5449920e2bb4a23c98b12da2fe449b4dff8f3637faa22c97b0c2a25f29bccd8d26f148660169218a8871e9c7cb543f9c6a1a6c2b7943ea883495c864855ea87f03542b1543d8e5e129c8d1890ca877266c32b94398e5e359e4838b21247d10ae017845121de1a8410c817d0d5a002c2598d671a5610aaa1bc5751c6950d606a8e34a1df1144466436f86de1e3a532c45112150dbe12e84d126b62ab4877803084532994114836ea8673eeca18c12702620302a17c1f90d2550b61728197059548ee172923aa85724544d55247932e491c4c95429871e00c2a13d1f509f521863a78860a84b008c2378c24a847275c4f38bfb13055086373838d0f21507e1c9800d275713649d5541d952600c2a0dc12323e950660d3857126a107e635181f8a82f049c1ca537b8e9e4deaa09cbef10c604b48fa53bd8d7a29ba914ca810dce0e449de922905424d3a7e8cfd112394d1e2288d5b268e29329ebc45127ad07e60fc8998a69f15549a7540d940a273c98d89dea80f274499d89c8a7cb00b401786e5072a1e429adc5cf19c3) (ReplayFast.packedGroup 6 0x47f4974906f96da3d5a5ebd20b108228844e2927120dd2b660468ad90e860b345eb87410a6647ac4d58a13142a27ec4df92cf128e4ec47a28900a417275c4ec893d136a25cc9758f45174547ae4c5899b1082264a5ebc98713222f5c8c6c99d211e266ca318c371319423e4eb89d9139226d42d0909697af26ac5098a1523ae425c4df4b93933a263461b899295b32b6414282f31ab6042408183c895d30cc457448d9860626a432e88d895b34924551c08d159902b63348960811b2b6404680ad099622c42b9873909fa2fbc416c0f9149d02b604686ab01590d864d189c913ba26dc3e9893e815b2b6404680ad0f2a20b4551856d183608dc1b0836901f632aa551c08d15b202b466986c50cae2f5c3488aa3132a423c4c98b931315423e4f189d328a2281a711c97d12e625ec847897497af2f5c34a4cab99a61a6c2b14c25a3d6274a5ebc6a5011920b6056808d15b21ebe3ca93da815b023435580ac8d7b3adc4758704815b2b6404686bd0f5e1eac2b68c1b26b208dc1b08cfd01590d8660d856d17ae0d842318469258230923d7c6bd011a2b643d7882d0d223c44a2a873f0e7214cc00a8e23132e32ac834514393a225f44fd918d137d388e537857706c20a0411a93f303f60f2491c812716b120b635e92488f5f1af40468ad90cae1ebc348899524f62cfc4c990cf10592cfe4d68a1b141e274c50387530c2a388a3d7c6bd011a1a543d78bdb13562854502896312fa475c59f89bea0d326f44d4897b141a273c4fc894506f61f4a655d069195626ac4e8897d13f6251c4df92cf0fa541a64c289d9138e280c4a7902d87f2129c032814716ad32ae363898b205a269c4bc89431376019463f8a79195540b636388ed8c2a23b2007c8a1110e2e7446584e5001e10f2777c6c71dde2e4e30a83f911da2e4c4ee4eef939227347df94069c7f0c0c4d54e2393c647548e7915c91b3185418190a713422554845893907f239f439288d88f5f023456c86950f52388c3d7856d26b1388e35e93a124360c0ca2f46bd811a2b6432b86bd1c7e33944ca400f9d0617c402b800f1ddd34b63d5856d18360d94231846925825092672cd2d27b6433c3d5882d135228348e489cf13be1d4c711482d933a1b1c67289a3105a269a672c6c71a2a24ac4709407110e0fe46724e3f95b20bb40468f1128aa15dc2bc8a6f0a660d949304d2d8982265a68bc9d911da280a611c5a116dd20b67df933a886f08d487b843705851af656c808d0d2a13063d486bd14de450a21bc04701010ff64e890af142502360468994847b065c67d408d9336023456c823d086e0ff431684c109961a3c395896d105a345c39c878f1846261a68bc4cb195b50dc27c4c2386ea31b4600d303124520b626587a10f1e504c1c6838f0aea497a260c23d086e130456c8efd0f3e1e2c377825d24164c12301c2d5126d13064cd808d15b208f421b83fd24f61a3c4cb896d130e0cc45518ad912b226444c58c6d123a248449188a1109e232c3f184a70be604e44a98209126e005c260873b0e72030c02b8c1f131913063c78375260110de21b8ad928ae0ff456c823d0d1e492221bcad9047a1a3c31683fd086e1444924443795b208f434783fd011a488c1fe8ad9047a1a3c00b808d086e1304416899d25fe180a260d27b1802261c92584c124413006976896e905b1ee429d815f05ea119c0168fba8c0725bc4c28e8d213a25c2260c331039e4964416894e886f486c1818d2f2442269c2d09330847b2b6421b835b1336264c6568ad9086e308c046869507fa26344c3874f24f61854301865718024ad448e891f11c2201411e84c109864cec48e88d71682195c48b88590d8a1e2c3c9873b06ea34b49bd8187031e345a600c6030cae1e8481782f30f1e1e2c00a838f0d8a48ac0b18571122a0a0448e83c911c230049f74d2d923a235c5a08181123e324447088870c2a25e42538c11082e10ec1308641001e34b2656c08d132d308e56c8437011a308c50c8a0b1442279c30a841710d2237c7df88d5140240b42884c23811a22f669489928c07132c2b48511251648aa21bc6031546180c56c808d0cae10dc50589d713ce33543cf8c2328a110de4c9860315b20ff40468657195a22f471f89a313420fe421b9069172538fe71f898a917b278c45e89d2a0d31b148344cad8c06256456c4c15982a32b248cc74f12e6501c198891911bd38fe71f92b4917b26b43a790ae8c07180c1fe808d15b2195c788932524f6195c4cb8d951326185421789d91cf60fe445e4f1189a215842af9001244d34be9698a1a8c070ff40468ad90cae3c449b294571a5e0bcc78893650cae02341fe8ad928ae180c697544b84b2071a697cd2f275243c4a17ca190d8e2882878d0f104514ea650386c7141934be9d4822925d6245c57189931a2a34bc50d460395b2495c14087b90e8a180c11b83c8a753282c4eb945113cd4d9e30a8992a6cb02349add0831e454cf64d889d7144228044a689c5130649c43e953259432282c4eb8a2113ce1b1ca284f2388de1b0a788c08d07fa2674969842b933610bc4c943fd88560ff431685531c690ff6791842b15b20bb4265808d1e22383c939855f07fa1b0c27b90f69e232b641ad82ed0996154c78891a1272a0a7403a933d0ae13c46468942f0859344e1748cbe8a23132c2b4853509f1))) (q (ReplayFast.packedGroup 6 0x5154355853320d24c0492c87e91342269c4cf8939205a25ba3ffc06507f22d5a3f4d0f100a2433c1b08cab001e5154299930124b21aac834934522861b1c30a86591a2a24ac46b848397ea262a1b0d0cf0f5615b46968482801f32ac02890cf21e24c0435583610fd22f7c4d589d113f6278496791d7140a1d4c3ff84a7096e47ec33683f905de24ac007892e97bf43c402890cf19564c043558361219e1fa459fc66319c91ffe8788051219e4c043ff87e9935a283c3a992fe86c30d8404f8b3f17be38344d589d113f625f496791d7140a1d4c25b800323f6129c1fc866d125622844438b9d158e139421e840f0fd138365ef86c71dde273c8e4897b096e31f44d4871b1c193bbe32e8eee967f2cfc4bf47ff932a2634363929286c341a493d89870ea64d143ff91fb06c224ac49884b7100a1f8c30a91eca4b349644d653019956267297fc9fd135a479c4f189c125db0dec5d052d389ae2aba949cd15125e232c4c885a1251717b449b814713112f7e4f08bdf1dde277a59fc9ad051e2cfa5b9c9d916e6286a92cc9c106f630925b9ca0d13d228545018e7b16e532ae028879519a61e3c12e90cf072a04b45d98caa86c30d844ba50f18d4a01426f5c8391e8a37aa851c66912d133863c5878f26c21b9c6704c01930e300495a481f903e2762757c3b904090cd6334866312c908a67d781a5040a080413d81c680a3014419a8eaf0451014619a8229011a13449c7872b155e05dc15184d100a2013444789198852149a40fc9c7130a28844d99259129d0cd60468919103e0cd4603c7b9162d0cd64cd898d2516023448c881f21e20ba47a68d95066a4b044d34335932a023448c881f05d23d34878898b25164b4c851809f07361b1c949892b125224bc5ce8b2111960cd44c844c38986301a7d7c19f1f5d0cd674085a1066a36d2851c99525a61b1c949892b125e232c49b89910b42428a969cd95258227f2945c08d1232207c1748f4d133943c60468919159a207a727ce4f1429207e48c822921e21a8c40f89870f7226746bd92c2903f1ee440f8efca1e3266c878928b1b2a4b4c4d389a3258226ca969c98d21e24a2c6ca92d313f64b0450a52d3a1e24a2c6ca927b1c9e2644960cbad24d63062727c3030392280c73d89d9130a286c636891d1142221c4028bfb14f6186c30e87c70fce004c25386631c9d4a4e60c8990a517256448cc9191335463629d908e96630194450884f166238ac15c4919a1e224644c38989132a26744cb90918d8e427248cc91904521e7c77e878b04ba4c12847c2f70e9124664cd8995212243c448c89a1134e268c4d989ad0b421f9248cc991212243c48478918a1e31a8c1144813882e12dc4278b9d100a0adc98d850d0c36187402f811f10251fae66687eaa12342444c3505199a21e74828509193162e9c4c8908f931a262425b8839123a247c49088a1110e32444658997082e129c3318ed30876333438385f30fd709b43f54e23833e2aba70cc663082e1d3c9748e8f123a247c491859f0b46221c8d187e308761b1436587930fee0dd43f38e190025385e5d68da09233423c4e647ff939a27244da89d912e624f41bd8ba31c3e2d9220ad2190f2509ce09381668453266c139808d0ffe2c7c13987ff18ce1054268909b0a5e14841148919140a26f450693a92139319e2688ae98a5e1484574909a845326ac1148ae98f3e41aa48cc99504e6105463387ff04e614bc57447ff932609cc3ff87b9082a24644d589a1045242444d149199232265260ac7b90a76385a48cc2730ffe105432e874f0f7202344cb842f133a1e2c3628b171c4624641988c148fff264c3ff841504e643c44d5822913461e7c848c78b0d8a4242878c995082a09cc8c6879f21e146363ff8415132e10bc32c899d0f161b149494d298f3e1d02633c79f1a512ba604687408fff105413989d1139e274c9e3865913b21e7c3c586c518cd1056139808d231a0b344c5841505d20bcc17a8b1f132649ec94587ff23ca25bc4aa925f12711ffe30a87ff12ea2ba44ad47ff8e9e1ffa945c9e112fa258c9388946882b09cc3da808d082a14bc3a04415930e26544c9918d251626343a7898b082a0bbc93d87fe882b12dc3a7808d19a21052945c273231a262c4c6874f0a7612dc5d38415933a1ffc93d82ed12a6197420a5271896e497e16a8af4a4170a14101820502e606b611a81aca31b09cc04687b50e85407e48e884f1b0909ce139899a99ab284c2998cd484e7264c4ca89870c2a262c139874f203e265a875cf1d127109ce5d3827299c313446708030959728044fc89fb27a2280a139c273132922f680f8721199109ce4cd827311792a8e9e389ce84e7264455182731596284c50a92cf2762365448b8ae316ca3c444f04acb84e63c448c68aa395462b2c17982f511b3236471f47ff896e18543ff8a8907f219743114acb811a2b2a5ebc04501f20202139c9951322497ca2a8273134226c442089a895b313448d54273a4be14cc56c87b704e641a45eb920b1082260a139c9931336210492f853315b21cf43db86f913ae273c4ec89b5127a0cac41c909706f6427487581470cba247449184810b4e1b4c0e488d70fc61fdc1d1884504e6088455e52619bee142292fcad90f6e46368c68986a4b30a3c78e51eba8ba518a5ebcbd7134226cc4d8899f1272) (q (ReplayFast.packedGroup 6 0x1df6118828a80a3045c007898b00a21df45988369167e265a598c4b70b2a261493d87531bea4e7a58dd29513351df61b4879509034f6c4b64369801e01442ca836880d312dc3a78839123a24844508b9d100a232c6138c1f079a0a5c14a88250bda1f1c0a3880900d10da61b489dd13c650241edcc4d18790da64c887e5132d08260a38e7080a3003c2ca8051041213044c289750ea64e7c25b8b1a841316544cd8989212e2672028c6a5001e0144104945b20a10826420899a80a342844c1874f24f6014208bc999019f4c0c08b83db130e16fc2e08595019e265486787230e3618544c5899d0412266c19889970d8e0cfe62e87768413393c3518015054a282c4ef894506624c6c455884d0412381c4b040cf8e4616fc2de8595054a033c2b687ab18360c9411b8cfd06d20404352833f13a228544df92df1256213c2a789470a763cd219fc7ab0c2a396470184b10c2614ec3be86ab0c2a1c8438d8c7d140d033e2df8595019e28544df90971425033e2a385950bce16fc240871b0c2a2cc406792df12562e7419f931b13cd0cfe96f892916420a9495a40cf89021c6c4f48a1b138e288498d80cf067e22aa598cb310d4649d44ef8e8f8ef62b3c98d4b318d4628322dccb31126d0f6e98181170b7e16541ed89d113c226ac50a84b71bfa24a42dc8e8f219e284a747c9d113c212dc4d58331142a1d4c1478803122e4aea2dccdef137d1116348908e87b74c0c08b85bf0b7a17042ca85b9134647944d9803107b6433c4d089a3054a34b420b927b22b90f6e4d989a10a8e0f6c98d88af11c61a944d686c724150f6e4cf82391a5a105c98d915d1d4622ac5ce829105262bb44958ed30ef60dfc3ec8a43112e1f2c22283ed07b52f6e3638777163724ac93d88048b734c0c08b85bf0b7a165474790cf0f5615b43b58237064a0a3c1528cfd06d20404352898b0962184c29d877d23d61d4c2dc8bda8efb0a3c4f489b713c624fc363854f16361df2905c66317213a3e981899b0b2a1d3c4c5828f1d1e2632727cc1502be0bd429d8e4ea3d70a3c747c4b72239393e34880171f75381e3488d6985e6482a693c9e9136e425c4f34bdb938e153c4a74481936a276484b89d6822f4c0c24089950e36165430a8d27022e433c5ed89a31342269c4d989a91c0e1ddc36386a313592f6e30a8d27022e2f6c38d85951ad227a44f189e70d8e316495c4d698e361c8469381170c2a2f6c15287230b2a38347278d6918fa27f2706c7210e36288463e8a189ad30a949608e4e97b72f6c2ca82a51ad21a2c6a483029ad3282ca0683311a8e4aea6a4c7b705e60a146b485e3026a352208bc9871a4e18542ca8e0d022e277c35589e69c1b349c15291eb0c2a3a3c3558a0d1c1a281a747c71b0e424bb42ca93451d1e27f463e8a029d1f1c8438d8e8f174228828f5cd270c2a1c8438d86a50d46282c50691eb13f14bb64d089b51392273497689d89a4f174c2ea8d27263a1aac9b3531d931616544c3898d13362644747c7210e360a949748e8f123a22845ce8e0b0a114c1667c8718890312044ca5091a66226b2838cb6d0eb13a062ea85d31a4f1e840188cab871a41c2460c5d30baa00c41c6861b8f3a1b9c3c64481a606186c4c584810b2a2634710899713222dbc4c948bb85a224da31cc2f71a4d186e240861b0d6a266a30dd3030b2a12044c586a513ce282c1fc865d263622ac46a86228b73212c5cc931a8903261c4c5898d096e32aa23ac00900160a8a08bc9e9212e26da067c61d0c361d3c25b80cf04da3a0448e891f122e2e7464888590c72143428484752122045a23ac48108ea1c0a08bc11f0b7222ec46088210fb2045c1bb921c8c7318dc31c8ff2819f1d3c193828f096e292448e891711422e7442c8a7b0f9e208c41f8243022e033c08d850aa607003c4cc53019bca444c52c92ff80ce138a7b3c65f1ecd47ee3b691faa2330c0488c44df8f56137a45cc4d3117143d61ae90f4a59f197499d522f853a48ba8cfc2eb233d43c667290f0a5271ba4a088ecd16c61e2c2ec9292a5531ba43cf878b0b7e17243c6813525272d6432a803104aa1a8423190ca8dab1d4436a4f538e963d4a6b0cd61004d45fe2659418a16303848584e31896e38c28b9c74f22fd443601093729e4b44344c645b38b663c9226fc53509bd3a8e20d8ea29173108c45c515b820e45ca3b4c76922b543d601090f480070a9400152818b8250fa93ec5d3268d49861c39280836b197c0da5259a722371a91ac025263948be01192a8a41304d49175203853e480a8d2c00b23492c463a88b10a33f13248cf51fd8016438a876c5cf21d9410e14790429b830c046e051ed8a6e4faa8eec7a724f9466e0108d5a94af1bc452b51678b96510a40ac2811029455691a8fde970f1d3c5c34a7f826a29fa8a1c29b23b943c611b9154a0d314148cd4f71876a3dc2633c5bb18cd40b63d294209e0f16fc7834fb38ae64ee27d2c49124113bbe14d91669cbb13dc7d94d2d8eda47f2672c2371f4906de52c87ed148606dc3e34cab851e1d3c72e8c6c829312dc5fc85eb0be6168c0a445e98e0a17a41d2449f893e17aa5fac13f0bd249825efc5a3027e17b20dbc6cb036e18fa3f4c37d0da61dfa1b0ca4916462f2a028ce5d25d1003e02890f106c21fa400793db0ec63c423f4c05121e20d840078cab219e) (ReplayFast.packedGroup 6 0x66e0cd83fd0e5a014436487af20ed29be9b6899c85830d549fc8a6f0d6235820cdc6c90e5a01441fe829920c2001c10b90a30f82066c0bf82c1038a096412d8d1c85832a8c39680510532476c1768325058e33ec02b82c117612a8e55189d085830b0460b874b16e50b0666a8a0a83371cb402883fd0d92418485187c11596085c0c0819b21763c8c2318aa90d8a365c2b180df1e5634dc19282c10e86195c4cd8761123a245c46b8ae31832285455e8a0ca147085c14c835514c3298419050618e5a01449ab83fc984711bc0134a9f8d863c8c54f46c98d921cb402886ab18453f3614c819f279d3ce601081a715611b2635186ab0d913c7617786ca9d1f1a3c1768fac8d970a641a88fb1058a069c03b80268d93266c4c58995132226744cb874b096e168463e46b5842e1abc35690ba87fb0ff44c644338cc63ce21fec99513221cb402883fd08661aac35a8c23138e1a8c73646b58e5a01441fe84330d561b144c586b513361b243658e838ba6175479446cb9542265a364c96d096e3a0c4508f5714f63a0c5ce86c90d9631e466c8bdf118a2c847b44e83923a3da235ac98b08661ad44ce86d10da625b42d08d791d66247449088a1173a232c53d8e8317be336235ace2107f910ce4c583fd0e5a01448e8892b086626ec35a89c51832271c611ca83153a174c37790ef08a21e2c55486a114e6500a541cc5918451ad64dd86b5181a27044e385a10eee1c6c3318fcc886726443968051150610cc8e888ef1e3a25447478ffb8cca30a278ec72d00a20ff45418c0d23a224747b4899a95070ff4219898b23a224ac4778a83133a3064851906095071ad47fd8335094e4184382826f12d5239651088e5129d237619d88be886725b41fe91d1118e262c46e866308661a3c891853f19a2265a219c4b724ea2fcc5418c27086617aa472cf1d0e3e292246ec3fd13164744495891d11de1cb402892c125763034472889d11ba4b7a472cc0d082e12dc97f92df11ca222c43c899b1daa4c6c7ab859f0b464ae489352df97221c8c49b8f1d13354b0639680512576303431c879d25be227446e92c0a5bf12dc97f84172582239444588791daa4c6c2cf85a3132e4ae625392b8a5832e4438d8a4913354aee4ce90618b4241847e652b98fa21c128e8c98923a2264220cc41927114a3e4508bfaa3a3262c8e88b9d263649d62d0899ca3a347444b64d9b882e366a8e8c72d00a20ff4606899b23a2262c4c88663114229ec6138f57096e2e7447092ad0b462e4469183ed289947ae4509446a3a30ff48aec6a3132d449e7278948a24718e43ce89969ff71ad44cb4e8f9c9e25fa744c3930f1d308e7a48e8f006130363ca91271d111fa668f8f6887fb25b41fe8992873b24ac47788c7073a17c21fec98d07fa26521cec77f073a1c121fec9910fd2262c1fe8c230c2a12dc32c8b6f2202167c2d188851106235457688dd260230347fd92cea203105c64647e98fd2265a1fec3fd0e5a0144847c79527f90ff63f4872d00a20ff44be897b130625fc217907713090ff63f4908f07fa42965098b1b14414286018909187263a3a847c7e90e5a014483bca5520a32a747478f298062316662c82a101c23ca2823c02b0baa3a04a0f4e8f8056175406f93ab225a0034740c45326993166378821514ae30de22986a094ab11443778aa926b648323f9d12d00190ff656587f30e964a3c1fe8a05137a47249d48c591af10ff63a58a5507fa278252acc3727891fce50a89d91cf6271c5068a1b067619643b0891d11ae22843f98a5516811fa639680510fd239663d493bd1f3d2fd61508d5d198241dc02a47e992da266c4c6898b1cb226743a587e9137a4724524891d173a50323f4c74b0fd226fc524891d11420fe461347e98fd22642563c77b0eee0dd43628db68fd326242d084b70e96292448e8917124222845ce8ac715c6232c53d87e90bd62fd42f64e598e5a0144727d3190f3a4d848808ba69c0f11449d78d5a9bef00ac06f85610ace11846b885930642041c8588453224510ae00785bf1bee2654867842a9c074f144ef4aa3954627626fbc00f0b7a0ba43dc85c11beb00c413f90a507921a9c55a48c19182261a693c989166320e44cd48c1932a25b4460898d001e16fc5988bdb8e9e1d4c510442b932e10ac4ce4b319316003c2df8595268a3a3c4ce48c18f564f6a1b4c1a51f5e045e1028201049a071a028c999132a0144867899b022e014459883691182003c390871b0b2a2f6c4f489e318bb1b1c8544bdb801e165462e4369822e014459883690c2a411c4c94369801e16544be896f12ea25cc4bc83690fca25fa598c995001e16545988bdb1a4e42444d14d27a19e266c4c6874f1182003c5ed8595131612dc62ecc5d18fa265a62ed1d114352f6e823898b11822e4c4c84b31801e16544b7897512e612dc1b4897f118226143a98bda91833a04007436991820c0c3488d4880a326544c380510c2a045c1b48b31167f1aac4c94b31801e1c8438d85951316349c9a28b3113762e844e34369801e16542e985d506d21ebc0078595131a262c4c48b319336187638d832b0eba24745ce931a86d325d44b9897912e25114018823906d21aac4c143698c3a1c8438d832b0eba247449088a1173a232c60f8e690a122f7c01a8df680a326544c3898d022e262c1b486ab00a1)))) (q (q (ReplayFast.packedGroup 6 0x114c93446c98d5a0d347e386c90106156471a815d0215345e3dc82f528d131760cd8c5d0ada1ad40cd88ed18b9338629d8ed70d2a1d0262ecc5d03361ad466ac7ab27f931760cd81550b82317439590590d920a8499f4c5d89ae13642ac8557001a2aa4795912c981b1d2c9ae41558336207c0aa86b496af380c4f04155833605544768c0d08a21ab45ab8729274e1042606cd610ac516e692b8a5e82ab066c40f86b5033623b46b0819b16ae1ca43568155103e179c2b18451096230341ba91bf072e0854539930102fe38d419281990202182c29d899d1312266c2dc874b1a8a362448b892315c61f8c08983a0981b1a7c1914b579fbe2a3c960483b846a18ca0aac19b103e055435a4797824e00b48fb883b0c151ad64ce8b1b132905560cd881f02aa00ac06f810d0bce23ec5ab81c50fe60dd43cb85b9931236244ce8547053e085c35a832102fe0c94317899b0e96351448e891712462b8c3f192cb0ef22d141cf8e8d048220042dc898a8fe723ec06f93ab0fe52d5e47d868f155e1abc0cc9257246123ee015802d1d0105560cd853b02aa23ea551c2f71ae923ee01686ad0962182c476c56f1c69207e3d5856d1836418c1ac8a6b08d2118c3078609261214ec0b0419b83360f642e7881f0f3a338246cc38b0f1d207e40f819b07b2173c007908f14aa066c1ec85cf001e423c828481f83360f642e7800f09a2303482c8c5919aa13443958f49062a223a2aac02d208d0f6640f819b0aaa003c26888ed07b21edc5948e0911b20ba46c68acd1976145c47d829d001a2344236933691f73fb447d800d00e2356a1ecc81f219e23b42aa800f0b2a2b2c4cd8d950eb2245c4908ae311964b2c1ec48ed8d46066c268872b103e433c2aa800f0b2a23b455182e91b1a0a745ab8e350c5e0d74165810727c52d5e0cd881f0aaa003c2ca90cf09a21cac4768aa316ae0a746c682e90e8e145c006845311a20ffc3188ab5059639749424b5785d24e345d44aa3a43634bc69692d11bc64b2a476c81f219e0a342aa800f0b2a066c1798d750d1e14cc00a90a3238609ec1028181133623b45518331130a3a348544aa3935626cc62e89ac91db36543ad891d122e213c57192cb13b2253c4c282b780ca0ada420c25b0d41155668b881f033613442aa884125764b042e885cd26ea4eb2420c19b09a24f6482c86a71081155668b8555103e066c2688aa316ae16542e685d120b223b25abc5551a2e2d5a2aac19b1a2e134482c86ad0e560a8442085d10b9a207c9ba819b1a2e134482c86ad0e560a8442085d10b9a207c1a68031042a003418f84530aaa1b22420c19b09a221047884d17a19e207a476cacb00620e1c10a93ad001a114c35086c511da28548548a1291db23b48548a1b141a185468b48ed941623b450c4b5783364d6c78848418b26036c9a047698f5a1da4831481f9082003c2ca8b570336207c26092df0d46005c4ce93250a660bbc6968da1125e232c4948b21125622844cd898b247a50541fc8139235213a2992cd2d1b4224bc4658929164226244cd89912792051ca0a52df96ae207c260819b1082003c2ca84d10d224bcc176899d131600541b48d2d1b4224ac46b8d8d022e060470b8a131416185496f481f83362104007859516ae4c9440f924925e71a448e8481f903e4cf46968da125e624a2992c6a516ad4c069e08320a583416400652bb88a6470c36e8f2c9083066c960899d25762d5c980898b0d46396498e89891b12210298ec9d7129a4c844c18a0b12d24c0e392925ea6032d5c72c819b0d464aec4cd9301059a21044c553018a661d1c387874490834c044df884113794c063a5899312a625b495c8bd107f2063419d886512394bb606d8d5aa57726740cd92c12575489e26892270acd4b7e32e8abea5830a6469552bb96ae262c0cd869123a239644cd8989126e25b4837d06f1af139fe268851f0a42400473f52b9933629244b64b57933a26445ab800f0b2a429449788cb187a265a94ac6ff094e26428edc2ef1751474617b8ba8a38350ac50950a59b3e261a851c68f05da0da219ac335141e19ec4b140a592da26244c880a5126d39fe406856696af066c2688c9516ae39fc3ab819b214a428c00684d120b1449e11a81aea247134428f90010abd428e5ab8e7f0eae4d6c7ef899d0b2a428a852c4d101c2223c852935b151d42ee1288202a14b174401882151fae2a7e11b8a9ea1471d5c66793cd122d41de236840a9cff066c4cd93fd09a21cac5c9c4d1053e0a840068453149e1d8c6874b5793162d5c35587c103361344395828d1cfe2e4c268872b05420a7c29980170e820034316845307d21b2471a810301b6041c2b3851d017939fe5ab86ab0f82066c268872b051a18e45c9ce7f12d92d5e35587c10336134439582a1053e1ab44e2800d142628045108a1908a650bc364859301b6159c2ca8b5726da18e4496833512d232446144b579306271478c894d00ca051c2538b5707d6145c1f446c99ac215920cdc98d03361cb40288e4f132a262c4c886c91725365e8f5892a96531edc3488b2883371b240cd872d00a2433c83b86c90336433c6cb9061933a4a544ca4d978d92429253cca79183d358606d8e3499ab411c01843fd834a476a0cdc98d0e5a01441fe819b20c2305e10b91c0973749b43bb4b73896e2e6a3d7c2152381) (q (ReplayFast.packedGroup 6 0x495c2af40858336003c0428685101e1aa42dc844909a2109a042c00f0822001c005905909a2109c0428c1684fb1bb49524085801e066c208827d20b21344340881f0fe6085c14f800b000e037c1908325224a1b14188808484fb003c0cd881f08221fcc10b829f0bee291c06f8321064a3174362837504fa266a042c12702620dd40078711002e249c29d8797010a02f2493c92704fb09f44ce4c5d89a2002c533c4270c991fce3f98cf68bef4164208ca73001e299c340819b103e17dc2dc841118ba2a3c67293f498bb4b1c556c00d08a6242a533c19b103e003c53985f70b72299c52393ab001a1abc22980310dda242a533ca73082323ec5334233804635ba0cdc233053e066c72c800f0d0a10441ba86d7042e356c52f864f01b6291c0de86a306420e24556832509a211864ce899b251a345a119c19b082239640078685046629cc7034233801e291c1c484608337066c007823314bf11443758aa8862b00bc0168396846710440cd8a730d2e1cac9af800c833710449d3800f03361a043448a5f053e002c00383150822085c55684d118ba037c19091250c8e05fc1198311035d2ab614f800f192a2ab4893930c8337104452f829f062a003c5238389155a003c52380df07120a7c1ba82170642066c67291f68337003c268844b06a2066c89286c5133a49b43bc892917a32c8495c89888337002c003819a955b32546fb4a5f8822003c52f8389155a291a52fca5f155b29cc0078681062a2ab4070800d26b63f7a556c00f0d020c54530d35b0ac1297e18a8411001e291c230c0df11f6003426c8460948f1ebc5ac8aad0c9d118664a85610ace35c423084530b26003408382a10fe34c04858431588220c5414f90f3042e298218ac69714e21cac18a8bb30ac110462088e592756003c3428a470dc2193421087f0948f003c3428a47053e1b5c5e84a479cb24eac6ad800d01b629cc583470b8842291a208ca5f001e1c2c3b4935b0d5a38d420880db1f021ca434f85668ed31da46b4c7ad1655297e0078d6914be1c2c5be8a8f001e1fcc67b8a7094bf1c2c5478fdf14be0d2c9e94b7d8f5a418a385c70b16fa2ecc9ad4b7d96fa35a40074df593b226144b5894f24be28326b4ca8f0dd63f7c3f84b7d8e162df49ad8b7d2756003c3f98fdf001a33de9638db698bb109c60bd2c725492f4632781c102f24c525bec8ed0e521ac48e248ed8d664e5a460c9cf13be28348e48dd08f5f194c833864c8e23109c553800c8e17003c38584d120b21cac150800d2316114c913470b801e1a0435587c10e2200bc36e848f001e1a043a18ad30a7e1c2c17786391ae23f0a388c6ab0f824eac36dc00f0d021d0c569853f05de18e40cd800b1c7a0ffc36d419b884e066c557448f891e122c326470b951e157c26b946525a51b7632784930ca51b6e202921323f9066ea328652819f0bbc55d400f8336033c2df800f1dfa1e7c3c586c98dde2a722fbc0250ad6297a067c19b019e17dc2dd84d10a5e14843da87410e8a39fc05887110c2117de0cd80cf0b76003c40f86b50b7614bc47691228817049c3084279a18a4c02117c6651e8d05561508b7c819f066c39681550f6a08bc067800f118225b42de85c105d237d2117c22f02aa066c3da827907120e1c0189323081509e60aa85f70dba09e2056cbd1015909e60aa85f70d4609e2205c4ab0db5096e3da86911ad2463400a422f82aa096c3d7822e86230d441888ce50e1509e6017842d182d02b60568a0484b708bc0aa86dd045e096c0aa819b1f4209e4364859519ee0dd412c8255133626743a5877b12522c844ce802f085a35141928fd70d4e102c62e4de3864a345e3a5877b1756351267bc22f005e10b40aa8279182f08543538d5b0816036c8db8c1698bb00ac01788d10d5200340d79202982f36dc468800c845f066c0aa9323182e05540cd93230e2208ba60bcc17033517de0aa85f703363174255803098bb066c9918c178f6a1b6e8868d5a8bef05540cd8fa126461fca117c155033617dc117839711f6305c904800d0d4e495c1a893f4845f066c0aa87b50bee0a6412d8fa1045e31743f986da98bb318c9ce45f784b605540cd87b50bee0be43a1492793ce275c505898312d249c44a645f782aa066c3da853b0e8109f63a59014845f0a1c112822f0635096e0aa819b0f6a1a448c68015124e16f42e0803104fa17dc1768749040617e412d87188bef05540cd8fa10f6a1a448c689270b7a1704018827d002a09e42fb827d0b8216f43488fa10f6a1d042fc871920ce31740ff829f0359112692b84488bef3cac2fb871898bb00ac017825720ce0c8c18d81ff01b60dca493c19b02aa1ed467b86c9833605543da82791f42356c88685f7893226744c6899b131626244ca899312da454420b83f90cba41ea215c00b1c7909e6351815583361cb40aa80cf118225b4215819b0e5a033c460896d05d21ee400785c11a2e005485182790bee249c12786c90791249e1e186c982ba38d22fbc399124e0f0213cc6ad156905560cd81550b7a170462e87b90d9217dc2b59257006209e49df46c9833631743dc90630d921ad268bcc1505ea057c29d8fbb0d1e005a364c19b18ba1ee4356834d0d920a646bb82e91a6649840d3916d058a009c07f83c88d93066c62e87b90d5a0d340aa8d7b002e345c36485571ac3) (ReplayFast.packedGroup 6 0x33da473cd7d0996363490c842d11ce0032458c1ad0f3e1e744cb801514be02343cb84cb116232b43c986c51702357c0158d6f24e6366c4d189ab1352198c5284d9ba4f61d3c19592b5123a213c4b688bb08b22b0402b818109fe1cf41169035022d35be004800b0546364a6afca5f1abb3d249534b81811a0bb45c08793011a3d246a4c03120ce42ea656c375195a2fd449187e312da0cec6b98936995b023426582ed153e2e06015822d1b1a071a54fd219072a2d648364a5f835a1e743ca879f0b9e266c52f899080df01bc27f4a7f8a72132c7dc807b05de4f5252fc995132e263420b89278b2a3a92458c997066a261c41c89910d93247c64884a7199a254a0d6c6c9035920c663585f0835b1e5c26581ad0f1e1e2c3788395025a156e34d856686df49ec48e884f14be25b20d6c5d30baa44f42df879710622e4c2ea816711620dbc1b5801509961e241ca81ad04aa093c39588ff0d42249c71a855b008e042a0d6c7890f2e17541ca883124322d6412a824f002a29fc1b78a9f002a0dbc4188b81035a07ea5c0c01506de20c439f81ad03fd2a7e45884cb0e8a0b345e884ff00ae266c541ca83133e410c4b84a8397ea49ec48e884f1fa625b253fc4cb0e5623fc5e8916102ee3e0c27c4a518c2a294235ec417094e1af2418c8310d934ff454186c914fe1e2a418c79706de2a7c26588310a721d0434a862d195920c6458896d1336132c17c87430d2a18b4a1b850100ae26246c49043130d0dbe1b78b8110610dbe2e7836f0f152e063cb9219099636342168b8119ef239c9224b8189962e048aa91aa9703132c6c687970baa1e241ca825511fe2f44468939500192a7e9b086d9174e17542df8a9f0d2243049824a9f9c9e2e9c2df86a30db21e341ba86a50f2e132c5c082550d52356c2b88bd10aa613e429c8989133626544c98a9f188b20e44c34a9f923a2a7c46b8933188a24d25fad2b51ed225ba5e8ce0f0d412e4e29c8ed697032a843c685d507292a7e6c489230fc6261c480899094bf0cec15849278d1e428c8b082a2903f174c5b047978f421e5c65580310ba641ca3f9c6651b351e5e3d085d51f2d0e1637683848ed3109c3d74711955e38f40d4802508091c2e3d587408dc7123c1f187ae8db71b6c007436d89ae114c84242798dda1a82070c00f02aa03842ea83931a7107ae0058031084e1bd46d440e182aa03842e98f2881c30554007860101c209e45c9800f0d0207ac070800f02aa18040188155001e1bcc539800d0e16334c1b640e1801e055430084d901c2496a300c391218509e613c803114be003a13cc155001e003413c83ff948e430c01842798de6108432641eb82aa4aa40074155810a05542e0800f03d61a140cd85d11a9204d406f802b0dae44b478b4155801e02140f586850bfe05545f4803082ab066c00781eb0d0a1edc04285ff0f5e09e42f18423148e1c440aa800c84f317fc98886e304fe2f846318601277d07ae042827901be04d48968a73010a09e409a80df225a003c0cd87690b8207ac340872b0542249a0f5c085033609e409a80df225a292c09481330ba2170400787970e560a84006845304ca07ac1ee86331c7a38d467282f31f020efc34e8d5e83d71da432991fd07d20bcc1ff8d75069a164c29f83bf020e07ac05d4797810a09e42e8819b001e04d43b485c1005a1e5c21383e3103d1e5e04282790b8217440cd813501be44b400787690266165432686c513161e5c00682a100aa357402b832514e20cfc4f48a030fe6286a538ca1913ce28043f9cb97183d0cfe3a5833e8ab32e0461e4279810a003c13c84d709b213442ac800d14be178a2acc55909a2135c394800f0b7a1fcc53945f9844e0c8213cc19b219e021400785f914e21a0413c8a9f1727297c0184a9f801e02140cd90cf0bf229c434082790062433c34082790d121122538c5ff0f5e2a7c2f145f9801e433c2de85f90d0209e401845f98b7a291c67b85bd0bf111260e1930e83370214007819b0d0a17fc2248be90062037c5fa4449801e02140cd86850bfe39642ca8a73192a203c20684490ba229c44f48e7b138e261451085091a8e3da2538d26d14e12cf65ce869694e32f444558697931a47a42844449948e1124018415584ae05522ffc491092a19320cdc085001e066c2ff800b053e1cac69585591add17fe34b8a710bfe1a5c0cd8b9301be00345d98b3c9ae3278c8f3850897271cac0428cd527fa2e4c2f146db88da4ce22ffc19b010a003c2ff872909ae13442ac86db1adf1fcc5fac13522591fce0188211064609742138da88db729cc2ffd059001e32540cd80850bfe1a0436d82790fe600c254fc42324d11b6e00785ff0d02066c042931104f31bb410a86a10ab6114c54f82788bff066c042800f0bfe1f045fa872b054231742e886da98bb178c8c587ae97eb17fc0cd8085001e2fd42f187af148e4eb48c54bf58bfe325404287f381be1fcc493c00d08a6207e9ad82648fe704cc09a8bf48f2f114c468934b04c91c462f1917d0f5d17fe007819b010a170452385f988924c422fbc53b1545112637682150d42055499f425184a2093432743118bf217fc3a0425784a6095c327419b810a003c017930f092212543268689206e00bc016872914e615647f74085801e066c18880848823109484d431194be114437590ef14e6))) (q (ReplayFast.packedGroup 6 0x18547e8875886c700b42289084869713ec3c942fb942625f474d89aa83534a7c4b6416d853a0b12091c3652205038e22e85ea8157264449b80ab131103760b689990352132c1a5856901ba35cc49386a3245503760d4834b0996037407181230ad20bec0d48fdf160a4c4c71a863101b2457c7bc42fb83521abc8a941238d5e5102071c34b099606a42b4855f0246037407182fb149a112c4cd89950cce1cbc4838b21096238d48ee92b6824706a41a58569099629345828c591db50376265834b0ad206a47ef8b05098603740068d8d03520d2c2658569149a157c22584b1160a130c091860b0a6e3f7c9398362898706a41a584cb0ad2130c6af434b86961a8c0d484cb18024e646b9c56101aa356a600c34b180206a49cc922a9abf3f7c9399312980306a4493c6a922a523fe33389948aab3f7c2b0842902562b6a1b1c4cb1ba90d6e4ee92cf13f10d2e1a5835b01c626544cd866728710d6e0d484cb0ae615841ad80d5149d0d2e0d491530d660d8c1c5834b1a6e15521b1c1a922a61acc1b1816d0f8a06a48a986b311fe1bbc85048ff83521e441c993d700610d8e62c80e3132a199ca1c802b035231644cd835b899615cca1d8fdf0d5649ca0d4c35b0b7e174c071816d03522a0447f8a1703f20d8a47fc16d035216fc4ff80e31422173c4f2841706b644dc4938a1c91f32c8448a41a986b605b42df80e30baa174c0d481f906c600c20d4c5d50ba600c42ca85bf06b623e43338c59035223fc3978907164224544d38c3f135923fe397890f11964cbc50048f98b7e038c2ca8d5e874f1c94185435b82da16fc1d380e311f228446b99229135e1a9450e93990b9e1654265835b26a20fac47f435b942235cc4d7898118020d6a6b9c65d0d462822600c3eb135e284447fc6a32422282454486150c450d6e147874f13ca105c47f8a090c2a19745e2835b24222a24605435b9ab648440758a890c4a063c1ad48f991f2199c3978989120e2c841d386a513363a0c62248f981c626521d3c16d133216fc2ca80e3074e3a0c4ca866718021cbc4838b21280a30fc97243a79d0616fc2e7859501c605b46b983a70a861aac47c43a781c616542e785bf1abe361c1f583a69b0f384c7894d738ae6132c9428f1307d6357c1d3c667074d357e4fd8c3f141d357650289df0cce2e42633c01701752fd609f87d097b301ec1654b87981e2a6488748ff8996218c27c854300f21ae21b1c6e70f4a09fc98241eb85d63eb20d4c79b06c5038e0f586a301c607ac26585cf1a7206a48aa92732732504c69c41eb81c606a42e788ff170e15a40f54b879a72132c5268561282604b43168a4691ff038c2e78d39035245542659273170e15a493b8b050a5204c4a1341a98dd2173c30093d72839038e26580e30ad216fc5828a4d1fbe34e4096842716b24192071c0e3286e2f640d48d3922aa1ba42658a4d2826109c316864c8353132c39586e90ba6175447f81a91b0e109c952862d008e218a071c6e917b2132c0718d390f1645549398b8724fa109c387864c970f34e4a0981eb8dd21e2c69c816d0ae215cc8778ca928521f12071c6e917b205b42e985d5150223fc0f58c67093a2ab40718b86955b2ab4229842720ca2d643878ecc955b09e438782551d9907ae2e985d503d61ba447f8a8117b205b42658d5d084e2fd400484531b3a2ab26aed31f0f5d2fd621383dd17ea3eca688cbed0e6533de3368a08995b28643358a0a99531bd486184fb8f160e343e242fb8f323442071c01709960024371864d250a15941ee84fb01c6012c9a882fb0a8603dc05d44a189423872633c7a51f2506a62e985d503d606a42008b869803286461f8a0097eb132c7d283dd07c64a147894bd98dd2316454093d7240234e2555c979182225fa541c40124d11e5e0a98ca8835316fc2ea85d302da20ec31987af22fe06a45408aab047706fc8cb4145950626445fa891712460dbc42c87e312da0cec6b98145127105b60b6879709962f6463385cf15663564212842320d61e543ce86e90e5634e47c78d0b16b2291c86386811336265c32b823b13112f660b6879709961ba42618c010ba617545ec803124264cac4498bd098031ba469c8a9f22aa109c832864d23e2096478a4bd9898605b4265872b0dd2174c2ea88ff03d614049428047267d130e265872b20b2316415084c3001a2a047404b878ba617543b44b8187c6193254fc6f30829297e3ce8cea94a31b7c55048e7859e24ca458c539154506b646b8b4082db06b43ca816d099641642aac55518b200c4261c5d30dde4f5a0b2c16501fe040c27e442d894e23142f9435b8fda061c261423b932225b44c98953094e2f644778ccc82db297c1ad87971312261c0b68a5f035a1e7c3cb879d0f2a29fc4b6899b1322027c4cb8995094e38644c6416d94be0d6c2164145867646249bd8b87028a05b401b823a8ab719bc456442d835a1e54216899a89e348647a4442d8f2e26240d6879f1322005452f808d035a1e5c26588b1085a13c43c988e7286a156a473ca5f0f2e06b40468015116210b46ae84f189e204b4357936889e34864265839516b22a7c127873d03fe068c9b48571242910b621681ad14be02343cb84cb12da0be43a388e70de21bbc01894350ac24da4278883a91cf1e743cb879306ea3002216c797099636344738f49085a) (q (ReplayFast.packedGroup 6 0x7be5768c27131503c635280f10dd22894397890d11c61b144ca92cf132503c630e80f10d561a94512872f121a22244c889950b9e265a078c6ab0c3a12dc03485d51bfe0144239839522aa0dd435289891322265c4c389930cd61cbc483890512222bb45cc87e31bca07bc327864d081a37442cf80f1144e28a40de92e281e3043407887d102860e941cf896d028e0c949718937053618da0f7c61d00d21a9423985d522aa265c4c9866b0e5e241c57684b7084e01a46ff805108e60e548aa906503de1a9434c41ef824e03740f781bd03e214f4a1992e3288d18de8d584d928ca4f7416445d580d21e4a239c06901ba11cc82886ef08a22aa4539920d0ace420c06d8c228b2711bc2c945d38dde174c3c5447380a201a423986ef153a00c447d80df225a00345d98a8e88e701a402884730f1600c42e9c45115521d8c906441b8dbe1e943c5437988360de224fc7010dfe3c143e8447387261e4a1bcc59f1ba10db61fc8bb880bb363c02e896686970abc50b83458ce2281a157c67719ed08761fc8a08831327341fc89f880a301a406e8051001e038486186f504aa2a84669878b031213441ff86a10d021ce49ad84630d8614842b0802121010626034802b01ba014400786f501c2430c12c8189005e127a028c999043a1bc403486a30f160abc4ca8345120e2c840348c5900a2087481683079a4e261a157c70f07fd087603486f1069601461b6806918b2174c10e86ab144a014430e84d106f20c1c157437989a21aac6ff8a4f01d61cac6c6828d132a289c4c48731120e213446a896d13260c9c77b937086db31644c3405180a22632183c6f108e61e2a157c02b06da003210ec0690ba61bc46ff8c5900a208e406e90c307fe1e2c1ba825922aa195452786570652003420680eb0af21aac0b4898d09a234ac6c68561051a1cbc062890711aa216c10e89d3135a27044bf8a331abd0876513872f120e24443f1890f119624344448c9110b60abc4c5821d137632344de421d843a0c1c2ea83791ce636cc7f085ea8bab32344bd430793f225e45198c1c855f26844d38c8d1351014606e85050baa0abc62c8050855f0abc35183068c37199c3974307860e175462c89951336265c6b38a30855f17540348c59060e0abc81684c3932a266c26189890e5e241c1fdcb2118890d166078992855f18742ea8c59060e08e4512872f120e2bb459091c1133626443b08f03132612dc39789051732243c465890d11c6241c59088d50c2a0fec568861b132e088e30a83fb1682242415782230e9e0d1230dce3917be296a2eac3070a0a01a4654802b005e2ab41ff430780d20c1c2e9c6e715350c1e355899701ba1414183861d18b201445128991132a1cbc48688890b9f44044c9449f884e4192183c6f500d2430c12c802b0c020624183432989b211ca183c02f0a0a1bd412c9132843b0ca41cf821d060d062600481890ca911ce527876326f9062626b83e3210901a6540847301ba16542e785d30baa08e462c86f100d2003c0c4861b1d9a1e843ca861d093e26244cb899107b620e224fc9a7135a267c4d18637081a37444558b9d15da2c84463849f1ae518de4d688930f5e26a432b83f9213e30f2239c06901ba003c0c48ecd0f2a266a0fcc6890709062606e800f0de2174c2e7825904aa419484986a080d3173c4c6861d18b2173c06e818900a201a46ff838d0de216544c884730f4a09fc0fc8c630e320dc424c82cd0e6638bc4874473873608e44cd89870e9e43a4050c907120a243c5a38aed1732232c65a8c1f1ba239a42f585ed08e602820c4c9990de2062439787330cae0e1412b8dc70d42155c22991aa831301a46ff8c59120e2c84a07406981ba173c0c486790b2a3164028898b131a26244c389951b3a2cc439787330c6e0b4c0344b319662241a6cecdd111562cc65908b309ae7269c4d88c2701c636743b046798d4a062433c86ab144919e630e8189131219e42e7898d081a03742ca85cf04723164028872f120a2e644c389110fc6241c42688d50de217542e98991132a106c6b986ab1326185431183eb11a24b8c6c6913b0aae1a826b9ce6924f6289c4b68327039a0acc1bc8ec119b119e606e85950b9e316402881db8e5e24145cc8696831306244cc81db081a1a9424e8c590b9e165430e8d7309f728ac39941db8baa174c2e78aad101d062606e85cf18b217542e9859503121f147668259148e419432b840d03b61cbc4f289c313aa26bc50e84b70a120cac6a3876083b7241c6b98b21136a275c41c89a08313266437881890e5e195c1c282570c9e13ec35081c12701062630e8997120a2e6406e85cf0baa174c2ca81db0cae19e43d7838503121034284895a83b724145cc80dd0b9e16540ed825920ca23de206869683b7173c766898d120a2e643788c590baa174c2ca8dd1081a36a4832929914e606c41298a4f0d420084355876508a6401439592a524b20a744c4890d0fbe241c42681db132625b447b895283b7255484581da8c3b03744c5437187820f1c1a68ab5046e04041b840699322266c03489868223187403440a18222028443f4d9d904a2f7c19e8a5a9b37199c3388a049ae7241c4828b2117323744a044bf5894e104c6088bf50be1357e5fb8a0698034d0c4e943ff805600bc1ff492781b2373227dcdcb0e65130e32d899288bb) (ReplayFast.packedGroup 6 0x16162c292ea95c334344c8458596ae248a03fc1330a3d011e2958ae90f2a1eac59891d115d62b84355807f0b0a15cc29584c90e562fc42ff85e10266148c211840709fe011c8c94bf18a5613246ac8ab308460134203919280ff1aac59891d10a562bac2648fa719c62b441ee840700463ff403f4ad18992148c28f813315a12b863558ae097672b6c8724ba394d64c5a570cb3123a214ac5758ae096af1f8c4c8896d126e26245d1898695c314ac570804296632cc45a08d031f4e338c03c8de6968300845274b3195d22cc43b18fa696631a243478ae195c20762586d297004d076629584c903b12ba629584c91c921d145c9868f0d120bb40218ae103b307645594ae18a5613245688adb805a04cc5bf8d5895a3439404b84fd001216142034043899213fc8c9804300122acc96c852280df14e4267806e924b24943b5422191062e647b141cb831a19bc2db4191957a1c0480e822103960642556c97b13da27e425c9078953f1a243a142639852318468a4141873e0e841318140908339dc4204a9ba3c623065ce8b471ae232644604a8f8e520fa2540c79b071e0f0a530c99113e628744f2859714ab39c469d4a4d97e21cba519c4d30a4517762ee80510bc5259e0d08116922b11bc2c548ed8bae45e2199c0510665207e7a789ca9037138c3e2c4b9096e276a373c1e30ca519e648e88a1236118de017802b04f6080c5ac83be8c3b2ad48ce80268bab2d5c4f445d3801202721bbc26306ee397a2e7c489092a18422dfc19f0b271334267800c8b1b0ba46d845819162005c2aac07d05de14e488480c289e316041b240918122462c32a44c385ee3c82239c299058a3ec403e90cc876b1a0436e9132875b1ca42e28ae8872b0cec1378f31073d0dbe9c1898686c705ec39486dd0c9e1bb434d826500610c1e3c18785026d087602886a102fa369486c802f005644d20a5c51f0a46175c2ec804d001a00c43788d82828b1bbc374842881bb27641fc8a0c818308744ea405181ba030400792a900a103064cc80510b7e05148398145018201442df9007132d03060a280510b7e330c18380c1029632ac8b38030860f4144060c0510b7e03043c7803100a215b4783869b23ed051602887a7028a00b40178307072a3d22183c4510dde01442df8aa914e616e42b393b324c9052e4cd8989130e26548b28a30828b01443d1899700a21e9c3cc9051133626244c39165005103b608780ed0295030602885bf1e0e09743c740a5a49e355a046c193057101a6921896e80a303740348051011a003c07080a51a721ba41ba91550f161e840609087028a13442c691ab0a420604299898924f60c1c4c5836310720dbc45d896c86c743ac4b7430793ae280490f89b0828b0374046800f0dd2030444980e100d234e48aa8307084d0306046806901ba003c374878b0f4234e452880a501c2014472380c109a22982060c0a501ba0234034800f0dd21e2c3d080e11a7245541ba8a5100a2151c1839087072a109c09390650c9a1a2439c873b1e2a40e400b80c1000e05cc8a78cfb089649ec99086c3043626246c48144860f0374070800f103e1e8454f42238d1230820f7d25325e903d61f1842681e3275c4e989cf180219b476140a581ba023400780690dd2334a046c99900d2029404680f501e2134406e888f149a0d8c06c859281eb03c4052806901ea1bbc3518cda81eb03c4052808d01ba223c9768a5481e30294046806900a2223c7a485d31bfe391a052c08d00d2014401880a5212203c407a830709a2024c56d938f085103d604680a500d2014401880f101ea0e3c11181ee860f03742a2945483df134406e935b0aa903d6078806900a2023401880a5212207bc2e740f180d2014404684d1006202948488d3922aa0e3c8d58306814b01a4028808d006203c407a80a503df4554098842915b5029635580f500d21a9451280dd011a37fc02880f1006207bc8768b0d08a6021c0498ad923fe243c40d80a5131507be07a86a5144a023469886c5081a26549b38ae081eb01a4028808d09a200c469c92930ec642e2078c4d111d902364cc898d00d211cc26184f10dde01443c58f4907660ec41d6808d08a2037407890ef0d423dcc73b90d903fa3ebc6e387330c66241c1f581ee81e311cc07884c300d213c41cd83ad0dde1e2c3d2899b144a1cbc4838aed1642470430e891501e90eb6034847301e2130c27884510dde00b406e80511a72207c20d90ef0d4250941d883ad076a3dcc73b90d914ca009c3279197000e05f492c853d002e0d8c04e8af10e66030425a944889870144261942908e603c4261899b00d201442ea8223130e1d3c52090e88bab50a469c44c3898603c423980690c6e02342e79155130e26242ea82cd144e3ebc971463781e2130c03486e90f161a8c3e245cf8f263ccc3c744c381e211cc2e784c3216a11cc07885cf098601a4111863713ce268c33c89de8c6f173c078806908e6130c1118a250e5e241c59091c115da18741cd80f5248e18da33cc74f1212265a31bc0f1133503d64d880f5183d088e3d292b081eb26a460789071642235432d8761135a03d411145d596621cca2e7c0f108e601440348d390dd200c43c5838f22aa1f143878427101d0c1e5138733120e2c84183441582f2070a078c06908e603c43778dff082903c64c686ab01e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26f21bbc35301520bbc3518685129e251449f890100a21e7448e89411c9222846d7424d86a602a417782ed0d0a2b341bb894f00a21e7436f8941097e240448e8921173a232c28485eb081a12643289181049a1c62480c0a905de0d4c4a7868519a21d5c56693c905322e9c407872b07ca3e921bbc685159a2624282835301520bb45f18685159a051c2f688c5164220e44ce89870f3a1b7c98c83770f1923f6010858e8c531dec3bb8da106ea1b1414c8db70943364c92243538d0a2b3405482ed0eae1db456c862909422f8c48088fd17d2002c14c876d192a13246598e0502f20d4c01684270c9a1b146868325067d0d4e0bc8299072e34f4191835301c924062678c9491fb02a417687570eda2b6400684cd192a18a6054874b05de0b345f18685159a26443ac898712461f8c49b876d19ee24044c442098e96385a054cbe30d461a145668a5f14fa23f41048ba5132218a46df8b3923b6262c5aa859b128226e405489a496ab271c4fb89b30972331c41c4629983213443428b5481531a8c47e86851072248c3f1891d1142235c195837b14be2f8c4c891db002a262c0a383a304c202a44c9820507f2060427087210c5130664c68be314be082493a899097bb12e45b24ba5841223f452f8eb117c603845ee8dbe967328842cd89f4841329f447e86851d622f8c5668b39041227344da89d71392476c49e81470bda2314590883917ba2682104cb390d4629f447e868514be2f8c5668ba5041226ec50189dd1832425c4d34c1997ba3ac2104c685159a1a8c5f18a5f14fa23f459c8ba50412271c4f491db129e03740a385ed118e23144508b2109c220e425c89b301c227da104c685159a1a8c5f18a5f14fa23f459c8ba504122e6e4508b9a97bb1a144078515192908263428acd0d462f8c52f8a7d11fa2ce45d2820913be2f7407083f923612f764db9097134508263428acd0d462f8c52f8a7d11fa2ce45d2874b23b608242748bdd00ae24a4590875d064a0b1414d829d2316203a104c209053203841fc89bd128a27b40a38f090bda015c80d88c484130fe44de8945041248f25eec4e109723684070898e974b28044e28a2113ce476c4a68cb5028e17b446388c311422b8c2708def097226c407089f496731a8c53e88fd0d0a2ce44eb8cb5184e22745cc8fc11ba12ce628286a314fa23f43428a5f159a2ce44ec80dd191a309c0708b579142435c5d24b3997c623f44c88b39123a24844508b9d11963a844c54b398d0a2b3435188fd1672203c2068b57247a425c4da8dd107f22e0682988aa96af14144d489a123ca30d259cc74b0eba0c9459c8299058a01dc6ad4b3997c626443428acd13121a8c52f8a7d11fa266c28291e9133a24dc3a58b3891fb2f8c4c88eb10a56297c47e9275131923f653e8a5f133626743428acd201a23f4945874b0d0a2b3446288c316422b8c6d082990eba0c946c98b5691fb3ac4295900d0d0a29f452f8be3159a23f45c04b9b923a333a5c0c99d1322263c4c68dbf097e26245ee8b9d0a1210345cd892f11962e025cdcb9b0d8a19325eec8c7170317b40a3893691fb3ac43428be30d462e0436b84cb11fa4684265852b0016193432783dd0842154c5ee85dd257e0a649264bdd8056070a5c0ceb10a561a1436b8a679702123c5334b55901e17e621191aa8983135c26c800d037a3812250c4cb19290dde55091810726121c2ee41e180163812054cb5515b229f416686a30bf2130434291db17c62b3461c80a912be250c4e689f913d6062425c80110cea2d9445188891f8210e2054c9371316263c25c814719ee02a42cd85ed118e22846f884e0815325ac4d98bdd01ba004427088a3114e2bb43ef8889103a1f8c4628e5b1d160ddc0f080a909412b665aa86a3183a2b6486b899b183227644fb84b90eb2331e4ec891d114203742704c198d461a148ed8acd183230e649d89bd12ae26d44dc84b9101e1034008867507f233ca60cc68523b624dc5f1814715c22f962f687db11892b663428b5517ca2b625b2c9cd031213825aacbe3132226343428acd0d462d540708be31b7e17e44c490d70f8a30e44c589931336263c6638b6518320fe4718824906fe11dc61387f711423aac48e939a98731a1435189d901ba309c44e8c39101d331e4958b9d0f8a1a146634b39931a051c2f688c315c6231459088c71142264c4c5899d13362ce46f28e391ea62d922fcc2990f523e7c1aa8b4924a603f42fc4b55a3d22d5260ecbe313212d565f186a30d0a2b345aa82ef14fa30746468a20983b30744c88d2d19ee16845b2892b173a331e7e08508983b277c4e48cc728112d565f186a30d0a2b3429f8b55183a3ac41668d2513ce24fc4f489b71bd6268a692cfc1131633dc4cd8d95191a16845b28acf1ba1323606e89c7136647345b6883897c71a143da8c21191a002c5f183e30dae193c0e182570d41345673d80510f8932a64c48fb71335323634287b518422b345818ca919193436190831b025a3caa67dc375063633da654c42722d600bc6544c8d8d0a203a3e2cc8d0f8a272267bd345130d32d61fc8a0a99531b848c04c8d8f8a3492631c4bf131d316649f89dd185a26da5f0c25117c1311626a8c849847171c2978520983b1d043da899097e31a445754b5785da450c90b82c4966307645bf802d21c92ba682192b308b1) (ReplayFast.packedGroup 6 0x471c740d0d7120e24145908ae30eb244444f34bc79afa0afc14d807d149e01ec03a82e5001a3a6c7408bc69d631a6c3264e9b88da2f1e0138015178d3a061c28729004a118c7c583e90c9600541004d7d9d0235f41c28e9b21fe3a8617290f724a248ec36186d71f153a6e74082e521ee1aac5278df90d62340c5e682cb285a11cc394829d001a3dcc28083dd17a2194c37581e320ce053c745c10b025a0efa740c2e521ee3a2c7408e9b226e293c6fc86b11a060b2c085847303ea0efc09683989d371a0c34382e521ee3c8c361846d0a0235f66be8729099a442c9504e8b8d061a1c17290f7005e1bb40df8e8b1e461b0c2368501099a13248994e8ba1ee1ac46818bcd0e52195477185009d031a1c34486831d020b9401886eb1d16293c6fc8f71179a03dca168b43053a00342278da49d171a0c34382e521ee3c8c3618f8b08da4a842808e83832e164a740c2e521ee055c0a78153149e1874791846d1cf7140c28084c90a852bee57d8d3a9ce303748e64e5981aa1592727c53b1e7938e682d892a8f033b143c08a42911f223c22885cd09a2157c07e86eb119a356c5278f229c5f1b843d28cc3204e1234987914d154923764f389db127e25d44ad874d14923d1446e4c5193e2278c4bf894913fa28642cb81470e9a314270ec9cf0cd6274a112c2250511323664686089abf01ec29b8d5e973f16ac5cf8f509c331d4c3aa89c700a226e270bce770d413856338872e98bb157c13285fb18b9380e2b894009bef1ddc124877a9be31a1434481ce9ac71a3c7a64ca3a2ce1e7c6558b55806217248394b37801e263c4ca866313161be44ce86c716aa26446b189930d6a2cdc30a852f194626326b1c98b001e263c5aa89910f7226743a8899518fa26343558e091dda266c49b896d00ca41c47844b55894e2d52651c4b9194530ee2e380968b07505c2334359965a160c1ac876a966f264c3d587410e8a338434a893705da153c4b64b35933a3df44c64a798cf61f7c4448c311ac610e2314c5ab0c511f864cb89930cb226522a7ce4d0f5624941928d7119ce153c42987e11c291ea6297870a8a9f153c4c446bfa4321e3424a878e87fb03a40b3810a85830ba457b422b88da13e20f7c40709fd014e02982991ffe08aa029c2c103de1e543d687ab1c061afc0298a7906ea27a44ed87511b7e316459b88c280a7380c49f81ef0f5a26dc16087a913c61eac4ee87951b7e08ac14c835507fa256c642805318b22d0c467837523f11afe0f787ad1312380c0f787ab0f2a08ac1608dbf133a00243d486bf06ea46ac0298b34858308ac004800703de1e540aa84cb058129e6115800705320d5459a8045246a3db235fc991131e3d4449788cb0bda051c77d8948845707bc3ca8e0305320d5411586bf058a015c5eb83211686085c006837501c21cac269898d133a262c4c78a791ea11afe0f786ab045603843d487950f5a1eac701829906aa0a94176873b0d7e0b2497a8bd701d60c849808b430d3a085c0e183750e56193c00684b509a626745e989951b7e30ec965877f0ea21b1c4f84c3b925624b446b88a1173a32444c98997255630ec6f286c703211afe14c8355046a089c0d58d35064234346fb800b025a008c1cb86a1005e1152115c22b03de0d546f88b2d0d7e01f42398f410e7a18c42814df1845637c452786b100fa40626f8c1ef06aa1cf46f84875928e283c43a89fa9c0f13e427e846d144508ae3b181ef86aa1dac11581ef00a215cc0aa422b86aa1dac3558299000e293c01081071ed907be1aa876b08de1aac14c8f6f0456340c01381ef020e05d47b64e0385320d5417793dd058937de14c83551bed37fe2538e3098d331a44f04df7a25634d26f8c6b108e5379e03e8a4e9bab30f45c18ce89b9b38141f286529b9718bc9c54daf8b3637ba052c5c5014916e610785b89b53038c2704d9d81121f2a6c7c011113518fe391829105261f3c72187fb0da618fa63ac4bf0b56152c63a85089ae708940ff4d7194da249263ec4bf0ea216ac63e4d67918e22846a84d5f8afa13f261bd183186d34f669e874481530bb40544869882e3efc4344d3d8e8e1a443e04d31892239fa693c1090b21349665a885f13e90a1e9828287230133e667c8be08a3b147409987ae99e7018c271407f85362fac8c5807e920314ac177855500f6240405f80c30f5a3baa446c4a70cde404c72d888d110e1f8c47791470eea3cea676c89321c2194a663c6090c223236081816098df31bc3974c39899a10046728500986b1d3460c4c1d8b42165c60cc99d17d301444c74ba58a5613447d384fd03b22cc487285d119052d564ce87f30b362b66717892e959b24dc4c889531b1210ca3f9c995133a1b1c2cd87510eed088611087f294ff1e8431dccab20ea3e62219c26f0cc6129c00881470be6231c4648837110e3244618843b0c7610ca53ec74b0d8e198c51f85a10e4231f251fcfcf1721240626485390aaa29fc8cc8fb908d6163a257cccf147e33721bbc5b728b10d4e29a8ed8849b2f8c4c88353049a1654528899c850f12bc0128286849b0d4c3ab80a905da1a14566824d06ee240456c89c713d213240a385ed118a2c8441c8c951365240612680510f3a240494989da92031a1456686a317c602a4177824d06ee34ec3ce8051123a248445088cb0bda31640a38e4919da)) (q (ReplayFast.packedGroup 6 0x316c06e41e385ca04ac04881e30c9e0b0c1f18421001601fc17282990d4223346d28a330c9209ec99441e382560f8c00581bf20760a646d2412b812201b403a807f073238d483b82e502561bac0f38655037a00342278a8f058504ae048806d00ae01d403f83991c6a41dc172812b0c9a195432b8689037e06f40f681f1001a0ca4018943111a20dd41c48153071e0f243de85310f8a05b40f189d5139626848a0872e83c71f140b690d715323a04397416d943a275c65a8bb88257024403a807f073238d483b86c50d361ba4376803105ca04ac1618729151e46aa095c15300da015c1728181032e0afc006872b1fda12d486d84d302560efc1ba81e302da30546df80f114e241c427141e386ea0604344816d918223da095c1f50dcd039e1c4831a81230b94165812b02a602448c181e6812304ac0a9815f02720b9403f83990c3a118c16581811c6a43dc791942d00ea024401786eb084210942488f8b0d4200346b68f6d043229843e288f719b60abc3978fd501b90246a1682e500622a04376827b037e07e413c821507821ef40288d3901ce17748c584d501224a1a095c2e500fe0e6430e84630596060471a90f71e4601d483b816d04f607d40f181f30c9e194c36e80bb01861b14374869d081a00c404392cd0a3204c409590d7063e13cc21a8bc71b7e1ddc801899a89e71f1486b88f713162a64157872f18563b120b6c2e502da13ca0f3c64d03ce195254cccc914112a065198279006113ce17283bf285a13cc1624a33a1b209549aa48f7943a282c4eb8cad0e5e2a6431544f3801a0dd414c8cb1151e4364206918b0d421f1436286450dd2435c2798c1511ee23044fa8a210b56279a47bd0d70bbe23069ae80dd9436287c4ec80dd1915177e50e8a21195a3152279d0d7178e36fc3bb935d01e224ac4508d248733008c010835d00ee46d4361407f85ca0d7c03f86b1149e1acc0ac8077235e0b2ca168299053a0034279879b0ec6042c2ef83bf223604b41cc80e908a609e22efc27b03ea07cc371812b017513ce1e483c304f607d40f98ef10dc50ca60df81ed0f2e00c203fc35f05ca0ca42ef84f300ea01fc194835f05ca230487b82cb236a0b14a16829916f2003423793e11a0218740818b0b07920f0c13d81f503c60dd467f86e30ca62a042068dbf13322a6c4ce48c1865201d48bd8b7880ff0ca4279835f00ea230447b807f124a151247bc32906be01d41728b7908de45ec165942d0c3a462c081865303c60f22460c32906be0b942efc29d179a0b0c0388235004e11bc5bc432989e601d43d988c10a8a0ca4622807f86be0b9403f85df0586065c006918b1465177e394829b2316148a03fc35f05ca025c0988125077e07d4161872900fd0ca63cd84f300ea230434187b30f620d7c17283290bbe36fc34182cb058a079c14c8999133a2e7c6e1890515c62e643bb86c511ee19522efc05716750ca646087630f661e6c1af82e527d2065c0f38a730ec6177c2af8453065200322efc5df0e564c3c14e8031001a114c1324b3b93321f145cf890715da138c4c548c191821d8c1af82e5149e2cec0388c4105861cac0cb91849883293c3b18b3b01fe01c402b83850d561ecc3d8879b09e60d7c03a82e50e520a6c14c82bf001a462c9f386e30c9a1b1434d83e907d6337c1df82611afa23bc495899318822b8450d8e1d143d31063628c411b5a286c70ec66b0e0136b66e187769883287c86f8c409afb22846be84e913a935f65a388a10e5e13a470e4cdf826a337a59dc385149e0d7c17282cb058a50b414c829d001a462c3718653029e078c74548c18ec61ecc3d8879b09e60d7c03a82e5149e1aac1c28b3b05960b14a168299053a0034371814f021604b406a83bf1b7e26640f1899d0ca6193c6e1840d0d8a23047f24b3b89e61aac1c28a4f0f361d8c3d987b105ca03e403880ff16761ca414d8299057e003404c93e70bb636fc4cc899d1b861b8c09b83750ef632664958b47173f265c64c89928dc700c43718e529677293c07f807101f21aac3d984f30f361ec41af82e505861cac0cb8a73001a36fc1f2864d0ca61a740f18321077e26641578375133a1cbc6e18b3a89e71a24586407589e620543588074961b1eb458b43b98f66055c85983c2875712fc5cf407589e62054236846f00ea32041728d7d064a2c340de8197207a05fc74d869d218e1cac265801503f60ee41d58ecd1b593a6e343828503f901d603a84cf0a01379e17286891d5e2c5a6d6d0d713320abc6c9c72f120e2c843ad899a9afb13cc17282c5058601d40cb8b0d961a00325e3cdbf1436280c5108ea513d12c362798d92868b1cbc157c2af068920561728db1156a2c32279cbc709e620546f38d7c902b1a0c23684070d0e3e2448d8d7d0c8e01ec00a881489e71a2414e829b0e5213cc012846308de140403d82bf002a36b43248a8f0019192617286490c8a07ec13d8f8a9b5b0a7414d8729001a2de41f487b323164d42279cab50d121a1c32b829d05360b946be807d00f6293c0138015050220540df8649001a2344547844f006213cc76d8e9b071e34e48b38dad077d3a6e39484f91d3614a43de4edb8792049c1b84e9b8e520a649a88157077e0dd44cc872f120a2b8c74d8ec593ce268c8a089da9d3726747a8898e89e713cc2c7815722ce0efc1ba81351906) (q (ReplayFast.packedGroup 6 0x1e5440d4dff853a462c8714def9d9a330c09a86bf0bb9137e352853509be1d1264fc417193e2fca6f3c5ab131d05b60b689ca9bbb27bc25c89d09b9724f425c894095a3147c2918ad1026636e687284fe9b5b318c4c64d7d92b62fcc4b14d7393262bd64b689531316497c49b495592de26844d48af512a935b63c681350f1535ae4f788e9139523de0a988f7139d3526633853e93db27842d589ee83af075c4f64c2d92f230b44b84aab84de1be433d8aaa9a631e848124d258f3e17143c586450a49337e2338023020642b25c2d4290f1d1f7601487dd1709336e1fc893c996b0dec6d78e1f1cbd32c6175938a922b24543b54ad995b237ba656c9751bba16840288984985710346154c8b8b2e1f9262ac2ed034a08141188c54990b14bc6944c6b8e8e1d0c29787c098b7372c71a4c55834a3b9a566c995159a2622622c00b1c4531062cd8e2c98571b144494c01834a2cb43b2938a97bf1a3c6104bd5853a01c41644bc780e20032329c5c90ca5160e8a5852f0b8a029440d8b630b052ee671e8ced0e2210849094b8d89b641625b2cbd705892cf633d8f3a96770bbc29d8dd6892b12542ee4273947a325206bcb3b00e2035c1628b4302160ba41394b3b85de455a1b4c68f002a0da2592c3c30792093c1444b0b8d124742583cc610eed194e2e58030854303ec89641dda0b21cac71e82a103b910ae36e86531c0a484c2154afda192099255fc29906412ab64948b211af12a6e3758d6a808b011414c802f042a0c6c12e872b1533134c26880e78d42118c22a40458532039c16182c5044e0c6c190812d008a00c2073c0e70532039410b8a8b947a1caa072c31b06420e5c096880d0062175c37790750e7a149424586a0808b011407c8bd701ca14ac2e690e681cf0a646bb834905d2089c162831b01ce0c841c38031008a03e45eb880d01ca13242958523111e34c2544c78b0f1a33c47d5447988f2142205fc53905de01ec05f4a85884a17fc6ac4a818cf633320c8c65922260642538ce2d140d13c67ce84f112490aa646b88a1100a0aa455f4a61941e3754502439786420c6c096839693ab26dc4dd89c10fca26fa408cbdf0bd603342388810913f227c47bc945155a26f244fc89f12fe37544bb489f87f223dc44f89b91baa270247bc9491baa250244fc065028e227c27448f1972e2fe2460c69d1de521ae4bb89b913d641e44a0481b96c62a74381cb630f1e44c46dc46e7939627344e487c51df631ac5f946e3a0ea2a72361c97f126a25e465389708c93280c4e38ca71435177e98d89748a3b166c85444f38a6a07c427e8ea924fd13065ce88a10f8a206c955444f93b227344e58c0120a911267f18cce87d312e478484e11da6018c02d8f428703135c5834345842e4f0a194c6d307021de215fc86b1a7508b6116802b1a9106560ca8d7325350abe092810a84bf00c40e0913b0dda097a11ec1c11b56193a11ac4230403147c2e181f58a46147428f41f184ea45da0f6c07d0afe13f20f3c4490061055611a81aa81bb17fc3d740c18d063eb2048c6e91c2e4192040c02f0dd63f72024c09100fe01d417286890182450c06e80f10102325414c8d33171a0b1411a8049220e1b0a078c46321963ac2040c0910182450c17286890e8e2c5c3dc807501e211b40408729053a00341f484230a7d020635680250046450c7b6808100923212078c0910182450c06e8689162e1ee43d081f900fe01d41728ea101e20b0c57e82350d8503c602b90d70d121d1c0fc829d1b4a0afc04086c500421b0c64083eb002a14fc102850504c203c427488a31142324448e815503c71d645104155932e333c99a870281e3274c4e58bd51802273482a88f10e0503763448b170f4207e403f807502aa29cc642800d0dc6114c132846f22f63a82060c09100fe01d4172835d156a33941a48e3508c60304658872b09b208f453940c18d122c5c1a4832505ca1d1c3dc87a10182141400a8de7030203740a9898f01e22f540b6c59b1399054e50689f90b3627b2078c98f07f212e427088a311422a2448e862b222e19b450c40dd81ba445c48e89211142232c4c7899301e212e44c540f196ca17ac5428c0081bb286450589f513ae375450040c19b7e266c88b891d173a1a5c206864d0d8a0cfc4ce409180fe01d41cc8e3500da0c9455a8ce50692118c0488689162e474460a87a1018236fc06e86c50c9a10344cd9117167a247206ed0d71b7e03c406e81531432282c4fa8dff1401054e6df9117067e24744508e7081bb27a419f89e681831a2465884c10e5502460368ab508c60d24672832500ea01fc1cc8e3501ba32c4048805102a605b46ca81e30eb64a1448e84b511422d1c2728345018105b61a58a1d141632d40b683450e422a2a0a9c0910696015c0f18a1d14160d1448388d502a5078e0488051069636543ad891d11ae2d1c1a28a0902a718ac0c092a08123275c4d0874f012103761a4832501ba272c4eb874d012103761a580dd068a241c590911713ea32d4095c4b91911037650e89f316d612e454c409193aa275c592834480db0b94048806d01ba003414d914481bb04ac04883e5209e04ac21083e307ca108c048807f073238d403a82e503c61b1437486ed0c8a192c018820103fa054c05b828115d61b0c791846904ca03742ca860b1b7d037686b87c50bbe) (ReplayFast.packedGroup 6 0x225c1198951067b1a3c63d42338cf61bfc3668442841b04fc06e80a5099228f40b484d1041a25dc4bc8973130a0cf43558590841b04fc06e80a50992134425a820d0a3608cc47b898b0b220fe44f889b91282129c0a3806509ca2bb44628ae10be108ce25a84d10992029406e813f041a1aac119451b93b227dc4a78d670c9108ce119851b13b108ce86b85cf0c12166c1198b388c13397c304893b11e22702304d07914920f6c4a445cf936a05b44eb8d05189a29222c8c59b113d083606e8990827f037405284c9147a05a426884d3096a1a9486b820d067a04fc4dd8943139a27ac5008a4900ca3f8a09fc1690d4a0cf486b813f136a24f44ec816d18a6275a09fc1690d4a0cf428d813f138a253459c90788a37253c4e388e516da2fe209fc1690d4a0cf409f859b046726e48378940827f1a940b4833d21ae21ac28d8e29046629ec27092ff14921a2c63d8aaf07da245c49086c303021f3c43b88cb10aa208c2a685ed027e033228dc6a516ad0cf686b8971126a25dc4bc8973130a260c2cd8c2d118e23144508b2107d20cf43ae420d8d460832289cb290605083626486a516524c7425a80a51bea13444c7820d12e625ec108cb9b19d108362688b290992037435284b5014a435c108820d076f180c4a9421189a22ca4264898f01ba1a9405290d7147a12d44c88df50b36365c108423397f2138466d894484232b1c6fa420da63a06bc1988955127106be93d90a7060641fc22c40dd89a614bc06e8b1f0f721d14179820d0d4a1a143458211085208cc2e383b7233606ba1dbc031147a1ca46d58e5284671a943dc8b1f0a5e132426884d50a4a405c09287150c2212b438b8d27179d084626484d10b8612ac119420d81ba14bc3dc874505e62c7c26a82110d561a54893820d0b86173a106c493147a1ca401881c102fe4cac106851b1a02119c1db8ef8842314bc06e87b909261d141798b1f09aa134c10885130a36170c60b451389aa025c29285cf0c8a394a249c02d02ae171c233421189a2132426a84d3012e08442928429090a08ce308860902ba11bc2c842118d2a28f439485c30062394c3178daa83ef27c44a4897f1e1e26b20ddd1bb076e349c79a40e584220e1c19191050635037629780e50a36171c0dd8b030f5203743a382f90992134c51e8c7b0c5506ee07285c30b8e00c42978a3d0e5208cc344868f0d2206ec31587ab0e8a07dc95e42338a5e08cc13ec7b51d4108ce07285c30b8e09f434a86ab046509f607285c30b8e00c428d84d509a609f2119c0a50992134425a851309a2135451e8e5304d244b48828d3681cb14bc05284c909a213542698a3d096a039411982f90e8a1ed43d585130fa61494800842909262aa23e9c097101a1f36098912c846708cc072852f09aa134c34786910c561eac11685252692025a315c0a50d6908ce05280e50a5e13242698a3d16061ea43a382f918f61ad20caca3d0e521de410b86c515320c5468e40e5947a14bc3e6874705f206f426480a50e5200540ca91a50f522c0c26a85cf03f20a2c0ff818102ea08cc072862b133508ce119917506e518ae4cb92eb1316247446b89930cda18aa3e6c6810d12132425a8d728b9f00b474544898b9e1224646416182c21c9e09384668e0721b474346e3867a3b22289c6c32446492c413851325d6247448b88a115c62fe44c2896f1d1a31fa361c6c31276239c49a46c38d860b5416889568d8725c416d89508a2724d44a781cf127105862338cdf02c108b62148485005a331a052c4c909a2134c25a8a7f0e0608b474085130a5e02942e290fd210e48649784513899229fc26884b5045a3a0437184c914fe1c0c26885130d4a377425a822d06ea49ec61286630d561b0c4da89cd127a272c4b989a116021d549b387268d87377475487cd26ce1b0a3e6ce190eaa25044f587d312ed1b0e93d8ddd0f9a49ec754880315fe230c74d86c295ff250457f89449d5323a44d44e9b8fa627ac3e98aff13f1144e25a84d1099229fc7408e9b1d42144c5d34ea18e823c6c3a245d78bae42da74dc4d1099212d453f822d1d023a6a2ecc8c7123a39c42ec4e9b8992134425a91eb118e247483a85d9153a39c2740c7950f3a1e7c8f588c7123a1b0c2ec87591ed21d344dc4e7196d64ba2476c4e309c2019466d8e35128901a64bb86c3130601a46268f3e845b23b411645d9943227144a68ca7140108b63818a7f0992134426a84d3147a12d421485d90f1e1e4c3ca822d0a4a20348968e81133520f63a69306904f26d449d8971107a26e2116c6c50f3e1e743ca80150e7a1ce43788827045a51943be8204904f262419a8ddd1b12209c738898f0f071d343c14e7192fe254449a843312f11e0e7388a488bb329fc51e87290a26176401887830f1a1d043a28dab03ee0be23c1c5d90f06394a72fca19129a260c50088f113ad394e51e913b1531209e50c89c5129a394c50047039cbe1c0c4138d3909aa134c28d85d90f064a9272fca3d25261e1472f81bd218d397e94987851cbe134426487950f0e29fc26a84b505f2375c98e8e81153a0e4c745c425012e1492740cb6b25d239c68f5891c9cbf1ce428a864c9ca7129c65391a3119137764df8947141e27444fd8ddd1c3a388e5c18ca68f9b24ec4b889b91aa212e43e64e1f8d1e474400a90a29c3b251c5fc897c9c0b)))) (q (q (ReplayFast.packedGroup 6 0x1abc92b8e350aca158457790c90d3616542dd80310646003c8f6826906a50c8e00581c1076909a671a80ff00ae1abc92b8aef010a014435686ab0d46020c29a84b10c261ee44ce8269130642644b842699a5a339c168809b95d2266a042c08507020382042c051133a02141b08e3501b61abc92b82690d561654191899a8037279c043809b0036275c29b8ed884d309a453a436193323884042836100a216544ce874b20061dea1b0c6a31c6a223c35580510f7a388406d837506c20c9418f831d0d3e1ca42b284610ec31ccc37dc9071642333c4ce4461859a21b451343618d46223c042859500a238843b0891d122e24845a38ae311960d844bf898512f21d2c39784610eed0d863518e35010a388407585950ace351448b892115c6232c1b0456780a226721b0cc730e9637dc01489fd06c217b45da811310fd118637d85ea84d344b41348aa88647114c34f8a6906460c841ba8de2870338d406d86af099615c46b08564810b38d406d80510d560e04896834506ea0c94084856109a2118471a80db07020d14084856308a2014435586a30d5e4da404286ad069a1efc258910c870338d406d838114d21abc355922d0ace0034672810709b21fc2447ce3501b61ab41a8834526ad159e9168a7308a2159c07e8e3291032de40838a4e90db11bc1e183c1020608c4013486b919a024238ad187234d17262379022849f093c8b640a1920a02845718df68aab01ec81182e721ee340a01dc723082e12e445588df26362b242868b910c8216b401d824719b110263dc8e088807183430985c90961049603c857509f902fe50c874d21a201444f8406f80f60bbc29c80170aaa317c05f812500de1c5404e8409053a100c6fd8bb7058d1c562648715188501be05f82ef0a72317c092806f23320272432c91b1efd2126237858e905300ac1cb482397fa05fa40eca6d1b31091629c8e1304891f663748ecd2552330c6f78d6d0722079c2ee848d15511f4e3748cab20ca1a8432681791e2918e656986390d0214e45d7871797723894215471585de14cc7dc89010c0a317a361c515232a4164934918b10924cac61b46c196ea0ac20cdc19b150a49a421181f48c93002c2118cec8c570d741df4611826a291a304c5331546003c28a888f03f200c22e7c0470b0516462958bf08b0714ac72487470a4b0bcc3e042d1926e25b416889888a37264460e898c898714e4261451589a214cc0498f5c83d3193c0f4871889cb292419d88bb18c9135614d8dfe82c70f241e0812702c511c61768a3487eb108c326437385ee2a7a119c6c11a05078e3a88e2c838b09640e240e58bce0c0c90d8d2f18822692052c0050a66132426884d509a628f439480a50c6a078c704923705ea205c3dc87b717522b2c19e8017060647bc4d3809301ca085c0e2862f02fd083604985c70a49078e0f18005105226244b6899725e6254c84489910992262c4cd833b1606195c345899307f20634432891d1af226742e28ba683c7029431a80050df2078c4c88953041a1eac3558ce0841b2624137896d059e13444c7899b0e9a0e541ba820d0f3e355a106c99b131225b419d86631d9226720f1c5330992134c51e8ed7067a264409fc7ab0f3e1ad2052c005014a2c2c4ca40a5814a264409f86a5132e078c00285330f561d1416687a9131225b44a9899504de1a044c9818d1ae2249467b927b064a2d4a0f1c7ab0f521a942c181cb8d561a5209fc991014a25b44a980050992134426a84d3147a1ca40e589971312263c4cd8995059e1d34053813f072a264c1ba8cf70d02078c557837302ea03ec19141e38d022abca3281751a1a324a0e5ce4f132905b62e2878a827f393c2998d290b8a1e7c55d8d2516c602c4233410f8f2a4a4a06ec3151531029e1678a490676072c48e40a5800a1324704923705ea205c3dc8a011752280c4bc89fb12be195c3408189095e27e2002c0dd132202942648005096a28f426984d1027e13944fb894f021e05b40538a1482db27646a888a319223f2450d410f814a00144a784d10992276425a8a3d09a604fc27289f71aa2228448e80a7142a23a450686ab21ae1d64a1740a78992029400289d9096a28f426984d1027e13944fb894f1aa2228448e80a721ae078a053c20d014a132425a87ad0d562cac6fa4005896a28f426984d10992029409f84e501ba00144e980a70d8a1b1c4e889cb0ea205b425a8d05118a22cc2a5843f1552453c4d08df10c9d029e4e5875102da2d7c6824005896a28f426984d10992029409f84e5041a0374002894109a227c425384c909a628f425a850517f22bb446285eb014e2574179833d0a2a35ac0a940a7894e2fe457688c50bd616942d388a31112324433d80a7110231c436386fe814f1f6436786fe800b12d451e84d309a21324052813f09ca083406e851b0b361d440b480a7129224cc61e84a7118e231446488a1116632442708a7b0a960fb41fa8005112e08ca053c59b0ea201946a8889d114e2bb45718877103a23142a5854d0bd617b461e8471021e259416a8011014e0c0c6fb8dcf1c01146e26484d3147a12d4179833d0a2a166c3a88a610a3629c228aca3d154e1454790451b8b3623a453044e582d225fc49a897712e6261425387510b3630f46ea88c7118a23244bd88a11166324427084e30a960fb41fa805b000a) (q (ReplayFast.packedGroup 6 0xada0e6cf210a4a2b4a0a4c051003602140a492d10292049402886a3010a48940a4805f0d561a8c00d80850d5e1a040e681db148e00c412b825104f2097c229871083b711443758e170db907364cb80510a2a486c9119221064616840b7c7db10b90526092805f0d561a8c00d816f0292266a06ace3501aa39642b0869b1f4a224a0a4c6ad0d5e1aac7c481c9013e0144351801b010a0c8c71a80eb0eb2247449088a1109e232c0e68a1b143e26cc50189d90c120dcc4f491cd0f820fac1cd84a70c6605240c0882b1582215c17141cd803626444cc86ab010a0144191801b0d461d6404f8609132e0dcc3e0839b1242232c48b8ae3010a38d407584a7187a3dac2f985a70b4a268c76f887e82df01444bf8985130626044bc8609199e32b41ed41258d56266c08bc0510d56457404283230769017e02886ab0d46006c0428e350d5a017c08b899701d604940b781cd130608e44b741cd94622414571890d1922241c590866106461d645108a011362275ca178edf07061bfc4a6828f039a0cb46d9416f928e25f416c82fa824b2654330812502de26cc74c898482df0494330872d0f7a0c8c0ed826906ea05bc166904884d31b1c7bb877883b74b9c1c0875a82df05641b883c304c20c9476441258cc21cb43de8323144250bc911872f121a24146488ae30e024bbc3bc826105e20dd41b8411782de266c02881db136626ac4b7811712723f54639411789960144092852d022d076e0ed897d047328c447c890683b731b482d891c82df286450789ad12fe31b448e8b470c35017e02886ab0d46006c042832300be286450d8a17135a25fc1ec8c6d0002245c34785cf15c64754965405f8d56006c71a805f02de014426581250a7214b450e8a1f142227fc53e89e480bf017c0b7c00f1331017e35586a300360214357857113322e944ca8051133a0144191805f0d8e28048ec89e71c1a3efc90541179366269c53e89a280bf1b1c02f8929125a2c846488fc92521017e3bb85951b92146a00dc6ab00a2021419186af1c6a1a8c92b82690036076c02f84cb23da0154577836109b215040188239022e260450e8a1f135e28444f2894b18da1b1c20b8663123a245c5ce88e115c616cc20c86431722348c3c0816f1b39045e357925700be132c13486ab09b21a8c71a8085003601548f68361002a0ccc02882fd001a03640398b050a023b642ca85fd0c62249c1928557059a045c170455786460bec6b28c5714410bf6357925700be132c57785410062136435186ab1c6a0214134801b00aa47b41b0833300a2155c0bb82fc8aaf4afc02f42fd802a15745e0855705f915761b792228aaf09ec8b0436f8cee0dba2a0d25715f91366357808500be118602a925c86c3132c02883231432285c50789ad0cce1cbc4838b21107231b43ad89c112fe0c940ae89272341017e351899704d226641b081db00a2006c35586a3010a0c8c71a805f14260ed6520802880bf014419185670cc20b3436383810eb226c44eb89e724aa1cbc7518c57120e243448285b515da32445718b990e021de49778edf04c20dd40ae862b183e508c4c1805f19b231e21c0cf7512390d8613480510d561a8c1b08a191436412450b41db8d5e495c71a84d125ae16ec0ed856108a62bca1b0c361003626521b0c6ab00a202141348323133626645208a3a86472f6c6ca89b083b7006c357925709a22bbc0ed421383324a720edc4d10b7615840058919101a14c4891401b8d561a8c0288269010a006c10984510d36076c01881c1064613446c6823b076a193a191c03103820d820edc2130d3611440ed801b001609a43579257010a014471a86ad0d561a8c0a885c121921ca42689133037a05cc55786570962183c30587bf0a8246bc1c042138036001c35586a300a209a43579257010a4b5c10983230d423dcc73b817d06c200b42de85631ef2193c8cb83b58cae0e06911922506df1cbc1c0890686c3002c89943238dd64a040184213842609e20edc01b0d5e495c71a84cb15de076c72c832283b71abc92b84cb15de006c00590c90d3e1a6c01881c103b613e4294913283b718b4318836302fd006e3579257010a38d400d84cb15de015400680d900e615944318e37219218b43b440558996114c2008e02803709a43579257010a006c0068fdf08a64c8c2ca85bb10821bb402a88d10c5a194202ac45304f210344cc82570cae076a00dc6af24ae13645778e3501b2158413480510aca1a6c2ca86ab0d46021435683610cae3e2431783b5003628749128a1f135e48bc84b89c28037014406c84d90e62241c590836f053a01c45ea8055064a006a1b7c36f24450ed63518051010a0b341da8dc724490ed614e8af086c3036492b84d90ac217042dd859506c1006e2e085bb0b2a014400d8d951ac90e06590836e86c300c402884d90e561ebc11d829d081a489492592211b8e12dc53b873284d31abc92b8e3504d2001c00484d901b2158457784f30b76170400786810ed109a6357925704d2003426b8fdf08a64c8c279800f0d02095c13c42699c6a0d841348381001e01f41a94381833e0a6c395868109964b4a1b0c6af24ae021471a86ad144603541a9800f0d020d8c395855d06461bac8a786dc84d31abc92b826909961344007868106c2158c34d8a6686c317042de8557064700c489d827884d3) (ReplayFast.packedGroup 6 0x12344cb821d0d421cac10384b5133602cc4ee89a31d7625d2059d2ad11562e7442d88c7016630f44bc40b3a6f6261a038ce35049e017c02780550d56266c03892e7131a445c63182a280e32a74377878b091a124455486a10aa200341898cae80bf013c71a86ad0d461e7c651805f1eaa15fc29a82f902b6100a02fc17f04e6328c3cf80551c6a1ab435186bf00be056c29d801719be100c2e286530b961e2408382550d4202f42e9845480bf013c0bf8ca30f3e015471a80eb0d561a8c78c852f0165013e02a86af1c6a1aac351805f009e1ca414c829b00e2076c65183ad017204462bf84f2817303ac059c76d1a2a1e7c19a89890166247448f88a1173a32444c68995132e262c20b8bf30a1a16547f0811f0f161b1424f40b3933632a488b4071809e0a6402f86af1c6a01c417690a3034a0da46ba8bdf0d1e387c05c80b3016e0b2c458863301f6117c10e86f10dde0c1c0184071809e0a6c14e800d05321ca402a8e350d5601c403e840109fe14ac4cd898d18c60ada038c04f053a017c02a8e350d561a8c038899705de005c08881c5131a0a6400b80770b12097c15e813905c6266a178c9bb0b2e2752171cd81164210b44c842bd8216012c05d425f8532035403b832502020af44cd9117017618cc48e808707d62e748d8881f1321071608882ef1c6a01dc62d8101237202ec39c8f2682230bbc71a80770a662ea4061810118b501c6355804f0532017c351807101af29fc5668996817f36244c44071854a01c429f8d1280e3262c4c6851b1322261c4cd898902222652027c07100be1ab41a8825f1a6205fc027872b096a3a3c35786ab0d46035c5a18d370f26288c51e84a10b2a0b14166899b132a02fc4f189dd127e256c21989b6817f2fcc4558b9d1642231c3ac8d05017e1f944c840d785c61ab4351805f00e205fc259835104be1cac74780551c6a1aac0e2839307221e1c7e680310942162406b800d07ca0f9c24b42e38d46017c038817f0d561ab41a8825f1a62013c3958e8f00aa38d43c6878b038a0e4c1c885951f9a059c0188a3d094212344c485890d420c5c08580570982231c682887518b2105c5b9425f8de21bbc34e803107260c6a0bfc79f04e60e4c1c88b5480e33a3c02f8e350d5a1a8c038862f15e21cfc39d925305d205fc201810101fe0b220bfc6ad00aa1cac35f904d0d5605fc171878d0f161a8409a913a80e31cac25a80551c6a1aac03882e3033e311489484c9064a266c12f891d222d0b8e39584b5147a266c15bcb6b0eb20a8e48e825f973a26444c68995082e11e20bfc0550d561a8c3628335132e266c5b5875904be247a0a8c19f02fd01c603882e9009e017c3958e8f00aa1abc71a86ad0d561a8c3cf8d290d7e14d42588c45209a0544139c79f0f1e44fc3c6415185d21e7c35f90d91312266c35086c50de21e24139803103020544929826884e72dac19a8273130e0cd4195875f123a20dc4cb8b9512a509ce49c894922e624ca06cc9d71396268449e89b52232273206ac8a1123a36044cd4071809e017c39587471f5e1d0c51e879f094214fa027c05f0e563a3c02a8e350d5a1aac35180cf1e3a01dc4cb82ef15e24f2c3a38ba90b020cd46a4804f133602746c88b6b0eb204c448f879319221b1494a405f80be035414c8e8f0d5a0d4402a86ab0d4601c4139899d131e0364147c5ab131909a6305873d0c1d03664cb89950d8e435c9658929125a2c8464889891ff6333c4b440738cca3332038c299042e067c69b9205072d017e06a82991d1e1ab478e83510d5601543578e350d4616341748d772796417c162807300e2288c3dc800d06420c7434f869d06ea28cc82f8c9507ca28f42ed8497093226746df90d700be47ec50989d71402279c4a6892b285e3a542f740d58d56015486b8e350d5a1a8c06a807d133a03642c682e9156a1ca416586310a0235fc2bf852b1b7e266c11ccbad2595036606a80551c6a1aac351899d21ae33dc06c87c117be160419a8239049e47ec4cb892d0d8e097e6489294849f14ac2648e490c5a35fa11cca0f135627bc4b18947137e27ec1378cb481b333dc4ce807d0afe14d40ed85031c6e07b419a899b0c6244a419291171a2e245c4f68ae301b205267a8898c81ab1aac02a86a3029203544cd41db85da0da429d8d7482931a8c59b89968253250c2cd8940824b286451089e7142631f44fa40d5a1ae33dc06a899c822f03544cd40d993e225744d289b90d8e098a06ad26b26b901ce1e4824f0785017e80191fa80ab1abc02880850036015406a805f08c20f6202fc0d500aa006c04280510d5e38d4351805f0d0211849bf81db01b201241748b171bae3ebc539800d08a601cc62e853f002e36442f18129020e02ea06cc6af010a015406a84610d02017c02886ab0d46006c3e086390a7e1d0206ace21022e2662039c4d7271d017e268937908a64e3c21191c3265609e202ac6ab00aa05244cd405580be049426586af010a01542b8801b00a238d4340872b03b60d8c15180d900e64da427e91bd01aa178a0a4c0850d4626641b78996824b04944cc8051010a006c0a49248839b26cc4ec894f12d6261416a806520850526355808500360144351805f02921abc34081db064607e401881cd0a7e134469585d1051a4e3c557818113361d6448e884f130e25b449b898b0662))) (q (ReplayFast.packedGroup 6 0x45e3a6898e817302cc00a84b501720dac97383fd222e00b4015891d209a0a2c5ce88e103fe453c3628995131a146c3318eb8817302e43778aa9087e045c5248921119604e64c88ca7126d045e4dc829d1375040626484b500aa1aac35190d7133a03de4c680e59bce4b2c49580d7973a4ab2041c943025237a2038c0571e110136026899d0d460154355804d21ae045c05e804d0d56015402786af1c6a1ab4351837501ae08bc08081cd0b1203941a68d37035e38f4388824f08be00241ee8083133a03dc0dd83bf02161cf440685230e5636fc03883190d421b1485440f78966435c09c80f7029e4ccc10a869d0062125c2ca81db199e28645098e2d1401076e49088cb0bda26420e6c101045e035c1ba80bd009a013c71a86ab0d461ee40ae81bb13364b140e641bb8d5e1ab4351834d1a6e0f1471e82891cce092c22f86a0820308bc06b8375017a013402780550d5e38d435686ab0d4618b4080834d03760574996828904961ee45928f810e7e076a0ddc34d21ae06bc99680f7029e0c749998a69042a1a7c0188a8f083e1f144cb8dbf133a01c43ac90a9123a1b1c4508e1d13a106be86b82891cce092c017802b06361a842f0872917d610fc9a987c5132e36fc4ce81af00e301c44f341af857e42a436389ee82030dd4150810101ca0574592932d0e7e0a240178cdf0b2a435c4cd81cd25962eac6c040e5a1ae0392080c2a121ae0c94693810104720f1c166873f037606bc4cd41bb8376184c243860c84730cd41308289005e00ac25882390c263af429785e48473486c71f8d2f1d92266a117c6a3066a005c1ba80bd009a013c02a86af1c6a1ab4355899702b20bd4117823905420dc41e18261064a041421a921b1c7e3b2491142a1a1ae1ee4072c3031c7e03944d3423985ea0d341df8b250512092c39c831f144646e2117c0bd05ea38d40ac801701ae0dd43558055009a435c02786af0d5a1a8c60a8ba90b1236fc117834d057a0efc69f828904964cca117d21b0472488a06bc6a30d5a38d405e8207009a015435580d6840f1ee42bf853503b7057476e40d7866a435c06b8a191442284c4fa942f03b6280206bd0d701ae26720edc59b160e304a06bc335132e264425387591d8624843ba8dde81ab39b49ae40bd8d460134355804f00aa02764cb899b12da435c4ce899513121b1c117895280bf0dd41508cfa809b013c02a86ad0d56013404e80d724f6017c3a38741059a1e844c580d512da266c5b592e70d82060431983eb184e26343198aaf20ba326a02fc0d7013a1aac02a805f009a1db402786af0d46195c15187a1195632fc4ac8a7f051216541038d15132e0c941d4878d0d8a266c05e8b6b255a351c3af40d78d56015402f804f0d46035c0ed8a7f05450ade4dc84b913690a8e4cd8991132e195c4c486c9053d097e69d8b6d1c51076e06b804d00be015435786ad0d561a8c0ed8657132e26444c7825f023f047c4db429f9ed234ec4bb429d938a26dc3a68597057d02e6003800b14ae00c454e80b881af035c39586a3009e02743a087a1132e1aac02a804d066a093c5c680a5131e262412fc99b0d9234ea127c71107c238f206bc6a3009e02743a087a1132e1aac02a805f009a1ca414f8a691c7a0f741f5824f01ae0a7412f8ddb038a46c4450891d20f90a76509897d13a226fc33c8f6884bf1b9c0e291b113aa22744508b99123a3da42ef40d79b76147a04ec05f0d46027429980d6849f0154356802f0de2360c3888e3d08ea0f7c796421d9b7605167448030813b013402f804f00aa1abc71a86ad0d561a8c04e814503b71e84655828903b505165c68144838b284c4fa8a011916279a04ec997066a027406a898b131a047c4cd8e71123a247c4908887038a32444658991187a141c2538ed5182210ec3f582e2813b14fc3d08cab02b20bd44ac8289164a0f1c082838f1a9200c404e80071b4d081e6558e61006212546d3848d09b6087439541db8f423a9c698834d1cc212520a2c997066a076c0a289e683b7265c19a811f1322266c0ed876d1a2a165c69d891d123e248c4508b9d19221f8c6be92ab155609bc16791b10676312c1f587391c7905164ee89db12b626dc69d826f0289076e4ae897704de3da40a2cd1f1821047e4dc82f1136902e6069912c816731444e0408792ee410c4d240719432284c4fa8969140208844a6404d80aa38d4356807120ae13242958d7f03b21004026800d029605f486581450d4101c603887a100be013c35586a3132e021c4f389dd13c225d44ad89b7094e01ce3f48072810f1a8c3558e3500aa013c02f80710f4202e429c8079002e047c05980c3010e1cec0ed81c5123a39c44cd41db8096077426784cd001a1f3404e41c5973a26447a7898e823f1a8c3558e3500aa013c02f80710f4202e429c899700f20cd409c8103020203dc28184fd0c5a10042678747001a0b341a2899b25ce445c48e891f12462e7464887e313220c347b184a712ba33344dc40b98172278c4ee88dd136d02e64cd851b132e318c9568b9d118e262443a84171d4a2642038c05f00aa38d435586a3049e0cd4038878f0f1a1654362899b132e02e405ec9dd107a276a05cc0b913de20f44fd40b9882e3adc4759294816701e429c80bc80e338d4127805f009e1abc35586a306ea01c41c58cab071e00c4377878b0b2a) (q (ReplayFast.packedGroup 6 0x5fe3aa817f130d028e95480a286c711a425840a38a5e26340bf89870eda14bc29a8d150a761e7c0518371110a22ac46f86ab255a1654028898b131e24dc4ca84170b5a16a4286808906c6254c334801108720fb47218e6a86c707245ef868f1af60b441b14371814605fc4c38b211946262441c8e208147264c4ca80510a5e14ec29a876d1a2a19741b88615131624dc1fc84170a1a0e04442843901461f221c0c3f915da46c21b8c6150a6a22ac46a848286df180c4b643618f3e0d821b4c94100ca272a1b1c99b126e263c4c589531e1e30844b64361a262194c3c7434d98520d1e6308f7c867b12fc2d6808b0a150cde1bf8d52848f1904123863c866b3f2c3ae4333804612b42358b2e866314ac65d43298f4633c4329878a86431244245855e86332d643284317897e4d8c28443138af6338a186c5b51fed0a0e3dd8ab507860f040ae8283004d087e571877b1bee1fdc08c821e860f2ddc368847c85fb1cbc5918d5485f71b4456b42f18b620dfc3bd42e386763cfa16fc7ab09e10af629d870a856f14d479e42a3994e0a7446442a18a6a2c720cac535169e13247d381ed165e11940ca41018cda040214fc66d173216845fa8dd0853b0b6c00887df14f238ac7f3428b8a762ec2144c68b158909b62cb8c2f1ec5099e6cc8ce51f39097e20b84bf110a22ac2868ac90116226a01ecb9d11c214242878b69007a3a4a127c52b25e62fc459486911606161211cc79f19c108d629c8746845f4c9c52441af830e06bc481420b8e3a4022071c753130d006e3a989ad1b8634b438d80e3134e39344cf85730996006c3598a4f135215048f6866b12720b7c51c890711aa188c1f58f131f664c4c08285fb1835038e6e18d2d0ae61d4c4d6876d0e961c7c38d872d0bce08d41178f1300ae20b45f7859500aa293c10589a901d604142a9866b179236644b793f70e5e060c3e1818f121e0e6c465834701c61f5a117c9ad0e3608ba11acdc31a5a15cc26589ad0e36384c280822f87d6082e33b8029120e235402a91f2840f16fc89741f7866e063c5a88a5283b70dfc68341cd8d9e0df43bc41c58b4e4eea0ddc5a71fb506be38e87210e4a392a0ccc133230500360069240832b12c424285c31905064e3ca878c8323164c39541718c2a327a0a0c2db028105a600e819082a3164c279414b859e0e52092cf8f25b9047e374886a8223002c19e40f78ea60ca2024c0a9009103a632c911281cb0a6c0a840d1853611c204cc4d304690036068800c806700cc0064009801203a204bc0090131001e003809680bf0b6c219404d85ca18aa01dc0551c6a03ac35586a3009e0134043805f007602cc4cd868f01ca265c60a896d21ae26744ca86c701ee26e44db85ab215103de524891715c62cd44c740e5a1ae262c4ce80e513b624fc224806512e903963e280e4817311244c740b38d461aac71a80eb00aa013c026808700be00ec3e2868f1a52328c139817f0a760b441ba927b104e266c5b592e7222e247448b89231142201442c87e3130e262c184839f03ee05c4133826d0416210c76987f480771f140598997007602e407b89f513de27ac4dc89db053e247448f88a1192204443f240f78e9a071205cc9d70e9a272a01dc997007627444e589cd1392165c373403b8166265c3e2868f017203543ac891d123e2c844508c9101ee027c08f84e107d618cc0c08125022227ac4bc89fb0676204c331803a8223168c2cb859f022227ba092c9db13c227742ce85990223198c76981018fa2304207bc7c509c62a546568bf9127e32b45fc8597128103564fa8a010b2e279a05cc99701721d640e240b993220f6c4cb40b385e6358c86b8dbf13361d6448b8ae3017202cc4c540b993c631a44f440b39b7e264449088cb123a2e7445087c519e9017e355805f1335020e05989f680bf1aac02a808700be013434791d1009e1a8c0418a7f017225b406a89b9056e097a06ac29f123a22847ab89411b961e0a05cc0871315020e34791d121ae1d6448e891f1242228464888cb089e020c4c289f71aa2253a041c08301663c240328e8d0a3a25e2059c9f113de27ac3638fc880bf013434791d10392013c02a8e350d561a8c3108c85163e435c63582cd133a02cc3948a3d02d2266c4b680b9042e017c06a8aad032902e686b896d24f633dc97380d5222e139448e89171246213c57187e31e6e0e841cf8193105e3e32059c04d0d1e021c64286ab163e015486b91d1009e1ab405986330302266c4b6872b051a13944c440b38a5e101400483dd213630ec2914087809a1a3c02780551c6a1ab435180b9010e474429580430802076405985cf0afe38dc59890e50b8e3562059d0571da2052a043c04d116202e4026868f009e01543578e350d5a1aac35180b3040e15fc29a811109fa381c6948057020a0d1416890d7024a49ec4ce8ae9010e03dc25f89748167013c02a86ab0d4604040598991035e06644c741af93ce25d449f89b7094e3ab20ccc4bf0b2e4ab40a7cb9d118e3bea080c04d00aa1a8c1798d63020227f44f589fb13ba31f450141018d461aac02a804d05e6358c0928dbf21ae040469d891715c6267435192ca820327c44fb89ef14fa276a05cc04d0d1e013c02a86af1c6a1ab435586a30992133c26688b1001a066431984eb09de13b46ba82f3020234a44cd896d0172) (ReplayFast.packedGroup 6 0x39642299240856b0ad43bb4391836a1b4c1be8fc483af17540eb89ed0b5610bc4fa4381999e0afc48b88770a9a333c48b8ae3123a22843bb877b1bee1b3408c8a4311220e0422d83f308850e062ad84e7006e3a12191d0d701c20c8a16ac9f10b3627f215ac28f131d003604a800c835b06b469d425d89923252022c325008906b60d6891c80b3063416a88db124223d44298f5b0c4a337412e88070e4618641fb801f056a01643e74371899a0d9e70984fc834f01ec0d34165a46e1324299881d24d241642118d59162a438c099873b02ca384c0614331a60639f212fc52b197a0cc402140bd899214ac6ac8523026602f2123c41710a22134471824704bd0d8e3348b4b1cdd0d863dc8302868f0d1c382431b863634341cb82590c9d0c663dc8d7a8117022c0448a44862700bc01585dd0c010b1e5c08dd08327334c3088192852f279c4e48cc913bd053e4fa814f140109ce4658ca684d7124466941318c9a109429087930262291a134c2630f2a334c0c98d6d16c6145c18c42638f2a1d020edc1db159e3faa09dc37f0276462212ec67b04d630420b1cd0319ca08c40b1423d864e2d4a11ccccf0b360f6a119c535169d083629784d32136148c2e3941a840f1a0432441ff860607ee6958f8f09aa114c21186db151d07c60f893010ac22a342b241f181be2a420f7c52b0d02010a0d3c17f034e11fc27f82c508023e3a0bfc2c702fe0b2a0d1d2bf01c106863b68f510b562b1c67b419d8ea21b342d78c9c832b198c957417f98723e3a0b0c233040e2cb403e83670a0218c420091b2828b166424d85ea827f254c59e898881db194c0a240dd834607fa067c4c9013614bc04e80cf01ba17d42bd857f156635640e88ee309fd037604e84c901363e9c71b80ed07ba101c011904b25120764611917d03f23e9c07683dd1c6e026c04e84070046412c94480cf0f56028c2978b4d21ae1ee409f80dd130904fe7d383dd258a132493440ed813638dc264852f2136148c2e390e481bb28844e38a0d1436029c4b540cf8992026c29780dd2136148c2e380cf21ca0c4a06ec0dd099214bc77240dd9c920274264809b014603741ee8b310d1249a497e40dd8a5e0274264809b008635fc211904b25061caa04ec4c9013614bc04e8e490e8a0654176857b0d2a17e4067c4c90a5e426c29185c7017b4394a0d81ee813b14bc264809b013a426c29185c70bea439471b409d8f56028c35a852f013a02647c79056813b14bc264809b013a464427f84f90a5e13240f682750e762d3c00a90e7005a00ac05e86950852068400581c70efa07ea05ec4c90bf1027626483dd2355026e297809317620bbc04d84c91f72466403d86050bea15ec8dc8ee31ab1026e049809b25aa38d204dc0930812026c04e91db0a5e028c05786ed0dd619141068030815f325451e821701ba36da04ec0930a5e04fc5d8409b812614bc5d887ab01461ad4051899d0126476c2978bb1081226240518cf70d121eac19189870cae265c04f85e71326254c654899b131609bc41c83f91a42247448b89230d9a1b3c46b88590fc6188c1d1872301da0c2a049c093013602743d58ce1015e02c44b68df1130d02c63d58d70815f028c4ce409d8136024c20480a3013a1a2435a409d8126265c051809d130e33dc91192c3138e28344c28eb512d5027604d80930cae266c04e874b132626244a9822f12d9027605185e7014a024c04d86951336265c4e38a0d130a25ac05390d724d216ec28a85b9186d026e051852f0bce02940498b1f0f521d1c8e8809b0d6a0264934409b859a261c911901f2569024e2f380a5132e14bc0518aa3017a2c7c3d487470e8202741008099084a0d8c05790d7019e026c2fa82750a42024c9f88031033a07049868c93130e33dc36280b102c2271c60689c482c3254c67b814b133502c64b88951130619ec8b9409b8f52028c2978747013202bc86b85e7014a080421282cd163e2a8c67180b100ae01e49d185c703e200c40ce81c1047a4c34649828d130e1b1404d897112a2261433d8262819f02f42978aa3013a02642f380a50e224bdc55740b18a5e14840588268815f14bc2dd8b4d016202bc1348ed924ae2f9c41d409d8a5e1ea458f80a3013a16ec8918569001d02f62978aa30d02033c3dc80bc819f14bc5518e090d0202f2051c0cf01461e7c56980b2819f033c051879f02c21b7c37a86f306c2194c018802d0e4d058606780a30f3e34a40bf878f04ba0584372870d081600c20b0c79f01461d1469480cf04721a541798161005a12220bfd13f019d05b612e9262819f1e7c0b689930f3e028c1398051131e05fc4c680cf126e1d141768953002236b469486570702261c2f392a90d2a26543c586f90c2a105c2ca8bc50a12328414b8295115622bc46a88891816302421d87cb08ee22642544273a55226543cf80a30e8a34a4954839105e61a541b882728723264c3cf80a31a520e44954838100a20e543488ce1075216542e28dad0c2a01444c7898d02fe44721d4c791243205821cac9930f3e028c3a282cd1a520e44954838100a21a5417c839500a21e7c1c0898f01461d1425a84b9097e26342e28b0f0a3e4f940578b7f09fe262a1cac6150d2a1a944cd8b6b130e200c4258d8487231e7c93d83818f1a1e2c1c8865286e30e341c780310ca6028c25583af197d))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1c55e911f07d60fbc0c3818f0a021fb400f80570f8e311c149821e82a7132c2b98a4f01b6343c1ec81f081ef27fc2548a16800713040ca8f7b099e0e8c35d839b0d56293c075800313fe285c4c08a11141226bc36386150ea6304c47788eb11ae238457180e919960bec3bc83f71c21000e00d872f121a324407b8003025308fc4bf40f7935a269c09489aa80071cbc48388d5120a2b8c4868c91109a000c4fe8a0f140e0e0c81f80f7170e44543fb83f70fd9000e00182d91286251c094c6c71015000e76f800302520f5c4fc89fb196e1c0407484a30fdd04a676f83831e021fdc4228c1127fe09c2090c6bb07461304267872f121a324411f8195226e04a409080eb149d0486397890515c60e6c0a98edf26d61d44397890711aa2414571890d1922329437f87770ef227e44fd84a3024203a452c423f92f23a3440541298ea2151c0948c57128d054e3a885470e5e241c46a890d19220b640ce835b0d8e08fc62b86ff0b62054c25187f701d21fb21adc2d9033a1cbc4828ae3121a32444fd880b0b362c4436787dd027b04f44334195899e44dc1d18f7b0d7612844cb8195143e280c50a89e90e5e243448288891732323c7b183eb1b0e27da0cac4a106b6134c26b8f7b032a2d6a26bc3a30d5647220cac6c7032a1aac4ef44d387463dec269435b9ef60e8c1ad84d393f628448eb8c3e86b7133c363862107463dec269835b15be27fa269c6c71ef621a4a1e89e4899f3dec35d86ab0695130689b899c895327cc6208a108943132444a852d06cd0b5e16b8673031a229224fc5b710de23bc62543178c8e0c5a24dc4a70b42403a24bc6cd148507f635287ad05d20d7c0fe8f9d02062452244c3f91119121e4328fa683b33e9c0ec8ce2890b0bdc11a4483899214ac7d38d7f0b1d07be1fc866d213e329a048c4c9192a49a47de84011092041c76581ee809f120c00a8091009d120e3478c5488ff1d2c629447d828e313a1e0c68119860f04766447990622fca23bca4f0d66340c6b7859324fe45ba23ac02f00561772205c40b03bd11c62ca85631b7d07665d981d8837f2a140de81bf065e00c404a8ab288d32b6c0ec40bd88d63b8c05e42878f3a2a8414384872301069e29c82ef034d10e621c844288cb04fc4cb446180f6340c3b382ea88bf009447e42eb85d646720d3c07b034e3bbc2c9444188822642227c02f00561da21b3c76306cd11262b983968883264c4c48997126e254c28d90128637085c18d443f8bba00c4927878e87cb1ca41f244399122290a21ac07b05d606940bf44338852164a118c52122b6074206ec23101b910a60de81e0884f06947d482ed190213d40bf438980fa2ada132c079021508fe363890d120a3244571823f0e01042608484cb11f6114c1328571041e08dc779410981be04249b4820f17de01445348cc107123394414410994d2132c09a8133269e099406f831d1982112c8968109004d107e2658a8288334a7c584440b906a1fea204cdc713310ede9f8852083e3132c0f843639a862742123c95b12ba258c63e896483af17542d581d713e101862d584170c2a254c0c6874b076e24dc008824706c62f1474e806107ee0fbc14988d31ecd1016338867d12c1100e13a8e368667003c9bb85110a6a0ccc2034393932e0e06352899a86d71a8424680e686d3261c51289990e6e241c48288d515c60ca450a8a1b19962832194c75325950c5e18b932b08290c5e350848d0bc2039c015902084972a6c96341fd86be07f2112c24b04490176396873500ba25942208a06858f293c35590f4856b132c4c7426b8e9630d2050c74b014109a625c874b070108168b88bc283fb0f241188b24816f19f4397409185de375c3408baf16761a8c0f58c55190206946008299016e117c87b819301221f020fcc6d920ea502a05ac1a505ca0a143468faf040a07f40a791b52896005405a8b8a829f1a340d2835d1561034e1c9831d01a6293a098d305090a1c62093c64d14ca03d448540d98a361dda06ac1271335020615a80e125c101a606c86890dd20bdc52f81f91f22193c0de80690eda130c68a808100a2028c326840d01aa04c44c740d5932e279c06a814f0a11064e31983dd155d04c634480a30dd23e440fc864f037a01a406c84c30c9a26343b68d15081a1d343ac891d173a3d7c4c841178a120b1c5ce81170311049e664899281b31a243748081133601444c780d901461a243748f910c9e07e40de80690a3626244c8814714a9036605186890dd23e44326840d0c9e07e40de80690102014406c893b127e250c4a0894d0b2e049c18b8934824f250425f8597081a02a44cb8e1b08f1045e4638c3c81b3045c4cd40818c9a09ac0c940698dd21934051805104d20fd451e8dbb22fa34e4528813115260dd472381271a1614cc4c3808123561624168899b0e9e0a34941924300d217641b5810b08b2036445088ed09720da2076c7a3065233c437280ec87fb065c51e43e59d0640f2106c4230419066621186550a3e066429140818e5628f41f28427091623340404271847e09c21f3cf8f10290f662298a6887a31e9c37483c4878f265430a89de878b1e3489c878a878317fc30843af85ea2ae21d6c74709fa0b346a043a987a239e21d1c7b311290e5e13285dd0abd0e563978add0e0d0a5630c8295100504265398109020a) (q (ReplayFast.packedGroup 6 0x2042d58bad05323712040c037014613740248c450eae02540278323133a2eb404086c51926070c12c82531a3a029667b8148812b012401b8be300761374024803717c6003c4c780a3051501562e18410809300dc02487b9075e00dc02487b900aa028c3ab8095014a2cac35a40a5812a00dc024839b00aa1374051899d0bce25b40e7898701c202cc0528b1f0d2a0834934409580aa012401b825b012a263c25c84dd1ae5025626e8037001e038479e86850a5e0f4c40786a91cee4254552404989ba00dc02487b5012a3a8429780d5131e003c3428ceb0dae203c17c86a903d2495c1888fdf22d5025601b80490f6a25b402a875709ba028c191853b1c9e111400780ad132a264c4c78615097208fc3ae891d07f20aa2024c96d00aa1d5c26e8037014626744cb80950a76026c07580e1131e333c024891705ee2b8c79081d726d903ae01b805512da025404d853b0eae13740518323133a261c97d8e9705ee24a47908da1001e075a04ac757006e028c26e832305a20254070927b126e019457440958eae137401b80a3064605e44c74055807600dc02a852f09ba04846ba81110d1e179c0528099040203ac325824b012a308a090c055006e14bc144809b0076045c0e0405580aa263c25c84dd006e028c4ce81e5024226342d5900b2559079601b83190bee0352092c211113904863408716822f1a0458f821281d71a048cb889303ca064a06ac96d126e2624171891d251e2632059c0370146263c3ab84dd064626741478ccf122e12e41084049931a264c2d5826912a500de024803700a2263c3a684b90eae02cc06a4037806e01240288117131d00de09280370092014426e86810dd20f040758787024100de01b812580d2012201bc04914fe0124028898f024a00da0bcc4b901a900de02486e909ba00dc1fa864d1f4a0a5c69c403784ae108c2128049006e01443a382f909aa1ba4073872b0c9e05e451e425780921ba4326412180a2048432781c32072411201bc04900a2263c0928049006e014403486e91a72193432785ff050e0fd46dd825706d50a1e0909032806f01240348287009200dc3c3878509ba0a5e02883ff0c9a193c67790390e56136c0bc842515310a1e0248051131e04963408117850e34ea01bc04919860dcc02480370d0a3344675853305ea049201bc049026a00dc40b843f092212343e94037932e16540248051131e1d3425c84dd0eae0d64180881b0c720c5414b811713220124028898f0e9a12e43ac82bf123a245c49083d5114221dc46584e309c21534412803708b620421acc13524324a4c2ee432b9ba2382c8464315938222f44de421195c621dc3bd87771bee152c2a6811908f6219a024c04904220c2602a898e842308448b8892885bf228442f4211932226742cd80490eae08443518a6e842326444ce859b0eae1374191877b097234ec48b892110ee232c2a6811904210b5601b80ef0199084631a899d0b3612e461e86d4809326740248211131d0a1e48e88a104bf33a44c9404984be137414382d5001e01240fd42d589ba0b1e4c9829b8eae0c8c857898c80930124007428784be13744c9875706460a1c45e8996850f0384289898684bf264c4c8899d0516263c14389211196245c42c891d114213740708cf7130e097c3ab832307f22ed4970838309c213a439284bd13120cac1858e5506110a2e4ce82118422264a143c75709ba0996191875884bf400c4ce425192da29244c4423f867626220ffc60903fd089e53f853e843f394474f83e88163266c05882df12d902c64cd86ab133602c43d584df1326262c058854f126d084e18c868105421c5a058c7ab0a761d1417a821301622622109c7ab0a761d1417a828b0d4a15b466a8c1b19fa293c0ad860d0c2616f425840b18d4a265c10987ab19c214ec3a282f5059a026c15e8ed7051602c4051898f133a1eac4c38cf71be225444ba826f124a3d441928fb484271eac29d80a30d4a3b5c145899d06b24b120f9c2f11bee290a099c2f5130e0a941b08df10e9102f605e825e800f132464185230266001a0f8c31501cd071e46388c3173a2b8c6a78c2b1ef9070617c8dd6812314ac02a809081cb392458c80150bea170c2e381d90062095c12881c101ca0be48b082128363094c20a412581461b7c5288475050d001e003941b0249065605186c500a2121c22f8f22826304c4432846914b904c6051805109063e9c0128f228253002c21091a6824311d43c940f785363fa2075c6810dd20ffc6499149038502ee14c81a2809b0a1434381310c99012e394841716d206c441140038d763dec44a83a3226e000c1af801f0ec61aac52786b10d6601f407582c723be32c4173919f02b209941f387290096140405d83df03e6013491c812d08920022075c07d0d2600540758e7b080e0f741ef800b099a055427e82e50a8603dc1de82031082071a07bc10b0c6e20346d286f70a4d03ae03e9129156e0b2c28084fd1f1e0b341dd83eb07ba150c0858369101a211a041c2e717b1007e14c88950d56293c3588db100fa20541d88f41044e34d2001d1371ef60e8c35d84c100060d3c0a9801f21be03da00fc8950ec61aec1d184cf0982000c1a7872f121a3244094890f119624145cc8ae3120e23540a99137149e1aac07580830ea204844fe8a0f05aa281c7208b771ff2) (ReplayFast.packedGroup 6 0x24c040873b000214e404d868b1bae265c4ca804f132201cc3ca899d0d8e04fc4758ae30fe6263c3168fb280e7265c4c884a712a601cc4cd409b92a6020432b8993013603d44cd4081800214e404087468137254c04986a513260a94844839b132e09bc3ca818d013619bc4ce87ab1322000429c80170d2a129c1228165131e26341a386c51682340c1b88a690322085c0f88db6812b09ac053409381c200046f68539176225b45c989530e8a0b344c487410126266c352899704de02543408993031a20746cc809b21e237ba04ac6a50395024e0708991000214e45d8896d1726254c6f689890e821d5c049899502f21a2c4cb814b14fa02544c68091130d052e345899704d6254c4c4899d1492052c48f83751922312423241799326000429c87410cae2ec44b68ded13122e4c4a980f584d608ba049c26b000214e45d8896d1726254c6f6898901261d02070c0010a722ec44b68b9312a637b44c487410162013c13580938d0a265c34080a7132500064c58037133602c43528991132e024c056899301c21d14299851b131a2dbc4ca8373131600dc4cd86a5132e02c44c884a7131a38c44c78001090103864c5803713361e54077898b006e266c3ca899d015a1a944cb80b11322129c070898f15c217ac5c1825e81c3262c01b899b0f5a26243ca86a5132e02c4070898703fe26744c884a70a362b62077c99d131600dc4cd86a5132e02c44c88995001e263c57081e2815b262c01b8e208127262c01b899b167e262c01b899b015a1e5417a89890d4a265c17b895304de0bbc4b682cd031a19bc0498987064e127a049c621131600dc4cd80ad0f2a024c4c780b105ee1a944cb8991094e05e471886951c0a2632056c98b012600dc05882f513360bdc177899d15c2071204dc98912da261c67b927b0479024e4c5803705ee02c4177800112d9020617b895305ea2624177896d0a721d04077899b0126014404087c1013607044c9409b85de014426582f7060603d44c3408180a2267413587b5132e029c4c980950102261a049c2f712a60bbc4b682f5131203bc4cd826b015a265c05389930a72263c0eb804f1a52267404a898701363ef4049842b131a113c0e181a11e5e24a204dc53904ea20ec27b84ed0135075e17b82ef12da0bd44c480ef133609ac056833b13221d7448f8c911312254c4cb826f0cf63042077c2450a721d04131899d057a2b843b282ef0a72098c17a82f706ce1ca4264859301de0c6c92441c5933a25b426e895313121a944cb87570162264461e88c7119e22843f18e87130e0384355825f131d05e617b82ef12da1a944cb87570162264425387410a7214cc4c5898d0002263c7188b3e80030144070899d0002261a077c98d132a1a944cb8757016226443a0874704c61eb417b899d1312254c363826f0cca1af2056c6a5133600dc4c5817912a614e44c7826b206208d43a08cd113120b3417787b5133a25b45708251123a245c4278ae310ee02b4351818d132502b619d86c110aa0ae439282910a9a152c19f80ef08f602b20e0c6a5133600dc4c585392062262411a82ef12da0cec668899d059a05e44a9818d0cea0dda0bcc691090904c6310803713161d5c37c8179132a1ad4028898f1a7624745ce8f63026226320bcc66d0df2179c4c4826b0eae05e44c780510f82070449b8147038a254c111896d14922c8421641c5894e09cc47a8ccc838300dc4c5826b098601bc4a980a712d905e625385e7131200dc4c587571a76247c4908c9111962a046538efb12a624dc75f82f700d234f20b5c5d719e2087205cc1a51f5a18cc23687291f1e494420083df07ba015c5eb80151cba08a42b2807f0c9a1ba44cd898b017226720a2c4a715b1013e02780b0803b00740a28e57094a0e542f585f3048216740a38d1a824301dc55840d5921e232c4828ae3038903361df8713078502b66bc891710ee1d2c3bd837f1bee0cec0f987fb1042311c2a682d508b20a4c0664043933a02b43ab82a5006e262c08885950a36320c02181d907ba11ac2038ae10d1e03542c14111815a262419d899d0e96264423e893681eb1a2c0ee40d58802132c4ce9269049d02b60278988813728dc934404f932a012406a82a50a6a09f4088898f01ea026c05680a3133a0cec3a5899312a606340278d78822347b46ad40f5809203ae29a8f6501ab028c830809b810e012204ace970e05020620f851080c715fc71a404f859e185448e891711ae213c4708ae31eb60ac418382f10c7d012601b898a8077123c07a4037812a012401b80a3133a137401d82e925f21ee47768c070cae013c6bd8ff1001e091c4c787c50102247448f88a1173a238464880630b564ab2031c9e313c224fc363821e809f264c01b804900763bb426e80a3053500ee02484dd006e013c297803b131e003c7d481fa8077012404a8037009e026c297803b0eae13740518323133a12e4040891d123e245c450883719222b8c67489bd140e25142708f091da60fb402d806301aa3ea45758a050cae4ea421882f1039a3fcc52d40d5940e26f45e98961240e0b6c0088fe7186205ac1f487cb0dc63fcc41986cf03bd020601b875709ba028c132404f806e028c26e82c70077012401d868109ba02540278c45010202ce26a8a8a8103263418480370146012401d86810eae1374191899d0a8e))) (q (ReplayFast.packedGroup 6 0x265c02189530cf6000449b80110d02045c4c884a7011e14ac2648e49040e2a140fa87a1081a267421d888511123a5c464898720aa29a40d1898e811f011c4cb808500d2045c4c884a7000224dc340804312a619ec008851b085638ec1f58559087902160348085011b3dec4cd408584d6011c4cb8069000e08cc28d816f1321001e119899105d2010c000852b1c8a32fc57b8007133a266c21182391f1e34ac4c74069808e010c0008069016200dc4c5853500e613240678dd705f202060f68e3480e702c401b898b014626741358989132e010c4a980730d02264c04a896d0102132c288856906a602ec9514081800224dc4c6804312a619ec008898904de02fc31a898f1b5a18a41a6808f03b624ac3678837081501ce000898d014602c401b898b0a6a267413580430e8e0be4039898f175a18a2039c001008602c401b898b0a6a1d1c17c8953126e00443ab80a3131209bc05f851106a60fac15d81a314f232a467b8871073d01a6039898b008e265c021895300d2264c4c88989000224dc22090130a5613242ca814d0a4101ce0348993008e01544cd89911312265c0218953000224dc220806f8912043c4ce4069808e015e71080559322010c0008989132e254c49b80550d020a8a02ac0911321011e02180010d4a1a144cd803713160adc126803b05f22c6428d804680771a141e981b1101e32f4295803b1549013e1088916808f1a94021800112da266c01b898b056e264449b898905f2297c23f899c8087000449b8043008e2644027851b00aa265c35280a91652266c4b6898904d6314a02ac0471322000449b804300aa266c6b48989028e013c28d84a70be2231c450805723d214fc7d4944680c7263c536815280af01544cd86ab00861a24027842900aa266c4c980570446207423b40578086013c023851b000224dc4c8898d094e01544cd8d691312051c2f888c315c6231c5ce88c50f2a26742d98dc1081e261c029896d00ae263c6d68f510ea23d3c481837d0115015e3b2815280ab1be4027898d008e264402186890eae00dc4c58055132610cc098866d1f22267411c88f3131e1b143268127007611bc0314055806e262c021842712da011c4c8804f131a146c02a899d187a071c02b898e80c70c841cb4057918a3a5c042898680ab01a4021404f8086013c034899c809f0154027874b072501563b680471322010c3448001126e013c4cb86a501522ca44cd896d131200dc19d8147131614ac264824f03362b84627404f8eda011c02186890df2173c4c580371336013c6b48988809f1db402380430d121be42e7898b006e266c3558993132200040f78936808f010c3448001126e02c4051826b006e26744c58535056e0a847908fa913120b344b680471492248c3f1813b01620cec0008937132e09ac4c98a49123a213c3fc891715c6235c01b898b01462674067866d131a187c0e681870b66290c3e58e8507de188a023c043016200dc4c585351f521a2415082b700020054023820d099201540df80dd04ea100c0a880e50461011e0218689016200dc4c582a10a6a3ea44b680a3133a000449b89891e420b341358a4912461f8c09d891715c62474427833b056e265c0e4898d085210cc0e685b3148620bc03186210a6a0eb40a884fd0522086c02b808c808701cc021899101d602c2021c0730002011c4cd806f010214ac049896d009e010a049c04700de02044cd80731c3e1644048c9930262265a040c001126e01bc4c481470122179c28d8081131901be04885e7165201bc4cb851b131a386c9564091808e266c13585e7132a0244594899700de146c6d68e2d0acd01be17980730a5601bc58c4091808e266c2f380730002024428d852b0126010c69e82ed12d9024e023899b00e6179c048851b0a5616546ac840d04d626540278e1f0b22264c3f0819508b9013e4c48047133609ac000893712da0944027892119a2232c65389968123000449b8989028e011c4cd826b17c9011e2f38073000224dc35280470a36024438e8dad00a2433c4ce898916ba4b2a048c0911ef601ca048c001126e01cc023898d0bce146c4c48147010317b406b88c680e7262c007898f006e02c403989890102266c3528997132212e4000893701de329c3ca88c7184247aa040c03713361a944cb80b11322000449b868f1c46097a039c98b000200dc058899113360bcc57b8f4b044e01ca027c691132e1a3c4c98995000224dc4c4804f132204c40a384a7133601cc0288081008e1ffc4c540819322146c4c68dad08f101ce34889970d1e264c4ca899d01de21a4023898c80df1a4434782f3197e2bdc35a4001800214e404980810e7601bc4b6807313122bdc81787b701221a3c79086b4812301bc4b6807313120004817899d0a720244099809300de25b403989890f6e265c040873b000214e457b899b012206e44c8902f133a026c24d898c813706e48178539099249a4361842303320c5c28f4091800201bc4b68073131206e44c880930f6e265c817899d01021cec29c8af71336265435a81cf130e29f4048898c80df00040378001034e264c03d809301021cec32b85391e4203444ca85930c2a3ee427f846107d6266c13588ac80e70e6c04980810e76000429c80730d1e1a447908993132e265402789910262266c3ca8047133a21a44c640738736) (q (ReplayFast.packedGroup 6 0x1034374864d0d0e3bec4cb401180a236b44c6898f000226645ce8b471ec24c2c70a840d0dd2264c94c8714801f09ac520872e800f09ac48440059a76266a000c001126e010c4a98005132a001c00789930c2a197c016899d00a2028c4c78991006e266c135803b0a56263428d8dad082e3d8c0b88011178a22ac45781b311aa22cc4448c0b0a9615346048e91088600fc6f0403b806e266c135800f005a26740518051131e00144ca89930c2a010c4a9803b0f42344c4b6818d035a265c0fc9027131a146c6d6927b223900ee016899d00a2263c0518991006e266c135800f000a26544c98007000224dc4c48131028e265c3ce826d1d422e9c4c6825d0b2a32a462740378d4a265c016899d0f2a028c4c88051131e003c0038005132a010c4a98001126e1a541108e49131900b60078007005a266c05886a5132e00dc2958090806f00144ca804312a6003c4c9802d13361a944cb80b113221db401b898f0fe624ac47081b512621f8c49788cb15c2001c00089370076340c10d803d1312024c8a388bf1b46014c1bf8db3067225b201ec02d13363dec003403b805a02c44cd876d008600ec1608b7d249100ee002802d13361a944cb80b113221db401b898f0fe624b464889950d8e010c4a9800f1326197c6148988806f00b44cd80070ae600b44cd86a5132e02c40078007000a00040ec8090805b00dc0168005132a003c3ab8b1b000e14d42f38993085e010c4a9865f000208cc4b68b33131e00ec4c68dad00c100ee05e81d8806f00b40028995001e1d5c58d87b5000e14d43a282cd132609ac3b6804312a6197c30a8001126e262413e93a5006e133464a898719ee425c84e8ca910720cd4368891d1246045446b87e31816050201bc02d000a2654007875716360004003853504fa1ed4199898f006e16542d5822d235900de135804312a600144ca800f132626241c8802d0eae2c6c00080070a6a09f42f3842f0cbe185449b8ac3212e261c12e898d1b5a105c0ed8e9d1106363a016c991001e001c00289950eae2c6c4c9826b0eda010c4a98001126e00b44c6852b03b202f44c480bf1bd6261c01b85951cfe2b8201bc001126e26240a38043000a003c1358111189e01144b6402d8022197c30a8417183a28fc74e8ac30da6234c46188830316302401e8eab03761fda007c007000a021a003c0ad1326262c01b899b0d4a265c002800f016226444c784b9132a010c4a98001126e1a5457a805f161a2622002c04312a6000449b802d000a26240238997000e1a044c9803b131600dc4cd80b100de264201dc0070d02264c0218953008e265c0028989005a013c00089370a56132468580cf132201541399013133621cc2ca8ad1228e34e4211926919ed001e023802d000e00ec4c5852b099201244c8808101390126016803b131614ac003804312a6011c4cb80051312000449b85e704e60154439899b228e09741318cf68077011c4cb8001126e00144c480370162264401d88c9194d00ee0238997006e02c44c880051312010c4a9826f0cf64042003c047132e010c4a98001126e004400280bf131200b44b682f916321d1c4c5852f00ca02ac1988819053a264a002c04f005a00ec4c8804312a6000449b8011000a1eb43d087b7133626744cb80370cf6129c4c5852b0992001c4b68049087a10ec1f5840d09fe35fc0e88522809322144448e971192261c82a8109131d001601680050d4a1a144cd8e490091001601680430002015c4c98681040e392458b8aaf000a4bdc3884057805a013c01d89970086015c003898b006e266c86781fc80af013c016803b1322010c4a98001126e25b4198898b06de265c253867b011a244c02c89871196042440d898f20aa267201dcb1f0a5e1ee43428492805b013c016804312a6000401d80b1014600dc4ce898b056e14d40398157169e1ee4150846712da0dbc08b8657025e04d497d8993031a0ddc1928e61044a0c7a01dc04300761be402b806900aa266c3ca87d880d3015c027838f0f423b3202bc03b0df201a44cd808f010a023402b408f8a36263400091e9012a0e6c867898f011e26743a8804300020c0c0929446812b262c4c88001126e262404980531d6625b2049c989133a010c4a98001126e261c67b91d31b3d0216034808481231be402180011ef61102042c03b0df2010c000808d088101a64ce803b0a3626440278037131608e44c783db021248fa01dc51b009e010c4cb86a51336093401b898b00d20c0c4c38109131e36b44cb86a51336010c1268069133a00dc4c5826b009e043431a803b0daa245c1284069809e010c000879d14be1b7c8ac82f8809f011c4cb800100d2013c4c58037133602c43d690cf1322263c25c80851f3626742538ae10bd63754463899311421a0458b9446810b013c4c580370162266c0348001010a25b4047c53f058102164c6804f131600dc058851b000224dc4c88047132e2e5c5fd404f80d20e6c02389970086254c000808512da0dbc046808f1326244c0488991019e024c1f5804e8127010c4a9867b1322028c257899c809f2634051899d04d614444c78dad0b56013c6674091808e01a4042808d0086254c000896d132e023c4c9867b126e00442f384a700b2222c4658e5b08760fac20680910a3630f2048c52b099236e4291408f808e01a4042808d12da) (ReplayFast.packedGroup 6 0x6c9d3848d037e293a098c157056a1db404e81310b2a1dec9fd801a82631dac11b80cf14c605e2096c157056a0dd4098801b0ef616540678179025a47d428086ab1c1d04c60ab82b5274e0e1c83183b10262025427e806700c20c3c0bc848d031504c60ab82b50266033c0bc813102d6036c0308147165a412c8b7411d81ee0b142c990411f1d0266298832f147a02641db411b8d9e125a08cc4b91499035e1408237276902e605c80d722b904365338429119a049c09f80ce81af02e43558085133602041da40998a62026205cc08512da06a400082cd132619c40e080d7132e072c4ce81d102be02e41ba83c3077e1ecc13080811336075c014810d121a1dd4855410d93360204042867100520e544838905121e128c46a8b2115c634246fb82ad05560a9c1a183410c4a1fb408c811d0e421ff477440b9810a06a400081d102be035c4cb81cb133a07044c9867101720b3408687b3276a0984140827b1a020e5424c83b90c1e00c42ca814d0ea2472a086c085039626744c986710102472c04289930ce22efc2ca808501ae266c0e586b503a226740e081a912da00040b4810d0b6a046c2d8898d10c214c409288b9130e147c29093f1084a4e9c69b4169810a035c4cb81cb133a02044b689931336075c33880b9039200041cd8bbd02d1075e042867118ee2a5a0b4c7790d9e2d143fb8845148619c40b4870709460bf452c41d1810a035c4cb81cb133a264c4c88029120e2c840e7936f010a035c4cb896d132200a44828ae3121a22244838aed094e072c4ce89930ce20b640d480b9039200045b881d10a36169c250898b07f22a1c21e877900261b3c5bd41d1987e02120e7c029121a32442538671187e1dd437f41cb810a035c4cb81c1132600045f481cb13361e6c014890715da33a46cc898a83972fa404280d7132e264c0e2c74d1211035e06b8993010a38544838b21038a000404281a902b22d249b741c7950e1de20e2c993010a0b340e0800101720a1470a890707921ec4662899a838300044c983251bf2021433880811b2506fe06d818a82e305040df414782e205e209fc13f028e009a0dfc127019d04ce0a88133006106ee0679279031506e61aa82992051031e459885b116e031c1d341b58cee19f44b240918dd21e648c780911d9906ce0d881c30d42002c358848d032906b65148084834f19c41b641a391de0a7a0d0c597065505a61388276803300640b4412389922b42050c5a1014103663a980d8808719dc02141118afa0442084c02102110096012812281db1bcc076419b84761c520ccc5470b1500262a38008832b151c22a41918a8e176a0c5c565131d05e62b0898e82e349944c7416f95e6263a0b5c44d131d05962ba898e82c715e44c740db81b6263a06fc0df131d055e2b9898e82a715dc4c741518ba2263a0a6c5bd131d052e2dd898e828f15bc4c741418ada263a09fc56b131d04ee2b4898e826b11444c741338b9a263a098c447131d04be229898e8253112c4c7412794e6263a092c4d1131d045e005842321c504563a88c74805f00bc67c41118ec6058a087c2d303ed042611b843681eb357402340f19e4a0212077c65b27d903b6017812881d71d4417840e7899210ca072cce510d90386172861c81bb1b7c85f40d7800a2672068ccff0101033e2af898e817f158c4c740bd8ea61dea05dc07d22dd00060008a2c8173000420440b7800239ea058c001069502b600093508157000429e40a980020bfa053c00113fd028e00089c2813b00043e1409b8002285a04ac0010a85024e00089e4810f00042a2406f80022602034c001142101460008692808f0004504402d80021a62002c0470736021c02886a9005a0014037870f01e20f4c73b8aa4800b000435286a3000a2662016c6a50d461b640288085005a2a4c0b5870f070201a4049402d810a1a94351802d1336024e0408a411326303c4ca402d8db2014404383130126193420680850d4a011c3518081131e00b450089e71ec221e44878e15141500b61cd8759123a2e745a38d110a3600b434b40938db21a1c387878b15121e3409a848d1552079a034c069177600c2023c0010d4a011c4cc408f8ce23762023c047131101e603c9068808f1a8c023800580a2263c4ca8993181e241c5908004808f011c3d280870db2106c71791590bb9021e04389890d4a266c04286a30f46023c59389951326196c5e180ed07f5023e076808f0db21e8c0439219132a02460288cc3026a194c5ac825520ca09e41f180e6811f1a940008051131e266c4cc8667040902360008bed1331021e3d186d9078902160008998810309ac4cd4079a33211ac02b903d233e0d4487d40738eaa1d4c60c406fa52637ba034c21501e209e2033c46f045501861a8847280bf0b4c77a40598c2e107202bc07b241d01563b1881c80a71e6c7ca8b611709013e1a7879b071623643c688c1092901363cd863a80930d2414c82c9058a0b940d54035806a1f2a023c7a503f1011652787652251010e1698731120e213473180670e4a22a201fc0230a6e01e42818371080d00f65eb8f4080771eec25584ad00622ad4816838d04fe4b2201bc2e5017100b60008999005a02dc4a9402d8002266470a8993086a25b45e580290e5e26244cb86670f4a265436f804c802301444c78011118e36b44c68f612616)))) (q (q (ReplayFast.packedGroup 6 0x52c005c141009604a40978a6b004e002c02fc0db0689012e5548170807f03ac0a58039828200ce092813f02f1008e1fc86771fe900460a58141024a033a005c127028d0026355808513262624008800924f6008c01c8001001625b45f484dd000a1f843988907109a216c02f8991276e00fc38e84c7098a00ca01fc0ad17d1008e4c98989007e0024008800b00462fa426284c70e3a49ec002800112da13744cb866b1472241c426885b00be00ce4c3832717fe060c0c38c470f8e20fc40482430a9230cc0354023801200440058d6f24f600e4000896d0e6624145cc8991006626240028023132d00ce0028be90b26447c7b0840d008d008e5f48023006602a402540238e561ba45f4817d23e2293c350802309160652025c733120e22d430b89030cd6213402f890f11962434648885b17d2137477487d51012210c4c3832707e2090c1598d19003a01aa008c0110b261324005912117d200e402580a70126026c64380690dd2011c7708aa8809700442c980390016448405880090002447c39889051732012c030899080972fa44fe8f61081a473c023d0650dd206f4016864c802302144c48011008e14b41b3881c808f002c8908009007200040588731121e232c09c899680230214004800b22420004058804700222634398890517322fa425f930a802300e400583130012448400080b1008e26443988905173226345f48f61081a419482c80110385011e01c851a807f00e44c8400b801200e4005803f133a132465982b5096a1d4402580a300de024c0238987014e0dec18183271b5e0eac5d08929125a24bc209806910b6031c64888cb01ce487472086870192040404d404b80960ad201fc99d010a00e4005859319660ad43a88009000200fa005c99d010a034c00580090072012e000804b0ea22be46d0404b80021d442cd80f3137627e44d38979009603ec1938731120e2414488885b15c61f8c18581430742032c2a48f8d1d0a37f2082ce0f0375034e04289930072002400580d302ae02dc2ca8cf70ce2472c352801a801700e4005881c81f719c44fc40f98b36264205bc0a502f2033c296830f1c1e02da025c04b137503be20789030115034e352858701de00e404e899d1b32293c069810501f61d442808e0f08e203e4051809b130e051405340f98162267467b91ca81df00e404e881c81a7041407d85011c1e062a048c69d042a49ba01cc6a5010a15f401c80091fb22fa405c8091149e1aac53687e1020a49ec3988907132a264c30a8b8707d6140425a80ad916a02a63aa8986807f2be456340398d5600fc01c40a5856a389c067403f8afa00fc52740398d4a02142be80390a521aac26484f91efe0f7409140398d5600240548039133a02c405c8733120a2e645718907116602945358997008a263422b8751097e3df4186811b1122045201cc0b1001202e4399890517322b8c48388b3015215f45278d99133a052467b803902920dd469b859309fa181c08580c5131a1d4425f85ab0a9900e6187834524fe0f2c0a48375132e0c74146898d0ea212fc7be85ab1eb23c34186811b132618643e580390a9902a6355800901721ccc4828ae3056a15f405680a9133a006c6d0859502f2033c1878168815b002405c8733120a2b8c15a857d0ed6293c056899d003603e46d040ad856a06fc06d8e0f232205e2054c2b50afa29ac2318df31ba6062a030c06117d1012e501837b134d011639b8905173206744f484130b523532004c0090d620d92012cf7d0eee166c4ee40098b0e0022005c6a501390026005800900163f645f486ab0d4a02c4133808502c241a439b8907121a241446a88e31732009405684b50b26447c02283e502ea05cc0c0802d1b9a012c02b85971ec203bc6be91cf05ba26fa025c9f9009627ea012c6ab0d4a02c4042816100163f648348737120e23544828b9917d20fac01281ab00ae443c50789e100c3165c56a405793be3d8c50240258d563dfc1ee8e0f004a047a004cfd917d2293c03e86ab0352015c06980b707ba415c03091630056059c004810a80171aac13386a5013a02a4527807d1d9e0084011808502c2002c2c984fd0a02437430385fb1c1e042c0678c9501621cdc4828ae3001200ac10c8bd10d8a2cd2054c07b0a6e357c054850283732c447a889dc81a7025406941ab93f22e1c4fd41a9949e3dfc03e80b681a702dc27e80a987c23dfa005c00b1f1e293c03e82c9058a065c0544061901a0abc5f5405786aa0a640698a4f0d661ac4030816700fa02a40859233032e164c703905701290096834807b171e0a640dc8057004a401401681e10355058604281cb011a06a48cf83e51abe146c0b081c1120a26744c88b990021072e04681a9233e0f946af82cd039605840eb82cd011a072c0d483e51abe467c05180a70126261c6e08ae503a1075e3b68cf70a36075c0e08905131a26444c38ae31b81075e4de899f0ce21d4c8e541d182c2070404241cb86aa3e8a0e0ce15132506a60d68a2b014505ae39283050a9905360ab82b5149e1ac406d81bf091a04bc9d38ba2826305ac3bd801b029a2c440ab82b50262293c35880db037e04bc5d1416b9622055c15a80f98b2a033c0bc8157056a293c35580f902d3383c280414d9622055c15a81790ef6006c09fc0db149d04c61ba8b110262055c15a85950ef6) (q (ReplayFast.packedGroup 6 0x661708a39120a2b8c0398f0107063b7c3fd8a43126e254c48688e31922241c57688d517a6006c2cd801d132a1b1c30a8ae716ce008c72b8019097633cc708401b95c622cc5768bd3017a0ca400e84b902320a540b584e100b60ea43e740098086264400a82e1147224145718003130e01cc78083831dbe290c49b8b99120e23540008bd324920d7c6cc80090a36263400d8157056a293c359807d1b1614041dd83eb0216188c02a80c50e421c8c76080890081006e5cc84bf1e9e0a54044808b079a0152004c4c9001216542cd815700350076092872b005a135200dca4f019e04bc05d400980362f4c64e92cb0d8a00b401940038086000c004801d01f2009200ec01500122f4c397890715da264c4c5896d126e254c0328cb905ad0026001804301f2018a001c0030012009400e8996804b00041a7829921aa00940b18153004e083c1ab8abf07622d9200ec003002a2f4c397890711aa264c4c5896d126e254c032818d05ae1c8c5294009802a2f4c02180030e5e241457183010ea22b1c3bd83750012000414c8a4b06ae2f5c02440098012262a001c063132e000400f801517a647844828b9915c60c04170839b0ea20674563877b1bee164c0018937131a0cf44334003800200540168003022e49a2004c0b90e66241457189070ea226442cd80d5005200243bb8821023500560218b9f120a2b8c02f8039002a265c4c380d90d8e019c8eb8328802b018401c800100be0b94021801d173e2414571890711aa021c00a806700a201640b1815301c2009c9c3896680b301642ca92cb06521c6c4d48bf71341019e03f800080c3010c00e8b9f120e2bb448788cb00ce166c4c580610051019e5ee89cc80c330f44c840398002017c172801d002a0a6401c8bcd17ae220452583b300fe0144a25820280bf00745cf890715da23544c5899312da24dc0328ec680b3049406781792002499a022d0d3004b00041a78025149e017c09340258002293c0df812f026a1a7c53493a71e1500760e480430002012c05c8733120a2b8c01284c90e560a340228d6f132e007409681570992000400180b700b205447d2813323064cac77f401d808602e4399890f11962414571890d1922241c42680b1033a264c4c3896d132224dc00e8c03026238440c7832d0831011600088950ec6000402580250602010c05c8733120a2b8c058839b008a1d444cb819d132224dc098859b0fba37dc09e40559d0a188a022c0010992053405b4025808602e4399890517322b8c48380b1012a015400d8997004a055c02c4025817200940dc804504921dd44c8899312da24dc4c684bf01de3d3a02cc2b509f2041427e405580860254000834f00b21d4401281b903221b141ba8db7168201542c98e0709f213f452780671efe0c7c70780ff09660f7404b8137012101660008157029a0292025c00100fe000a021ce4d000100fe0d089f8807b0d8c7c289a080730d541a28197007900ce26a864d0c9e1cac21281b11531000604286ab132600cc0008be9006b12e404740298b3612e43a88907120a243c06a8aed11662b8c36a88cb1b5213842a58df708620f3c21c4023830a189a000c6a50001002625c8aed1166138c16a81d48003021435589891932264c01a80290066265c004809d133a19ac65290d50cd61cbc48788cb120e213446a8b4700021dfc1ce882512da0dfc1be810f1b650006335872f121a324472b8001120e00e43b9802312d900e62d385a50e5e24443f1890d1922241c57687790e3a25b497f87d10bd100d64cb8033173e241c4878911006a232c3f18993109a23544ce86cf0d9a1b14014866b007200044b68023021e1dbc3b8820b180a2e2201cc009013a267405790d51b5e261a01ac9970066264c48788cb120a2d1c004899d0052263428d8f87104a068a014c0091321008e33588d5109a043c57681cd066e3c040d78a431ce612ec97f40098d4a0022008c67113250026042899d00122622005cb99096e103c73481a7052a00d2004c6ab0022002467b8023006602c45cf8907121a241457688e315c614141be837f0bce264c1fc812b02962a1c0058777132a200430a82fa8013004467b8009132e00441bf80230d8a046c4c589930052241c4268aed11aa2d04057804b12da01a4021810f14b100ce004898a80231aac4cb8011007200a4486890511c62b8c63f87790efe26a438d87510b2a0504005803301e900e64cb8011007202c43978907120a2bb457181c6807300244e7803f193200249c987790efe1d442ca8038807f00244e48029121a24144718ae3259e4e4c3bf8f7d13a21654005c141007e2d04005403f8dda1bac01880df0d3602fa008c9970012262c011899301622e7c4828ae300c22414571803f01d60044097812900b202340d680b906ca3e3c9ef4059920a2b8c071811312221f8c4868889120e235428286cd0d8e0e9402c887d10f601aa02cc6fd217a01645fb406b8fce241457189110fc62434444890715da235403583a502261c74047406b87f21bf4137843d17ee3b1c009805b1d0901a625c8de480c31b3c28280b10bce01a403080f1130e1d4c0958f1e80c31414058806080d301a416681ad01720d5414c872b07fa0b0a034c6cf0a0a02c42f380619472241c5768060804700244cb898b1326008c4c6406187f204ac5438f1e8097) (ReplayFast.packedGroup 5 0x31140cf817b0d721adc1c4403180660022017c02d1c6a0d74341806d006d0086016802b0cfe1e9401080dc805700b433f8037034a053c65886b88043070c015802f00762f82005c02d0d6e2ad433f803d004e01f407b859300ea002c0b28501023a13f420082e71f1e05bc04a92410a32438a006c02d0d52356c36b8687093a2eec64b83f5004200c451e8bc7001900fe36b8687021900f679c802c80532674014899080171ae4016813b056a05741ae807d0216140407b800a8073199c33e8962806b00b417281a502fe01f471a402d805a0212019c01d0e6500b6004802d01721d82016cbe901722bea014c98b01422632001c003239500060008398804b00046544023800243e2010c0011f15007e001875e803b241c590801b80061d6200cc993001219c400740158dae1a1c1c28c9701310026000899a80070204000c6a5010a0004001879b001213c4004801d0002000c3cd90230b922fa400a81990206006c3b68d1506be008459282cd01fa2c4c355801901a22f4c02e8907120a23545cc801f051a1c8c92981810c4a015c4fc401f95da00f445a84e1078e4ab42cb8188803b000400180090b92408c3cd8be905ca007400f8199004e035c084401f8002000c00490230f360b94072838d071e00c41c5835f020e50b46d38a5d0f15007600090230aaa0442004c6ab0011006e001804d0001006600080531f2a1e6c5f486e91ada06cc98780308013265c00a80190086000c4c880b90fc21cc448389051732243c4658aed000225b43cd8be90eda0e6c31d8d15009e49ec01e800913be26a401f8f8480132bb46a8898d0012265200cc0030002014c7cd8f9507a21e6c374804f1ada00c424880471b4d005600191370001004e173815900ee030a005c40102dd0026335872f120a2e641bc890711aa03a430a8aed1bca36f448788cb121a238c53d8c891b6a0fcc2d181b680072674355899713260004001800b05ce0d7c3358009013e005400e8019173e006c483890d120a2354576888915c63c044c3898b1dbe0e0c1fc84a70fee10f43f3801303a639d200ec003001619ac51c89070032262c1fc8d4a80371c6c38e87531342189c81581a6803300041af91df0106012c0bb8154802b010c4c8400b8086002405c8a39120e2414571866b109a2644005898700e625b44c58e651dbe0e0c78081af1ce60cb40c78cd68017010c4c88043017228e44828ae3039e04c2004c9971326000402280090172007c01a898a8013010c0228a39120a2b8c4c881cf1621000e4cb899300860054001924905c228e44828ae3130e26440398edf07063c0452180091316006428d800b1319))) (q (ReplayFast.packedGroup 4 0x1044ce4003801626740018997132a1b1c71c92e080170024001800b036a50e2005c003001600bc006c0030012264c003c007132d002e4ce800911fe4e12001c02d00620b34012800b1456023467b899d00121a1c0068003007a030464081a51f1e1ae41ee81210596056c0cd83250046345c2ca8708800700c4005802519ee267400680131456002400882050006165401f4013806228ac00a808c801b002c004899d004a003428d8208801b00c40068a2a8017009401882cd00560b8400580430cfe00f400986e10d6e00b40af8283004e05b403b8c6680271adc016867f1f5e0a0c67790be801700b4015803105c2005c4ce8009004a01241cd800b0156004c014872f0d721012014c0290011002e0168031059a00ec33f803d00161adc69d8ab5004e245c0ac8ae3019a0dd40dc4049805a00c40158025059a010c33f8faf0165010e0158009133a00ee202938480570094004802b0037006c021891c804b00ec0124047a5b645a467282ea808b00b4018808d145610d40eb402580121a8c01289951326196c6374041805a00c40468a2b086a010429691991f1e0f746418595214a24ac021cb470381010603c802c807700ec00440398072081201dc03b00721bec397403b805a02d46cd800e806f00b43418036804300b433f80dd0042) (q (ReplayFast.packedGroup 3 0xb4002800b086a06944c589970cee00b40018be900620b34637872f064a241c1658aed00e10016016800b086a06940018be90d1a00245588a2f19620fac192898b003e0b7c48e400180120004001800b000a06d4007400597d2008401c4001805a0004004800b006e02d44ca8997003a28c2000c009000a000c006800b001e00b40d2865711fe28bc0c98aaf000211b40768ab5004e1ebc140838f0f2d003601a800b800a265c4c98009000607145f44005800a000e018800b1456002c018808d005a002c67b899d0012000c008800d034a1a0c0c9819b0d8a3032008c02d0016267403d83e50022011c02240118016) (ReplayFast.packedGroup 2 0x850012000400182e10065000600180010032001c00e8d10800700240018001000a003c32b801b0016007427d400b83d600b2003cd330059001614c802c800700b4173800100061ab436540038012264c0038001005a0a6435486a7235d00060188001011a00040188a2b0012)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  intro h27 h44 h46 h53 h58 h59 h64 h91 h100 h113 h118 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u54 := (R u118 Z2753 118)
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
  have u117 := (R (R (R Z4072 u27 27) u53 53) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1001,Z4145,Z1001,Z1001⟩,Z1727,Z2470⟩,⟨⟨(R Z469 u66 66),Z3651,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1200,(R u7 Z1978 7),Z2675⟩,⟨⟨(R u70 Z673 70),Z3841,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,(R Z2168 u122 122),(R (R Z2881 u54 54) u64 64)⟩,⟨⟨Z845,Z4060,Z845,Z845⟩,Z1549,Z2369,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3443,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1069 6),Z4167,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1784,Z2541⟩,⟨⟨Z528,Z3710,Z528,Z528⟩,(R u121 Z1261 121),(R u36 Z2022 36),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3878,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1479 u125 125),(R Z2219 u123 123),(R u57 Z2926 57)⟩,⟨⟨Z882,Z4079,Z882,Z882⟩,(R Z1610 u64 64),Z2388,Z3297⟩⟩,⟨⟨⟨Z391,Z3522,Z391,Z391⟩,(R u7 Z1120 7),Z1857,(R Z2618 u59 59)⟩,⟨⟨Z578,Z3757,Z578,Z578⟩,Z1306,(R u57 Z2078 57),(R u118 Z2797 118)⟩,⟨⟨Z751,Z4023,Z751,Z751⟩,Z1499,(R Z2273 u100 100),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z937,Z4098,Z937,Z937⟩,Z1635,Z2412,Z3314⟩⟩,⟨⟨⟨Z433,Z3596,Z433,Z433⟩,Z1163,(R u70 Z1940 70),Z2652⟩,⟨⟨Z625,Z3787,Z625,Z625⟩,Z1395,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2838⟩,⟨⟨(R Z786 u72 72),Z4041,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1522,(R Z2325 u125 125),(R (R (R (R Z3184 u46 46) u54 54) u58 58) u64 64)⟩,⟨⟨Z977,Z4126,Z977,Z977⟩,(R u65 Z1675 65),Z2432,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,Z4150,Z1009,Z1009⟩,(R Z1744 u66 66),Z2482⟩,⟨⟨Z478,Z3656,Z478,Z478⟩,(R Z1212 u72 72),(R u71 Z1994 71),Z2682⟩,⟨⟨(R u70 Z679 70),Z3860,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1450,(R (R Z2191 u44 44) u59 59),(R u118 Z2887 118)⟩,⟨⟨Z856,(R (R Z4064 u27 27) u91 91),Z856,Z856⟩,Z1563,Z2376,Z3257⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3470,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1091 70),(R (R Z1795 u67 67) u100 100),(R (R Z2566 u54 54) u58 58)⟩,⟨⟨(R Z552 u44 44),Z3716,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1277,(R Z2035 u8 8),(R u118 (R u117 Z2783 117) 118)⟩,⟨⟨(R u71 Z721 71),Z3882,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,Z2250,(R u121 Z2944 121)⟩,⟨⟨(R Z892 u66 66),Z4083,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1614,Z2393,Z3301⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3550,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1130 7),Z1883,Z2630⟩,⟨⟨Z596,Z3761,Z596,Z596⟩,(R Z1320 u122 122),(R u121 Z2093 121),Z2812⟩,⟨⟨(R Z760 u8 8),Z4028,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1508,Z2289,(R Z3104 u122 122)⟩,⟨⟨Z951,Z4113,Z951,Z951⟩,Z1639,Z2416,Z3318⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3613,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1174,(R u118 (R u70 Z1947 70) 118),(R u36 Z2657 36)⟩,⟨⟨(R Z632 u69 69),Z3824,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1414,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u117 Z2843 117)⟩,⟨⟨Z792,Z4046,Z792,Z792⟩,Z1528,Z2356,(R u118 Z3204 118)⟩,⟨⟨Z982,Z4131,Z982,Z982⟩,(R Z1687 u113 113),Z2444,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3422,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1041,Z4155,Z1041,Z1041⟩,(R u36 Z1749 36),Z2486⟩,⟨⟨Z504,Z3663,Z504,Z504⟩,(R u57 Z1225 57),(R u71 Z2002 71),Z2691⟩,⟨⟨(R u7 Z691 7),Z3864,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,(R Z2196 u59 59),(R u118 Z2897 118)⟩,⟨⟨(R Z866 u2 2),(R (R Z4069 u27 27) u91 91),(R Z866 u2 2),(R Z866 u2 2)⟩,Z1575,Z2380,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3491,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u118 (R u70 Z1099 70) 118),(R u36 Z1802 36),(R u118 Z2586 118)⟩,⟨⟨Z559,Z3722,Z559,Z559⟩,(R Z1291 u58 58),(R (R Z2060 u72 72) u100 100),(R u118 (R u117 Z2787 117) 118)⟩,⟨⟨(R u71 Z729 71),Z3886,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,Z2256,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z898,Z4088,Z898,Z898⟩,Z1620,Z2398,Z3305⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3568,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1146 71),(R u117 Z1892 117),(R Z2643 u113 113)⟩,⟨⟨Z607,Z3767,Z607,Z607⟩,Z1387,(R u121 Z2102 121),Z2823⟩,⟨⟨Z769,Z4032,Z769,Z769⟩,Z1512,Z2302,(R u57 Z3117 57)⟩,⟨⟨Z964,Z4117,Z964,Z964⟩,(R u1 Z1649 1),Z2421,Z3323⟩⟩,⟨⟨⟨Z453,Z3617,Z453,Z453⟩,(R Z1184 u8 8),(R u7 Z1962 7),(R u36 Z2661 36)⟩,⟨⟨(R u6 Z644 6),Z3829,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1418,Z2154,(R u117 Z2847 117)⟩,⟨⟨(R u1 Z811 1),Z4050,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1532,Z2360,Z3226⟩,⟨⟨Z987,Z4136,Z987,Z987⟩,Z1698,(R (R Z2460 u44 44) u64 64),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3436,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1051 u69 69),Z4163,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1760,(R u57 Z2497 57)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3690,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u121 Z1249 121),Z2011,(R Z2699 u100 100)⟩,⟨⟨(R u7 Z700 7),Z3874,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1471,Z2205,Z2910⟩,⟨⟨Z875,(R (R Z4074 u27 27) u91 91),Z875,Z875⟩,(R Z1586 u91 91),Z2384,Z3293⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3512,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1110,(R (R u36 Z1823 36) u44 44),Z2606⟩,⟨⟨Z571,Z3739,Z571,Z571⟩,(R Z1295 u58 58),(R u57 Z2070 57),(R u118 Z2792 118)⟩,⟨⟨Z739,Z4018,Z739,Z739⟩,Z1493,Z2265,Z3095⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4093,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1628,Z2406,Z3309⟩⟩,⟨⟨⟨Z424,Z3589,Z424,Z424⟩,(R u71 Z1153 71),(R u6 Z1909 6),Z2648⟩,⟨⟨Z613,Z3780,Z613,Z613⟩,Z1391,(R u121 Z2109 121),(R u117 Z2834 117)⟩,⟨⟨Z777,Z4037,Z777,Z777⟩,Z1517,Z2315,(R (R (R (R Z3179 u46 46) u54 54) u58 58) u64 64)⟩,⟨⟨Z969,Z4122,Z969,Z969⟩,(R u1 Z1659 1),Z2427,Z3328⟩⟩,⟨⟨⟨Z460,Z3623,Z460,Z460⟩,Z1191,(R u7 Z1971 7),Z2665⟩,⟨⟨(R u70 Z664 70),Z3835,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1422 u91 91),(R Z2164 u122 122),Z2859⟩,⟨⟨(R u65 Z830 65),Z4055,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1537,Z2365,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z993,Z4140,Z993,Z993⟩,(R u36 Z1707 36),Z2466,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3401,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1002,Z4146,Z1002,Z1002⟩,Z1736,Z2474⟩,⟨⟨(R Z471 u66 66),Z3652,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1204,(R u71 Z1988 71),Z2677⟩,⟨⟨(R u70 Z674 70),Z3854,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1431,(R Z2169 u122 122),(R (R Z2883 u54 54) u64 64)⟩,⟨⟨Z847,Z4061,Z847,Z847⟩,Z1550,Z2371,Z3245⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3445,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1074 6),Z1786,(R (R Z2562 u54 54) u58 58)⟩,⟨⟨Z529,Z3712,Z529,Z529⟩,(R Z1263 u91 91),(R u36 Z2023 36),(R u118 (R u117 Z2780 117) 118)⟩,⟨⟨(R u71 Z714 71),Z3879,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1480 u125 125),(R Z2220 u123 123),(R u57 Z2927 57)⟩,⟨⟨Z884,Z4080,Z884,Z884⟩,(R Z1611 u64 64),Z2389,Z3298⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3524,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1124 7),(R (R Z1875 u5 5) u53 53),(R Z2619 u59 59)⟩,⟨⟨Z579,Z3758,Z579,Z579⟩,(R Z1317 u122 122),(R u57 Z2080 57),(R u118 Z2805 118)⟩,⟨⟨Z752,Z4024,Z752,Z752⟩,Z1500,(R Z2274 u100 100),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4099,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1636,Z2413,Z3315⟩⟩,⟨⟨⟨Z434,Z3602,Z434,Z434⟩,Z1168,(R u118 (R u70 Z1941 70) 118),(R u36 Z2653 36)⟩,⟨⟨(R Z627 u69 69),Z3789,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1400 u27 27),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2839⟩,⟨⟨(R Z787 u72 72),Z4042,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1523,(R Z2326 u125 125),(R u118 Z3198 118)⟩,⟨⟨Z978,Z4128,Z978,Z978⟩,(R u65 Z1679 65),Z2433,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3415,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4151,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R (R Z1745 u66 66) u100 100),Z2483⟩,⟨⟨Z481,Z3658,Z481,Z481⟩,(R Z1213 u72 72),(R u71 Z1997 71),Z2684⟩,⟨⟨Z682,Z3861,Z682,Z682⟩,Z1451,(R (R Z2193 u44 44) u59 59),(R u118 Z2888 118)⟩,⟨⟨Z858,(R (R Z4066 u27 27) u91 91),Z858,Z858⟩,Z1564,Z2377,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3471,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u118 (R u70 Z1093 70) 118),(R (R Z1796 u67 67) u100 100),(R (R Z2567 u54 54) u58 58)⟩,⟨⟨(R Z553 u44 44),Z3718,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1280,Z2045,(R u118 (R u117 Z2784 117) 118)⟩,⟨⟨(R u71 Z723 71),Z3883,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1485,Z2252,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z894 u66 66),Z4084,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1615,Z2394,Z3302⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3563,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),(R u117 Z1886 117),Z2639⟩,⟨⟨Z599,Z3762,Z599,Z599⟩,(R Z1321 u122 122),(R u121 Z2096 121),Z2813⟩,⟨⟨(R Z761 u8 8),Z4029,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1509,(R Z2297 u46 46),(R u57 Z3106 57)⟩,⟨⟨Z952,Z4114,Z952,Z952⟩,Z1640,Z2418,Z3319⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3614,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1176,(R u70 Z1949 70),Z2658⟩,⟨⟨Z633,Z3826,Z633,Z633⟩,Z1415,Z2145,(R u117 Z2844 117)⟩,⟨⟨(R u1 Z795 1),Z4047,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1529,Z2357,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z983,Z4132,Z983,Z983⟩,Z1693,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3424,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u117 Z1043 117),Z4156,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u36 Z1751 36),Z2487⟩,⟨⟨Z507,Z3665,Z507,Z507⟩,(R u57 Z1226 57),(R u71 Z2003 71),(R Z2694 u100 100)⟩,⟨⟨(R u7 Z694 7),Z3866,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1465,Z2197,(R u118 Z2900 118)⟩,⟨⟨(R Z868 u2 2),(R (R Z4070 u27 27) u91 91),(R Z868 u2 2),(R Z868 u2 2)⟩,Z1576,Z2381,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z368,Z3500,Z368,Z368⟩,(R u70 Z1100 70),(R u36 Z1811 36),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z562,Z3733,Z562,Z562⟩,(R Z1292 u58 58),(R (R Z2063 u72 72) u100 100),(R u118 (R u117 Z2788 117) 118)⟩,⟨⟨(R u71 Z730 71),Z4015,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1490,Z2259,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z902,Z4089,Z902,Z902⟩,Z1622,Z2399,Z3306⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3569,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1148 71),(R u117 Z1895 117),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z609,Z3775,Z609,Z609⟩,Z1388,(R u121 Z2104 121),Z2824⟩,⟨⟨Z771,(R (R Z4033 u27 27) u91 91),Z771,Z771⟩,Z1513,Z2304,(R u57 Z3118 57)⟩,⟨⟨Z965,Z4119,Z965,Z965⟩,(R u1 Z1650 1),Z2422,Z3324⟩⟩,⟨⟨⟨Z454,Z3618,Z454,Z454⟩,(R Z1186 u8 8),(R u7 Z1965 7),Z2662⟩,⟨⟨(R u6 Z647 6),Z3830,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1419,Z2156,Z2849⟩,⟨⟨(R u65 Z821 65),Z4052,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1533,Z2361,Z3227⟩,⟨⟨Z989,Z4137,Z989,Z989⟩,Z1701,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3437,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1057,Z4164,Z1057,Z1057⟩,Z1763,(R u57 Z2502 57)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3696,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u121 Z1251 121),Z2013,(R u118 (R u117 Z2729 117) 118)⟩,⟨⟨(R u7 Z701 7),Z3875,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1476 u125 125),Z2207,(R u57 Z2923 57)⟩,⟨⟨Z876,(R (R Z4075 u27 27) u91 91),Z876,Z876⟩,Z1587,Z2385,Z3294⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3517,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1113 7),(R (R u36 Z1824 36) u44 44),Z2613⟩,⟨⟨Z574,Z3752,Z574,Z574⟩,Z1298,(R u57 Z2072 57),(R u118 Z2793 118)⟩,⟨⟨Z745,Z4019,Z745,Z745⟩,Z1494,Z2268,Z3096⟩,⟨⟨Z925,Z4094,Z925,Z925⟩,Z1632,Z2409,Z3310⟩⟩,⟨⟨⟨Z425,Z3591,Z425,Z425⟩,(R u71 Z1155 71),(R u6 Z1912 6),Z2649⟩,⟨⟨Z616,Z3782,Z616,Z616⟩,Z1392,Z2112,(R u117 Z2835 117)⟩,⟨⟨Z778,Z4038,Z778,Z778⟩,Z1518,Z2317,(R (R (R Z3180 u54 54) u58 58) u64 64)⟩,⟨⟨Z973,Z4123,Z973,Z973⟩,Z1661,Z2429,Z3331⟩⟩,⟨⟨⟨Z463,Z3642,Z463,Z463⟩,Z1194,(R u7 Z1974 7),(R u36 Z2666 36)⟩,⟨⟨(R u70 Z667 70),Z3837,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1423 u91 91),Z2165,Z2865⟩,⟨⟨(R u65 Z832 65),Z4056,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1538,Z2366,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z998,Z4141,Z998,Z998⟩,Z1710,Z2467,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3403,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1003,Z4147,Z1003,Z1003⟩,(R (R Z1741 u66 66) u100 100),Z2477⟩,⟨⟨(R Z472 u66 66),Z3653,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1207,(R u71 Z1991 71),Z2678⟩,⟨⟨(R u70 Z676 70),Z3858,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1440,Z2170,(R Z2884 u64 64)⟩,⟨⟨Z849,Z4062,Z849,Z849⟩,(R Z1555 u27 27),Z2372,Z3246⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3446,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),Z1789,(R (R Z2563 u54 54) u58 58)⟩,⟨⟨(R Z550 u44 44),Z3713,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1269,Z2025,(R u118 (R u117 Z2781 117) 118)⟩,⟨⟨(R u71 Z717 71),Z3880,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,(R Z2221 u123 123),(R u57 Z2928 57)⟩,⟨⟨Z886,Z4081,Z886,Z886⟩,(R Z1612 u64 64),Z2390,Z3299⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),(R (R Z1876 u5 5) u53 53),Z2626⟩,⟨⟨Z580,Z3759,Z580,Z580⟩,(R Z1318 u122 122),(R u57 Z2081 57),Z2806⟩,⟨⟨Z755,Z4025,Z755,Z755⟩,Z1502,(R Z2275 u100 100),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4100,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1637,Z2414,Z3316⟩⟩,⟨⟨⟨Z437,Z3606,Z437,Z437⟩,Z1170,(R u70 Z1944 70),Z2654⟩,⟨⟨(R Z628 u69 69),Z3791,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1412,(R (R Z2141 u44 44) u58 58),Z2840⟩,⟨⟨(R Z789 u72 72),Z4044,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1525,(R Z2327 u125 125),(R u118 Z3199 118)⟩,⟨⟨Z979,Z4129,Z979,Z979⟩,(R u65 Z1681 65),Z2434,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3417,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1031,Z4152,Z1031,Z1031⟩,Z1746,Z2484⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3660,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1216,(R u71 Z1999 71),Z2686⟩,⟨⟨Z686,Z3862,Z686,Z686⟩,Z1453,(R (R Z2194 u44 44) u59 59),Z2891⟩,⟨⟨Z860,(R (R Z4067 u27 27) u91 91),Z860,Z860⟩,Z1569,Z2378,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3472,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1095 70),(R (R Z1797 u67 67) u100 100),(R u118 Z2579 118)⟩,⟨⟨Z554,Z3719,Z554,Z554⟩,Z1281,Z2051,(R u118 (R u117 Z2785 117) 118)⟩,⟨⟨(R u71 Z726 71),Z3884,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,Z2253,Z3052⟩,⟨⟨(R Z896 u66 66),Z4086,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1617,Z2395,Z3303⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3564,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1142 71),Z1889,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3763,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R u121 Z2098 121),Z2814⟩,⟨⟨(R Z763 u8 8),Z4030,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1510,(R Z2299 u46 46),(R u57 Z3111 57)⟩,⟨⟨Z962,Z4115,Z962,Z962⟩,(R u1 Z1644 1),Z2419,Z3320⟩⟩,⟨⟨⟨Z450,Z3615,Z450,Z450⟩,Z1178,(R u118 (R u70 Z1950 70) 118),(R u36 Z2659 36)⟩,⟨⟨(R u6 Z635 6),Z3827,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1416,Z2148,(R u117 Z2845 117)⟩,⟨⟨(R u1 Z798 1),(R (R Z4048 u27 27) u91 91),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1530,Z2358,Z3211⟩,⟨⟨Z984,Z4133,Z984,Z984⟩,(R u36 Z1695 36),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3427,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u117 Z1045 117),Z4157,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u36 Z1752 36),(R u57 Z2490 57)⟩,⟨⟨Z513,Z3666,Z513,Z513⟩,(R u57 Z1234 57),(R u71 Z2004 71),(R Z2696 u100 100)⟩,⟨⟨(R u7 Z695 7),Z3868,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1466,Z2198,Z2902⟩,⟨⟨Z872,(R (R Z4071 u27 27) u91 91),Z872,Z872⟩,(R Z1581 u91 91),Z2382,Z3291⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3501,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u118 (R u70 Z1102 70) 118),(R u36 Z1812 36),Z2594⟩,⟨⟨Z564,Z3735,Z564,Z564⟩,(R Z1293 u58 58),Z2064,(R u118 Z2790 118)⟩,⟨⟨(R u71 Z732 71),Z4016,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1491,Z2261,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z905,Z4091,Z905,Z905⟩,Z1623,Z2401,Z3307⟩⟩,⟨⟨⟨Z417,Z3570,Z417,Z417⟩,(R u71 Z1150 71),(R Z1900 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z610,Z3776,Z610,Z610⟩,Z1389,(R u121 Z2106 121),(R Z2829 u53 53)⟩,⟨⟨Z772,Z4034,Z772,Z772⟩,Z1514,Z2306,(R u57 Z3124 57)⟩,⟨⟨Z966,Z4120,Z966,Z966⟩,(R u1 Z1653 1),Z2424,Z3325⟩⟩,⟨⟨⟨Z457,Z3619,Z457,Z457⟩,(R Z1187 u8 8),(R u7 Z1967 7),(R u36 Z2663 36)⟩,⟨⟨(R u6 Z650 6),Z3831,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1420,Z2158,Z2850⟩,⟨⟨(R u65 Z824 65),Z4053,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2362,Z3231⟩,⟨⟨Z990,Z4138,Z990,Z990⟩,(R u36 Z1704 36),Z2464,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3439,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1060 6),Z4165,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1772 u3 3),(R u57 Z2503 57)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3707,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u121 Z1252 121),(R u36 Z2016 36),(R u118 (R u117 Z2730 117) 118)⟩,⟨⟨(R u7 Z703 7),Z3876,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1477 u125 125),Z2214,(R u57 Z2924 57)⟩,⟨⟨Z878,(R (R Z4076 u27 27) u91 91),Z878,Z878⟩,Z1595,Z2386,Z3295⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3519,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),(R (R u36 Z1825 36) u44 44),(R Z2615 u59 59)⟩,⟨⟨Z575,Z3754,Z575,Z575⟩,Z1300,(R u57 Z2074 57),(R u118 Z2794 118)⟩,⟨⟨Z746,Z4021,Z746,Z746⟩,Z1496,(R Z2270 u100 100),Z3097⟩,⟨⟨Z928,Z4095,Z928,Z928⟩,Z1633,Z2410,Z3311⟩⟩,⟨⟨⟨Z427,Z3593,Z427,Z427⟩,(R u71 Z1156 71),(R u6 Z1918 6),(R u36 Z2650 36)⟩,⟨⟨Z619,Z3784,Z619,Z619⟩,Z1393,Z2117,(R u117 Z2836 117)⟩,⟨⟨Z781,Z4039,Z781,Z781⟩,Z1519,Z2320,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z974,Z4124,Z974,Z974⟩,(R u65 Z1670 65),Z2430,Z3333⟩⟩,⟨⟨⟨Z466,Z3644,Z466,Z466⟩,Z1196,(R u7 Z1976 7),(R u36 Z2667 36)⟩,⟨⟨(R u70 Z668 70),Z3839,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1424 u91 91),(R Z2166 u122 122),Z2869⟩,⟨⟨(R u65 Z835 65),Z4057,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1543,Z2367,(R Z3235 u64 64)⟩,⟨⟨Z999,Z4143,Z999,Z999⟩,Z1724,Z2468,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3408,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,Z4149,Z1004,Z1004⟩,(R (R Z1742 u66 66) u100 100),Z2480⟩,⟨⟨Z474,Z3654,Z474,Z474⟩,(R Z1210 u72 72),(R u71 Z1993 71),Z2680⟩,⟨⟨(R u70 Z677 70),Z3859,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1449,Z2188,(R (R Z2885 u54 54) u64 64)⟩,⟨⟨Z854,(R (R Z4063 u27 27) u91 91),Z854,Z854⟩,Z1562,Z2374,Z3247⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3469,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1089 70),(R (R Z1794 u67 67) u100 100),(R Z2565 u58 58)⟩,⟨⟨(R Z551 u44 44),Z3715,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1270,(R u36 Z2028 36),(R u118 (R u117 Z2782 117) 118)⟩,⟨⟨(R u71 Z720 71),Z3881,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,(R Z2222 u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z889,Z4082,Z889,Z889⟩,(R Z1613 u64 64),Z2392,Z3300⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3546,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1129 7),Z1880,Z2627⟩,⟨⟨Z590,Z3760,Z590,Z590⟩,(R Z1319 u122 122),(R u57 Z2083 57),Z2811⟩,⟨⟨Z758,Z4026,Z758,Z758⟩,Z1505,Z2276,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4101,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1638,Z2415,Z3317⟩⟩,⟨⟨⟨Z440,Z3610,Z440,Z440⟩,Z1172,(R u70 Z1946 70),(R u36 Z2655 36)⟩,⟨⟨(R Z630 u69 69),Z3823,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1413,(R (R Z2142 u46 46) u58 58),Z2841⟩,⟨⟨(R Z790 u72 72),Z4045,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1526,(R Z2328 u125 125),Z3200⟩,⟨⟨Z981,Z4130,Z981,Z981⟩,(R u65 Z1684 65),Z2435,Z3351⟩⟩⟩,⟨⟨⟨⟨Z141,Z3418,Z141,Z141⟩,⟨(R u117 Z1039 117),Z4154,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u36 Z1748 36),Z2485⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3661,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u57 Z1223 57),(R u71 Z2000 71),Z2688⟩,⟨⟨(R u7 Z688 7),Z3863,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1454,(R (R Z2195 u44 44) u59 59),(R u118 Z2896 118)⟩,⟨⟨Z863,(R (R Z4068 u27 27) u91 91),Z863,Z863⟩,Z1570,Z2379,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3489,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1097 70),(R u36 Z1800 36),(R u118 Z2580 118)⟩,⟨⟨Z556,Z3721,Z556,Z556⟩,Z1286,(R (R Z2059 u72 72) u100 100),(R u118 (R u117 Z2786 117) 118)⟩,⟨⟨(R u71 Z727 71),Z3885,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,Z2255,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z897 u66 66),Z4087,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1619,Z2396,Z3304⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3566,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1144 71),(R u117 Z1890 117),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3764,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1386,(R u121 Z2100 121),Z2815⟩,⟨⟨Z768,Z4031,Z768,Z768⟩,Z1511,(R Z2301 u46 46),(R u57 Z3112 57)⟩,⟨⟨Z963,Z4116,Z963,Z963⟩,(R u1 Z1647 1),Z2420,Z3321⟩⟩,⟨⟨⟨Z451,Z3616,Z451,Z451⟩,Z1181,(R u118 (R u70 Z1951 70) 118),Z2660⟩,⟨⟨(R u6 Z638 6),Z3828,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1417,Z2152,(R u117 Z2846 117)⟩,⟨⟨(R u1 Z808 1),Z4049,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1531,Z2359,Z3225⟩,⟨⟨Z986,Z4134,Z986,Z986⟩,(R u36 Z1696 36),(R (R Z2459 u46 46) u64 64),Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3434,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u117 Z1048 117),Z4162,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u36 Z1754 36),(R u57 Z2496 57)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3670,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u57 Z1235 57),Z2005,(R Z2697 u100 100)⟩,⟨⟨(R u7 Z697 7),Z3873,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,Z2201,Z2904⟩,⟨⟨Z873,(R (R Z4073 u27 27) u91 91),Z873,Z873⟩,(R Z1585 u91 91),Z2383,Z3292⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3510,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u118 (R u70 Z1103 70) 118),(R (R u36 Z1820 36) u44 44),Z2597⟩,⟨⟨Z568,Z3737,Z568,Z568⟩,(R Z1294 u58 58),(R u57 Z2067 57),(R u118 Z2791 118)⟩,⟨⟨Z735,(R (R Z4017 u27 27) u91 91),Z735,Z735⟩,Z1492,Z2262,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z911,Z4092,Z911,Z911⟩,Z1625,Z2404,Z3308⟩⟩,⟨⟨⟨Z421,Z3583,Z421,Z421⟩,(R u71 Z1152 71),Z1905,Z2647⟩,⟨⟨Z612,Z3778,Z612,Z612⟩,Z1390,(R u121 Z2107 121),(R u117 Z2833 117)⟩,⟨⟨Z775,Z4035,Z775,Z775⟩,Z1516,Z2313,Z3158⟩,⟨⟨Z967,Z4121,Z967,Z967⟩,(R u1 Z1656 1),Z2425,Z3327⟩⟩,⟨⟨⟨Z459,Z3620,Z459,Z459⟩,(R Z1189 u8 8),(R u7 Z1968 7),(R u36 Z2664 36)⟩,⟨⟨(R u70 Z661 70),Z3833,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,Z2161,Z2857⟩,⟨⟨(R u65 Z826 65),Z4054,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1536,Z2363,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z992,Z4139,Z992,Z992⟩,(R u36 Z1705 36),Z2465,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3441,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1065 6),Z4166,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1783,(R Z2511 u53 53)⟩,⟨⟨Z527,Z3708,Z527,Z527⟩,(R u121 Z1260 121),Z2019,(R u118 (R u117 Z2736 117) 118)⟩,⟨⟨(R u7 Z704 7),Z3877,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),(R Z2217 u123 123),(R u57 Z2925 57)⟩,⟨⟨Z880,Z4077,Z880,Z880⟩,(R Z1609 u64 64),Z2387,Z3296⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3521,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1118 7),Z1852,(R Z2616 u59 59)⟩,⟨⟨Z577,Z3756,Z577,Z577⟩,Z1303,(R u57 Z2076 57),(R u118 Z2796 118)⟩,⟨⟨Z749,Z4022,Z749,Z749⟩,Z1497,(R Z2271 u100 100),Z3098⟩,⟨⟨Z931,Z4096,Z931,Z931⟩,Z1634,Z2411,Z3312⟩⟩,⟨⟨⟨Z431,Z3595,Z431,Z431⟩,Z1158,(R u70 Z1938 70),Z2651⟩,⟨⟨Z622,Z3786,Z622,Z622⟩,Z1394,Z2126,Z2837⟩,⟨⟨Z784,Z4040,Z784,Z784⟩,Z1520,(R Z2323 u125 125),(R (R (R Z3183 u46 46) u54 54) u58 58)⟩,⟨⟨Z976,Z4125,Z976,Z976⟩,(R u65 Z1673 65),Z2431,Z3335⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3645,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1198,(R u7 Z1977 7),Z2674⟩,⟨⟨(R u70 Z670 70),Z3840,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1426 u91 91),(R Z2167 u122 122),(R (R Z2880 u54 54) u64 64)⟩,⟨⟨(R Z840 u113 113),Z4059,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1544,Z2368,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z1000,Z4144,Z1000,Z1000⟩,Z1725,Z2469,Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
