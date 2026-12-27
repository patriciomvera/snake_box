import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2476231 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539291) (lf 155653) (lf 155653)) (lf 1035923583015338118) (lf 55531042021443) (lf 8389501029)) (node (node (lf 1433759) (lf 3539327) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 16040714439) (lf 140754200232120)) (node (node (lf 7969822190145161576584) (lf 11274616849) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184553) (lf 68725987057749) (lf 3383707)) (node (node (lf 87046200935750735069642768) (lf 138550948364346) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356244527) (lf 6913024067) (lf 3244337))) (node (node (node (lf 1351813) (lf 3457381) (lf 1351813) (lf 1351813)) (lf 8560118009301034107016) (lf 15638143173) (lf 130307430383788)) (node (node (lf 1812127763) (lf 12885991488) (lf 1812127763) (lf 1812127763)) (lf 4362477609) (lf 51132995510293) (lf 140754468831420)) (node (node (lf 6241361947) (lf 15435874321) (lf 6241361947) (lf 6241361947)) (lf 11584834534455804051482) (lf 53332690034719) (lf 3391763)) (node (node (lf 3422855203) (lf 17046683732) (lf 3422855203) (lf 3422855203)) (lf 106115691405487) (lf 129757943210148) (lf 3440955))) (node (node (node (lf 237585) (lf 3457393) (lf 237585) (lf 237585)) (lf 7315234859) (lf 6241755211) (lf 8523735119)) (node (node (lf 99516339658901) (lf 17046741118) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834789) (lf 66526426865689) (lf 140754602934462)) (node (node (lf 14832607389) (lf 126454038577176) (lf 14832607389) (lf 14832607389)) (lf 68723570860061) (lf 53332690051161) (lf 3162395)) (node (node (lf 55528357437477) (lf 136354877866086) (lf 55528357437477) (lf 55528357437477)) (lf 35738221944865) (lf 130857454854310) (lf 3547567))) (node (node (node (lf 1679533) (lf 3539321) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 15906611405) (lf 1657385143260282928)) (node (node (lf 10330573011789929414664) (lf 737287) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 4228276247) (lf 1558297154291458122) (lf 1157563659344150720)) (node (node (lf 14966595743) (lf 105565196386356) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 141302345490653) (lf 3227943)) (node (lf 2751782947) (lf 141300197728417) (lf 7449976907) (lf 3391821)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (lf 10920688686960707141640) (lf 15369609413) (lf 8389500973)) (node (node (lf 1187857) (lf 1187845) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 53331750412365) (lf 2072701)) (node (node (lf 32437539397651) (lf 12482723857) (lf 32437539397651) (lf 32437539397651)) (lf 1116998273120764072) (lf 68725718556749) (lf 3178765)) (node (node (lf 123705863954585) (lf 123158187999296) (lf 123705863954585) (lf 123705863954585)) (lf 4362592287) (lf 1876069) (lf 3424565))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (lf 3959808043) (lf 1044953874094915720) (lf 909415)) (node (node (lf 1220629) (lf 1089626) (lf 1220629) (lf 1220629)) (lf 797232803100295312) (lf 1531274456545656852) (lf 2089087)) (node (node (lf 4093878293) (lf 16912449553) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 69825364451359) (lf 3195157)) (node (node (lf 6644097059) (lf 16643981402) (lf 6644097059) (lf 6644097059)) (lf 140200686117023) (lf 1062977070777794724) (lf 3277117))) (node (node (node (lf 368669) (lf 3391859) (lf 368669) (lf 368669)) (lf 4094009381) (lf 7315529805) (lf 140203773452495)) (node (node (lf 1677910035) (lf 10200743943) (lf 1677910035) (lf 1677910035)) (lf 1387141674136125460) (lf 15101272217) (lf 141304359002337)) (node (node (lf 2214846487) (lf 98967321215016) (lf 2214846487) (lf 2214846487)) (lf 68723839311917) (lf 53332690018337) (lf 3375389)) (node (node (lf 88255274378863047984037892) (lf 139654620758136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441187619047604256) (lf 136904835916005) (lf 3293509))) (node (node (node (lf 647185) (lf 3391869) (lf 647185) (lf 647185)) (lf 4228259887) (lf 6376005711) (lf 811059)) (node (node (lf 84122774184073) (lf 15301640199) (lf 84122774184073) (lf 84122774184073)) (lf 170428463464486) (lf 1558297154224209946) (lf 3219847)) (node (node (lf 12819095703) (lf 125356405981236) (lf 12819095703) (lf 12819095703)) (lf 106115557138605) (lf 141302345474257) (lf 3424553)) (node (lf 6912548903) (lf 9445602264933595545760) (lf 7449894955) (lf 3244369)))) (node (node (node (node (lf 10872733828) (lf 3440993) (lf 10872733828) (lf 10872733828)) (lf 1333091880732491784) (lf 1695943) (lf 8389501005)) (node (node (lf 663569) (lf 10201636888) (lf 663569) (lf 663569)) (lf 26941189365801) (lf 12396644407632502292496) (lf 208915598639164)) (node (node (lf 10404224882845128286226) (lf 688145) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1531963) (lf 139103322218653) (lf 3293453)) (node (node (lf 123708011454621) (lf 138551351017536) (lf 123708011454621) (lf 123708011454621)) (lf 4228341807) (lf 59930162274341) (lf 3359031))) (node (node (node (lf 1237127) (lf 3359083) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 6107537483) (lf 8523735143)) (node (node (lf 46732801122323) (lf 15301910628) (lf 46732801122323) (lf 46732801122323)) (lf 3557187619) (lf 1827015) (lf 210015244501054)) (node (node (lf 10805813403) (lf 92369177608216) (lf 10805813403) (lf 10805813403)) (lf 35738222026805) (lf 17114603743) (lf 3211543)) (node (node (lf 93469629776035) (lf 126458870415456) (lf 93469629776035) (lf 93469629776035)) (lf 1144019871287689390) (lf 1612349146651181126) (lf 3309887))) (node (node (node (lf 1286289) (lf 3539315) (lf 1286289) (lf 1286289)) (lf 11879686315) (lf 100344827939109294114947140) (lf 131407076245678)) (node (node (lf 10671562903) (lf 12080021511) (lf 10671562903) (lf 10671562903)) (lf 103916265447573) (lf 16711950553) (lf 141304358772929)) (node (node (lf 4228112411) (lf 11275026472) (lf 4228112411) (lf 4228112411)) (lf 95507501207548606221221916) (lf 53332287299617) (lf 3277089)) (node (lf 125906229436579) (lf 106115691389089) (lf 136904835915945) (lf 3227975))) (node (node (node (lf 647215) (lf 3506557) (lf 647215) (lf 647215)) (lf 7449468971) (lf 7449731147) (lf 3080313)) (node (node (lf 101715094462601) (lf 16643981319) (lf 101715094462601) (lf 101715094462601)) (lf 1396149972701069334) (lf 68725987057755) (lf 3318163)) (node (node (lf 35736342749209) (lf 139650057355316) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 9445746397716005126304) (lf 3195179)) (node (lf 88859811084653856798556166) (lf 4765294659) (lf 1630363545496010794) (lf 3424597)))) (node (node (node (node (lf 303109) (lf 3539297) (lf 303109) (lf 303109)) (lf 8560118009301034123428) (lf 13356277897) (lf 139104127590605)) (node (node (lf 1712273) (lf 12080685108) (lf 1712273) (lf 1712273)) (lf 4362477615) (lf 1008921229322190992) (lf 141304224653533)) (node (node (lf 12483526811) (lf 15033171985) (lf 12483526811) (lf 12483526811)) (lf 34638576115755) (lf 138553297830044) (lf 3244303)) (node (node (lf 8265006124671624773776) (lf 15301640276) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216705567) (lf 1603340847750348836) (lf 3506487))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1417261) (lf 1671371) (lf 8523735087)) (node (node (lf 46732801187861) (lf 16644087928) (lf 46732801187861) (lf 46732801187861)) (lf 417811) (lf 122060287819926) (lf 141304358887647)) (node (node (lf 12684894365) (lf 10201235480) (lf 12684894365) (lf 12684894365)) (lf 33539064504365) (lf 17114587343) (lf 3408153)) (node (node (lf 29140078338083) (lf 126459138850916) (lf 29140078338083) (lf 29140078338083)) (lf 1581121) (lf 1612349146650951718) (lf 3440961))) (node (node (node (lf 1417349) (lf 3424633) (lf 1417349) (lf 1417349)) (lf 11879686309) (lf 14832771277) (lf 7449747505)) (node (node (lf 48929945346069) (lf 12885426183) (lf 48929945346069) (lf 48929945346069)) (lf 101167217803412) (lf 52233044189259) (lf 141303956119745)) (node (node (lf 6375858207) (lf 136350717116456) (lf 6375858207) (lf 6375858207)) (lf 106115557187757) (lf 12986944728738332016672) (lf 3309861)) (node (lf 125906229502117) (lf 141300197744801) (lf 15638241449) (lf 3195211))) (node (node (node (lf 1695889) (lf 3408255) (lf 1695889) (lf 1695889)) (lf 91277957943850287122169894) (lf 14027448519) (lf 141303956185273)) (node (node (lf 119309428007061) (lf 17046683655) (lf 119309428007061) (lf 119309428007061)) (lf 101716973658265) (lf 51133398294557) (lf 3449251)) (node (node (lf 53328528777241) (lf 123157785346106) (lf 53328528777241) (lf 53328528777241)) (lf 9298010295745849426076) (lf 827491) (lf 3522861)) (node (lf 127005338427555) (lf 6644392003) (lf 893029) (lf 3359067))))) (node (node (node (node (node (lf 548869) (lf 3277149) (lf 548869) (lf 548869)) (lf 1384489) (lf 55531042086981) (lf 7315693645)) (node (node (lf 1695903) (lf 1105925) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 16040845519) (lf 136904768684216)) (node (node (lf 7969822190145161560200) (lf 11275477032) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184537) (lf 53332555767837) (lf 3178761)) (node (node (lf 87046201075363972919820304) (lf 139650460008506) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356244511) (lf 6913024035) (lf 3309873))) (node (node (node (lf 1613957) (lf 3506533) (lf 1613957) (lf 1613957)) (lf 1400875) (lf 1044953874766020804) (lf 138554371571884)) (node (node (lf 3422740499) (lf 688133) (lf 3422740499) (lf 3422740499)) (lf 91880723694654925561987088) (lf 1531274456747122756) (lf 140754468700348)) (node (node (lf 2214830101) (lf 15436226662) (lf 2214830101) (lf 2214830101)) (lf 11584834533905444192282) (lf 69825498701903) (lf 3424531)) (node (node (lf 6644080675) (lf 15033172058) (lf 6644080675) (lf 6644080675)) (lf 106115691405471) (lf 1062977070777794724) (lf 3522875))) (node (node (node (lf 368657) (lf 3482023) (lf 368657) (lf 368657)) (lf 3288703013) (lf 7315497035) (lf 8523735087)) (node (node (lf 85772108734596) (lf 1187847) (lf 85772108734596) (lf 85772108734596)) (lf 33538661834773) (lf 66526963769369) (lf 1153061708313116862)) (node (node (lf 8117414157133615939732) (lf 136349643374616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977645) (lf 53332690051153) (lf 3195163)) (node (node (lf 55528894308389) (lf 138553901154406) (lf 55528894308389) (lf 55528894308389)) (lf 1441187619047702576) (lf 1071984270166769830) (lf 3178821))) (node (node (node (lf 918828892453732484) (lf 3187075) (lf 918828892453732484) (lf 918828892453732484)) (lf 1433647) (lf 1695823) (lf 1657385143260282928)) (node (node (lf 10330573015638421454856) (lf 1106010) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3422871575) (lf 12765570287955624935450) (lf 3162371)) (node (node (lf 10671579287) (lf 12080283700) (lf 10671579287) (lf 10671579287)) (lf 139100906021045) (lf 123710025212065) (lf 3309863)) (node (lf 56627600613411) (lf 141300197630113) (lf 7449976875) (lf 3440973)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732508196) (lf 125358017388676) (lf 8389501029)) (node (node (lf 139273) (lf 1089553) (lf 139273) (lf 139273)) (lf 16040583343) (lf 5436465229) (lf 68726792364093)) (node (node (lf 50031738724379) (lf 12483436602) (lf 50031738724379) (lf 50031738724379)) (lf 1116998273120764056) (lf 68725718556701) (lf 3195149)) (node (node (lf 123708011454623) (lf 125357211287616) (lf 123708011454623) (lf 123708011454623)) (lf 8523358271) (lf 59930162520133) (lf 3473717))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (lf 3959775267) (lf 1044953874766020744) (lf 1040495)) (node (node (lf 29138736029715) (lf 15033171973) (lf 29138736029715) (lf 29138736029715)) (lf 864788446912544912) (lf 12544200349672429617172) (lf 69826438225983)) (node (node (lf 6241361941) (lf 16912621692) (lf 6241361941) (lf 6241361941)) (lf 103366643761306) (lf 12913153249393756454942) (lf 3227925)) (node (node (lf 11208532131) (lf 16912449626) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 1892455) (lf 3309885))) (node (node (node (lf 630813) (lf 3424627) (lf 630813) (lf 630813)) (lf 7315234853) (lf 6241755205) (lf 140203773452463)) (node (node (lf 2080579607) (lf 10201653272) (lf 2080579607) (lf 2080579607)) (lf 1387137825643986964) (lf 2040025) (lf 141304359002305)) (node (node (lf 4228128799) (lf 102265856147496) (lf 4228128799) (lf 4228128799)) (lf 68723839311901) (lf 53332689952801) (lf 3490077)) (node (node (lf 99517145063587) (lf 139654889193596) (lf 99517145063587) (lf 99517145063587)) (lf 1441187618913386528) (lf 15638257893) (lf 3342661))) (node (node (node (lf 385031) (lf 3416479) (lf 385031) (lf 385031)) (lf 7449485359) (lf 7449747535) (lf 24831082546)) (node (node (lf 101715094462613) (lf 15301927012) (lf 101715094462613) (lf 101715094462613)) (lf 170428463464470) (lf 1810525) (lf 3227907)) (node (node (lf 14966841503) (lf 126455917625396) (lf 14966841503) (lf 14966841503)) (lf 106115557138589) (lf 9445746397716005191888) (lf 3457321)) (node (lf 3154436131) (lf 9445602264933595480224) (lf 6644391979) (lf 3342673)))) (node (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 1892551) (lf 8389500973)) (node (node (lf 1187977) (lf 11274616837) (lf 1187977) (lf 1187977)) (lf 3288719405) (lf 14027448525) (lf 1711436585126035516)) (node (node (lf 10404368998033204142098) (lf 1187924) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638710399003) (lf 138553499295948) (lf 3326221)) (node (node (lf 123708011454617) (lf 139650862661696) (lf 123708011454617) (lf 123708011454617)) (lf 4228341791) (lf 1603340847750594628) (lf 3408183))) (node (node (node (lf 1368199) (lf 3391851) (lf 1368199) (lf 1368199)) (lf 102816082649251) (lf 6107553867) (lf 7449927759)) (node (node (lf 29139004497941) (lf 15435874309) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 1826967) (lf 1720444884026638398)) (node (node (lf 10537361557) (lf 98966247473176) (lf 10537361557) (lf 10537361557)) (lf 35738222026797) (lf 15101321375) (lf 3227927)) (node (node (lf 1351717) (lf 136354475212896) (lf 1351717) (lf 1351717)) (lf 1144019871287689374) (lf 1612349146651181094) (lf 3350935))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (lf 11611234469) (lf 13758980293) (lf 139654017433774)) (node (node (lf 86871620378758) (lf 12080701492) (lf 86871620378758) (lf 86871620378758)) (lf 103915996881045) (lf 15101272217) (lf 141304224751841)) (node (node (lf 6375596059) (lf 123156577386536) (lf 6375596059) (lf 6375596059)) (lf 95509714830349899919622172) (lf 12986944728738600517712) (lf 3178789)) (node (lf 99517413531813) (lf 141300197744825) (lf 15638257833) (lf 3293511))) (node (node (node (lf 9961593105864873607174) (lf 3539325) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 6375989319) (lf 25233924184)) (node (node (lf 88520954912905) (lf 16644104312) (lf 88520954912905) (lf 88520954912905)) (lf 106115288703145) (lf 53332555816989) (lf 3326211)) (node (node (lf 53328528793625) (lf 105565599039546) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971885) (lf 9445746397715736690848) (lf 3244331)) (node (lf 96218610196643) (lf 5033730115) (lf 1630362445313294378) (lf 3473749)))) (node (node (node (node (lf 565253) (lf 3375461) (lf 565253) (lf 565253)) (lf 8560081976655523119240) (lf 15638077639) (lf 139104127590573)) (node (node (lf 1543675923) (lf 12482723845) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 51133264076869) (lf 141304224653501)) (node (node (lf 1286173) (lf 15033573472) (lf 1286173) (lf 1286173)) (lf 34638576115739) (lf 1826911) (lf 3260687)) (node (node (lf 1335331) (lf 15435874388) (lf 1335331) (lf 1335331)) (lf 8523341871) (lf 128108474179749) (lf 3522871))) (node (node (node (lf 9740061023700435124228) (lf 3375473) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288703019) (lf 1679437) (lf 8523735143)) (node (node (lf 83417800140907063963435012) (lf 16912449541) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959840803) (lf 1777753) (lf 141304358756543)) (node (node (lf 14832378013) (lf 10201284632) (lf 14832378013) (lf 14832378013)) (lf 33539064504349) (lf 17114587295) (lf 3424537)) (node (node (lf 55528357404707) (lf 136354743648356) (lf 55528357404707) (lf 55528357404707)) (lf 35738356260913) (lf 13208364209366475784230) (lf 3473729))) (node (node (node (lf 1679493) (lf 3449251) (lf 1679493) (lf 1679493)) (lf 15906250925) (lf 15906513101) (lf 7315529777)) (node (node (lf 48930482233367) (lf 12886007872) (lf 48930482233367) (lf 48930482233367)) (lf 103366241058964) (lf 52233044189211) (lf 1157564759124410592)) (node (node (lf 10805829787) (lf 138549740404776) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 12986944727638820388896) (lf 3326245)) (node (lf 8412490009117514285188) (lf 106115557171361) (lf 16712016041) (lf 3244363))) (node (node (node (lf 1302663) (lf 3441023) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 14966989007) (lf 141303956054201)) (node (node (lf 6789122479188201341064) (lf 17046757502) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280873) (lf 68725718605901) (lf 3482023)) (node (node (lf 53330676293661) (lf 125356808634426) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808193998979228) (lf 6778806339) (lf 3440943)) (node (lf 783718705347707014) (lf 1613893) (lf 1024109) (lf 3391835))))) (node (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 11953868503918561476612) (lf 7315693613)) (node (node (lf 1695919) (lf 1089543) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 8781650092566125297862) (lf 1153058409375531192)) (node (node (lf 1269787) (lf 12080021521) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 68725987057741) (lf 3211529)) (node (node (lf 123705863954589) (lf 12885590080) (lf 123705863954589) (lf 123705863954589)) (lf 69823350956091) (lf 811075) (lf 3375413))) (node (node (node (lf 1105927) (lf 3539301) (lf 1105927) (lf 1105927)) (lf 3154485291) (lf 972891882010476680) (lf 1135037413527748780)) (node (node (lf 3422773267) (lf 1089620) (lf 3422773267) (lf 3422773267)) (lf 106114751783081) (lf 1531274456747122708) (lf 139104060407996)) (node (node (lf 4093911069) (lf 16643981329) (lf 4093911069) (lf 4093911069)) (lf 104466222637226) (lf 69825498701855) (lf 3522835)) (node (node (lf 2886000675) (lf 15301640282) (lf 2886000675) (lf 2886000675)) (lf 140200686117051) (lf 127558718357668) (lf 3178813))) (node (node (node (lf 630801) (lf 3539313) (lf 630801) (lf 630801)) (lf 4094042157) (lf 5436448837) (lf 69826438291535)) (node (node (lf 98966516703364) (lf 1105937) (lf 98966516703364) (lf 98966516703364)) (lf 29140480991253) (lf 1843417) (lf 140203706269886)) (node (node (lf 1302559) (lf 138548666662936) (lf 1302559) (lf 1302559)) (lf 35738221977629) (lf 53332690051105) (lf 3244315)) (node (node (lf 55528894341157) (lf 139653412798566) (lf 55528894341157) (lf 55528894341157)) (lf 1441187619047702560) (lf 127558852591782) (lf 3195205))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (lf 3288719403) (lf 5436465227) (lf 202317522141232)) (node (node (lf 10330573015638421438472) (lf 15033171975) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 4228177943) (lf 1558297154291458074) (lf 3187075)) (node (node (lf 12819095707) (lf 12080332852) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 141302345490641) (lf 3375401)) (node (lf 3154452519) (lf 7121298999747529801888) (lf 7315677259) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (lf 1333088032240467976) (lf 1630279) (lf 7315693645)) (node (node (lf 270353) (lf 1187973) (lf 270353) (lf 270353)) (lf 8781505959783715651750) (lf 6510223439) (lf 208915598770268)) (node (node (lf 50031738740763) (lf 12885426193) (lf 50031738740763) (lf 50031738740763)) (lf 1116994424494424216) (lf 105180088500219139439820828) (lf 3244301)) (node (node (lf 106113677893785) (lf 126456722931776) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956079) (lf 59930162520101) (lf 3506485))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (lf 10994520702001000833058) (lf 1044953874766004360) (lf 909391)) (node (node (lf 46730922074131) (lf 15033475168) (lf 46730922074131) (lf 46730922074131)) (lf 434227) (lf 1827033) (lf 210015244632158)) (node (node (lf 6241624093) (lf 17046683665) (lf 6241624093) (lf 6241624093)) (lf 104466155389082) (lf 12913288357932668928030) (lf 3277077)) (node (node (lf 11476967587) (lf 17046683738) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 61029808365607) (lf 3211583))) (node (node (node (lf 630829) (lf 3473779) (lf 630829) (lf 630829)) (lf 7315365933) (lf 7315497029) (lf 139654017630414)) (node (node (lf 2080563219) (lf 11274616839) (lf 2080563219) (lf 2080563219)) (lf 1387141674136010772) (lf 1777817) (lf 141304358969569)) (node (node (lf 6375612447) (lf 105564391079976) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 53332555800657) (lf 3178785)) (node (lf 125905424130211) (lf 106115691421881) (lf 128108608659625) (lf 3162439))) (node (node (node (lf 385055) (lf 3441021) (lf 385055) (lf 385055)) (lf 3154468903) (lf 5302214727) (lf 2039929)) (node (node (lf 88520954929289) (lf 15435874311) (lf 88520954929289) (lf 88520954929289)) (lf 170427658059798) (lf 53332555817045) (lf 3260675)) (node (node (lf 8191210140627843104918) (lf 136351522422836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472885) (lf 8302034753247350751392) (lf 3522857)) (node (lf 6912532515) (lf 9445602264933327044768) (lf 1630363545496207434) (lf 3375445)))) (node (node (node (node (lf 73733) (lf 3490145) (lf 73733) (lf 73733)) (lf 128105521160359) (lf 15503843527) (lf 68726792429645)) (node (node (lf 1319057) (lf 11275378728) (lf 1319057) (lf 1319057)) (lf 35737416622121) (lf 15101206735) (lf 1711436585126035516)) (node (node (lf 102815008792731) (lf 737297) (lf 102815008792731) (lf 102815008792731)) (lf 33539064487963) (lf 123160135041180) (lf 3162383)) (node (node (lf 7084274890716363292816) (lf 737364) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8523341883) (lf 1603340847750594596) (lf 3424567))) (node (node (node (lf 1630343) (lf 3441003) (lf 1630343) (lf 1630343)) (lf 95669055742114) (lf 6107521091) (lf 7449927727)) (node (node (lf 46731190542357) (lf 15436128358) (lf 46731190542357) (lf 46731190542357)) (lf 483379) (lf 1630359) (lf 1720444884026638398)) (node (node (lf 14832345243) (lf 102264782405656) (lf 14832345243) (lf 14832345243)) (lf 35738222026781) (lf 140202833862863) (lf 3277079)) (node (node (lf 29139809902627) (lf 138553498501216) (lf 29139809902627) (lf 29139809902627)) (lf 1144019871287591070) (lf 13208364209366475784230) (lf 3375425))) (node (node (node (lf 1679505) (lf 3375481) (lf 1679505) (lf 1679505)) (lf 12684992683) (lf 14832738507) (lf 7449976913)) (node (node (lf 1253401) (lf 12482723847) (lf 1253401) (lf 1253401)) (lf 103366442524836) (lf 136904298930329) (lf 141304224751809)) (node (node (lf 4228112407) (lf 125355600674856) (lf 4228112407) (lf 4228112407)) (lf 95509714816837451367415836) (lf 12986944728738600517664) (lf 3195173)) (node (lf 125905692598437) (lf 106115691323553) (lf 16712016101) (lf 3342663))) (node (node (node (lf 1302673) (lf 3359103) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 7449731143) (lf 25233924184)) (node (node (lf 101715631349909) (lf 16912449543) (lf 101715631349909) (lf 101715631349909)) (lf 106115288703129) (lf 51133398294605) (lf 3350935)) (node (node (lf 53330676293663) (lf 12482936890) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971869) (lf 9445746396616225063072) (lf 3309867)) (node (lf 127004935774371) (lf 6644342851) (lf 1630363544824922154) (lf 3490133)))) (node (node (node (node (lf 1122437) (lf 3391845) (lf 1122437) (lf 1122437)) (lf 8560118005452542083208) (lf 15638077637) (lf 138554371768524)) (node (node (lf 1812111379) (lf 12483338298) (lf 1812111379) (lf 1812111379)) (lf 3288703017) (lf 51133264076821) (lf 139104127525053)) (node (node (lf 1946378261) (lf 15301640209) (lf 1946378261) (lf 1946378261)) (lf 32439015923739) (lf 53332690034767) (lf 3293455)) (node (node (lf 2617548835) (lf 16643981396) (lf 2617548835) (lf 2617548835)) (lf 8523341855) (lf 130307497435301) (lf 3359035))) (node (node (node (lf 11342651529) (lf 3408241) (lf 11342651529) (lf 11342651529)) (lf 3020251173) (lf 5436448843) (lf 7449927759)) (node (node (lf 83418980732527781374738436) (lf 16912523388) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959840787) (lf 66526963769429) (lf 140754603065566)) (node (node (lf 12684861589) (lf 123155503644696) (lf 12684861589) (lf 12684861589)) (lf 68723570860085) (lf 1144037465621381278) (lf 3490073)) (node (node (lf 55528894275619) (lf 138553766936676) (lf 55528894275619) (lf 55528894275619)) (lf 35738356260897) (lf 131407277777063) (lf 3506497))) (node (node (node (lf 1417373) (lf 3473785) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 14832738501) (lf 202317522370640)) (node (node (lf 10330320810210796666888) (lf 688135) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846777897163456660) (lf 51133398212635) (lf 1157564759124213952)) (node (node (lf 10805829783) (lf 139649252048936) (lf 10805829783) (lf 10805829783)) (lf 139101174472891) (lf 123710025212121) (lf 3162407)) (node (lf 8412526040113556504708) (lf 141300197728441) (lf 1117020816129425576) (lf 3293515))) (node (node (node (lf 1433735) (lf 3473791) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 16040730831) (lf 140754200363224)) (node (node (lf 7969714099905612644488) (lf 10200743953) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280857) (lf 68725718605853) (lf 3514795)) (node (node (lf 53330676293657) (lf 126456320278586) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 6778806307) (lf 3522863)) (node (lf 1035920284480454790) (lf 46734412128323) (lf 893005) (lf 3440987))))) (node (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (lf 26940786647049) (lf 11953940561512599404548) (lf 8389501005)) (node (node (lf 927837191354318982) (lf 1106053) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 1712209) (lf 1153058409375531192)) (node (node (lf 50029859676187) (lf 12080783412) (lf 50029859676187) (lf 50029859676187)) (lf 864792845361676440) (lf 68725987057693) (lf 3227913)) (node (node (lf 106113677910169) (lf 12885639232) (lf 106113677910169) (lf 106113677910169)) (lf 4362592303) (lf 811043) (lf 3391797))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (lf 3959791659) (lf 1044949476048404616) (lf 1957999)) (node (node (lf 10109040946669330530323) (lf 737285) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 106114751766697) (lf 1531272257522401300) (lf 1153060608667254972)) (node (node (lf 6241394717) (lf 16644186232) (lf 6241394717) (lf 6241394717)) (lf 104466222637210) (lf 69825364451407) (lf 3178773)) (node (node (lf 3422871587) (lf 15435874394) (lf 3422871587) (lf 3422871587)) (lf 140200686117039) (lf 129757741613220) (lf 3195197))) (node (node (node (lf 368645) (lf 3359091) (lf 368645) (lf 368645)) (lf 7315267629) (lf 6241787981) (lf 69826438291503)) (node (node (lf 1237015) (lf 1187975) (lf 1237015) (lf 1237015)) (lf 1387141674136125476) (lf 16711950553) (lf 141304359002361)) (node (node (lf 2214846491) (lf 139648178307096) (lf 2214846491) (lf 2214846491)) (lf 68723839311925) (lf 53332690018385) (lf 3277083)) (node (node (lf 88253503491431971867082756) (lf 138555109113976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11806208975238779502624) (lf 130857387475110) (lf 3227973))) (node (node (node (lf 385041) (lf 3375485) (lf 385041) (lf 385041)) (lf 3288719399) (lf 5436465223) (lf 202317387923504)) (node (node (lf 88520954929301) (lf 15033491552) (lf 88520954929301) (lf 88520954929301)) (lf 1396149972701069334) (lf 1558296054712582170) (lf 3195139)) (node (node (lf 14966579355) (lf 123157382692916) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 141302345490593) (lf 3408169)) (node (lf 56628003282983) (lf 9445602264933595545776) (lf 7449894987) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (lf 1333091880732508168) (lf 1468216364241534982) (lf 7315693613)) (node (node (lf 401425) (lf 10200743941) (lf 401425) (lf 401425)) (lf 1450033) (lf 6510223437) (lf 208915598770236)) (node (node (lf 50031738707987) (lf 12886089792) (lf 50031738707987) (lf 50031738707987)) (lf 1116998273120665752) (lf 139103322218701) (lf 3260685)) (node (node (lf 123705863938201) (lf 136352327729216) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956063) (lf 55531981545509) (lf 3522869))) (node (node (node (lf 1122439) (lf 3539303) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 50032947060803) (lf 909359)) (node (node (lf 46731190509587) (lf 15301640197) (lf 46731190509587) (lf 46731190509587)) (lf 3959857203) (lf 1777863) (lf 210015244632126)) (node (node (lf 85837127663781805736280084) (lf 17046839422) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548349) (lf 15101321423) (lf 3162391)) (node (node (lf 11476983971) (lf 125359358771296) (lf 11476983971) (lf 11476983971)) (lf 864796144299262110) (lf 56631493189671) (lf 3277119))) (node (node (node (lf 9887797121271134814212) (lf 3506547) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 90673421238059478307651620) (lf 7315628109) (lf 139654017630382)) (node (node (lf 10256524826167014998022) (lf 11275395112) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103916265447589) (lf 16711884953) (lf 141304358969537)) (node (node (lf 2080595991) (lf 11274977320) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 53332555735073) (lf 3211553)) (node (lf 99517413499043) (lf 106115691421857) (lf 16712016103) (lf 3211591))) (node (node (node (lf 647199) (lf 3473789) (lf 647199) (lf 647199)) (lf 4228243499) (lf 6375989323) (lf 25233924184)) (node (node (lf 101715631349911) (lf 15436144742) (lf 101715631349911) (lf 101715631349911)) (lf 170428463366166) (lf 53332555817037) (lf 3293443)) (node (node (lf 1318945) (lf 138550545711156) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 9445746397716005191840) (lf 3162411)) (node (lf 6912598055) (lf 9445602263833815416992) (lf 1630363545496207402) (lf 3391829)))) (node (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (lf 6789194545579406164104) (lf 15637995717) (lf 68726792429613)) (node (node (lf 1450129) (lf 12080021509) (lf 1450129) (lf 1450129)) (lf 3288719401) (lf 15101206733) (lf 1711436585126035516)) (node (node (lf 10604478619) (lf 1187930) (lf 10604478619) (lf 10604478619)) (lf 33539064422427) (lf 138553499295900) (lf 3211535)) (node (node (lf 8264866511433774596240) (lf 15033172052) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705583) (lf 1603336999258325028) (lf 3473719))) (node (node (node (lf 1122313) (lf 3457387) (lf 1122313) (lf 1122313)) (lf 102266259734699) (lf 12175256455500821782594) (lf 8523735119)) (node (node (lf 46732801155093) (lf 16643981317) (lf 46732801155093) (lf 46732801155093)) (lf 417827) (lf 14966907031) (lf 1720444884026638398)) (node (node (lf 10805813397) (lf 105563317338136) (lf 10805813397) (lf 10805813397)) (lf 68723839311931) (lf 140202833862815) (lf 3375385)) (node (node (lf 55528088969251) (lf 139653010145376) (lf 55528088969251) (lf 55528088969251)) (lf 1144019321196232862) (lf 1612345298024710182) (lf 3408193))) (node (node (node (lf 1286277) (lf 3408249) (lf 1286277) (lf 1286277)) (lf 15906218155) (lf 14027432133) (lf 7449976881)) (node (node (lf 18143619768341) (lf 12483354682) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524820) (lf 16711884953) (lf 141304224555201)) (node (node (lf 6375596055) (lf 126455112319016) (lf 6375596055) (lf 6375596055)) (lf 106115557187765) (lf 12986944728738600452128) (lf 3227941)) (node (lf 125906229469349) (lf 141300197744817) (lf 136904835899561) (lf 3162443))) (node (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 7449862223) (lf 25233924184)) (node (node (lf 101715094446217) (lf 16912539772) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184565) (lf 68725718605909) (lf 3416479)) (node (node (lf 35736342732825) (lf 12482986042) (lf 35736342732825) (lf 35736342732825)) (lf 7084401006900703232156) (lf 6913040483) (lf 3391789)) (node (lf 127005338443943) (lf 5033746499) (lf 1941613) (lf 3539285)))) (node (node (node (node (lf 1220741) (lf 3424613) (lf 1220741) (lf 1220741)) (lf 8560118009301034123400) (lf 14027366537) (lf 138554371768492)) (node (node (lf 3422724115) (lf 12885426181) (lf 3422724115) (lf 3422724115)) (lf 4362477613) (lf 48933972254741) (lf 140754468831452)) (node (node (lf 4093878299) (lf 15302008932) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051498) (lf 69825498701915) (lf 3326223)) (node (node (lf 2885984291) (lf 16912449620) (lf 2885984291) (lf 2885984291)) (lf 96114251527134608856825886) (lf 129757943210180) (lf 3391803))) (node (node (node (lf 6198790635083801870468) (lf 3441009) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094009387) (lf 5167996997) (lf 7449927727)) (node (node (lf 83418980840616371454885892) (lf 17046683653) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1482805) (lf 53332287332377) (lf 140754603065534)) (node (node (lf 14832345237) (lf 125354526933016) (lf 14832345237) (lf 14832345237)) (lf 68723570860077) (lf 1843297) (lf 3522841)) (node (node (lf 29140078370853) (lf 139653278580836) (lf 29140078370853) (lf 29140078370853)) (lf 35738356162593) (lf 130857454854342) (lf 3522881))) (node (node (node (lf 1679517) (lf 3506553) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 15906480325) (lf 202317522370608)) (node (node (lf 10330573015638421454868) (lf 1106004) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 4228276263) (lf 52232909840411) (lf 1157564758855778496)) (node (node (lf 12819112095) (lf 102266661453876) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 123710025212113) (lf 3211559)) (node (lf 1368103) (lf 141300197728433) (lf 7449976931) (lf 3342667))) (node (node (node (lf 1695879) (lf 3506559) (lf 1695879) (lf 1695879)) (lf 16040468655) (lf 14966972615) (lf 140754200363192)) (node (node (lf 7969822186296669536392) (lf 10201735192) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288604825) (lf 53332555767885) (lf 3547567)) (node (node (lf 87045020344130017658339344) (lf 136351925076026) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4362592315) (lf 843875) (lf 3211569)) (node (lf 1035923583082487942) (lf 55530505150531) (lf 892973) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p2476231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c00a8b29117e1b3436388ab117605f407287390dee1fbc56c88a296530e2c583cac3160e227c36c86d5115622ec265801b0032005c451850109561fc43fa86f90dfa21b43c6868d0c1622bc2ea868305ee225c592c2ad05952c1e2658ac3002e005459288bf0d9a1b1c45588bb02fa039439d86f90f722c1a592cac3018e228c5628b250fd92c860be80e50e721bdc3f784ab162f13b44534b0b96aa2d92561cac3165d2c161b686a28edb1bfc3b64ac389762b0c44f8b2b1676225c1568b0505ca2cf43b386f70f0e295a582c4bb16562c145994b098c8a1ab23b4c85b0ed12c0e53b881a95d7176c3414ac395862bac1be838b161622fa575c0db16422ca2561c0db018e2b0c1c58b17117d2ba65b18690958712ec00c801715d222fc5618b03116622ec57588931562225c1a383c516860b32575c019002a07a45754ae996d2225c58488ab0da62ba445d4b6989762da444982a107921ed4592c70110ea2c925b4c4bb15612d9e29186b496cb006c00c8a5e96c727543c44b6193aa1fc25afc63116bb15dc2d84b5b8afe16ca5acc57716af18c42d94b458e2e2d125aacb350ecd2d4e29c8b518c921af25a7c4130b7d2d3653b880c9697147c2aa4b49850e021a5a3c6f910212d1631c807296872ce43db4b418a46156459fc46b0d592cf625d867d15db006400a85db15d92cee17b868095272a4c3384b3990d61e1a59bcb110d59295e00c801714ae1a0258fc4cb163d2c165828b21116d2b0e25d8ac2966b21ac40e4b338032005434082f70602225c44982ad041a0ba44f587649663205c39e4b2f960a22da595c8a3098212fc5954b2d948e1aba595c8ab0db222da585c6c10a622c2a561c8a3097e2b0c4554b278d0219f42e78b27148222ca594cb05116e12ec00c80150cfa176c4498aeb841a0a843b58aeb07912c9e00c801510ea21ec38086f90eca1e5410682e911260ab417d8896964b290435888b30a362b02591c79110ee1ed2590c4bb163f19f4586c1df146e2c3258ec6f910b12c1e1e283c9068e225c1508b0696371ee458cc6f910b219c23a0c8630e812c5e3668b0a962b18c4589c6af162321d43808b0f90aa19c2586c8b30bb607a44494b0b91562c2625f88a2960f2ac44494b058982228a581c6c90d8e22ac26188b6960305ac1da4aff865e1a8a57ec539010d2bee32086ae95f301cc08987170e8721943a14af780320054150821095eb182c5174af38c761ab2578c67314f21ac2577c363064d2bb6106889295d3006400b8347059a1e143c38ae90f112bae37d87ba95d31c0437b86f910ea1edc43686af0786195c3474ae78afe2b9642e8a0b0b652b8e19b869095c31bec3b54adf8cd61e1443b884695bb175433e4adb8c36018a56cc50109552b5e2e88ad5860219fa569c30115512b4628d86ac959f19dc3488acd90ae2b2e4358868959313c437b88690d212b1e26386d90cf9106e26386cd0a6215cc25c841b0cf92b1600d8017094d2b0e2988ac1882612e255fc2f70cfd2af6265867c9577132c5424ab986022ade2ed8a86956b0e944f14ab38dee20a2558c5db1509292e525820c94bb29743b54a498ce6006c00b8a48955f189c2e04aad8e022aae43a86ae9553176c33f4aa78dfe1e3a552c4a715472a643f74aa190f62a7e33586f910952a761658a9b8f0e2a6637b8a9790ae19ca54ac36f00c52a4e42b886b0f0e0b2a548c6fd0fe92a3e36a86809043208442187f2951b0b2c545c7f5102e1e32544c86b0fdd2a1e2658682950b0bec3414a29868e28a2541ca030f152a063188a290d5d29fe3808875148129f633a8a5b90aa1c0452d4a7b8c6219dc3578a7990aa29de43b887494eb0bcc539c35714e129a62bb8a6894e3075c16a4a6f8c1622ba536c6770b6229ae518885494d3006c00c8a678b2e299650a867494c7216442d883e94c313c43484a5f8aee165a52ec84310b9296e2bf8a59908e19aa4f3c9e710e91d86429876094af0bdc165889694ab0c7c3cec7010f39294e365869e94a30abc527c019002e0b2a525c76b0df6292a526c5c90cf9292e42e86749493215c37b88a30fde129a523c85b10f5291620985c48fa3214c3e84a438afe19aa520c63b0d5d28fe2e585c4947b1b4426285310ae5284e509878694770db41f74a3986da1a8251bc4130b9e171251ac2af067a0b1a519c785146321dc4134a2f8aee1652516c6cd09aa1a02515c6110c26013a514c2ad10ea21ec38086f90f0a1ed43ca82c9078a035c1754a2784ca08b250ec7d710c61f0a240c481143928962bc85f90bdd288e0fa85d10b8928862bc86010bd9287e433883190ee20c250ec28b010d286e31489b0943321dc3b24a17875a0eac0434a15903a284e4358856942324f405b8966941f0ba42d98a0d8f2e282e421882c941307b40f789db93b6002a503c3ad0a761b12502c0a90595280e37d8820940307a417449f1801607144f849ff8e2e27f602789fb8dd21c2a4fcc6290b6527de37280b113eb1b8c00549f3801627c602786e310c61c224f7c2e913db21544f5c8770f2127a6039849113cb279438a49e78e02215433749e590c61f924f1c357064d27861ca86ae93bf182c4eec3470d1d276e03986e710ca1c5a4ecc71700e5275e34689d58df221b24e9c84710ee21524e8c42b0852115c24c49cf83ea17124e6c1d70b49) (ReplayFast.packedGroup 6 0x19ba423c6310d5a21d4380880d10aa211c4838c13182f19c44934c1385fa0bdc47f890f17e712fc5f948478c621ab443d86f9105621d438088550f0a025c04982ad0ce2249c2b084cb0cfa1b544878c0f03be07a44818305043623fc0d986b3816e0b2a2b0c5d50bb6247c481857717611576497851b0aba158442389270d0219f460289230d66241c2ea8c13182b176c4814c139246247c608c5770c620ab4559c1e90cd616cc5598848981f0e2c59582e9181b21ec3cac85b0f291ace59d82fb121e240c35985d5123d1ace0f4838b0aee18c435985b3181721ec604c85b105530162e7867c908f24bc48b851b09d6301448382ad0ce221543808846980f2a8c2524b9789822e5a423c7f9108e21d4270866b0bce1ab2602c561180224bc28d8097012a2c3c380887516561ac4487837d06da0faa601c4c10ce5300602a80510a312ffe1988320979b2f34174884910d61e4a5fec85516e30ab452c47ef96e21fba5fdc3fb08492d1e0be86730aaa2d1c42c4bf9865e1a425fbc1e917eb0a841074bf382fa15525f8c23506592fbe1b183ae97db0a8432f4beb8af217e4315876b8ed616525f4cb030b292f9e19786a497cb0bec33f4be3942a16524e9c66b13a619d25dacbb514cb12ec53286e58bf21b945f0c5790b291efe53285948dff1bfc3df4bdf8c7616c25eec9d517a11b963728bb497b70ad41754a99840a197a4eac9d5103d1b9625d8a990dc92f66174881d840a0f0a37ec37f05d51b96266886912261b944958601098a246c280868c8dcb014444680c3103a132c49386e51206244c47f87ef0976131448d86030386241c0db81c103660b6c48b86fd09da2f3c20084a297af17dc3524bd583d216da555c6210d491cf61c58aaa8dfb0cbc1b686fd121d180e2bc86030806164a37ec17d0cee216442f86f90dfa1ee439e83cb040e03925e9c79110ee1cda5e8c6010d1d2f3e4618889011202b405a89f2979b0ad43354bcb8d8e1a7a5e4c38b178f0ba459687948dcb1b9440e8bc2978b1a6c1924bc38af22ede2fc85928dcb1b941fd8bb712451b9e43286e6976f026404985d30826109a4ffc17d07951bc64ff80728dd3092412183ca8dcb15e42fc8629040620740d984bb1186222404b80930112164c26589270cde215442c885f0e021be437e8827107e1cf42d985b10cba197c0ef819d07e211142338243042e2f0c48381c705f21d4c3aa875911fe1b9437486f1176e1b8c38287c9001600ec20280ad01c12f0e3f7878711862224044866f10aa216438086f9104e20fc2d8865d07e211142338bc30dd21b9c38587c50016013c20282b3015e0b2409684a49787230c3e7840e97830ab41754bbf82ea0e241e44bbd85f608825ddc0b305912ee619883c4976f230c44480890192032c5044bb58996249a5d9c1df0b652ec60f485b2975f0abc19882c6975b18ec59e4bab89da128a384c709009d2ea61a38ace974f19cc5d2c5fb1747275c42c4ba1874a0faa5cfc0b709492e763578b9b86fa0c924fac6e513e92e66300868c972f19bc05b885f152212925cac3470d212e4e05b82c89723089c11584e509c2042c0878435086227ca5c7c3850d651f5e43187d688a7114c2054b8d8d22219c5c5c70110ea278254ac37115292e2622d84570b3d2e1e0fc85c497032e045c2c50f0c321a7a5c0cadb17012e0e0c885110add2e0634f86a10a222a52312c46100c614443124b7f88ba102a5bec69516f7219c52cc70114b12de617f819302012dde1b682d694af2174338478f8f1e295c3384b258032005c5924b7587162c525b9c289043d2dc637b880f0aa92dbe42b867096db07cc10e4b6b963a19ba5b4c03d02012cfe544885684bb09740314b3d87161aba599c2fd0d012cbe34d85a096431a3458bca7710cd2bde2ea85cf163d1fd645b87f505c2223c267868105c2223c59088970032005c1818305113e224c15682cb0f0e1bdc3b38af6961b17dc3314aed8baa1a0a3fac8b70fea0b8444784cf0d062c3457647f585c2223c59088970032005c1818305113e224c15682cb0f0e1e3437b86fd0f6e1fd458b88ab0da61b3445d88bf068e0a841c583c2962f006c00b88a3162e12a2595c38b0d612ca626b8686964f135c3414b0b9462206a576c5d50b9e2c2c5764b1f963e22ca590c2e1111e0bf42678683003200545588b0d0baa173c449820d161722cc58588ae963f2d9445747af8e3620e43d747a790ca1e9a583c33715b317ec3474a9d8032005c1568a9c958711a459f4a578dfe2182524c01b002e2b6238fc35705a90b8617088b71586292237ac0730dea1c7a3b5cb030d591bee3808875083718ac35642e189960b8420d889f1676225c156876b0df61e2c52b441b85c22b0c063801b002e00544518b07117e106c59088aa960f031c56182e10716228c58388bf08362c7c455441b9112220c29884b90d821af4240815f08352c7e00d8017002a05f407287390e761bdc37c87ef0f7212ac1e284eb0a020cbc35188ba8ed719f43b58b1f15d92c1e33e85cf0bb622cc44981e9164d0b862658b0706fa2b0c00d8019002e0054594889f0db21b5445588bb1146140425587ef0fe21fd437b86f90dfa1ce43b3886d0f1a0394348868d02de0cbc30588af05c21a0c1f285d7051e084444942e18032005c17b889705c20b2a594cac30036)) (q (ReplayFast.packedGroup 6 0xe741cd8cee99cb07b42c185b299c71764266803d031a338c2164b7392262294197835d06b60d641638cf1133d2bf635f86c119ca14e401e8a17054a2dca1efc5d9150e26745398963055a19c442b885d10b221ac421885b0f0e210443d8ced12720f7c1478afd134218c432f86650892279467ac6d7132e130c679c9d1132927964d0891111ba1b6c29f86ad0d5e2b0c24881590736279257ec8df12261b2c57e85fb133d0f7e2ec8a7312c60ab4543899d0ce2215c435878719da216442d887b10d233cc543891319ea0d7436b83de99ef146c20d4cf5934218c448988a5133e1b6c26286ad0a3633d4197835b07c20d64348806309d6125c2b64cf587ca062c0c88117064d33ce2ec8a87133a29cc4b1867110ae21ac3c38869055a244c45286cb0da2267c1ef832f06b60d641638cf180c606cc204868f0b4717dc2d147af8c6618d403987af073d33b6266803d01fe040405483e3059606cc1104ce58d7e1b04241853b0a62285c15283e707da0d6c0cb4af38a3e2bca4f2c9e500e52bf614782a50cbe189c5038afd0d89274628f8a7887bf0c9c67283e4843313c44ca40ed8406237c48888a311ba22940638ceb0b1217645398963055a03b44d08a87133a0f7c338885710ba216442a886b1086216c43b8787108221ec3c882eb05da0e741cd81df03da274449c8ced133e08641478cef8c62197c3328613158601cc38b8865140b1c2c3aa8a2b039202cc165421987ce086419781b3058d27462ec803d043a073400843df8bb22a1c4ce8a7312c60ab406389d10ce2215c42a886b10ee1e1c3c882ed03be0f7c46f80d302c60c9a4e8ca7312c61764266803d0d06267433882ad10ae215443588770f0e1e4417681df043e08741f181b3140a040a076c5d911be244c4e886bf0d8214ec2988539142e0a9414483e707da087c1ad80ed032d27465398963055a176406385ab11be1b3c36886cb133a267c338885710ba2154435884310ee1e1c420879105da077c4e88cef07be0f9406982a50106194450343df865e0f7c67849d19226133401e89d1043e1b141478c5493a314e425b89d099db0d7467783e899d7266455b8ceb19d933c616381b3043133be0ae80d299db26744d0867110b2216c43d885d108620b442b886b109215dc3188b590d5e0b7c3354ceb956e267446f891319d61afc36085310a72265c50b899504fe0f9c1ae8ce7133d33ae55b8ce9933a1b2c4cf86d1132e2654673c4f1188d33960ad8131032d338e204806299c30fec66fc48708493376197868e9877182c66b48279876209a342c5db0d09336e31d899a99b31b143138b5a99af197c3478cd5959620f2669c4090b3d33461ab83e48c3f17dc333461d8c3a018430f4ccf827e0ecc35247cd90c61f321d9c05f00ba18821d8c3b301020ec261fcc3f13c12cb6596882a999b254c4db897905420e141e14ccb850a08d2664ca13058d331e287851100c5331602f806106ed330e3388a6b0b6d330616c82d5027a030a5f7c36d17dd32fe15a8cbd86fe0ba265dc8490cd52d260198b48942f021c50b8cb98a761b0265bc1c3196e300238ac8630e2932de54182c6961716c45858592974718045d14cb5855e0b1a659c6c70d7932c62fb8caf8542199a4ebc59313ae207a656c86d0d1932ae3468b6109451fc642d87f08e7b21dc315873c9953216c40f473b90b61cea653c6cf0d0132961c58c9c99470f1459182ea994305f415083c8993f18ac38086ae993b0ab464b8b949937182c5af8c430d1931761be8c5c993315fc31d8bb0992f21b43ca82ea8f371f043cd4c65872a31941bf892f0d96243a64ac0b70955324e32c83c898f70df43574c6b8aba026404a805100aa31ac28a85190ae631dc63d86d7125e249c4878c918716323e3158b1294f319bc53c86ac991b216442d887b15e5291e63e87ba909718c433586ad148e212a645c51f0835322660586ac990f173c3414c85974a19c2641c38b178121d643b8875190318ac3574c7f98662b8a63ec843108131ee3698572967f19bc59f84a298f3172c2cf4c778d9215ca635c4c518d531d60eb8c738b9a1692638c3850d5d31be2fc8be09477025c04a82f714751c6638c807297472e8c3374c6d8152031c07d4c6b80a2015428a4c69969a1552633cc0d05d5319604b809506fa0dfc1f6890e902b205c40a46f78dee21a46164c638ce6249a50fca1f0bdd31860eb830e98bf2b3434b4c5d818e0baa62dcc330d213166305859298af08d41924c558c4e314e2fd865e98a312ec56e4c4f867a1a42626c6f710d22e52625c6f710d21a32624c57f1245311e338860b174531163568c0b0b712f562bb8bd4988728c44334c4190e62a9c1634c3f8cba30f643a8c3b90ee20ea61cc68d0df6219a61bcb170d2130d63468b170d5930ce58c886c986330743384c2f88361c0643a870110ce30b62fd868c985715543488acb101d30a63148c278afe16c2612c6550aa5308e31485b098430ab41634a19855a082c50c8791104e0ba42d9837d0c4e1afa5a3c4c3168d30060e18a2e8abb0154028855d0a62145237cc4cf166515762ae891b180213ac49789130a361be449384bd183f19cc60ec6fb10a91be637c8c1b9246306604c8093108f104c2e784cb08551be631886ad10ea21ec38086f910aa20ac4238c13124e15845434c13897a) (q (ReplayFast.packedGroup 6 0x42427c8f30021213647d80109073234c008481791960042404c8ef00211ffe47580108ff7233c00847f991ae00423f1c8e300211f8646380108fbb2314008407d80fa004203dc07b002100d601a8010806700cc008402f805e0042012c02500211ece441801080ff01fc008403180620042027c7b3009d002e3d9800a8eb71ecc3ad4073901201ca377c8090ddd1f6640487dc8fa720243e9470f90721c3a379c8390de51bb641c86ec8dd7214c375475790a61d5a399c8530e651cae429872a8e0f214c38347c190ca1f623b8c8650ee11d5643287548e532194394476f90c61dba3aec8630eb91cbe431872e8e37216c38d47a390d632ea228c86b08a11c864358720814f21ac053479f90d61fea3bec86b0f3d1dee43b87f884f31f0413c424f8f82093a389c7c10e251de63e087a28e7f1f0439f471d902e1c723bbc8170ffd19ae428866a8e97213c3354749909a19aa228c7e108a11c963f1845084f31df413c47238ef609e2127c779049d1c863bb824e825f1d24097471d8e9604ba053c721014d1c6e39180a68e271c9405340738e3a01ca387c71b00e5013e389804e8e1b1c3402746f38e1e013a005c6f300151bbe377800a8ddb1bb400546eb8dd6002a3d7c6310f5d2c2e2bb8b0a941300ac50446e380321b8a661c5771985333e09e8cce99ff0c1467f4ad58bae2b525c1c6d71705033e01480ce82ff02340bf4183811a060a0c0c08d030102f600b80bc817f005c05f42a3811e0a8a0e3c019038d072600c81c883e300ac0f8440f805a103a203c01b080d101600d8404892302442484039802a00e201dc015007502ee00b80ba9a27175454341dd84a60772680c6d51a01344617b871e8557025c1554a3b8daa28ea5bfc02316fd126604c84988187007c06140c5803e0312154c0970551065604a8194807f00bc01f4a278476289a0cbc095032d120601a848081a700c406941ff806607fa0fdc03303f5066604a819883fb00cc0fe420180660802205c0230815076e01081da88a7008c2294af18bae1a0a371c5770b02160c00581c90dc6218c3a948698cd20adc0e3859485570944155484382fa0f12420c51f15e11f263158c7a81db1f24076482b987a1aba3e4c7c915a5207e2e281df178d1f263e480ed81da0e944d0837d191e26723e4c0ed07a60f7c4cd80ed074a268431887c9133a0df458947c9933603b41e983a513420df41dc82031222228c36a899f0c621abc43d887910fa216c4358843103e20ac43488410f9226642eb8a868f9318c45ac85770c1628bc5af81ef0b261a3c12487c8906f210c41b4ad188262b4267ac5fb19c52b46262842294570e6c3574833807a040a3c4c85b0f111c5e43588328e172bf432080730e2e21943858a2b15a133ce20485a899c719cc671885699db059c1934ce9882a121238ac71500e5309e12b8234984b14c43604afd8a0e2b9e1a7869095a31a3c346834f069a14140274a7384ee09d41744a43873a281629286b0816702cc1a782c890b304ac1644849963220fa388c04f10121c42416c13f0ad91e460ef80c705d903b645288df01da2bf23c3c577133103b652180ed0602267417f893905e6258c3c38a0513420ab4338885710ba21ac4218849105a29cc56884c510b21e42568c939140a2684679899694e703b4180899d05e6258c15682ff12721e1c50289a1148619c425d879110ba210c416885710d6212442ccc270b5e19aa3e4c3f10f911e4642c885b10f62b443c84a4381da0c044ce82ff12720bcc4b18787140a285e31589a08dcf1b9c00547c98cbe197415184450f06101440487c8940b0ab446f89130d7e1b042988539132e285c261864b0cea296c4cd49e590d62124521478781da0c044ce82ff12720bcc4b1867110ae21ac434885910b6204467489990bb230941018a7313362b9c4d0899d077233d44d0899d0ce22174421882d19ca216442d887b1082215c435878710d20ab448888a311ba267c67686af04d227943098a05054621943bf49e5933e19744f2868c8f23215443b879110ba210c41682ed0b723436063840d09712b9e1dc86cb0da2267c573899694e7176446f88a5082629ca573c67110ba210c420885710d621a457381ef0bf63432502c6131409343648888a31a19343e2788c2c95cf2b9c3384c258c4e30944d0863b169e266a612c6270d961b44362899f132e146c261899509e230943464d0d8cbe1974347848f069e0d344fdc2a3009e27ec3bf47c790a61f1a674c0ed06022674338885910b621ec42e884310820bfc49c8ce9134218ac67a899d133e182c32e8c4713cb111c4f24d0b84d2099c1744d098ce2215c4358849055a3422674c30119d134262bb866a9a0f020411a4d05865e0c92681c32f01520b223e2c8650f8934061ae86a099ff176c59441dd835a077267ec03d01f533ee1928281046933e61ae86da99e3094c11a4cef835e0c92675c4f10d19338e43588690d1d2dce31386c481db237c45280ed15fb266c20985d314e7273c00843df8ba62a1a076c20311be244445188dd122622940768ceb0b1217645398a8712c6267415683df15fa2684338885710ba21ac42188690f0e21045b983e707d20a3c15386310cbe19942fb848719c624e467686a1133d33b6338885d108620b43188ce510b2216c43d884110ae21ac3c382ad0d5e) (ReplayFast.packedGroup 6 0x36244b4478f856a147c69a88da86730ce462889b30f1e3492693c8610ce134964cb89a31a4a26bc4db82af1a4e367c6c182cb036619c442b8a891aee12a44d883fb1b47172c2d24d839346265c48c88ab11ca0abc0588b1910f619c442b8d830f4536862c0858313b5360e29485271af2161c3738d829b3f30c44db4d2792a635bc48c88ab11ca26dc27a84f913fa19c442a8d2714ee149c2948d839b1e2762693c91911ca26dc42a8a770d621ab41cc83970c822762692c2af1a3b349c3384c518672265c4d18953136e0abc6928d1d135e350449e80b718a2360c3c28a590afe26c42e48abc9b07360c25287ed1b3b29dc6ccc62b13c1360e15782c9067614a429384f509b6360a6a0c4cf0cfa1a042e48303136235044c44d83923222ac47282af059606fc4fe89d9072e08a432183230d5e1de44404d1d92a60abc68e81c3055e0b2c68a80b7131234dc49e4d25936a254c1578d25135e366449e80b711b621ec3f8878918a212942758d829b3718c44d84d99899e19f42e48c0d1361360e57f82c886730abc19c88bf11f224b44ae89a1135a13b46c189c9097a19cc42b885d10be2a2459c879f0f4631f440a8b9f094a128c6b780b901620fd46cc851d0a42348c4df8d9b175e161c37689f50ea21c240bf84450ab5366e1fd892d11f222fc0d981b50b4e27d437585f70e121c64222862f0cb9348e0e18d229b330fd4270843f0e12161c4fa4d83934213b44ae8d831b1226fa6cbc28f0cc935a6267867d0d0217241818d691389360e15781c3151a251c26786810606264c6a5c37f1a2a0cc459c87b71aad0ce61578d830672352c28f85250a46265445388e1122a12f4339885710aa217c5448b3914ee20546c789d90e321c543a687a31ade36545cf84a3094a0fd405c80b113fa1bac22281a30ab62ebc0bf4d958a0613fc4fe4d6f855e35ba6c5c48f0ab515060d581fa86730ce446d851f132a26a42a08d8a9b270fd42034d918c6227826c7c3971b1b190c35745418a3e245447088a70a46149415781c30a822a3449d84cf0d020c0c4f08987072a3454198878513d61e7452c82eb14e60c842bd857d13b2028437345418386147c48a88e1114e15042a28d8d1276133c34083031a46261c1ca87b7177136360e182af016e0b2c3c28a590aee132c60289a69b0f2a2c2554a8d816e2a345cf4bd989961a0219cc8790f3e21ec1578bd9133a22dc4788925135213b428f8a9f09ca13840858291821e04341fc88790f3e22045c88587086210cc2f286e713ea1c244ec8339037e0a441274bd997b2147c6c34bd997b2361e6c38d8b934a36262658adc9b0f0abc69a4d37899e34da5eccbeb10f61fc45ec84cb055e19f43408d8709da212c5cf8d89060624fc2e489409b13262c2e4898c9b0f26642e48c0d13352f6644086ff10f61e543c482af17b136162768b909b07254428f894f09da360a5cfc4bf173d360e466889312020abc46d887b10f22a7c3be879f1af2161c5c884e509c2042c087810d086210cc375870d0e320ce41cb831e9b0311c43784d7f840a32ea6a5cd4b0ce12fae0e18bea9afb248447686f09af730344dc4b8b8c7619c45c588549af316143d14d77855e27926bac1e703c6276a6b9c627169d35c66ab89589adf0ce46b6c1bf058d35ae15089fe9ad335044c94d678f421ff45c8831e9acb0e5465d4d63894e0b2c6b0c3fb036616926afc1410a29357637687349ab71bfc4404c0d91b60e540f48c0d197535664b581e91975355e15083c29aab0c0c3434d53872a0baa425c57f109535462e485be9a9f15fc2e589c49a9b19cc6a5c85514ee236a5ecc38506622f6465a4d4987320e5c3784d4791b621ec15a8a9e9a8b043c4f94d43855a1e8a48bc917001e1f8a693cd2710ad35061988d3f854221da69ec57f137134ee203800b0f9534e615a87a29a6f0c0c3404d3590f634ce2bc8a9e9a631dec4188b910bdd346e68d81109a5f1bac3a24d298e661c62692cd291a4934b60bf8d2b8de61d42694c2af1a4f15e43d14d2590f2236a691c2af15122ce43d182cb196a15ec2be80b901620ce44fa87091a4313fc68fc403094534763c2857914b1346e3a189d89a331e8c2f384e09a2f15545a084ff0de13456198888699770ad41744c5988f611fc2154bd5891e12343784b81959a2f425abc167022d2c8e4db84f1135923ee1428289036123de0fc85c691e705f42ab48ef8afe2d5a475c601137d239e31485ec91c715e462c48df8af2164a46dc3950d61235e4df895d17aa2712469c9af098624fa454c8a90d1a1a3c19e896709e22592467c7e309e22142465c33d0c1622f4463cb630d1d231601a80330b8d22f60e18a34915321ac3464887855e070c163488386fe0f0a43bc2b506fe07a41748b23078521ae4bc84f112ed21a60e08a2e90cb0ab443448638dae2e02008c8a50021216e450885a90a722f44294851915a2142427c8b9109d2136460884c9073226441c48179122205a404c8b510111ffe45887fe8ff722543fd47f9913a1fe23f1c8a90fc5021e44680868fc322343f047dd91161f72017c01d005d009644280248f67004c3d941dd80420772155c27b055500fe00e803e8073022c01c403b811600ea01cc027007100ee013803a810f221c043400f801e021a008c8df0021216e46d801090a723dc008485191ce)))) (q (q (ReplayFast.packedGroup 6 0x353a71dc589097a0ce454d892d117e0abc05b84a7172e364e27f870d0f8e364c52c4e3987f62f0a6a7ca591a9e169271bc09b019d371e1c989d8999b1e7c27442919b8e0602035c291062a01ac6668e2d136938d63c482c89c6712443314e3189ae2bb26edc6110cb9333618886d513120e141988ddb19990a461488e2d872a38b46404e2f8baa1682716c33d10f238ae5658ad896c72d8c1644e29853a184c32f4e27867a2b626c2c09117a90a4603583150522256c4a78d851c4b147c4a84d858daa25341988385119a224c48082af0d6221e43be879f063e36144a84e1f81fe040409b8198852301ac18a8291133e387c4c88cb51c47147c4d54cb5870a0cc4358887b11021e243ca86ff1969387e15789ab191621ec70f8a9f128a0c0c2bc8d13137938861818e169c3f21ec3c487f1055e02dc25f82cb0366070c25389bd07f637a270ec5cf169d0a4636a82911c370e1419882a11bb60f0a148c2af130a261c44f890d11b2147c2768c8b10f621e454f879f052138663e7840e9c2f135c6434c5193b21c3c6ca875118a138561c288bc9c270e146db4e118aee2a7a707c3850d61383623c84989c171cac05e4deb8a02304c5668c4e80d7366443d8b1d00d637aa148ce01052101ae6cc8b11133a249447888b712b221e43cf887b0f120abc6c1806b135213b43d1829189c20a442724e0189e63802704c579137534ae2aa8553029205fc2478d2a9c0f0cc44214e0596223662701c671138d380608584e498a32f546284dd182fe371e38787509b831df43db49ed83d219c44f68cba90b302843d185e906451e3e1578858872f172c5a74209855e0b24190831f0162054c3c7406b8a3e149429188a711c224544a88995135212f40358a9b0ce60ce4104885f072e0e146a988150e1e36543a8817f17aa156a42cc33b10b109c61918321047e09c46ca89d884eb113c4fe406b8a46149413a839700d5082625e867310ae2ce45288dc104112eee0da82ca968b0abc19d8bba917b0abc6e3406b816e12fc2918525055e19cc13a885700d62ce45a282ca84eb02dc25f82af0ce62a6c42b885f15122ce45988a51059606d46e88029004e0382104c27504110ce63398a131b050c5619c88bd12e20c544b14241867e1a3c120831e9aa70e641cb89d893df0ad46a948a983d227bc338431592ce0c4428089650a3e380443d887915961e7c454869109ca138418a85e5153d38064b289670a3e236a6ffc33710853506483800f107129564ec860713f922f619c8a5512ba268445e89b68433140410c4a55867229544a98951072a37ea52ac33914aa0e546ff899713460abc19e84f7189e35044364dff934626cc619833d055e313c3388dfd90ae21543be8a770642136c3584a5586720abc19e83951bf6229c4708915132a140462788670f3a29dc18f86af0d622bec138852514a937ee278851f189e2c5c3584803829e0284089450d8a1a1bcc4014df9801e1fea6fbc00f109d37d63be83209be7130c3394df1902a1552696c9fd1a5a27626f7c6410e2934b62918db915861414696855885c3005c00a82e101c11e363c68b3101c137b60da89f29ad30abc6b782c90de602743a3811295372a6c6b748bd8a02313c4368b1d0f120abc19e8c13059222f44e480b7137e35a44a34de98baa16926a0c789059222f46a04a55855e0cf438787150e8e37a4627868f0a12142c3848d6f048229543c24de9855e21b443387890f3a37a419045e3863e178c3574deb8ce226ca6f4c2af1b060b2405881129bcf02c42524de594161d226f1c70d0dd637862c28a589b73148c6dc4dcf8e2a373c4ec4ddf8c6225aa6eec0c718cd376e43a87b49bb312f46ebc3951ba5375604d82ea9ba719cc43a88549ba312f438a89d91b2a301c05a80ad1b9f1c241fe86e69b9b15f42bd86e69a8326bc05b8d411279202e37a880b0a55372e6ca8b9e9b931c544ec87190dd61c246ca83fc9b832d145d74275897a19cc42b8b391ade360c42f881510aa29dc0da8b451b820e641cb86ab04e9371e1988b429b77135c56e4d8b8542220a68bca591036165213ac4bd1b7605fc68b4209855e12f4339885716720b2c05b80b11ade360c527885f102a215453b885d15c21df435786b10a4a148c104871513b21d343848d9502fe362a104c26b04e209d4104832302261d1438380389b87022c04782109b7f12f43398857151236fa5a2c4bd0ce6215453b86b10a46149435788571672360c3be8a89036a00641578dc3037e00646ca8b449b8736f46e184a31b8b0fd43d14dc38dda1bac3a38719022609c41914dc1897a19cc42b8b391b06215453b8a890d5a1abc2928523072e36fe38a871913b21c246ca83fd1b7a1baa691c4bd1a4536f60588c0687fb0ff42514d2985d629cc69480ce9b771d343a787151b2a36e656185529b6f0cc46ab4db5819e0baa6d9cc05137136c6247855696530c0c5944daf89ae30126d6c4cb085936ae32f865d052e2f5265ac3c31afe32d26d4c585153d2d0e05b884316860b226d3c4cb1809369619881750789367e0ef8a369b070abc19d8d7781720b22692c60d091e1972628c17f0aad2be60e185988f1f09c457c4339867225c44b189670f1e25b425e867312c6259c4b284ed0a3e0c6e42b88550f3e29dc27284e10d621ab418d85e70f451e3e4b389650f1e) (ReplayFast.packedGroup 6 0x1a3c666865d025a09240278ac30a861fac2484e558c622a6435785771caa20fc6048b5905be2a7a72bc02d1cad39563188a990d5a11cc01686af1caa05642bb860b199a197438a86f50fca1f5472c8593140621bc34684470a86124272cc47316cb0fc42074a998c6215dc305887b10f221f46548c09159631f4517859316ca2d6454c868d0d1e333432f8249033a112c133812d13fa1c443bf8759054627740e34e5793fa38b272ac6310c1609cc1348b59104e197a729c9eb14b20bac17485810192032c5044e51867a13dc545c2c915161292727c2f50e3d39363678d369c931b446124e4782c6034a716c4731c3705644ec4de385d609cc1764db5815636ce15982c893f315fc4fc4d71801e00c26a9c193020535262938b089a6b149c3564d338c4e2cda68ac2c9093a19ca65ac4c1016e19cc509ca13059130360d181c8955b2ab44334beb82161c722f1c7a110f6178a3c6c017002a1fd4527878d111d0a46716829095bb182c32e4a7f89f613f46a4478b90ce1dec270429180d627a43c5895b14fe1344148473595221d2a148c53f15ba25341c289510a4e14a44a7829110ea1e12148c331070a233448082af0592360c05b80b105221e5469482eb0d5e033c44087350dfe1c3c5c1c29907850a461c287b910f60f146c7829095bb0abc31583950d5e21ec44a89030a362e0c4318d3312a929fe53f894d06620e1415786b110f21df419088810dfe21ec3ca87890a7e0b241e2811d013a051c4a780b703021d343978db494ff106c43d82af158e212c54f89570af217244aa478b93d201ac5f58c0d0f16386c4c8478b89a229fc3c58b3914061edc7098add18cf2c8c4c54a7f8da60abc53f85270a522b746f18c67070a0cc468a8db705922e4c474891d0f721ed4058879514ee34a43574c67855e293c48688d91316070c72382cb0e6227646a980b70162033c6338d8e95bb1b4c56e4a7f930e35c41c28db7149a1ed453f89a686ef09841bb4c0d89a234d41ca8d9910f632a43ca8cbb03d22c8c36c8db297d727a40358beb181a32d44c84c0d89a230326bdc5110d4530363698c05196a30344c64beb93d201ac36c84d1180a34d45f58d7a9a6b1b644fbc4d115b927a64fb895913d225341c28c8e93d327dc4ad806b119a2404157853f1a6a146c4a885270a5239244aa894f0c5615e42fc87a314b220f443c881b0cba363c30189e89c971f942484e49898a2e0c44a890310c534d6157806b1c92255469a841a9c93131444a89031096255c1cb84130b96171414486530a5e2e0c4314b0397862c0c20d4e4783860abc6b78d83059627f40588e3d1b9a391650187489ab331f432e4ccd8122023c3324adb8c322b6a637cdc3038624722aecc6f012a02642ae857493ef3564157806b13ee146c70289c7199a26ec721c1c30af217e468b4ccd898a2e0c49388b910c531be04a80990ae52c8e0e18c6e93ef2c8c157806b199a30c44a1819309a6106c43d8ca90f12267454f89f7109627041cb84130b96171414486530a5e12542b94e418922013c3f54e3f89d21384087810b09ea27ca4fbc92511e222dc4dd81c30af615f471e82af1ade360c16589f70e1138f6201860d15f138ee43c841a999b0abc03580d51862249c01f8ccd0d6221ec3c484c5133a02dc16581c31376212c4e083970826172c2e2842b051212543294ccd9862249447888b7055e18ac356887b10f21e243cf8d6f168a26745c9831313523334272844108663522701c4f509452c8e0358b231ab30e5431586af10f6220458e86ff1ab1378e4c28d15133135c64c38d1513492c8e36b8b231c053566338898f066235c2035c06b12e2259c6ac851f12c9376628286110d19141e2838dab86821a426acc06b1a4625c46ac89489b3b0cfc6c9c6130d1d35661ca86b110f61e546ac8d9f19752a665ac860b153228ba6bfc33f0d1d2f9e2758be69a9f0af41904d2b82fa0f22138c4bd056a0bac694809b014209c46034d2380d625b44b389631bb225c2591cd9d10a9078e2c181e30b6528d614e83398bfe197a0a1c385108501ae035814312ba0ce446589be86730ce455388731646313a19cc95d0672272419e89b7055e28d44d085011726313c4a3886d10e61e5437f8d130606264c441837f1afd0ce64db8deb1341050e035831513960ce40a14a9b8e0e1c3219cc95d0daa264c1508331055e220c3dc879506fe0ba443b81df146e27120a1c06b12ba24b447c88bf136e27244d0867110ae050c69189be828701ac4e58143136e2724338885f102a215442b8a8913420c5419c86de8727123c226865c8673257425e833915360ee449688f9117e0abc1c980b7016234ac52c85870b0a1b9c375874f0e1a123c2ad814d02fd34ae6d5858714b10e4e2c4892d117e129c6c984a4828701ac18a89b712ba27244d0867110aa215c5448b3910ba31f442f88151c7627ac25e833915360abc36f839309d6050c19782c7059206d4058892d11f222fc6f14393877224b445f8d2b0aaa154c24786f30ea205fc0a582ea82870ee44a3877d16722a2425e8339153624bc49688f9117e230415786a50bee186430d8063031a353c05480b1028604146f1822b07260c8a6f1cdab0aa6123c6f14dab89fe378a628c5850dd50e4e49688f9117e0e441c98dab0c5a31426a7c4bd055e0b2c0d984a707f6)) (q (ReplayFast.packedGroup 6 0xd346c9478f873a032c17545a3801a178c26285a30ba6176474645a3804600740068021085a10a4243841310122a6431888b10b4621222f1c00d119d0f561048c4711621a2402c802300b600842ec86230b51082606c800d10a6082440b800d06220ee4008867110ae2ce454482ad016e32d41658249016e13044458013172e129c096844b06a60c5637987a884e32e5c45242098ce2003417f80d906ba0ab402c801f003a21544f5820901f609c41ea82a518ad09c600680d906ba016400e8021042e077c174837d19f5082642a89eb05fe03641ae82ad00b200740068021018e0bac176837d03be0c9410b827b046903661eb889d01b20c542f188911182003442788531dae20e41048271115a064c00f801d0992040c17f89e884e30e544458885002612f4339885710aa1df453b89eb140a1abc57d82708bc70034008800d10a63b5c006884f098220e446083950046008453d85e313d222d463988b08bc713041ca82b511162214009867310ae215453b89eb11b61abc57d82eb02ae29cc06489d91b9a1e8a18ac4cb001a03644298ed70daa0f5c46085e3113a1a0418083148bc722741ca82b5098e003436a849d0f461e4c17481df0d020c043fd8a3703d2202224ec6d507bb15e42bf88b1149a22d2120c3031aa50826006801081b322741eb889501b222641048ed3117108261eb80d91132230434482090ce6215c58e8acb04810f6e284868c84830ad41ca801f00420b6c19785e30d1d082658784bb14ee236c28d8057003e016c010851905b20b6c1ee83db0add036629f88c1072a0ad44458885001a004c19e8d69109e082406c82c90f0a1e2453b89eb0f3a21b435788db15f60bac53983210482313c34781570e2a113c090870881b30cf41ca82b51116221424e8c4f171a21b4433879514ee1e741758afb0642026c06c814f1a511276006849d0021082619e8395056a222c442801319c619cc42b885515962ce43be8a77189e090435788db15f637f43c7844f041214326b4c4c70db20afc4608d6906020a426b4c687057e23040068e8e9aa7007c00e8d52912b0f5c460889d072a00344568895107237ec3f1489587ae230444e8395056a222c442801f001a004c0108ed305b20b6c42782f5065e205c261867310ae2154565877d14ee27ac348850704820c7c5218afb05d21414384826d0e290f5e1eb8e9711292fe61f98436912b00346f5885307ae225402b8e99109e3b8c36883dd107219c442b8acb1ad21fe45ab88cf17f20c9a771c8950d7d3a6636786be9bd722541eb86cb1d310f5e44a86bd001a3b8c41c86cf109e19c442b885515962ce43be89eb07ae1b126b4c8ad001a37ac00843d7801a1b2c42986d1115a0ab4445801d002600841be83a507a60f5c17482eb113a077c19e8c4f0a0e085c190850509e21fec0a78d689dc7007c01082d905b60f741e686c29dc314045d14cb98de61ea41a843dd803e008416c83dd05b5225600688951972213c1d48e490a761b0436588530ce2215c565800d119e30b276fc501185932e61d486cf1971394605b8e509da7007c0108ed29dbb2fe416d4ed19826213a742c0811d093b365058a56912b3b34142864b05123b4400688091d92225445c4ae583d22b943384a0f83d2283a76dc3a51db30d741924ed7803e008476ac36d05b53b4e17b82d89da3003415a8ed1074a1fe2766c087001a1924100880909063b3445c86cf0d820e9444e82b5112b00740108ec5112a0c042ed821c9d9b021c00686491012016411a8ecd1d923b4600682b5055a1fe444c8ecf86ae0c92766c0870c92003440483a5113a3b2e15a8ec98afe3b1e52c8b0e9d8b18a42bf8ab29d8709fc1544da587063692502c39914093b0627584a496cf18dc5b34125879204941e14ebf8d921af275ec6370a461ab275dc29914e6197a75cc64b010d3ade36b86a29d6b02c41644eb38ce2213a758c1c506860b1a757c9d91d5b0e6c53986ae81b705bc063801f003a12ec06d80fd11213aae1c582e88b172b2c2c5868c9d531284165458b95121e8c2c584a29d4f1c1401c4ea583862f8e5f186709947007c00e810301fe05bc0638ca29d471b6459d4e8780ae007c00e8e869d4315ec2be89f49d3f0c143404e9d8542082a74dc63119ad3a6635f8e978a7614e41d38086918f231c1644e9589a219f2747ce8f05213a4e2e788b49d231b642688b3a9d1f175c2e88e8d91623a2e54c88089d13301445a4e87820603fc0ae81989c1b008c00e805b085238342164e8581061942741c2770de13a06201840113e539fe15087fa82c305840cc4e7d838a2f8273dc37306ea018a12ec6a10d3e16840a0825c9cf30df41934e7789da2e7a73ac7a30f2539ce4c9837f130509561938255065939c61568577180232dc0f4881b068e28c44f585b305da0ba40aa87ae9093212432e4e6f84da06941164e6d864e0cac1418c269cd7075c2d04e6985421992733c3470386397264bc38b055a325c4ee4e658af218ac2c98e6397da2cd441e4e61869605dc1e54e5f8d1e1a341a58349088e390272ecca90f12396e2ca8c3d8cd20b1a5c7cb8f187a2fb272cc43f0809391672285929cab246c007885093e306f44f84c9b869a185c3474b0b8afa0ac43d14a998c1615dc3188a990d5a39542d88b0b193620a4604801b08962cd4565883f145e) (q (ReplayFast.packedGroup 6 0xbaa507c757039122c61738023010e015c0cc88ad01b2224415688a1057e2214006801315fe0df41c3838911621b144278627141e2024338885710ba2ce463e8a0b058e0b2467284cd1d0e0c244528203199602c4626865f0cca092c6c24c4d897a19c442f881510ba282c445888500260efc14f8bd51b7e1b8c2ac8b5788e616c257fc08701b22244156802316ae2bfc1754b57915a228400687950f361ee443083c316ae0f761ee884e96af228400684cf1d0e0c1473f4aff81b2224400f801d103b031c2d6c4cd01f90b9e011808700ae066406c8891057e0164006885306f61cdc2668023010e22b406c8891055a007c00e800d1d0e03f406382e7109e0bac3cd886107bb304c00842e7804622841a38087115a0364448800d060a22943fd8501172a0ab443688730f121e5437f82c7103a0b9a043c05900ae0afc011808706f60f7446085310e6e16b2507c6491d711cde01188a100b200341be837f0ff22d5c19245ad855a008c450800d010e214c1a380d91122132465183dd118214c42d680c701de0bac64e87930f3613ac59c88610ade22943668d15109d16b61a384c9003e007400680fd02de22943f183c509ee159e62687b687bb008c450800d010e214c1a380d911221324156888b110a007c00e838b07ba0bac06380fd02de0f143dc87b50f1229dc16486af15f629ec04d8d2887bb0d1c445888500261e4c3ca8acb16721ee443d89dd172a0b1c6a983c50d621abc57d824b089e049c135814d0de1021e06c889109920ab401188a1003e007439b88c10716021c28d83dd0ace2cac6ee80fc87bb1cdc46080870a36008c450838b01b2224426482ad003e0074595887b11021e5437f82eb018e03f40b7856315fe0f12043c02311421cdc460838b01b2224400684c9055a0afc00f801d010e1b4c427867110aa21844f586ff05d6031c07e80ff02de0c241e482031a1616b2043c2ad0e6e230401188a10716021c06382eb0f2a21ec640408781b22244264801f003a03f407f84b902de06241ee8411010d0f7639b88c1001a008c450838b01b2224426482ad057e098c1ee884f0612080c33885ad9116221442b88550f4629dc4f586af15f60ba453d85ad0e3206a43b081f087bb003418287fb05420f243dc83dd153d223614583b48e6f0364448800d09920ab429886c90d7a1b0441c828b141e213c693888d01de034439b8572911b1324446801f003a03f425c81890901349e06c889109920ab400f801d01fe031c1758a2d8f36349a507c6c9001a28b418287fb07ba283a41cc0231142015c006837d06fe1b0435f87f90a6a14dc41c4a0f89aa1b3435e8627141e3a226bbc34707160ab443d88810f121e5437f82c705d235a61028d53868e0f0a67dc1bf1bd9332e1a28d7697730dfc5dc4b5799961b12104c5d10d050366006802311420ab406c884f0412214c57c801084e310043754209801a008c45080d9109e0824456827109d62d5c19786a30d9232444604b678d622bec4054b57855a003465a801084e3003406c8271109d2be61a38cb48e6f11f40434209801a004400680d9109e0824261867310ae2a245cf4209801a2be445240d9855a008c450800d041222b406c885300220f5e1a380b70a020f5a06cc4cb0046228410488ad001a229445882ad01b22d0c1a283430d8e230425f80b702fa1cdc06580c916ae2d9c2aa8b9b8a3e1f8a5b3c2ad0046228444588850026204440688190fe21e243ca8a770dfe0b2c1748b670792067414c8dce96af003457cc4ed0fc5036601180d501b122c601188a100ae00341be837f07161fe446086c70d7e1b0429c853b10732d5c043828506591cde10488ad114a12fc05b8023114205f4156805700b6037c39c8737167227ac16482eb065e0e2c460849d8d8e145435142418d0219f42eb83068413131c452824101aa008c15f800d0fc613dc10488528483008c450800d0482214c1a382ad016e0f5e164878910da2e5206cc2bf01b1090626380d500460afc104c6d301b31a0433e85db060d008e006802107ae230406c82091172344441c82ad0046214c1ae8d010bee0904263849d153e20d443d8af884830364006802310a60d7410488b90daa1a8c02b805b0a29008e0068011041222e41eb88c10482003425d8023003a33ec4588b9b0852104c7454cfb8baa2b1c7064241841222e41208cfb11612f4e0708bd305d933ee01180211bd12e361818d128483082445c83d711822e3444884d7048238345cdca991d252e36006802101b2082445c8d1110720f5c4608a99116a2e6c3fd8601055a02dc0e18b8d05952e6e05b83010ba2182c5cd868d10da1fc42524b9b8a0222b436c84d10d0d2e36006878910da1a34587c4f70fc5082606c801f0042082444c835705b50f563158a24841303641eb88c1001a08243fd83d51162008c0108b0f1b4622d2587c67110ba282c64c4af98c5617bc357822317350f5618883d515f21e940e182ad077219c442b8b3516720b2c163812906a6093473e4af9801a070c1568885002619c442b8b3905960b1c57c8ea50afa15ec4fa80b100212be609483b91116004c12683530f5618343884a7b873a0bac0ab86b093d3185457c889588961a321eac3d5188d168e04e811087ab070c156867110ae2ce4163868b0af23a92104c3d7118208242d183d48f53) (ReplayFast.packedGroup 6 0x1f203dc00d00f500c6006803080ff003403f4033801a00ca01ac00d0069231600688c4998f00346634cc1801a3302312c00d0c49218e0068862952b003454a4063801a018a66ec08911121c1605b817d110a03946e587050075332631385ec994728bc2e98922984f356442e48c196d61ee21eec57f153d0c6e18d86cb109a1b5436b88c10ff218ac4f0887b163a0f744284b9b827e1452460c00d184e0c6c365884d0daa213c36b885106da1f8416b8b9b10f61fc465186a51cda04cc56d88c0994702a42758011193b12f42524b9b9736106a613c00d06361b5c42886cb109a1b54427836d00fa0bd41e98817098619dc42a8a771b321fe464e8325184e1a9264ec00d15de01ec5ce4c05827e030a18dc00d06da01f418d8c0505e60aa412d86a0980b003418d836d00fa1f8458286a104b6118415480630c4204fc0eb82dc918323043ff431b86da1a8c006836d06361f8460286a115b61184310856384be0b5218dc00d06da1f84602856305ee213c3508adb06361ffc42683a50ff20ad468e4c4d8f46215a602c00d0ac60df41b687e1004a1f743d9805d180a0fbc17b82f305ea213c3fd8817160a1a842758cc706362144008884d0986304c1d28c0710ae215442f87f9015a27ac40a82b519760bac6bc81e503c2032c06b86eb0aaa156c2348718980b0db4602456386da0f9c1f582f705ea213c2b18c0582761a8a2b1c00d06da01ec3f081970d422b6c3ff88c1109a2c142b186c097e304ec0cb4b9d826a045a587c2ad199219c257fc4691c35230631585f7004a1f743d985791182106c35781590ce2212442b885d15862cd438b8c7d0b2a164c2f68a250cbe067c1f9826f00e627643ba86e7144e0af43d148c1801a00d4017887b10fa32a458e8c7d0b2619bc32e83fb0976337a18dc00d0d3a1f8418d8adb0ffe15e4315867110ae215438b8a77144a1abc46087f90fc70c643d1431b8d3a13ac2888135002221443f18e6d097a147c3fc831b0ce527c616b82db05f6076a460c00d00fa309c5ce48b9864606960d281f0916b1b2434f4697868e1a5a458c403080227c2456c1c1036e27ca452c1bd05620b2a450c4d11809227642b8b3516452266235849091230d24347488b8da63a52442c343038a0b3241cc5290d61207636d83e88f7b14045cf47378daa19fa2f1c14b029a1ac224ec2a1068e335a0c5c68f02c32b2c3db40db83260f9202bc18b0ad9008e314865e802709cc009401f834e0674163401384ce0f0a006c00d01b6213c24e80130976008c450867310c21bfc00f83c50026008c450800d099a131440b817d1159008615c87a2803f015c44c801f0042058224ec0571132007c0108161001a036c42780231142004c25d805711320dfc3fc849d19ea214a26ecdf10f79036e26580138026003402b8899056a1fe424e885301b62c3c452449d803e0084173c36305b5036e02b8899003e00841738edd115a21b44398b1d0dfe19c445c80db09390b9e00680571132008c450801f00420b9c4368873163a1bfc33888b905b20b6c17d82fd065e1372173c0571132007c0108edc8027015c44c80231142007c006802100260dfc3fc82e705b60cbc1b188530bc61a4417380571132003401188a1003e008416d88ad065e0b644368873163a1bfc33888b905f60bf426ec7fb1ad6205a173c0231142004c1c588c1001a0b9c36488530bf6003406d884f0ce2215c56580571132007c0108cdd05b50b9e009802311420e2c460837d1849036e01188a10716230436688388027015c44c80231142007c006802100261e543cd87b910c219c417388b88027003400987b9163a3acc17481df00ae226400f800d00420b6417d87fb03d228dc45a401d89ee1a42009c013093a22e2009c2eb05d2031c02b8899004622844458885003e0074006801300420b6c19783c5078605bc06d80fd0cee205c42b80d715121df43cf88a50e6e214c1b1889d094a129c3f187a306420c7c0d483f509b6137411d8e3e8e6f00343f184ad89ee129224ec0571132008c450801f001a0084173c2d905b60bec1978d570ff5058619782da81b30d0c6b6408786860b1c02dc24307850166058871280af036444884cd00460364448805b01a20204450801f003a003407e816f02be056c02b8bb900b21fe202bc05b01b22244068801d003e03f40af80570046021c0b082e711821b0445288ad001a1f8c276815b01021ee43db8b1d1596016444e8c4f10a61b1c768405980b200345f842e780460364448808700b6034445288ad001a007400f80fd0fc613b40b78145055a228444280130716147c595887b10f222043c48795153e1e7c37f8ccb05d60ba40d484e109ca2ee41fc80a11a5e044202dc00d0022008c450805b11820e2c04388ad01b22244156888b110a0034009849d0976133c173884f0ce621544308a7713d61bfc52186b10d5e2bec2a28a73078a27641a18d94893b003401188a100b623041c58087115a015c0cc80d911220ab400f801d01fa031c175879510f62e6c35842e791220ab44458885001a12ec267884f0ce636f442a8a7713d6290c3578afb1a51016e06c88910046021c02b819900b6007c00e84ad096603f202dc2e70046021c02b819900b622c41978737103a127445c481d914a021c45680d911220ab400f801d097a19cc42a89eb103a))))) (q (q (q (ReplayFast.packedGroup 6 0x148c46d4a858aba246c60b885514ee242c75e807900ee01d47748d410aba246c5a088ff182e215c5658a851256326c57e885513d629dc04488891e4a18544fe8eae9e4f191c35782731e293abe46180891d5d3c962ae891b15fa230c04488890d1a14144fe8eaf855a1e3c7574a85950a243c2c4805300aa31ac1ae8aaa9a07123431b884896832a14487807900ee01d47748d411e4a0ab448980d5182e217c40a885513d629dc42b8b390aba246c46180891112290c68182ff1206070c16580b901621e8c6e687310e9e033c0bf8de316822762681ca33124e01e403b80751dd23504542890f055a305c42a89eb10ae2ce404b809501263c9c0d981c31206085c0ef82e905da0df406383e51a0603ea793c2ad012e02540498b0f05960cbc05483e518ba03ea792ca33124e3c8e2ae891b097a244a60bca33182d3ba64898a33124e157448d84bd1dd23b844954ee9950a243c635836d1dd21a92790c41308493ba62c48ee89e3f34dc0694a339466244a51dcc0b0d6928ce60d8a85121e01dc03a80790c622a644958a3b1a823c7c1808303120623fc0f482ad038628ca78fc6a900f201dc03a8a85121e2a644958a3b1a821b5404b809507de0d74485867f0bb60a42519c6b314663c5278ecc370d5d3c6e123824d07953c6622784490ab53c5e4fe8ea69e2b15dc2d94f1383660b52784c4f117313bfe0d581da950b2a14481862b1da2248c60c8eef124d3bc630787089da30e2c2bb81e9165a16ca415c62b10562fb2743c2950e293a0e04b8093044206ac10f4cdd8a3e2caa5d9cbb303612a1654289270ce2215453b838b0d5e189c31889230ba62d3a542ca8511fe0c142678ab11e1d2a16489838b0aba246c4618089111212fc0be8e830a46149466e87b910220f141e48245053227646ca855b17aa0d145424cdd8f121cec3f8855d123612fc1018cdd150b176c2658a85120d3a0e2ae891b02fa12fc101838b01122224595887b10fe22046548795102a1bfc68a8559078a0f24247848d048a196c784870d0f1e1d5c4324d818c7219922aec55d122535de09383c497f713f427d89fc8abb3a0c2698bfb1e2635dc4878ed1125e3a0c778892b01320254049807700ea01e42ae86d9124e31ac2b6851b122e13dc55184a5015236040814bfb9e2635dc4878ef112563b444978e830132025403b807500f212ec2ae86d9124e31ac2b6851b122e13dc6c08bfb0fda1fc453b886d0d5a3bfc3138631123e0e5c4914d819186022403b8075111201e417a86711a82215c42a82ad15961e7c53b89eb14f61a443d484e10d5a3a1c1a78d8097f7026404a80930206040405484b717f612a2789cef112563b444978099012a1424789868d10da219c3f88a770ef63c5425d8c6b19ee15b278acef1125614247418099012a01dc03a807918d613242b6851b122e138421f84a29e273bc4303892a9aef3a0c2698d769e230d2c749c50b0d2135de768892f01320254635856d0a362cac6bb8b11124d35de04a8e8309aa3bc44958ed1125e31ac04c856d0a3635dc17e855d1e0a248c7498aed123d35de03b807500f235047878305120635dc5954f0f812a024c0288f0d818a040a782c2fd1c2d3b46778892b1da23c12785c4d30ad93c264618089111233d614c8cf49e0f184c14f865e9e0b3c1478386cd124e3bc45d3892a9e0f12ec04c809518d614c42b64f059d06134c2ae458b8b16101a781c63914553c06309868f048a197a745c1d105b53a0e778892b0132025403b807500f231ac7418927098e3a2c2b686cd0a3624bc48b84f71832248c31887010d593bfe778892b00ee01d403c89171dfb182c7594e8391fe13046358ef11256230c04c8095011201dc03a888900f213142b6851b0a6224bc48b84f70ce6301c42b8855016a2a24565879f14ee128c00e868d09ca138435686b1087e09340a884711d053bee19b868e9df3030c16d4ef786920f0a779c46908ee1972778cef30da6249c3648ef09deb0a841e54ef3898a1572778c6d7121e32444974eef87162c4a776c0b711fd2f5e1b18bd69dd717e43df4ee980a601543104ee782e61552772c24707853b8e1c5892e9dbb18a45724ed7884a308e2068c229da718042ca4c8d991a19ba2f0c4e10bc21ab2768c07700ea01e427b89169d7313dc6164ba5974a304a4ebc60b13ad32ae2fd8caa9d6713dc3464e99981216c274bc16107893a4e36986cd12562a644974e8f8402086a746c6210d3d2e8604b80951741158649182f705f6243c4818bed104e1582745c4c70ab93a2667781fa97770ac45dd4e87873618e435a4279873618e414b81e504f139fe2cb86690595334604b809519a139ee1b183249c3717e42f64e0d9932260a6e0c37f056a220c6e0831e9be30b6416a813d1be137f616a835f86be0d840314dfb85b20b542d085a5027a117c6f8c26100c536361348d8c9bdb17445424deb8d1a1a4430883410e1137a617d82fd007d346e230814100c504c60988116824313a427081510242346a6eec2290be9372e1d486c09b471b2c6c9c64b074e1afa6b8c6af15f6178c13589d8997b264465e89809adb006c00c85989ab30084697c2b70dd528563388a151785205e47f800f102d349e15682e89a2b05ec281855499eb0a7c378400d801a39ea66fc00d1ae12b6e0068ada84bb003412e407d801a) (ReplayFast.packedGroup 6 0x21b43f88871102a21cc37f82d10fc307443f042d1913a240c48789130aba246c461808911122ef419782d105b20bf447f84bf02fa27fc25284a30ab615541e28295053602d422289fd15fd0b4602a891f00a20b4471880c2980324bc66e8916977b01445dac2d505b60bf40614aeb95d61fc44368c2295d7244c2ae891b0a0232b403c807700ea3504489855d123614045cf87950f1232dc493807900ee01d46a08095012623fc26782ad1e1e0c141818903121e0d1c16480a901fa031c17681e91835231e19e88c6955f0cdc6c54aab85fa2c9a44ec055123e175c04b80931139241e2918b0891730d1c620489d83ae2ef21aac38b1a4d0b4e0ef8aae842b172434141dd860a2baa02ac055176a085447f82d305fa1a0c60a805505a622e449781dd0d8e24ac2ae891b122614042fc8355189620f21aac055117224bc0ee86cf121e2ed410a88ff05fa1a0c2fc8bed0b9e18a449142d3917224bc02a81dd0d8e24ac2ae891b122614045da86cf121e17e410a88ff00ee01d403c8d411e1e1a5c182886d1cce240a0eecc01125601545da807900ee01d40ee8d410bf2085447f855d1236244c787850106060c144878903068e1a5c0e18e5d10d9077602a82150df223fa02ac055117224bc6958e390d96243c2c4805303ba0b4c1be837f12160d5448383631cf60b54372c1ad03b50d560ee8903124e227433842d383ba240c49380550ce221544f588571672085447f8095012601dc03a807905a6350415681c305d631b416542d3917224bc6958e390d96243c493867110c21bfc0ee890305420f0c19783c90aba246c02a885d18fa215c5448c6b1e460b5c35280a90bee244c657854f0949077671c892700aa19c442a89eb10ae2cd4169890b03ba077c1aa82e91a4e2aac48381b306c60b521aac2d31216015471c837d06aa241c1b18c6505a90d560ee81df124e0154338885513d6215c59a821511fe025404982ad05da031c372810083bb0b4c4858055124e19c442b8b350b12025c049807700ea01e410b81b315560d541be8c651a8207746828b0e98cb38e403b8053039608d473d4aab9c7231ac33482ad0b2a2f5c4834a6586c61a921aac093012e015410b81b3043e0b4c4858e39124e19c442a89eb10ae2ce459a8c6b042a23fc04a82eb018e03ec05482cb120e0d8c1aa42d3917224bc6958e390d96243c49380550ce221544f5885716722cd4635821511fe025c04a809318ca0ad417482eb03be031c10f821701f606cc5d7890705a60d5635285f71945015649388b9125e34ac71c86cb121e19c442a89eb10ae2ce4635821511fe0254049807700ea01e402a890b056a0dfc17482eb018e0d5448182f91a820cc416480a914ca03f21aac8610dfe217463e890f0aba246c46180891112362c15081e5065e0ccc19a8bbf0d4a2f5465840559c721624635805300aa3a34483836315550c5618a83549d1b249c45c892f1a5638e4365867110ba282c42b8b350b12026404982bf0612299474685d3124615dc2fc859307f63b5a746c099012601547574a6594ca249a71cc92b0c16249c65bcf23196e19ba668c3a519a134ae4938c0112563c8c33b8857159615845cc4cb790ae2b2c6114c018b1231ac02980551d192f6e1bf8bda842b08546004c238ac21a3210acc6b18460854501885d104a1bfc2ae891b1be6249c351832f196e243c0be83c51a560d8c1bf890a9a57308c63586a3065e01dc03a80791a8208544128aa7055a0b2405b8912996f308c635869f0d460cbc2fb8e39124601dc03a807906da35041568cb715a6240a611c2151406217445c892f0aba246c60086c71be6249a600c215140621bc495856118592fbe1d286be90ef0cdc43b4aa9812e024c03b85db1d1d085671c8923155224ac2ae860b15ea15dc2c9821517de1b841fd81b301aa026404984cb085a19e42ed8903038633044834bef842a2aa4495855d123622e449786cf124e130c337885715962e64554892b0ac3157448d85011225085671c8923042a308c49342159c72248c554892b0c162bd40d9807700ea01e42b08d41180208544814561917224bc71c89230aee2aa4495860b0b260fec2ae891b0132024c5f7890f1e4a240c1508bd903d2132c21684250ac2103431385b70d7e20bc1be86ff1a552fbe2658b3a955322e44978c6b1dd2249c363869f15523bac5f7890e955317dc71c892300ee01d403c8d41180228bc48181b3042b2aa410a80970126176c10d4215842a2af25f7c55d123605f445c892f18d61b1c34f86a3065e17dc03b807506c6242c5f7837f0d7e0f1431387bb18fa2fb44818f2585f62aa2775c6cb16093ba671c8923184715dc04c8093184617e42c983fb1dd1308e2ae891b1c72248c261866f10ba282c2bb8c229c73157448d8c19124e37cc42b8b35082638e404c80931dd31b942124eaf881610b260bc2ad05d92d062be819d0b292a162bc8eea94671f2c20248b980f201dc03a8ee91a8222e448181c3168223fc60b8857167228cc3598912946728cc493807900ee01d47748d411172240c33485f91d4922e65428c171172215453b8d909173157448d8c1710aa29dc5428eaf168223fc42b8b3900f201dc03a8ee91a822d1450282af040627ac3be88c301120e5446d89e105d632ec28f8a7313b21c643a18761100622e2757c55d1236)) (q (ReplayFast.packedGroup 6 0x24e1f98e5880f310a423c842c80ef008c007880880eb008c007885a80ab008c00788c480a7008c5a44051801e00ca011c05300aa247c02885d50bb2172c493890312460a84338885d18fa2b8401181e9041606cc2d383fb08420b42028c05112261334257809711fe01e403b80751a82249c02884bb0ce6215c59c82ad00aa247c05b86b3036616941fd87e080a30264049842b0826025c04c8093085a0fec1688053095e10ac1dc809500a203ec18584b5018a03f2168c05300f201dc03a84af1a82249c2ae891b122612f4339885707720c243f08f0f1dd9025e02984af00aa247c04c8093079a06cc2d0809711fe135c787842b060a103448182a105a2248c011882718510b4604b88ff095e015448f84d71e1e0c141e681b30b42157402982d1125601e403b807507722934363869b076a01ac329890b1d12170204bc4cb012d1cfe39f87f6812f035402a891f079a06cc2d0855d1236014c168892b00f201dc03a84af1a82244c1dc80970126344c60c8241060e2aa4363869b043606bc49783b5064a0e2c45e890a879b157448d82d1125601e403b80751226230c1e68888918701e403b8075095e35044898c6b055a014c04a80930f121e5461082cb0d660cbc05488ff09ae03f435180c70d8e3b8c17548898aba246c03c807700ea12bc6a08913055a20fc4448a8d11fd222625782d11256135c78783051206306c02982a100f201dc03a84af1a820ab40f4802304162f2c3b2892f13d63aaa168c05300f201dc03a84af1a82015448f855d12360b441a385f70b42244c0d9850115d2308225bc4bd1751014e03c807700ea12bc6a08055123e014c49389130baa243c2ae891b096e0c0c47f82ad097e02dc444892b05a214042fb85a10b3e06cc1fd8d870d6522260298927121e015448f85ad8baa1b5455e456186ba1a8a25bc053124e0154689891e86f30c0468940539226157448d890f00a6240c03c807700ea0de41e6c4ed122d0de62ae891b00aa247c2ec84bd00f201dc03a84af1a82025c049867310ae215454489eb06f206cc11085a505fe0fec64a88fe86f32ce403c807700ea12bc6a082ad012e02541e682cb058e23fc054832f05fe33f462e83e481f7015448f85d9012e024c03b821f1d060802029c05301f60de449543cd951201e403b8075095e35042ae8b9f12350de62ae891b05a217dc4898501097a015448f859f061b0fec59f40fb80a6243c07d890b00f201dc03a84af1a82080c2ae891b061a1b2c1578913097a19dc42b8b3918d61a8c19782c9172602a447f84af0132025404984cd1e1e10ac07e83cd096e1b02186c4af0cda157469140fb921e2bac02a891f00f201dc5d58653072d02262bf8ae480a712bc101866d121e015448f855d1236230c04488890b96248c338885710ba215438b8c7d141629dc029892f1a4618c44858c2312560d7463586a5122617dc01184bd0afe106c47788491a0617b414b852501f60a745ea40fb951201e403b8075095e35042ae891b1186022444480b90a061f846f383f31ae9014e0298055123e01e403b8075095e35042e589230ce221544f588571672080c336890f012e0254049830d03d20ab417682e9018e0df407d892b0d960fac19782c9015216b207dc055123e01e403b8075095e35042e589230aba246c338885513d60ab40f482ed05d20554354885d1416215c56588c301122224168861301f618443d78ae50b72160457e804f13fa1f543d6840f00e20e7a07dc07900ee01d42578d410ac2313a029c90f14aa015448f807900ee01d42578d410b96248c338885513d6215c59c88c3012e0254049808900a6014444481e9055a0bb417480c706fa05541f283ed065e1b2c16482c712560de4054809b037e06d4168831101f618443d788ff15ca02cc2c089f294ab015448f84af0b96248c2ae867110aa29dc101866d125e348c318890b18f6157404b809507ca33e41f647e19512129a257c055123e1f844878bbd0fc2243c6328055123e02540498927095e17642e58903124619dc42a89eb180231ac4898eeb125607a452a88ff099a0bd40808cd1018e242c15a82ec94ab0b4430986110aba246c280867710be205442e8a0b14aa078c5728581179e301a52ac2d10c26157448d85011186022444486330c6a19542a9855b029a05e452a4c0180aa247c2e585d91206249c5d5c923125e18c46248ae4895f249c5d584ae913b13b459f44af8132024c25747e198ca1f8443d8b1d18c631943f0887b163a30046048c191246132c44e890303d20264049842b081a15fc2db4c0180aa247c2ea8c628fc3319402a891f0fc2249c6358c23125631b42ec85cb0cee240c491885d10c20a8463e86ff00463002636c099012631b4257c42d095e109a636c7e1124e2eae63283fb122619cc42b8a8918ca157448d807700ea01e45d5891698031a9419783631b16242a3f0c055123e17542ae891b00ee01d403c84cb0cfa1f843638c008fc3015448f85d512560b442fb87e10b41319602a891f0aba246c7918927122612fc47f8c4b85fa344a011c5f7004531060e88cc0979731ac5e54c238bf60b4260acd8d1b012e86266842c95d71b2c1ae8ba085a30b445758055123e32dc4938bbd85ee344a168c9130aba246c611886d163a0b44609892685a3015448f8aeb0aba246c48985011846) (q (ReplayFast.packedGroup 6 0x2a406f4fa1938a3ce44ae486b90d626027cfcf8f0d59091e33282470cb93e7649c894f1ad6261277ac98d1dea255a7cdc34712e53e664fc89b09e8b3d144af4f979d12071a7a8caa502562cfa69ccf5112a9231669e8d3880ab015447b88c49427284c3384f9586fe26127c9c50113613e464f0897a9f1f18c47c6c8db12f93e2e1c5897297e30fac1f382f517e124ae156892a97bb2f744714f899366250c25f899c9f0f0e544c04f85838625ba4f6c98113220dfc4f64f8386fe262a7b9cb991ee53e060b4890e9eff17ec314849c9efb03d42b94f7b80d6260a7bcc9b7134225c44c987ef128d050609f814105b50f461e883d30ae530663688c189eef0ad47624f75867a0cdc4b049ed9302270c4e389ed12b53dce4bd8ae313153dc61b482d69edf1b5469b4f6d86be0b6a7b5c9bb1392271c54c89c09ed310240314f67981629023aec01f0eb938364be8e0d12953d0e4bf89c91e8625627b2c9b11eb6254a7b1c36905b50b86170888e97ff0abc5ff4a5194a2226a7b0c085075d3d7e48f895e9ebb0be416b4f5b83d227e27acc79517813d5e5e189be976f2edc4de4f55933e304c4da4f5393160d1c4b44f518542262a7a7c5fb0bf226f27a6c23303613d2e1d583ad001d3d2650a89be9e8f25544dc8a41181632627a2c97f12ea32d449a4f43852225b2656ccad13410ede0418085076d3d065e189bc9e7f03fc08081370189381e4d8897d131a25ac70389409e7b15fc4cd4f3b938e256c4e18f398c52022266fccdf12a53cb679689989e6f021404183b49e6b18ec4dc4f3385f60b5269ec5791a793cc643e8c7d0c56197a797ca8513793cb628089ae9e570b5416d8f2985f2030a791c57914cd3c3e591894e9ca70ab47624da19ca629641cd8da09ddb05a40b1832c9d9b270c27b89a69b8f3b3478a4d7b8722371a431c6d71af6218a0b9c1730aaa055c0714ee98a6614bc426c00f1099230e2bf88c29dcb018c1b48d7095ff072c57f4ee39866277a76bc2bd14b13a360fa8e8c97532ea41e44d4582163512769c53b0a720142731cb230bf2398a757c7090e820442529ca530d460dc456d4217854a085a747c34707893a362e685c4995b32b44db4e898eae1c32741c2a119ad39f609c81949bff130c4608ca095930cdc6ff8ac90f6d096612c82a89ce31924325890e9ccf104425c4e65938a25744b88c75137d394623086d51ca20fac09d80631cb3095c1924e5188c2096c0318135064d37be3218dee9ae3030416b4d5389ee139a1b4c36b06d2018a3aec34700260f0c1638087040a07c43ae81c884eb0d1c3dc886d10f6354c1e289dd172a091c6b8812704e938e63648c249ab72efc6c24c89839a16925fdc63b191223ba0a1c1431ab6337253fc337070a2b8c77d83c5078613ec27e8d1b13fa35c21ccc85710aa2b2c53b8d8f17f60e6431b8d3487330e646ce8a7f0e2a37aa5fdc85514ee363c42b8acb1b3a1ac457d85290e2a27645fd8dea9c5b1af435f816b0a6a0e9c0074e1b8c961afa6acc57f1ab137f61958dfb82ca045a1adc35b06b2018a6fcc36706ca018a6fbc6a30d3e0d9c56d4df188621bc250fc57917a2180450f4d1b849a3b9202dc24900b5078615b81e11d55008e0118d1a9bd3008c6f44de5804637f26e8c0231bf50036011800c95b7008c56d425d80460972007c023001d331e0118cc68c4b008c31248638046218a54ac023152900fe011803e8903008c24040638046018a6c3c24d19713606195832502ca2e726bec2d91aeb072c0184d59855e3b1a695c5791da5348e011800d0d42341612f82da9a07008c6fb4cfd804614ec29c8df699f3008c0eb8e6b0b4a117c6f84ced8cd20bb266fc1e913612c1e583867099ab30a450682ea99a3008c2988c250d7a0eb42408cb781a612e21afc02306bd32c606082f505ad32b62808b989947008c6fc4c9599aa197263dc3ab064a0a143624c6d82d633b2635c28903f528ee51d8b5898cb008c00787f88e531ca439847138ba21702084c9fd0dce02bc0848712948b174c5224c638c961b1262ec33700391d763ae875298931094611c40d1851306e1a4829f078530660c98572960f215c5658b069803179425787a28b47139c27081530b452f7e2bc89d297ab0ea41d38d40979f0ad44e94bcb860a20ca5d5c87913c10bc61ca82b505e12ea60ba8d849693088c2f74aff83ea0872575c39514431e8c43c86b68e3b14045cc886f106e289451088670ef631f44368ca910e218042bc89d70c06165432e865f0802067c11e848d04ca36144ec87710f821b9c5138437021e02bc70083410a961c72554c62b12e1295631d8ed0949b2cac4b8492f856a249a495c2b512bd249e5bd868c924725ec4a5897d12122354326491f92f6070c4a5491b82d20eba489c60b12f5243e0118cde921715dc2c949038c5225aa47fc219132e13dc4d148c39bca30a23f7c4bf02fa1fbc5cf48b185161942456c023001e214a444c4290856115c2054809807a08823f0c28900a3008c028464f84321a32326c60b1ce10a4610182908abb17e473243cd8d520f3228bc6051cf9144e32680850c9d12d6289805f0a2d12be3348d5885231aa41484479803222b2210c01911610f3615f829086170abc7284309811a3742168c8b31af903ee2bc8e1a813315fc5ef409781222bfa04ac02d1c59) (ReplayFast.packedGroup 6 0x21f46048c7d16ba43744c64705897e1c1204ccf67013143764ab90db8bf22fb2608c98d12c230444a650d9904e3d6a1bdc26106f5435e5b186908e6b1cd45cf50d5874a1b3c34ec69d0ac1434e4b78e5312b54346156884a9e67075c79942718fe22a7c25182b9056e09c27dbc9b9131625547db89bca19f18a44c890a112b5433615c86eaa19343244e24f479e8e26fa80cd0191335432e02f805d0c4541fe83f820aa193264c4e5895d0bf6431e3148f5b218b209c5f650c386be379416b81d90182018a860c3431b09095612a8234a17f361485ec38705320f2285dc7030e1200e40df82109ff30ab45c94aed860a2bb20bcc50302f215521dfc811107e199414c83bf0a4a148c4ec8ff919e90efe43d883f1022156435a83bf0cc93f3e6048fcea1731fc439d87890e0942de14c865ea16b3d2c3ff50b387560eb403a50b189ae0772857c40d084542b681b82c6a1570ab449350a987de09f41f45019a0322682853c4d115d9429654c898aa1473d6c4a650a197da209c5d8468586021a1284fc87b213b0ab454f509b95963ef284cc6c71b75425e33280d91b093fde22d849883ab0a9c0ea88089faf20dc3a4418989a606242b74eb58e123ad44fa4deb87062ffa680c0b90a061292658c0b909491c2e30781c5145d190e321870a970b36746f5482b8bf220aa34ec69d1a010dae1b58cb080b30acc02c48638dae218c5c28a949cbf024472f48659ada2192728c3a11fad1a7634e8e509a4701846914291857e0a4237ec2ad0df9372e29b8dca9c5b1b447164fe186223f82774c43f1fed2fe62988ee882b710fc5fc413182b604c2011c2610045202617f8808a12b090c12586e90a96199a849c08d011e0f2a848c1750aa9423e31989d8a11b0e3432386b48c7f18fc0f78b5a99e71a6c679800c964f0c14593508b860e344a844c2c9202e1e12843c7410225421650685b8844337440eb8221043a0a9410050839f4e254a6e8c1d11ba119fe367867e9797135c5e5508190f60ad41ee507f8eda211283dd07b172941f66c2855aa0f70f744365079860a38c274ac6cd1d29355636c84d51aa941de366867c919726644b188cb129d22f64c0896f136a267c1bf88bc9ceb0ad473a8fa6a0eb26d44d789b1153226da463c2af118d406680c89989c6b38d413a50738266030a838c9ef12b941be15a8b7aa0db17e44b4506b92922fb44b04e15931625ec4b489bf133226bc70a893ea0d31cd42514e838bf63a0a7f8c37f1fe11a564338694a0cf0a1c10050658c62272a831c631137d418617b8ca69f233e444df4c95992a1a32741c94f1d0626127d9cfb31305417e6048bb0a0bb06ac019505b872a25d281bc0b9206d4166418883aa0af1e841905055874e0ea46815053853218d461d50518c52252c5f68972a09f26144b086b3126d3d860418f60889f112c227504d92d215dc4b5504b86fe01d26e5c6d11b9541262c084069fa33f44314897c91cf15fc47350479e9e3f92818d03105454116007860b0ffd3dc61798f709f5326e47d48b98a0870a9c1f24e999d3221b2820c00f0ffd40fe4aa8fa7131540f64f582ee90b71fe4571885aa0770cbc1ae82c9055e260a79fc03d05fe133479f5039941631f431a8f1504ce197a81bc0b1084140ae8158490a06b05240c0503385be1e8a818c7d90f0540be2bb8a2f0842164a816c49107e240ae3f290298f9a103a813c4c30982265a812c967098624ca811c281035e0802810c9b50986251280fc2c50b2d085e243865c83e707cc10b501d897a2e8a80dc38b04e9406654c899e9daf3b5c4fa428385060c9a80bc2af14b140564188b48845f08bc19250139062206a808c76f1cdd403e4bc82af12cd4036048808d0ab5275628b89d5193535fe30b8d7ea0170bfc0c983eea01325f4571898ca00f0034351500580720842801c08d011e0f22800c4670b613ffe00686a483cf079c3238f14889f113c2c94d7790c21bfc42b8acb069635dc348489595962cd430a889512153bde016802b0b6d0a6e14d8ef69d270d3c74946e584a61b927fec0c709713fee20186150b253fe66ca817b0ab53fde2378bf89feb39bc2fa4ff3838634aa7f8c2b517fe1bf40a780a114113fbe41b887c9fdb142c28487089d070cdc74142dd81820b727f5cef308e620fc60480989fa325f4044894a9cb31ac47e886ac86b30d6472c4fd39fa627227f4c1e919320ab45068eaa96432c843574e2b8ce238ac42b43e18ad60f842b64ee585ea3b927f3c32706560a0c11a4fe598661a327f1c98f068e25b27f0c3951ce53f7e01a803109713f764e2895d1326260c7ad8a0d1f4d3f6e4a78999130a398c4b14fd98906194a7ebc32504f60f9a7c1cf8312f53f564b181c3129d3f4e1c5898e9fa318ec7e04fcf976225525eec9c717ba26ea798cf3108353f3623f84830b8d3d367a681f9001d3f2e11881b09f93394c4ae4fc791f619427c2cf8512b53f161568ec898a3314438c4fc38c56272a7e0c38b13193efe38b85ee9f7b0d1c56c4f4793160e2c7a34fbb85b603e416a4ee1897a3b827dcc99b129e29544c24fb78c523a0a7a6cf4d001d3ed64e189bd12b629544c84fb3953225ea7d8c3951e8d3ebe6218c2c9247248c4af4fad8c522fb27d5c37f13193ea64cd8f939f26270a7d3c1e9197d3e6e7ba8f9b12bd3e9609383ca9f47)))) (q (q (ReplayFast.packedGroup 6 0x2682427ca2f0cbe2d0412182051f2d1efe47f89ab136a13b44cf44938a5e399a1b2c6a10d3e0d94663447f8562114e2c387a2883b0d1c71a4237a21e3e4210fc06315b6334a100ca8512d100c6266803083e7214c42787ff119e2e8a07fc5770f7d00ce17f803d0402087a018c03105fe00f45b48187006603fc0f98fde81ff00cc0188e66806708dc018803d05fe03fc0548b790066316423f847b0bb2174c2ed842507f614e47b58f152031088654c89a4806700c45b48187007a0bfc0f98035007a0bfc0188b69030e00cc0f9c1cb03e6003a019c237007a0bfc0188b79002221440198853148a140411085d90bb61ffc80e884e844308844444237a086374418d4031899a410c11b8dd10061105e2308514846f24bc266904316da176c57f85d901a20bfc01e8d3d0062124c0e583fb083a105c229840b03e601844879131074a14e411b8c19090a3cac313832f17ba20a45d98f93133544c669e90191ed6144c242852f20ea304c42b8b35226223fc5db504385fe03040c68832925f034426682ff007a24bc2494d7d93f227025eecb351596460c5db44938062072c0f9890f08221094249836905a924be17f892f01ce35f2497cb6d0bb2114c20b841d07f6176c57f80d1099a0bfc01e88330152030482180610062072c0f9890f125e40647b58bdd1e2b41d425e8aa497bb14bc8c2492f947a14e42428e4f05aa34f47a782370c4e0cbc0d88bdd03be450c78a8f5511fe24ba8c3c9b3136a26bc47f8ba2a30b125c2128b7f0ad937460e5836d1e552db606884cd05fe00f401881cb1ba22db4007841111112bfe17f803d0ba62bfc018504386d2410c031518391fe1a4278ac85710ba2b2c5058fa90d1e3c544de51818bb20882029c08501020a9410f805307c945fe15980ab059545f659a8d2b159615e45e882c10f4545ee23e84830ae527ce04f812913e545e61b686d50d4145de36986a10d3e45d6287800ca1df0bec4b889a1060a251c05b8301132626b47bc89b7222e272c1a384f721dd3de64b882ad1326251c4d088f9117e14fc0be84ed1cee12fc7bc8a8d0fee2a242908aa70dfe203c66590bd0dd241f28b9c421094d159e1a382a10ace0f0a6b4c34707162e5413a88730f121e5437f82c71ad23aaa8b8c79504e905260a5814905d51d6e0cf84650922071c3ad87eaa2df096c13083eaa2db07642d04e6b8b9a39aa8b5c223181545a63ba822ca2cf21bc63e8bed0ba625628b2c9351ff2257a8b1c5fb19ea1c543178e5f0cc50f6e30883daa2c3397c657515f83020f22612cc2505161af28aec64b0d79456e583897494d719c45358c28a2b325d45838984a2af15e44c548cb919625d20b0c337155e05843494e839d06267a8aac1411769291e5238ca0a26b44d476f5153933e2e8c4cc4ba7974e267a627c9c3189e25aa813d027127212f449e4e079f56381a24cc499136142b64bd898110d62e8a7f6ca89167242b42514b859b3a3fb45c241fb835e07ea837c1e9041d20262a58664840320240d582009f2734f44be906f1f252ea60928ba8a2a3075c17c82d48fa71f4c3ac4339853e0ce28a7c62903de3c528a6c5f90c5e08a45f690591449452e69088210c0545260d9820aa28f0ad45ef514592ea12f44bc514392ea25e44c08c13159a3b7a8a0c97906fe26227c9cf93138544fe3aa81c6a24f0ccc4fe50058542401251fc00f006a01445d18a3f20813e4e7c9912698cf319c4a64c27984e25e20fbc5d303ed44f64d789671646254a1bbc6a306ee1a7a89dc9af127e34e44ff898a9a0b008c6824e998c1615dc74c868ca27326f45ae89c299131764644513791ce270a5b4c2ff16d140a60e885a6845f0eac117440587e2101481487c2a26b17ec437883711cd4486890897ca2671c5c6054a1d812628740ad51319e9e2cd4565868d1e8144be22584450aa544b62bc89bca25718a44dc512995b225ba893cb991371449600782331e960c92891c2f919f144864b5833d13850dde1d98376a23f256c5f68990984f32fc4c445c38bf2309c33741f783ee170a88ec17b07892d8e1a390ee8d2f0d1c34b82ad16c5446e6548af4a097412c63251199e9e34f486789c2a22f1b4c33e4653806a00cc03e86530b85445632588f698c70eac6314f9d9f3a265a61bcc370d59444e1c58990865b11fc24185be84ab095419650dfa1be26f2888c6d91141443e31589bea21b349c4b3510b84620caa884c28b0ca5441e31585f90af23fbe2f68fef0d5d2b5e36a8ad6a20b1b542b05103855a25a2880c5c50b7e0a2432950ff8c5626da87ec5c50fc216fa87dc0810ca543d687a8944981715fc2f74b3d9386272c4c8895b167a302c7ad437ba1960dea87cc1e90c622f1a87bc97b12fa260c54c89809f933f244b850f592822a6449f50a5a14a2632879c5e3078943c62d2825f0b3d2cf63158b3ca1df0ab486b4fb79e9e3eda876c3a50d8143ae83982daa1d33a145034fb19f6225ea873c96b12e225bc54c8968a10722bc474891d0de128a64b782ad12de1acc4a2469d8daa1a7224cc97921062622141c2830655115e49c899f1452258a214c42b0852115c24c50e594aa252a871c2eb13de3e2a7c7c979132e262449e896706622e4a35acf8f11b63e2c35a4fa99f52270a870cbc112c542e625f90b8a1bf25bc4c88e6312b53d9e3158e5910f6) (q (ReplayFast.packedGroup 6 0x39520f5c32f033221340f9802f00ea08e41a182451a820f247ae881702fa39543648cc70d45054e54484a30f3e0ff421f84e70b4602740a987450e861bac4ec84af03d60ba23ffcc07025219cc42b8a89094621544f587dd0f66009418a8709055a349c6de87a303520fd44fa4653922e03f4681802f00ea286400787dd0f660094339885715122b2c3cf84ad09463c44571868d0d22093422687090e1a1d042d183f3180107ce48b802f00ea03f46818a19001e1f743d9802506fa07cc456867310ae2a24565879f002213dc00e8f1110b61a34251832f069211341938709070e0e24082871509ca11bc6a941f3801e0044017807501fa340c0cc884d0ca60df471c8a1903e619cc43086ff10be205442b8b39001e0ab472a89170f66009466584ed0ffe0ef41dd90c10ab51ffe0cc884d122e03f4681865306fa38e450c81f30ce6215c5448e5509da128c1fd84a51672003c15687dd004a0b1c7f681b32082169c56d861b06ce315a329c02f20950d860f9904a84ab01dc09c89d283e7003c6a08255022e01741b08c56833307cc42a8a77005e01d41c581990ba61aa4007865283e703f46818a190ce506665208076832f19cc42a8a77191504de2768a8c805f03f46818a190cde245c0288e55001e215c0178077027204dc429831b1a86350209bc0fd1a0628642788a3e805f00bc0cc88571512245c0288e55001e205c0cb805f026e3dc40088e771a8100be2d588571512245c0288e5501fa2864007802f0ffe205c0088e771a820c6c179918103e51ffe48787fb899a2da20ccc90f00623cfa028c0fd1a0628640078035121e014426284b90a362fe45228c8d00ed04e6007803500a217142e685790ffd04c615686b2820307a43578bc710f619a482f40fd899603f40078035121e12e43fd85311caa329c03a8917002213b428d8a19005e1a0436388ad026215540b7817d0202205a098c4ed1432204440787f1159612b400e8b9501520cbc16b8d4081fb003c01a890f09721fec298802f01fa19e421440fd801e00d448784b90ff614c472a8ca700ea245c00884ed0a3603f474f82fb102e1fbc6a040fd801e00d448784b90ff614c472a8ca700ea245c00884ed0a3628640178ca3054234dc4298b9d1a820c1c09c80fd02de13740984139818a04fc09e86a2826305bc0cc813117720f2409c8e790ff12e766538075001e0a8401a890f09721fec2988e55122e0044276851b14321be440b817d0aaa206437f8ca107960df4825832f15de2e743514d37994e01d400782a1006a243c25c87fb0a62395448b801109da146c50c87dd0f66009469b8d410df2205c0be85551022203c40c87f115961e7c37f84ad19d60f6c7888ae309ca2efc0568f1b1d5d34de15082ad0ace2e541a3837d07120e1c436886f21ae1afc3c48c7d0172189c84b4ca7801e245c0088035121e12e43fd85311caa13b43678d371676329c33e88171a820c041568a8d1946070c2ea90408ff7003c48b8035121e12e428d80111432213429e862b0ff601d436c8d371d221a0440b8d41060202dc1e686ad0ff221ec3f884ad094a214c27585608ff7003c426862b006a243c25c853d005e014451b8077208a1ffc4448ed10bb61fea822d0a70baa463c33e4fdf887e34ea20ec38b055a1072708c7950f720f2250cc00f002212ec007918d1fbe00d40178051208a384472a853d097e205c2148a372162175418182fd0cf201dc65187ff00ea35040f482a10aee070c50c4e118976003c8c68fdf0a3601445fc862b232201d45638ea31a820ab43568a370baa21ec03b8e110ffd464682284bb001e46347ef8bf90c56146c01a802f0d5a21f463e918f0cfa17542ed87ff21b6328a8c7c6790aca10aa822c4bb001e463448b8fdf0d02463c36c8bf90da601d431588ad071613dc5908d132089463e25d800f231a3f7c017890f1caa14f425f8ca71c3e205a8c6c4bb001e340c7ef851b002212f472a8c3117f143065df90bd21820f2a8c5c5cf150d3bc64da87bf1de12b062628ac0a313104c4445179885211f421551438dba369a898c9a10a02272a65eccbd056a2602893ceeb22f2410e1d98416a01b02d42524fe184b20f927c9c413108e387423e910098d731ac2e24f8b88ba050428a41958ad615cc09d81949b5b344c6f48dac98bf317c609463d886618f42f6458b8db21344342447f95962a2400e868d09460934094844d0e121bcc027872d0f96162c05d82c31af211fa2c5c007013e162a23fca891bce11fc4fa4f5984520c7a795c335224d388e71189ca969b2d345954f15969a33720a1c985127226844ba814313290a5614a83c89d0f21ec43c887f11021fc456588150dfe2924788868d0aaa156c80683c908923c6c28f85230a4a1c244708e8712a13bc64a28991133e272c4d5817d097e147c6348cdc9ce70cac19281651119399e7398fe11f1523ae47589ca9cbb269430089aa9c6b0e2c4c34dd1932213dc4c2424f844e093a669cfe119751cfe39f80e496971abc43d887f0fe220542558985132a24e40be8b4a990714c42b54bdd9396419435644438d1a1a44221811f1b0d2de6595838b1eb221ea5b6c2ad05d62de41c58b6c976725ec5af897c974727847c586ae96f3259c641898896db147c4c34aff8c1a3bc2497c9c503d2305a467c1c30c163972428c7891ff2) (ReplayFast.packedGroup 6 0x303c54f879f0352138427283f9029e02846ae80ce8df71bec3f64b699ef226b2479c51f127602dc28f898702fa12fc47088a70a4a38d41568b43068a0d0c25287f715121bfc40790bd20f90ed68588997132a12d45b086c713422ae44c284eb076a24e44cb817d0a3e228c48888dd11e6123c246838b19ba2de444080cb0dfe210c5b483c8876b265478a898482cb0cac1928165076930961d986a097bb2d4c5ee8c01875a0eac0074bdd96a61b0470d8b9d8a76003a5b4c34519e91c4e1c58a7713d61abc69386270c62077c38989b096c3176c55e4b4b8a3e30d21acc32706b204d40314b0597ba270a50bceb316c212b247dc4f10f1633aa3b5c8db12f112ce2c087a282a70ea41d38152879f0f3c73e40578a66015a0fcc1f911f61702205c413151a01f420585cb03a2310474685a50b420c3c2048b051ec6432c061440b8976104c546876b16d2102c25c84930a3614cc02a86271695102e25d8413151a1dac03e8b9d16d2174c01f84b3180206ac0698cc102ba0c3c8c28b05081610942438f4f109230942608a16984b18ac4a34c0188262da42e38bb581a6020c87d4b698976104c03e8b9d0ba600fc546876b0a622b0460085c70c4e39c40ae8169230a38e42058f4f084a121c424476b80fa26744d4876b15822da45da89bb173a30042e386271ce217e46e58169131e38e44e391671d6530062de80d302d21b125dacc411d1a0e5c1878dcb1ce12da63b58ac11352267403e89c916d2172c0e88c411d1a0e5c2e285a1061e189c0d780d30bee2c1477689c712fe13dc1ca8b2096d301f45b48b9d911217140fa803e96d326ec4e4876b1582031c4d4899d00fa174c5b485c7035e06ac0698eed198225fc18789ef160a1e4c4e38acb1df92da62e98959007e27243b58ac100fa189c5b489c7160a263c1508b9d084a121c24b847d001a30943328bb5107629dc6004c258d4215a43524c0182d2058c5778ba2976b003c310825f11f52e762058b7f08be4614352815d1cf92da64dd89a9133a182c27b8eb3192a21b44378487195231f42128bed07f6102c5bf898f0b32017c1f081b31df115ae663856b0d3e116c3104b0586da1b5c58286a1180a3414663476b80fa146c29785330a62003c53e8055139226ec31388fb036617e42bc876a969719c442a8a771696130435689a096972cdc4a34a8da04e3e2253ec5cb065a43f253cc5cd19f1290634689ca947f147c4cb4a37937e26bc28f89a4943335b445749f187460c9248bc9c714f2272a329c0310ba60bcc67c865316ed243e2bc823680ff2a144d2407d80f601fc03e800e915b268442dc4f71359214e0f48cc2909b111c657481f938e30dc4e448178da2364a0fbc5390a76104c0fb800e84a3094415447ff8c4e207a2f0c85514ee215c3cf85e082430adc15c86eb086a04823fcc77b10cd1f762ec91228f6700a40158c168e7b175c33f467986ca2b6c28883670d45097622e825c87fb195c1e543f59ec21afc24186c084a70bdc54740fd84a60d8c1fe8a6501fa0fd416b86538766030a1fac0fd07fa29941b182fb07ea0ecc5da43f58dca0ecc12a40fd81fa0ff4532861b06c63ccc2fb83f50d8e1b543698253015241cc19583271fce088c1be8c4103a206bc33c85a507f628dc2398653132625743148c0b20b23eb2329c62b0d5e44cc43c4473928227144d3899b136218ac25f84ed169503f617381d101f90ff61b18d8122aa06b407e43f586c61a84351846100ea360412b806322aa04fc0d689f084a70d8c17e82d505ae030412a825300c60fd435084610d450fd61b182fd05ae0b540608255035a094c36a86c71a0e045c14183b5064d03f603f807d00f603f212ac36304a90d86141831b835a33c212acdfd1cf501de62c842880eb0d8c35086a315b6186c09a814103a23f9a01ac531184900961b986a0802317e44cc400f802241040a98077001e00d42e590fc8023003c48b80fd1a06286433a8857159600944568b9909ee0042017cbd1173204b42fc8bed0c5a458a012c02f1946003c2fc857901fa340c50c867510ae2cd42ca81c1164635045e188610dfe217463e87dd0f66009418d807505422fb4657862d0c5e111412a81251752390212ac37d06c107ce39e885483d72c2432284730b71066636488b522ea1a820a9ca1901fa340c0178ca30cde21745058f5a82730fcc203402f801e00bc008405188661382017c917005e13b4028402f801e00bc3fc82b502a500be017807501fa340c09c89170406286400787b3004a0c440a982ad05720adc603867310ae217c544879f1662128c27284e1023a0fcc25786ed13ea1d143968703022202ec01d8171029e038a0a9c0fd1a06286412a80fd1a06286453e4139801e194c4298199109a245c07e8d0303e600bc03a8a190fba1ecc603867310ae215454489eb0946054c3fc83af17b60ad465d815701361e8c09c83f500ee282428e8e391ca9054e07e8d03143200bc03a867310c21bfc42a89eb10ae301c0f9831103d60f141e18123029a0a7c48b8a191512128c3cf81f3001e1f743d9802507fa054c384870d0e821c542d18d0b07e612ba1fec3fd122d07ae18880fd1a06286433988610dfe301c054800f0ca6214c0f58a19122e03f46818c07025219cc42b885513d6194c0f9800f0fba1ecc01287ff02a60ff628e805180a2))) (q (ReplayFast.packedGroup 6 0x459629980d11581458e05a8c068de3225479386f09cb7183c1a181c51cb5455631c9133871a1aba773c5251dcd11fe544847f095944c65cc897aa2270acc05882ca8ec71d8c0f850fb9b9a16542c981bd191943e61508bbf024a2ea438a8aff195d31462f885f30c5e18b462850f5880e12a2877c5870bdd3d6615a86eb0dce1c646bd8f58a19f239c26c868ca15b1b1c35f473f8e7e1292427c04d109d42962bb90ce9c0f381c4be4ca78aee329a4f9c01713e542868a290aca01f15dc8504c5f8a02317a7c7d00f1f1d18f62bf863c82f312fc0bc4e83933625d43148e82a13f254427b894ea12f37444c350918822133425c507d898202dc5525067816e1a5a82fc16f0ad9416e4e59065204e1aba82cc4ed2121412e27a8445167d22e64d689a1132613dc15688b8960b388c58250459452267a821cd61095141064a890f9134d409e88989caa003255c4c68d8b12f93ffe4da899102fa25127f6c86d0ed22fd2564c37f15913f9e4cf899512ea24e44c28ac9132d389671289529fbf24f428f893a87d33b344cd425987de09641f44f8ba26226da78fc1df0b8d36be78f8dae9f13119c2dc4f0b83263c2a7bcc4c50925178628f85e09ee312f4603413b88c20fa41f3813b04b6018a329c36d0ca61a8213eceeb08c21a8212cc27d04b12d2e2788b4a83fb06ac0fe4f3fa2e2349a799c33714c13c7e71086dc9e3b0ab40e18d168d0f0c0c26b85cf0d0d2ba657482c6917322e45ca4e418b9e369c5a790770d8e390278dc5cf08261ffc5a74a278f861f2c3b78715009e289c2908e009e2b25841c589709dfb13446f64e5393c225e2717c03f108d38b636988a09ad3017c1d98ffe99833b144a44bc592c20ab45e24c6d801e2f2606884b8978b3b144a64b6d8c622f22080c5ab12c225244b88ddf071604025a6c5310d792cbe1568d68919f277c1a388cf10d91fe63fc84e486f70dec7174ad5a14a264245ec961105625a235cd0f5128d1a6e30983491d35144e4c888bd12891216729895280ab12c429d86b900a90ec62fc89ae86ef0ddc8218cc484271b3c03e8dcb1c92131c2988e2d1e3e33020d8cb6d1341050e0d88a2315aa175c20f86a916c22adc109814307620a1c83381af165e05920a1c1b1156e084c5b085d700fa06bc0a18bc50b4106c60d88143944612d40a1892b15aa175c593888b083e18ac5d1887b0fe22a7c2bf8efc8287175c5938ad51116258c4478142883f2d843638b68836303f45118ad50bae2c9c445807d039a06c47e585a50b42088c155823316c22adc265821f081217dc34d821b0d8e2d3421c8419083e144c3158115001e121428d841b10f621e43f8871718da302c77ec941134e26c473b896a98db302c4cd4115822a31b4193816909713bb60fa8a449dd31b1c5ee4a238826288c03e4ed392ee25d449a8e7712bd3b467698fd89be310cc6f84d418a1e2a52662c6a1198a3502757c37f179928fe51f89949d57416c4d04143930a265c4ba833102853a7e28f8d469d3b15e462b4e8d930e0e144bb4e7da2ca25d273cc57912d139564c182af12e1097612e869e9c83132c6d385cf08261b7435c8683097239c4068830697df1b3c5f7425586c60b9c195813304a938ee1c5882a8fb311bc11687750fb201cc2948ee89bfb1b041d4800e86532b2c3cf869109ca0cbc082832886b31184011835898d7064c2698574987f18ac61f45bf98d616fa6c9c40900190b7617c82dc9b031e7c71d4d7188ca390220bc6a3082e1a82612c375184910a6181873680ef01dc21484b90106034a423c4cb0baa211c209839708fa10a26afc6d322ee33c46aec37515b52f962eb8be4998717246614d418d3e357c3504d37818e029a683cd3706e60dd456d8d069a6f1b246784d07998e22d2682cf8b0d49340e364851499e31a84351861b198d14de30d916c8a6b14d429b4cc389960e5c20986490851330624084b895ab1b5456a48a585fa35c2154c3e907de09f415448858baa087a29bc537001d02fe07180e5013602fa2ded05d0b7a1682166c8850596229416682b3068a3a023c5c78b0d19329e31990010cb9328e3578f1d10f213dc5658bd11349323637383ff13f92f3615a8bcc98af427c5954af595ea2d5474e4c3792e214fc61acb690b9e3c142658413007e45e42df4b6d89da26b25b4c5db156e132c8774b4d8cf643ba0d3c5770802006c6048b590c622a7c77b86ad034e21e443e879f0e2e31f42728ccd014a1bac3b985f91e6228945c88a2691e7069c2bb84f509f2213c74088f30b2d213e385860f109d23ce0d382ad1f2d223e3638b608df7259425ac2fb156d0ed627584b501fa2ae45b086c7076a258c4b3896512c225c428f8b4d21622fcc49943b5896a2d843638ab901fa080c1da86fb11ca26244db888f216224f4479887b11021e243ca86ff16da0ab41c581311d56032454f80870dc6077c52289b091e71bec25a8ab916c21b1c4c489b7071643fc357488fa1620ed437d89a3096a2d8436389b71572262445588e509d624f405b82ad16f22cac38980c910f621e43f68785153e1e7c2548131034613841f9858f1fbd1bee1da84b516c21b1c55c80fd09d642c45b488f30df6261c49d84bf02fa2d342aa46fb89d612d407e8ab916c20ed485886c716d223cc37d8b9f126e2e7c464888f16560ab45bc887b10f2) (q (ReplayFast.packedGroup 6 0x29544b880ef0d8e25944b3896f1e122bd4305886f10e6070481c8d5a96271aa478a8b1298d3283450041018d520402632cf7f213e2d5e2fd857f2155209e864862b0d9a427c84b83e90542314c4138c988d9b327c7e0838b1f5e428a080c10112d50a2e31a908e8427352c02c419585163e02077cb5709a21b34298868118ca020c24a8f7922f603bc109819498cb3a542e786cd22ee2d5a5cec60b1df52d5e3668b4c96671afc35e83ab0a692c264138fac95cf270c566c68907d230b2540c93b016e2652515c9631d662592300c601080d11fe27b847e942f13f462d49df871e43ca4e7ce970d21248e29c8b9c922f13f457348f3855a2b7c7fc48418e8e168a3c5c0b70e7d114e15b84528c83273c03e45e18c12180484141218f7e102c48988410242248c33985fb135617844da41218f7e0484339892511e222dc4d489b3133a271c4a1839b073a285c5a5851f0d1a02b4320878b10da1c6421a85e71a5e2a7a090c7bf10ae215442f8acb0f3e29dc59888150d1a0b8447a89291f0e26ac4da831107360e747118db90e32048468c86ac9083102c48987bf11e6245c34689c7135621044da4917922e248e2fd89c6922f102c6e989138f7e272c4e489a1174a26da479c86d10ce2c7453b86730d6226a428f89b2916b388c48b416382c6045a2ccc70915fe07142cc4645961219145ab489b8cde2b347494685855a29ea26dc529071e1ac226ac647145510a61568ec687bf0d1c00e43778b1e3aa20bcc92b17bd016602c85cf02f20ddc02c82098996369c20986d900ee00fc1808208879f344c4238301007d05e61bb817900b225cc1e7898107be260c733842908260e5c2e28627164217dc2de4429926a25d40bc842900b10f7e1e7898112e60ddc49a897502f201641ef84299226419c8b8895e87bf3a541e7898106ee25d449a8979097e25cc0bc80590bf632ac83383fb12be31d471743cf86ee016444584cb082601dc511803e86ef01641bb8f0512bd0dde1bb898108520ddc4c082ad00b2133c33e86c71306399c78d437786ee25ec1e78973119e252c18283df00b10f3e710805886ef016471084cf02f20afc4b980591136242446a8aed12962cbc720898284830e240b883c882f325d40bc84ed12ed05e602c89790b9e134488b898109ee25da059c4d51665016602c897512ee175405984f709da260444589788167132c4ba8179126a02cc4bc84bf12ee0f3c40887f1101e2b2c120897302fa0ddc4c180590baa162433e86c722cd0f3e4bb8241016625e44ba8179126a12fc4b9817d06ee260c02c85d51136235426585550ab619f429086c713020f3c3fb87f10dfe21b4788801d069242fa1e7c0b312f209044b98179126a05f44ba84bf0ab6121c02c85d51da6128c1fd8dac86ef147c63483ce8167090402c85d512fa134483b89830c6202cc7338ba310f61e5460482711562252a138ca010cd22ec2059c24109a205e4059424180b2175456383b902f224d402c85d512fa242446a897904820bdc180892b1da6252c01f87ed03d228c44f582ed1402032c26580770f5e10342dc42419a2601620bcc0592162252c4be85d5155624ac76240b380b224d44be895f04821b4c36680b31f362602059c9731306399c540405986ee24d4059898312fa25d44bb897b0aee05e402c84bb04e2257c4958a590f0a04c473e8f5f0b16176c7cd9117130109c67518ab121ca25ca02cc97d12ee02cc4c1837712f625d449a817900b224d44c1897512f615dc44d890911aa18c434289731746295443d887910fa32a43f88c09153e008463e8b5919ca23cc25284a3016a213c740405992fa15dc48488d512be24ac13880b7153e296433584f910f61fb43c2813122e63e7c06484db00b11a16268916c84e3257c49580b714b21fb4252417992f2147c4be8577113623547cf84bf0a3e13b443d887910fe09c43cf8021102a1d1427281791dce04421bbc0b3130625f44bd88b512e642c487240b386ee260405984cb0d9e2cec3428922816725dc4ba8377130213dc4be897b0166244c7b9886f18fa132c5589050816725cc059895e86ef25f4363818513be3194792837698cb25cc314897b0bf2403c4a549df92f225ec893895f1ede3b4c3f98a031646252c18085db0cfd22d618184d71f662a3c4c048a18cd216bc17646c38aee3c721e7c51f0d6902ce15f897d0b1226044898fb3068e277c467905310da21bc439894b19521e246048c7d0dfe0f3c4bc90b10e160d1c15f889b1212235449a88431b6a24ac1c480b3194e43ec4ec43cf8d9a33fc73e41858d9200d40c286c90a6a0f3c71c86bd0106120423e8651898a306465b43cf8d920f3c4be853502a6194436143cf8a6a2d446e58c6486e724ac76441858d9238e401a85310d7a3df449a88a112fe0dcc4af84c512ea348c26080b7180e13ac45a86a30ade2b6c0c283ce9efb3d841d791650ca1348e450897f06e6257c338885712f615e46a143738d9214c435e8627098a341c2b5897b004a0dcc69185f912ea097c35182d5015213ac60388490982121c7be8934914322842988cb291431b241fa88a122ef00d4328517588ee09ac38a4d5b98fa1bfc6578e611ab545b617b916ca2e3132c558803f0b9e46228b6ca8f20c23ecc4c0516792f626044bc84f109460fec34685f70b3d23de03e8d3311ed) (ReplayFast.packedGroup 6 0xdec26e832d09da147c72c887b10f222043c48c090f3e1bfc2708f5b116624844768fc1131a0ab45e382a103ca2efc0438ccb1be10cb626b85d5042b08542098f93220203c41969090890b080c1bd8989090a26c4156838b1e35214624289b086f7216c4368ca9159a25c41bd8b6912ba2c8c4df85d511162ca21bdcbb3098e272c566897110b621cc37f886d134226b427b885113ee26fc2ea8aed171a257486488b913262abc70e841322ca06cc03e8059111a17141bd8cee93ef272c2fd8579215521464e589711952251c4fb89bf164625742c58993068e21424fbc9f7214e2da436c830697672ecc5b4895c97672b344b8885b10da30243f88ca9164626fc4d089b713962ecc36e87bd1b76251a5d9cb8d1eb60f3c4e24acd90b6219c4378c7d10da32a426e84b512ba2fbc4df85f9159a272c6278d2b0366344402c8e91136e272c2bc85f9125a22fc47c89a11f161c744d685211a612b365d980fd096a13447168acc976712d415f89b70996094c61b8bb2989f2fb44c94bef896a257442d886d18122fbc61acf5b13892fbe25a8c4b007e2dce2ea8f9296532ca44d0485b90b62682566cea31fb929fe17d8af090b7216c53f8acd16532ca45b489c516e62ece4e28fdd01fa3f225b9c6d5157e3f22594c4dd136e06c459489bf16d238bc26b8e17072e211c20980f12202120c25c4b29936e2da44ae8c3512e22c8c731882313262a447b78b9f128d2b364db8edf139529fe42d85d5137e17e44db864f1396176c4ae85cf138a3f247bb80fd00b1216e42d89cb111629fc56685cf0bb63f244e24acd81fa173c2ed8fdc94ff2b1c53f85db137e15e42fc895d1e3a1344751897094ff17242eb89c51d223f2242dc5fb10b61a3226ec4dd0c4e3872503c6c70cf913763158b13140e137452a86c71579281e3158b1301de1374313868916e618a45038bef0cfe01644819121189e21b43c48a7f12823fe44cd4a7f8c5218ac58984dd140e1b3c5944a07940e17ec3158b1301de2dcc5668a7f060a38c45a3cd3d21552b3626e8aab120529fe4ab862f168e18ac58980ef14362dcc3138347172a159c436886710e60df43c4877b0dfe3bd40bd817512ae23b449088b3134e0ab406c86c51be2146c2704a07968e18a453f8957007e2b343158b1301de286c4a082a102fa137431388730dfe2abc1e5897d065e132c03b8a070822449403e4a7f8c5212d426e8b27128218ac58989a701de29fc50d4b73943613c431489a694ff13743138a7f169e240a37bc6f7101d29fe2788c2d10da21c443987f1102a1bfc73b89850c4e0d1c0be8e8f07960df432c86c50a36155a526c0ef198519fe17b867e89bb18ac2ea85cf149a29fc31390ad1966248c1d38b470d8e0eac02c912b09ba33fc37c89030c52352c4ab4b478c52263226ec5cf149a29fc31390ad1966248c1d386c70756146c07785db09961a041838c25168e105c1978629134e26c44a0900109da05f425f84dc968f18a44cd4b138c52271253fc5d51e9e173c52a862b0bb618a431789c51372255c07789a714363c24436886f10e632a463e86ff1fe634ac48181c114fe2bd6265906094ff255c47688b3131a0a846578bbf1b0a05ec1a58ef494ab18a44e14a4d8c52173c4e249ffa0ca270a450c85d10aa282c53b88d713c22eca2dbc9b721fe2782244c62b01f511d626d87151bde34d220ac65d0cce090c13589fa853718dc2938b36852b183c2ca42018a3a13bc2448552828b29544b68145052a2594100896f129229544b6814512d6240c14d43ab8d7a1afc1d58922853707a44998961120a225c4688963098219d442e8855141627ac5d885b919ca19a42c088a105d203241be83870dce38e404a896709da2d1a14ac9711bbe2c4a100c94914aa25b40a2896b126619c44b2885514ee25844b682010a363464526420192da2174505885513d6080406580c9018e258443086ff10ae2a240f48905112e234420a8d7705d219a415b85b71762103423a84b90976258c14d84f7095a373c06b8294882b0df466c8f14840325840f482ef05da0df478a86691a322dcc5d8414594aa25b44b08949120a225c4688965193e08044b7867110ae21544308acb0f3e29dc37f814512e23c540f08a7f1656337426d8afb1aee0a6c28d89671582031c17582ef0572079438789d90e8e27f4373811109f610bc273414594aa25b44b2820112de19c442b8acb028a3e6c00e8962828b25844998a5512da2594100896f1292327c3388d1910ba31f420a80c7028910564998c63129227fc3628a0706fa003c20a8af5097127fe31389fe828b25844b6896f1a32318c43086ff10ba31f442b8717120a225c4688c5505d60bbc6bb829b0cd2077c0f28d23001e05145038df10bf63322691c649082a171a68cc51b0a62259c2788b4698ab0df44b789610542315436286bf0a621b824ffc2a118a50806344896514aa25b449989611292241444b88d1054234646918967204a05f46ff867707120e1c1bf885d10be218463e88150dfe27fc1008d2f025213cc60389629a5f0c546c28f19195d0806126824917da189c1cb82009a471b2471c853116a63afc0cac1951581346652a896d12e232de5548b12993f2954516896c95eb13146ff896694ab0c1c8c583071a2625ac183893312c22524265896903d2225c46886810542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36341514a6d925a2dba531ca6309fa13ec3884a638d221a341a586150e21276e47888b713b5163635f86bd074e14d2125c24b1d121632520ca0103d242124fbc30115e124b65658e268b1b1634606405d80c2017428c47ab87b63c5c5fa4723882616fa34dc37b13910b0e1618c9c895f123428e8552882b3a2c03e43778cd20dda1ffc5f9009b27243378857166a26dc2ca8593036601341ff841512e2272433780131226215c544836d095e251c80689a0895f0bd416a4415939219bc42b8a89125a23e44d0903709490ffe27989ac809b27243378857166a16542c9885f102a21544f5885d18fa004c1dc89b7125a22fc47c8415009a112c1ff84451a4a44bc2ad81b11de6053413583090e3201cc3c182a3036e081437582b901920bb220ac9c90cde215c59a859307f6165442f8b3110ba31f45448013077226dc49688bf11f212bc0e181c512ba1054384870d090e12343e68707007626842009037094a153c207869b138a174c2098427007a03944a3469b941630a2257c91312e2004c1b689c90cde215c59a8595036612bc0e0895d05e60b52257c66f10ae2cd42c989a1080224b445f870d0f4622fc47c84ae849f3e2c52041b18cde298c3334013802606c412789cb139219cc42b8acb1f161a32127c9c9046b26dc25e89a08363004c2fd89ca8027004c15f82351306264c36f89c9136e22fc47c89ad0d3626840d884bd0e46401c28a811b0f560c344e289bf049e17dc63c47ab897a304c2bf8629167e217442a8a5914da31f415d82bd07e20e4c69d424f897a26fc45f88f9138a39942e582a10ce2169442e885f10c206cc63e881517da32bc323862f1b0a0ccc1274723897a26fc45f88f9087618642048c79138a2c4c609857f14da2cfc42a8a5907e20aec15e8d3a8d3726844e48235130626dc25e91468c8f148482c460d8afa118615d8a588843123431685c2802708d44db89711ef639544d0898313262724609885716722ebc0098d591389004e4c189930662215c59c82c9016221544f5801308420674669442193d622fc47c84610841004e43086ff163a0a6400983810c5e08a439144619bc21b9a210c5ab04061d7c0f88cd2846b26dc36f84210622264c4e4892d117e23e423089bf00ea26b44d08971097a304c6de8c0710ae215405c8a890f3e128c11a82c3068635e452c8587071a1bb421f8840846b26844db84bd132601d460988571512128c1fd88610dfe217463e879f12e2301c05c8dbd135a37dc188892d117e23e411a8df9004610ec306838d0b0e0ac44e9460d867231e458942358e2e26b46fb8993136e24b445f88f90d42105c2fb861b026a0c9c141832b06fa08d411183c3078a066c14c829f02ea37c462844618b1218344b88363184a1a84351846100c6097c12b82548c1b0ab468e4421939224b447c84eb1bee26fc34f86a30bee0cbc1b1857912e22f8c3388a1510ae2ce421089a0894315e4388870d0eea1bac1f980fb0be618bc11644218a0612846d98420871b1bcc38687470dd60fcc2d1429583860e3414a82451d4242ea1c6c7110e1a1eac383900506a50a464a88965052225da0f3c78d042a0dec0f386dd0f7e369c37c8ef115aa406483a888d0d7239641c584bf02fa3a1a0f3c21503ce3c148b841e78a7e1e3410a837b15aa40644fb862b0d5a21ec43c887d18122b2c3cf8c7d071a22ec47a892912b626f44d589c322720a845f681e70cca1834307846709221f943f3871513fa13e408384e4871b3c441ed8aad123a26944dc88af1a7213dc34d86651ae213820f3c1e70c8e0e3459649f7842a40641bd878d15aa14fc5578acd1d9a255c4d388b3124223b44dc85290a4e182c556886d10de219c3f88c7d0ef62fb465786390e2a27643f28491080610f44fb8d52959b08541bd878d15aa18c454c8955071607a43578b6d10f619a47e74aaf842a0dec7da878d9d221e32556ca990c163b3434649f793ae12a404e8dcc8f1b0dec10a878d0b9e221444687bf20ea40647a78c39137a26ac4e18b051606069c43d488da0ea28dc28f8e231532269a442c36d0daa216e61284168f1b0bdc543421586ea2ef41968215007e2dcc196878d104f434c4e1478d865a0dd46c486d90f7e08541bd862b104e1e344b2888d12cd209e4ca885b132d1e36315866d0e021ab43578fdf02b20e6c1568851016e435c1a7834d097e147c3c688e11b0a17ec64a4485930e31944d34473962e3aca1bac32d06ea00fc5b9882716790dd610a832d86f60dd423985ad21160cb4080848512ae38948684485890a26144b1838b055a3fa478d899a88e7175444543758baa14dc4428375117203f42d282d505ee399c16d80a907f60dec3158059189600fc6af884708e642045d148b983a201f2366cf09223621b22e0c5c5035e16fa143c3251ce6059414385c0842b22e436689ab171a135c2ea9079042a209a45cc99f0baa22e44cb8d5513ee0dea515c38b155a3ef24fbc4dd130a17ec1c586af10f22b2c4ee8c4b145522e61bd84dd133e216c4ca46cd86f61b3429f851f09da22e46d78c2f21a2270a366c37b13ee13dc19684d703ba2e3436649f798960dec26e85d5136a25bc6aa82ad204e1abc43c8acb13ca3c6c57348b989ba312c446c96f10b717ec5a5448584060dec6dd86d5090a38d41568f1b208112166dd86d5090a) (ReplayFast.packedGroup 6 0xf3c4788671004e00ac42e8ae1041a083c147885f166221544f5815f11f223741e788f1005a23b401482f1182e0bbc46a88d106fa0e2c46c835701c212f420588e505ea036a070c1b311aa23641ab802700520b6c72780a901c223220afc3cf11e21d94466815f11ca19c401580270052217442a8ae113d62fd417788d906fa39220afc02d11da104c46e879911a2057c3b283cf11e212f42c888e90b9616fc0e8830d0b49164646e83cf11e212f43b288cd0f3223440af802b004e00a4337885710aa292c54489eb0366128c25282ed0b2202a415a88d505ce3f9447a47998f660f3c51688f08ecb00b42f088ec8c83174c32045e18ba61eea0afc8e1005a23b427584ed09ee239447a85310d9238e434f915d16a6401c007845b02be15c21e7c02d11da369c47087990daa236436388f90eca23941e7802d11da00a428f87c522e217823e2c7990d8e23e43b288e50a3e1b5446c802d11da00a478285e08f3300b44768799144623323ddc4130c811e6601688ed0f322364104c5cf1c4208223ccc3cf11d223d4305876511ca00ac01388e11fda33aa3b2c3cf11d203bc36986d9098e23e447a88d90c161e643b288cc8f3300b447680291bda325c46847658056009c0148bf5071640f43b243cf805a23b46d3802d11da17241e788f51116239447080290d8e1b5447c88d90f76147c2f0cb7911a10f3e4708d13005a23b42e487c511a20ab43d987930f322b2c59885e10cfa20bc46c86d906060f3a417c3df11b91f16689802d11da37a43dd8a4d11f11eee689802d11da0bdc46c802b00520e2c177879510f61db63c586ae8bc3344c01688ed0b9200ac01380290976131c267867b11ca23744648bd301c602dc0be88d1157e2362016c57f005a3bdc417879b0f6500b62f0802d16c2234477b882f119a17843cd876d0056009c01482ed041a0ad40d980591a222fd446c453386ae43b47288922831314cc0c4460197ea2b8452b402d805a17862f088f08b6b215c5658d0e805b00ac30088e9005a23e42da8a9916b223d441786d50f360d5446c45b591a200b447c860111d200ac54c863116b223d450586d501fa21f446c8c7111a900b630088e90aee00ac01686c701de238447a88e51e1221b460484dd0b69180630088cd0056009c01487bb11f21b3c46c8bf50eca28c44f58ced1ded1eee30088cd0056009c01687bb11ca1b6446c86310b7220bc3b68bf48f77238428f802b005a18c462246018c0212d44684601828623d430088f911ba238427b87bb06f223623ddc14311ea00a465246018bae2c9c464814311ea3a5436788e111ca236427884b511a22e5443687f11cee23722f0c02d14d50c162e584130b8a41742d242df856e43320fac3f30f8a18020c5ccc112d505964288966811b132460c408b8c7602641fb8fee80d325d44c0801d12ed019e4e183e9201101960408164808b142468f40438082005454d803a80830104492808d1202010c17d8305120a23f40228929122a022c48c86d316c1011604689010082249402182fb120a0ab418288fd008a24341a3818b0f721e245c98910808b0234480804115722492021c08d1202010455b892480830194033804300d2010402282df011a24042f081f500f91e2e313839685bf0b7c16846618c52212230fc07d0356168212ec6c904ba31e22f0c2df12420234522890086b317e442442df8ce2217463e8629199902461ac86a0811f1b241b2408d81222494338885d15c2023a045c08b011a244427684bf0f1502465738091107d062e1a3909281231da4047c06500ce010c0348041008a0244168808f011641ba048c091124a062c0d98a5c8123010c022806500ce01a402082df2106062c0d9808f0122370c3b4883f09ba17e433042df8316104c2e5820315e224946a885c5051215020c5c2df120a062c492861f0b96178230fc61f0bc301a40338065008a0104021908318de2d54591418b831624a416f890515ce20fc6548b23123a080c6d386c70429062e16f89050bc2062c48c808f01221374331883d1596343c48a418b8bc2062c486808f01221374331883f19522c8c48e85c9158d062e1a3818b21251786034806700ca011402085f70bc217242d042df85be249446082d905b60bdc197890d21261eec63e8ae691830b7c49280a9118223f448484bb16360bdc6434b1b95ce211437f883f0ed21cec047808b011a243406e900305ca083a484c2df124a2424573c4dd1999242646088fd0152022c046883f0e760392460c2df1e0a249216fc2df1252242404780910bf606c216fc8c1015224240218069008a019c0208065011e022c0468ae7210615e4337885d10be21845708b310dfe083c07288fd16360b5417a890d20060b7c4e94b1b865e0db4849890c95cf02a4045808d0ce6217c59880e511fa030456d8acd8b961682460c909159a24a476a82db121a0cbc4609092959b24245668672921319b40218069008a019c0208065011e022c5738b1b12522ca484185790ce2215c42e886115c21bfc107840b011e02343d182b505be24241e48e4f12192ca620585cb0a6f030429b821e9637244448a8b1789ee3212578c5cb0c3d2b9e573892905b60cbc1b6890d1636424a573c671159b215c56582db065e2b6230fc08f0122297433881b310ba168463e861e94bb19c452e8dc2955f)) (q (ReplayFast.packedGroup 6 0x57e02089fc82bb01043844135804e1b8a090c02700821eba08cc041004e190a079c02700822e42073c041141103860d982ca80bf0ad44bf405d9f1a2712026c9c5137e15dc026405580aa104c0158531124614ec6d1864b14fa07dc7a7866d08161efc02f867510ae2b2c34689bd056e2f7a02ac05d00aa104c01580e10b960e5c07382f319f1039e32585cb0b8a15042de85a508123d8c5cd80c31dd6432a070c05d00aa00ac336840b00fa066c776805f00c30db4365885a80bf0104013867510be2cc417088570f3e2b2c59a866d0f7e461c7a791530d1a26ac4ad89bd1e5e44b44a28bb700be06240e080210c0602d41c6405fa28e26f202ec4130c820154015866d0816104c03e867310ae21545448a7700ba172c0e885a50b8a0fec20481af1ec604840548255094e039c4d0405d805619b420580550ce6215453b8857159601f4209805d0dca06ac2e3862700be0184192832b1bf604d407940618cda08dc03080e080bb00ac336805500b903ce6b4812081cf25d451f88da81c315e41ff406985e629c2030ce5313a227844bb405f865e0db48c188b5230d0176090836d1daa015e6678ef880ab00ac336840b082613142f08ac1007e01f40638e4701a6372c0b4815d13c601742e3839703be06ac33a885d10aa31f453b89eb00aa15bc2b98141092e0da477c40558dae01541e7856d0836121c02b86ab05dd01760158bb480af0f3c7c886af15ba3e1a02ac569085610942e58b7e805701540159165005a14c43688ac11ce21af2016c055099a00ac8b280e1005a0cbc1b48357092e015c56083e1018e13ac22e8305079e19c462d8855130227ac4f740578826015a016c055005a00aa02bc52f14fa003c1e7851b11ed00b6209916505ea064c018815f00fa0b541b581cf022e1b9477f832b0b8e0edc3cc402b80aa0384018802d06ae00ac275815f0cda117a015c05501c20bd4016835700561b440c984cd0062017424b80570ada19c428d852f10ae21540078a77074233dc1f289ad139622b4128832880bb015407082f5005a0d5c01586d10326430c1e790190ce2215c42e8855159631f453b8cf71e16121c20d820d0d5e27fc58a8aad137100b602a80e1099a00c406a806106d20174338885513d6017c0af802b0da20f3c87b83d91a1a27ba015c0e10326133401882f5005a00aa02fc4cd0abe1594015405d80aa03840c98a3d00be0184018867100d2039c28d8f0b00ba3b92034c67110ae2b2c02f8c5b00d222b45c583e880c301540708193099a00c424b8a3d00be01842b6851b0ce221540738a7718b63e7c45640e790ae21543cf8a771f3e25744d68983138a22b427282b5062622a2030c05501c2064c24b8a3d00be19b4266803101aa13ac22e8c5b065e057c2ee90af07b1017e4c089c31716272a02ac03103fa0154197836906ae10ec030858908120c1401387bf0ce2316c42b89ab1176267c4da89811386062425e82b509661e8c59f805f0b06026c69d4061865e19c442b8acb00d20ad419787bf0ce2164442b405f8ce2215c42a8acb13d61a44176895b03d2270a02ac42300be07f401882f500fa0b5416b81d1035a0154030818701ce045c2068413065619c415480e9918a215a030c1ab035a018402f80f301d20ea406889f1023205b2074c4cd0cda05ac2ee867110ae2b2c7d480e902a60f8c1f240e9899a104484880e9111105ae20985c71ce212e2079c66d0db6096202ac07d035606b406a866d01e601540b581170656093a02ac7bf0cda14e412c805508bf411c79d40f38962133406a866d030e03cc08b88890656093c29c8923074e177402a8e1a849f14f47e6824e88470bd403e82d5039e3b920b5c16b10390f8e76186c4849f19c442a89eb14ee217450588571596383414688eb049d0f66338885710ba21545058a7713d6235c14682a992fa25ec429894a851b0104013877d056a278446d839513de29ec23b88591a51039e26684b901ce0b5a0fec42306da133401882f50cda2ddc16a80f301ce07f404284112122150462c847b090610942cd82a883fb108c17a8b7701ce0db416a8187031a00c42df84cd0a7a003c25c8417081a104c1ec83e303fa01f40e881ad1cf60a3433886271141108e21187ba876f02141db8fe0884700c417a85f70b7e0db43368b7705aa030412f8adb1dca3bfc22f845b0eca108c20987b2884706cc3368d3d084619c4206885710ba215459a8a0b14ee165446b8a3708351eee01885bf06da0bd433686a516ee0b54060851500c2116422e87650f761f144a989b121fe02223e2c1b306da00c417a866d0ce2217442a8c7d141629dc211840d00fa074446b841b1902083428f854700fd108e2668423117217723ddc36d00620bd418284131dfe1ece2e387999d8644241f24765899a02142088541084610940749091090622e4154c5c70bb900961b682a901b600922dfc36d05ea1b2c20b86a1031a036a13dc1e503de255a128c27b04a1164656587a30d2244b21f7c4470921038636b80e0879f26b44e589a1137e0c3627b8c4685e30c7c191811f100508361be86ab1b2e0f92070c36d00620bd40c980e0831313b47b8415f85ea22e416a40e18d42036e1f7825b055100b602e82a88057064c17a856f031231ac2978497001e0da48544027805a23b401385e1119900a62de85c4804f) (q (ReplayFast.packedGroup 6 0x36c098893a8c4718dc0fb4591844225442428e3b13490efe1bd83bf0b2203f402c83950a7e08844a88485134a20ac44289868b230dec1df8485044226944a8829102a6261c71a882a8a731b8c65741538cda1b540a943bf86f626ac29f87bf0442254445383bf130e1c544b2822103cd0efe1bd89ab090a269454c8209134d088651182210bb6222c4d38221111e0884858893b0e6e261c4d18995040612144d288a706f618c41df881b1046209453b8a9116622a9c638853900b203f44b243bf86f6268c4ca90b112761cdc4c38623090a269410188a70df618c425f84ff0a061644385887b077e057424685430d6242341c781ae8e6f088418085db0e6d088631187bf0b16188c3df8221134e23a477e896491d3261c31187bf01de0dec4d58995090a0d1c71a84dd1945088631187bf01de0dec4d58485044119ee38381ce8c47265431190b11275188e37d88a7016e188c25f89a30bb603bc2c5888b06f6261c20e89aa8c47176c31189ab0cf60c0439b467b930e188c4d585db090a269410188a71116107c4d1859102fa38d43dc881110f6156c64986ae8c4702dc25287f110da12145cc89a4890b12144c38ab91b1212144c386cf042912166c488e106f623a42428965189600fc2ea86c71a2619ec31183fb0b3d188e4538d8911c20dec36389ab01de268c2428965189624ec47489510f7e265425f84a3054205f43fb8a890dfe203c6b58e61048242f42ad834905dd167e878859f085a2e2431148e98df61216470837b1b121b1c15f88e9127626ac2678aed0772390424248e991c20dec07789a31b121b1c4d582ad07ae2652470c8e107721aa41ba48e191c226ac45390b111ca2594540841c91cb175c55d48e18d520ee420bc14306e9054e4d480fd21aa25941bd869d06fa0ab44d48b611b4e410209dc6cb0276368c5a98cfd20aa1b0209dc6cb0d461a844e0813b074a25fc02f81531366105c314857f135213ac2fb88b715b6046c3a48a9f106e1ff44738c0b01e608a411385210f5d194635084178766105a0a9c3a500be27040a983a9074e14d44618495081a194209dce390d9604ec4b686bf0d823a14491827f17e104ee4d986cb027613ac4ce89c10afe0ab4762873512b20bfc4a147658eca057246ec229044e1eba39ec3010e79236602787ca91af0a844b5890321b2314a46ac7d702b923466348f5a919b17e44c5446d82be05ac3e7820d081e032466a443d87ee11b463e86310cba10f481548ad86da3ada2a6c1af1c9513660ba856887df259473d89768007000c133c57f0c623fac356887b10f2302438b85b108da239a001c631115a153420d8003106a20dc38b8b1d10de20f4337868d0cba151c1f7400384ce2c540ac81ad0fbe07dc31888e7181630cc347868d025a08fc22084d902be000c21b454d90f621e443e8b1d15961c5c63e866f0d1a239c32e84410a9a1242456c2670c621f9459b857f0f9a06bc0ac80990116103a133c57f0c62099c43e8c811b1a09bc4568c5284cf18c463e8a0b0cbe099c47748c98c62217442a8c7d14ee363432f48c5837e0d34587436b825a0daa460c9c9137e371c4e246358c6a42da45ac05f14b11826304860702b922b67df883c91430744727485b82f605d4843815c90b308340e7425984b21d1a09aca010269214e1a2911c8f0f1e1c4cd40db8db20c0c0c9900b01b5110e3fe886d10f6139427088db088521462c581e6909f07f40ae482f835e057240ec9b9131625547f4896887cf05ac055820c85bf0a3c1ad83e6804f009c16f40418082298a405c04113b5092e020824a8f5701043d544a18082009c25042958082009c14a4803804e010480d447f804e010423f4599808216623ecc02700822d9a23ac027008211d2145c02700820a2a3e2c0270082289a3ddc02700823d623d9c041004e31423d7c041004e37c23ccc041004e43ea3b2c041004e45d238ec041004e43e2378c041004e1bc238cc02700823cfa38ac02700822cba388c02700821f62387c041109d1c360208f2a8e13010457f47058082009c64646f58082009c67d42cd8082009c16646f3804e01044f946ef804e4302376c02700823a0220ec02700821072221c041088500be0138041005d1bae0208f968dcf009c0208dc88dc7009c5d4464d80822e12321c02700823ad2320c0271a7516fe02089fa877f010401383be8b37010485d4591808242e22b4c027008233d22b2c0271dad157e0208027206d14f60208027205d14ee0208cb88a730104382452f80823fc2286c041004e202a258c041004e35ea23dc0270082351213ac041004e09d223cc0271d4111de01380411bdd117e01380411b410e6602080270731108e02080270e390426013804102110ffe0208d86862b010418a43e9804e010469843e5804e010423c4097804e025a04ac04101290f8e01380411c7d0f8601380410c990f660208e56879f01046ca43b7804e37321c6c027008236fa1b5c0410a190ca601380411a590c2601383088627009c0208dce85df009c6c242a9804e1bba005c0270015096601386ec84a3009c373424f8082009c6b3420d804e1baa0fec02713e907de013804113b1073e01380410e3106be02080270e2906b601380410de906ae01380410e1d01ce013804100e5061e02086f282db0104388404f8082013a0b5c0410e19) (ReplayFast.packedGroup 6 0x19fc1bd821520f2284420e83d1131119fe1df89670d6e23fc33f873d20f226245088b628cff0efc0b285fb0d6e0efc39b88ff077e259c35b8a1108da1a5c4c443bf8d6e312c36c803f108e1b6435b85d50da619fc4c484dd0bf60efa36cc8e50d6d1b4e35b868903ce2f941e886dc8d6f1b6435b85cf135e26c447f868920ea2bd436946d98d6e173c4d789b10aee176c4a9860b1e3a259a35bc9af0c161a2435b89b120ea23fc2bb86d30cfe1b3c4b38f1d15a6254a369c5770c1622ac4c4868d13ae249c436886f0802100c15b82b9004e32a46048c7d03fa1fa46538753092232bc333829f10c91ade4d788ff0c161a246d388870d9e1a344c484dd10de31f45f685e112a51a766c787d887a30f444db846d8d9e36221e8c6a906f208521d1c32f00d10e861578aa118e10c0e21a8431044e213a140c7ed0f0a358a059c0ef06f6069c3698e2d09a2445c34085d50bb60a040598303103a03bc1bd8101087a03bc1bd894d12aa255c1c582ad0aee18c455086ae8503069c06dc0ef06f60a0406d837d0d3a0e5402c40db9c5a134407791170baa176c140825309ba34f41bd83a1129224c41568a2109a2445c2ea85db12aa17e44a482ad112638b407786b709ba34f406d837b0a4e296440d87850a2e237c51781bd1faa180c200909d0f4611b441a88291b061224512863f0e210e8671684d1222e17542ed82530d6e0e8488188d0874338b426880ef222e17542ed86d30d02094c35b84dd06f623440f4892b14761a7428d83a107460f4424a800e8d6f26e44ab896b087b0ab4721428181de38b436984d10d02445c2ed85d506f614fc18380fd00b2399c26e82810a3610f435b89b91056255a35bce67087a399c638887b1f621e546048b5f081a20ac25c80c720e110f64c6894d056a2342140c6b710f621e443e8c090e2e0a04851898c850331f47d890dd1ece12242fc843c834f267c38a89bd0502272c36c89b5110e270c582888d104e036c3df887b03ce3e1465481a714bd221e1049142904f132c558896f055a0a0436c89b50e2a26f44e18b050aee2a8236cc4cb0db22ac44b7858b05021c544de89cb204e0ab44138f1b1385209e2bb8aa120b51b661408715137a256c0f3896f055a1b644e189ff0fd715dc55946d98502272c6d38f1b0db2409a3c6c78d03011f1631c81e5178d165e23c85968f1b06ac3a8473f8922013c3f547158502132c33e89910baa2a1c2c489cb1176267c10a820320f20bec813896f055a238439f84f909ea1c543da8785010e28a40b5875703921d8e0cd807c8e7f17545438281042a0bec4b7899f20f2251405b84cb0cfa1c543f687850952358451447159396409c53b905b0d5e35cc4e1467d93ee0852140c67d1b121b3c4c884cb01de0a040ee84b5128a3ffc38a42818cfa1cfc6258281104d1cfe33e8d890d9e26444ad82a10502270c0f4899f01de1efc3c68a87099626d44a28fff007e0c1c25f876300ee1034208873f0a3615544088c0918511cfe33e82810d0701f40e88f4b1f8e1b1233ec4cb0e7e25143c680ef0cfa1a0c36789911ffe1f1417d87158e2a25ba442c829107a2d746728ca704a23862428c5770f461d243a58e45105220f441b90390eee096e6728ca70672096a3e2c2810f1a19f436791188e7f1e3426b90b10cfa1a0c26e86cf05fa437a140c7c51e0a369c36790b10e6e1cfa0fdc28103f51f163c680ef0f8a21168b88a871bd2211a3e2cda70d9e03bc7ff8945132225bc26587151c811e362ea8f4f0b9e270c4de85db12b63d6c4148b35164625bc57a90a48ec7264402c8cbd06fe384239fc4dd21bd1cde5c684d71c811c5610180ef136a054c3df899f097e1fbc05b8e770a3a148439f87f700761bfc38190bd035d1bee3b881f68c6f42f417745918bf620d443690ce8abb02c405c884e8a6734f4493448585521d8a1dfc953218a3d92005c00b14650bde8be8b6e852f070c549425b8c52239c6058d250cbe1f14049425586fe25da110c9a3114e1a8c3508cc70bee097c12b8bed195e180c3168255092225dc3f3870d1b15081e2358e5e82a7081c4d58485134a08844a88153130e036c07789a309ba398c4b280fd00b217e4150865f108a1bfc41f8c091eb60dfc4d38ca11e0a24ea0a9c0db040e26ac36380ef090a054c197865082a712144d2822101b6081c4d5825b12ca25445918825154e054c443805884b703bc0304207890a269430580db01de268c110895109ba081c4c38bed107a2b2c327420784b6259426e8485134a182c06d80ef0d12268c1108951114e418425d89950f7e193c211886d10de21c4654873b18fa205426b8d2b18a624ec103817285230bdc367853284b712144d2860b01b603bc4d1822112a22c8c501886f0c9d036e06d837b04420a4406d837b0442254424289a50f1a261c746882a81b7036c1df89a304b6259414b8851130d0a5e24289a50af2036c72e89ab06220dec1108951114e1374150855d17da30ec41f883d06920d2c6548acb0e2e34ac34681b7089e0084250425b890a269406d89ab06220dec1108951114e18ac59189d51036280c59a883110de20f45128489185a2b646298add08820d3c14b846502ba1dbc3eb822d001210da06dc3bf13460dec1108951090a269436980fd06ca25944ca81c3164620945538591130e44141ae8cc704b6)))) (q (q (ReplayFast.packedGroup 6 0x3bd20eec01b002e12a20ddc5010d2221cc37f886f18fa15242a381631a720f2a0b1c60b195e06ea0b0c13700ce146c1df83d102a6148428e84d7066e0d2c1a4805902c60584784860b10da21bc4398ca90fe231f437f8a1903ba151c26e8adc83bb182c022815d0ad206bc333865f0a9609dc1e4416187a2135c09b80670a360cdc02c832f02c60efc0ee88af02c1077628d84cb02c626e4558895503d2418469c84bf0a8e24fc26e82fd05aa19940d9907e82c7132c5588c4b0baa00fc03b84110d05058609b84cb065e0efc280868902c2058c25284a301520fec16b82fd1bd224fc2ea859e82c705841a4834b026e132c55883bf02a6019c290851d09ae1fb43f987f70fe228c44f58ae10dfe21b41ed815d035e42f41de8163189624c413d87aa82c726e426e827112a905861a4834b00ce0efc0a985210a0205f40b087f71512058a0b0c3bf02fa0d241a5833702a6019c290851d0a02129425180ad02c220043cf81638dfe203c31b855a82c3140476f886f10e220dc40a855b091e061c112884080cf0efc0a9850102c212fc0338bf302fa20444078c2b0fe22b2c3cf834b069229242518f090e01019e0b080d5099604dc558803f077e0f44033829109ae054c280898d113e04e44c585d51a2601dc20890b302c60d7c16784090b49058e193810509ca1ff460490a282c3058426b8137077e0f440a98941096a24c40338291126e17ec0f482a10a02193c47d886d10de21cc19f876918fa1bfc1078635177e19ec01c4161826e0efc26b8153099e2aac0b081631e12182c436886f195231f457b81dd09ba2fb40ddc13912ad058e0dd813705fa1be4267806707a20a4426b81dd04d60cbc45282d50dca0c9419586bb216a058c848426b8d123eda0ddcc4b026d058609b806707a20a4426b8153077e263444f81391896262a09cc5770e29019e1df8137057e135c1e881530a02016403384bb097e41840b0860b0c2618440dd8aab0272312c7b9413990da219c65487f10ef62bdc27084e51c02043c0c3816b0e5a1f1c05d8139095106ee25d8941126e2ac419b8d3f1261058609b83d100ce12ec83083bf097e016428081bb126e2ac40b089308377054c02c83bf0a02193c433877b09ca04340878e0110e220544378c7d10da1fc465488fb00ce12fc25d8137057e2aac57b833f078e0a4c0dd8add0aae199c2b4826b06110f1e280833f087e123c2548c950cce02ec135872b039d0cfe232847119290a4e09b82fd07a20efc327886f106e21b43f89061057e135c2808225095202ec393872d035e061c14983d68377019c1df855107a2054c47d8465091e0164280864f10ce1dec272810d021e38044368ca9026e12ec8308d6d0376057417784790c5e0fa20ddc153077e193c4368ca91ada162443986ff09ae0cfc0dd86cd145e15a47d583c68377090c26e8cd680cf01641df8137057e054c280806701aa1bdc2a984af091e0f7432788fb10da21bc4338ca90fe220dc3bd8a49094a128c2728e0107e6043c08680bb044a1c9c396847903fa061c0dd859487bb0efc2808553026e0bf41e88e4d099e135c305865b07af38c40ee898b137221dc4aa4067826e0f4457a8059077e054c28086f70aa612bc247806710da21bc43387f1106e1dec52484a309c21394700810f021a089430584dd0a02219c3bd84e5021e21b43f884a31c0229241eb86ed0afa0fa21ebc50110ce1dec43687f114920cfc0798a1e844b0fcc20386410f861f2c0d7804f0c5e089430990ee80cf0efc247848700b204dc26b81530a021a2462e80670d1a141c7b98d9d113e19540af84b5056a132c2ea84b1007e2534215840d14810b064988ac9129904de26b813705820f441eb84cf1c9a2bb4369896087af0efc09b84d712d6225c160858902a6140449984bf185a15fc89a8cab10ce29642188435056e0ae4320413785820f4423683d70582054c1df85011a2614cc1838203055a0f744368b9515fa1a3444f89370e6a04dc308824a87bb0ab41ee4533a0f20ab483d8bc487af0b0426b83bf0a0222cc29982ad131a2e541a38b6307ae21bc4398ae90172250463e86ff0366133c57689571dea159c15081bf02ea0e1c17785d50b4213745864533858211b41e842c1877e0f440a984d70e6e14cc36786b70a021cf4459898d055a3c2430582c1119e2d8c1eb881d10da21c45748957015202e405889410afa15ec6548795102a07145e587990aba05bc3ec8db08e7b0efc1e8815309ae1cdc29986cf0e7a1ada40ec3bf0a02182c49346b78a0226e4457910313161adc5b183d710da219c43980b10f2a2a7c3bd86ff0b02160c128820d0e621d143ec84e5103a05241c48e8e903b033c37e86968fb31cc428e852103ee033c6f1453396c214cc39b873d22063b144aa473d877e14042bb860b215514ce39b84d7077e14044dc82ad0c1614ca39bc4d702a60efc4b58897209a25a438ac5011e12182c565892713ae0ae4200862911091c061ed84e107e61b6646c84068da7235c4a444d79446135c343c03f0b9e132c209807689af0f4478284d70d0e178472046878d9e1a1a160c3471ea62634366860b0aee0b0449346cd93161b344c646b799d61a443058f528d2f027408e81108cff10d401343d1877e140438083bf06f6322c0a9436994e231d42048368877f22ac35b83bf12ce) (q (ReplayFast.packedGroup 6 0x3f94338885710ba21545658c7d14ee1ea4347834f0bad18de241800e8b1b27bc3c780c901cd11be1568eac87e7054c4d483bb12ca11bc4d586d707e60c44431858d134a26b431ac5790bf218963158be3142a19c459b81bd038a215c42a871710ea03ec512826f0e210fce23789ab07e6189471c89ac8c4b25dc1ca85328baf054c4d488a70d5a1abc2eb815f0c4a1f9c0388d8d1c65175e223865c88df054c4d483bb12ca229c2fd85d708f218ac42b885515961c5c53b87a915b230b4640841b069e11bc13786250a122652312c15f012e2122237c5ef0be21614220846f11aa10da2ebc3f3135a1b4435f43f382a626a41f989ad06fa323a299c153191e26a224bc49715290fce3688b4c87770fcc15f83b90a6626b42e1815313520fcc29989ad0ce221544f58a7710ae2b2c4538395056a2bec53d83bb1329170e0a989a90ce2217463e88571596229c31585fb15b230b46298849025a0914223853a8b3f3bcc286453388ca14cc2bf859e8b431b4440b8dcb0b1a1924007453382a626a41f988a7077214cc2cfc59f134d0da617983688b3f054c02a89a88a6717ec33886610c52215c42e8fe515ca2b2c63e8a0b088e1a3c6ce865f0c7e04b42df43f393560db436b83f3135a3bac51c8cc7132a14cc0a989a90ac60bcc33a895110ba282c7ad8055134d0fce4d58863134a17e42bc8153135218ac2cf86770b86215c42a8b350e2e29dc5e184890bde320420d8ac3088a0fcc21b826f0f82025a2cfc5331329162e36b8a39115a097c312444f892e31aa225c5bf0cbd0eee6c781af0c990c2e1c481f68433054c4d4860b0ce2217463e830b0cbe0eec56e8c47088e08621ddc153135219c442a89eb10ae2b2c59a855107762f42185c62d089508664538153135219c442b8acb0c1627743478349188e04b442e8c7d10aa27ac2278ebb166a057c3af8219145e162c0f882e907760e2432f830b0ccd162e0a989a90ce2217463e860b17da32bc235844a889f054c4d4867110ae2b2c59a860b0cd2311c3478595025a193c227444b82a626a433888570e2e2b2c59a88a7160e2e041a58349089515465a082b705d1112e3058c2d1a56237c2bc862f089605743b787d702b617cc0cf822c84330864375444f82a626a43388857166a092430588a70cd2068415c8c470b261bb4227836a891704a429d412382a626a425e899482270dfc1988153135211e443086ff078a0abc42b8b390592048c6db83c3010e2ebc3be88a7063e2ffc0cf8147013a099408987450e8e1d5c0c381ab0392122c31683588a9f160c106453382a626a4260802b1275144e200858f004e296226bc2191859124e05684a688f3054c33889a888e30cdc0a989a90432316a232c97708af0e94724443f894e3d4405d428192e2251c4d685cb13420dec4e484c1055a02dc1408397082617140ef828905da031c5cb84ed136e2fe4560428193d60a02167cfe70a26019c546892b1f360b3c7a2867310ae2b2c496801d12c90f7603381a687af386c29a43d186660bbc2ad43c78ce6271a127ca9f049d0b760eb8adb001a0b72000c00700021b621dfc1ef070e0ba21afc8610dfe21544f5838902920f1219fc6570516052e1e1814b07950c96507816a8433086433882a110ba218463e8ae10dfe005419f835f064a0f0c60d868b02be2fb465787e711310c96150867110c21bfc42e8c7d06be0c94629435f86963e92192c67110ba31f419f82a115c2005443086ff10ae2b2c10c832500de052c1e5868b22c10cfe308884c802b005400c8210864b09dc3388857159618b40d7815d06922b62185c65508d61a3c0d7834902b90b660c083ca859f250c4bf899d13520c2c4b64293855a215c59c82c910c21bfc42a89eb010e2f04421816b0136382a0b0c161016509ee2a783cb025a1bba138c99b00ce270c363826b13721be467f895709ba2634731896a84d7266c03389c3044b1b1c6c4420f855a378a0f3c0730f0506ee21884f509c103fe68d805b01fd058e5058c0910fa164420d416181de0dec3158a2a81e3019c4cd80f100ce26140b08067130a019c7bf894e82c303bc1bd85d70c62019c15f868907161abc593845681e3019c34480ef203101de10687da80cf054c27b8c2d00ce03bc1bd868901e2175426882150cfa01dc27b90b102c221b43f8878902c60ab41c58937209e02dc821416390ce29dc43687890d5e18c42f0898d12820d1c7fc41619e2a30b44338a770d5e17846ef40f18d12019c09b815309ee03bc1bd80f10b16288c8738ad5172a0d1c436878921623fe435c40f18d12019c09b815309ee03bc2fd80f1168e439a078c4d101de173c2099111150e4404183888901e2124a09bc4d101de01de55881e680cf019c1df813709ae0f440a984cb156241840b0898d113e253409c81e91316312c2ea803f00ee103426e85b9181216420b0c13707a2132c830806715620efc0a985210a3a135c28081610d2221b443987f118121bfc0ee81631896175401f8077081a13740dd894102fa3bd20ddc5fb0a0244d421a857f124e16ec15c80e682c70efc28083d102a60584348886d0fe2077443986ff0ed204dc265906100ce2ac426b81bb094a02a40b1913b137234e44aa82fd03d2452416c41638a021a4443687f103ba21bc63e81630a961404348886d0fe2077443986ff0272) (ReplayFast.packedGroup 6 0x2fb46578d570796052c13b837d02f60fbc177822303821c8203fc153135203a44d18589132a12f416a81b300fd076e03d899502a626a407489a300aa261c25e866f10c21bfc42a89eb10ae1df459a88a7056a0dfc5ed83c507860c8418f80a10476180c42d40bb8af2054c4d480e9134601544c38995097a19bc43086ff10be205442b8a8900f6035400288a71a421e8c01082b703b60e1c30780bb02f634542818f510ab61004128809683b712f469083c51a3605ec05dc16b0dda1cac21f407b80f6054c4d480e91346265425e85890176076c124807e83b7054c4d489ab000a0cbc27586a50bee265407489a309fe140c6098855114e0c540ae860d01d2268c0a989a91826215442b8b35114e15e42c984010ac902ee07489a3132a054c4d48c1310ae2a2425e81db1a4202ea0edc8571512054c4d480e913462654091c4bd0252129205dc055130e03a44d1899502a626a4609885513d6001403d80d5114e048c18a816b0e56076c05d809b17b5076e07489a3132a054c7b889a8824701544c380e9134626540a989a91826215c5448b35000a01ec4d5832f097a26b4199824d024602a4252412392ca25dc11c858905ce3d743728eff12a2076c1f788691e96348c4d3407b81d2265447f8153135203a480e89a2800b054c4d482ad1a3a0bc44d38055130e269423c885d18fa001403e8eed072e25443138bec800b01544c382f1134e26944d68123135611e442b8b39055a229c00285ff0bfa01ec0cd87a3132a1614665884e80f70e5c324864b00f6003a002c5f7055a01544c38153135203a44d188a70bfe17f423c8857167226540038005097a332c6de8be70c8510de609899480ef01dc21b42f1855a054c76489a882471a240a989a901d2268c02a8987132a1efc25b405581d2268c0a989a900aa26ac091867310ae2b2c2fd864e80ab11944d382f100aa11c66d1892285e311944d3846700ab26b4091805502a6307c4d441a5834a0bc202ac465134e146c23389ad132a054c4d4805512ca048c339885513d629dc42b8b39151203a44d185230a4a229c1568ead03ee11c42c385851a020e3412880b122260924164447180aa350c4b244678d96368c5a88dfc824703a409189a288cb054c4d480e91346265425e805512ca15fc1b7c2ad13a509fe2d985b90b02103a134c1ab100d08ce25e89d284431b2c529421981ce305a0c8c34d0c26317a089c48f1bb503fe28286071fc9015607489a3057e03fc1b6812300aa18ac1b7885710aa1c5c53b8c811b320df44bb83ef15de088c51289a500fa1054450907280ab03a44d1805501fe0db40918153135226b449186cb0d820ea4337800f10ba2d4450589a71eb62544034806081ff03a40a989a9135617ec3df8fe480ab015407489a3057e048c07f836f10aa29dc6408d9906fa25dc1f7823300f903fe04080e9135a0e9c089405581d2268c0a989a9057e0ee44d585fb08f23f9442b885d0a022cd4565871714162b641978191135a01544d386611eb630a4473846712a228741798a7101fd064623c885514ee36642e141138d96044c13f86be82270db477586cb17e103fe47189a481d306444c380e912ca044c4bb80ff04d2088403e821913561b2471c8b511e9508860a989a90322261c074896501fe19c442a89eb10ae2b2c1348221127613242328fbd1355119671c8ebf1d0a0df42408ffd178108860748965055a054c4d48191130e044c4bb80ff132a035457c89ab0d921314668421982a626a40c8898701d225940e9c6712136215a07fc219135903a60e98153135226540c8898701d2254433888610dfe217463e8857166a14fc4bb80ff08e2362c4d5832f0441074e0a989a90322261c07489510ce2215c5658219135a074c0a989a9132a06444c380e912a219c443086ff10ba31f442b8b350a7e0d8c110c6c91a0e08844d2421982a626a40c88c91130d074e26b89aa81ff25dc0a989a90322261c33888610dfe215453b82a10a7e26b4746869d0bc60f22074c5e1134e08640748d07135a18c40a989a903223bbc4c340e9934a03fc4bb85e102a626a4074867081ff17844d385770432080c15f8153135206444c3899506c611e442b885d10aa217c4308b3518fa282c4f58b310dfe074c17382d501520be48a7893b20e613041f98aef06fa03fc2fc8a2f194e154489f81f683a706cc0e98595198e2f5a10cc191130e26ac10c8153135206444c38995135619c442b8acb03ae17642fd8efb12ee273489183fb081224ec7b684c101522a921f9c1710196037a10cc21913490eee80f8aa486df054c33989a884d3146c29889ad183a11e210bc3470e320ab43ae419182a626a410b89ad0322146c69983f2842f14c40c8c1531352085c4d383f30c4e0eec4b283b9032226942bc867110ae2cd4385885d141631f438b8b230bf228542f6865f194e40e4818815a8323054c4d483bb12ca19c442b8191135a218c4d5892d08c9085e0c885a1135906460c889ab0bf6175a0c8c1910dae1a7c36b8191198e0dbc350419188f217dc2eb89ab07e6189c1dd89650772215c42e8855042e2cd463e8a7703222b6c4d28b230836320428b865f1de6056413481e783ce2aba10bc5f70bae26ac36b83f30c4e217442a8c7d14ee193410b85708c9b1b5c66387c922dd175e1f986270776259429f81531352))) (q (ReplayFast.packedGroup 6 0x3e3c3c2898912ce1c4c1bd41438166015402c82fb12ce24b43db8793028626bc0b289890c162ee410988c6828702cc0a18161034d084e06b86fc82cb02cc49e90b1016624f411c84cf0426059213bc7b910f604941e48afb09b61e3211cc0b3127a08e413b80b300aa016411c8953127a262437c89af0d8e0dec1c2882a842702cc4a9823900aa016410989af0b92281c0354213816626244b38055042508e60d380b302c3019c4cb41378166015466240b38166019c09b816112c63bf426880b300ce1a240778a7f20310586059806702c2261209bc0b300ce015402c8985129e04dc4b180ef06f624b43db8e12826f02cc34481368203450446840fd86022a3a078c6fb04590156148823901e2015407e80ef01660dec7a380671f7103f614884dd047203c402a82f1065a019c0d380fd060e05945ec86c702010cb64cd894f13322614008900e85e3001411c805507de0a4426e823901e203f47ed823900aa03f40b280f10522137469e81010d8e09c43288bc5065e37e421d82f1129241b4807896885e30ab455987490cd6224c4aa8a03141620dc55388c30bf21c2c1648ce511ce0fdc2ae4101800a015411c80f101fa0a4469e837b1e8e040428f8c5718210a4607882910d120d7436a80b30ca10a4611c80f100aa0c440d380672032266c4a7899905220f844b1416382c62ec211cc0f100aa08e417880ef01661a2480c42f1847203b44c280f1133201544cd88a3000a265c26e801109962ac44b182ad10a108e603381a701660ed488284dd01fa0014078805505e226c44c6896b0472147c20f42f180ce069c078888f00ce069c05983b5220a001402a8d3d06f6176c17882ad10961e8c28f8879175a2622178c067034e02cc1da910501fa259c178896081e303c419680ed02860f72196c0f1065a019c21b432d865a03c400280551336253c7ad882915960fe421bc5ad034d0fe66878996865b001402a80ef01660dec033899b129e058c64c40f180aa0cb40a184b5034e019c79e8963130a03c415683470f7e17ec5be432d9a260cb40028055060e03f409b83ef834e019c4cd894f132e0f2e6878c431eb50cb65c684cf15da01546258277034e019c4cd894f12c63dfc4c24277a1320cb202ac27700ce069c774827700ce069c05983cb00aa1b541ae832d0ca101561e5827700ce069c07e805512c225341568e43065a262a02ac27700ce069c1e5837b09ba03f400283110cda0e2c357887b07de13b428f805512920dd445e43ef84ee019c0d380fd016632a41e5832d22790f2e1bd827700ce069c0a1827700ce069c56b80fd016600141e58961131204444c582ad216215e439a89368797174413b8067034e137407e80b307161abc43d879505e2367c88642f180ce069c07e84dd07161abc43f8815000a0c4433684ed0a3e2fcc02a8b27126509de104898504ee069c05980fd12c60bc41bd8a3f0796050c74e89988797137410a8fda85e309dc77481a684ef08244c2800504ee03bc4cb84dd0bf6343c4378c7d17da288c4a742778d120dec13b87bf147e30ba13bc37b098e08244c2838b09ba1abc2fd8a2b10fa258c63e8ded17da253a05ec98512c64384429807b108602f439480ce84ab05241c489ce82232614276898880ab0ab45958b7918ae303c43d88790fea06a43c4879f09ca1384050814f07f208343a2869700aa044211dc48308fa15b211cc067016626c427687ef128226e473190b112ad076e157810d153e415a0a9c569079642f41a1882e824701644bf40e9886a10c442740a3856a313203fc62f216d01561a282c8800b001402a8e350a66001203dc09f1ba9001603f89ab02a626a4002896500f6269407489a3132a1efc609885715961a4419780a301521052051c153135203a47b889a280ff00144b2807b134a01fc4bb80a3001a10ec1978153135203a44d18055130e229c4ca8c13056a0dfc42b885510c21df44f586ff17b60c7c19083c5078608ec050885a8147054c4d480e9134610dc42a89eb014624ec8a8895100aa261c0728fa7134d03962e585370829028e0a989a901d2268c02a8987098605f4051895103ae0b6c054837f08f2215442f886113d62cc437f8cbf01ca0f240ef8037051e176410d40a380aa261c07489a302a626a41bf8dfe80ff00144b2807b134a03a403f893b11720d8c16d80c115b634142d3407f82a626a4074805500f62694002896506c626544c389a31826218437f83110d12229c06a817d014601fc12283c906fa0c9c83982e718c20b5a051c055130e03a44d1817d01aa054c4d489951826218437f83c51ad60df44a8832703ae43aa03fc07f0a0613fc18a407f982605f442f881510ae2a2425e855b091e048c18a407b80fe26540a989a901d201ec49d8c0310ae2b2c4d587bf185901fe4ca8153135203a44d18055130e01ec49d8c0310c21bfc0be800512ca01fc197836304aa0f1203fc5f9132a054c4d480e9134601544c3807b1276300c43086ff10be2cc442b8b3502fa12f40028965114e01fc0d986e905b602a406f80bb0b26100c20084bd0f46301c0d080a30a060f9437540bb8b1e2a9203fc99502a626a407489a3097a2a1203dc153135203a44d18995097a00144b2807b017619bc62f885710ba21844d58c7d0dfe076c4bb836300fe0be44a880e9134601544c388a70542) (q (ReplayFast.packedGroup 6 0x1443fe828516d50ea6002838389da258a028c0050a3a014214cc58920d9059e1508299053e259c0b0867110be205442b8b3517c6164c0d081c70ea606bc0ba852102ce44bc2aa84f3086d00de01b80ef12c200140b0896b12d2413444b890320da19c46e38be310ae217442a819d166a1c5c63e903913d6011c07d8a250c7a2fb40e384350ea61dbc0d781fd045a04341c182b900f60334053437381d213a20a2cc3317a100de4b580ef12c2058444b8903006e25bc1b985fb0afe051433886611fca0d2c1a4885710ba111c38b8c7d141605b42f7807f19ca45a21b9c03712de03bc7ba814592de38ac0b04037806e25ac4b386c90cf20dcc0b0407989e615a201bc07902c203bc4b08145129200dc4b581e90c01051600283a9191201f203cc00502c203bc4b083a912d601e425d867710ba217c5058815028a1764266893312c605f4276855b090e308c213414581de13340a24079800a05841d480790ce225ac42e8c7d1416133c2438c48899f25240778961120639a21d4c16107f6258c25e889c80f3176429f8079085a3fdc2d481cd839a01f2077c16101de19c2142c96702c2059e25e896281df215c5658285000a059c077428582c20a142678670850b14c41d48bd51ef2125404680d281df25bc0778c2c82cf135c26886cb09b224ac76c835d064e1afc360828502ce18da26bc4d90d96088426b809192560d7404844d789ae215a26cc857074a24ac26bc9e500aa25aa268c8571cf21e8a267ce3910ae2b2c002896f185a13dc4b144cb96f60072234c2af21111126234904b0a19012632f84490cc9011e0248046800717ec001427d8d9609f2023c0470e1d005600a859a817b02f410444c787361f1209ac66902690b3600d82cc896f2e9c0c544b5942a0952241c2610ac51206338818a88f3428409144719e5e0822236c0170ab907d622681f480cb27c4032446780361c12232c0190de910fe00d86ec886f0064375441f8036190220bcf550411092e00c824a84fb0db413e428985123b420eac5d903a91036810820888172a7412943f9a28a048a1f7d02502c10f9e4698100878f29a4129403f807e0f1a1f0c03f118104ee01f813a87bb00fc45a4013807e004a1e5c03f1225017e01f805e876b00fc405404d807e01321bdc03f1c110de601f881e86eb00fc205432d807e2a32187c03f1af90c1e01f9054860300fc7e942fd807e3f8a17dc03f1ed50bc601f89ec859f00fc7a242c1807e3d0a148c03f1e7509c601f830e84d700fc4ac4255807e26ca129c03f116d08e601f898e844b00fc36f4215807e1b6a104c03f138d069e01f86e0831700fc4ce4161807e25b20a1c03f128504de01f89c0820300fc4dd40fd807e1772077c96f09e2259a06dc17d1f4502f64e189bd0aee2f3a05ac03f18122c743388d7c8167130425184a5016a1bb2033c03f116e25fc087810b01d10166338869a80ab11c4233403f817a036c07e85db007e1b3c2658b3b00aa3dbc0334055817a036c07e803f09ba173c69e86cf09962cec2ed805500b20ad407780050166019c328832f0202062c4798300820326644a78e4312c5019e02a8067034d03f601f86cf1579019e03388ca81b700fc23680bd817a08541bc803e817b00fc10484cb00aa016405e8f6f01fa094c06d806a817b069c03390188167137402a8059116626e44a0896b12ae070c591881b104a20c455380fb144a35bc1658b45086a10c411583e6807f02f4059803f020225844c2894d00ce069c3638da71b1204dc4c6898b0bee1b0a080c0bd01660014265803f0202069c3638da71b121a0418380050202069c01f86c7026e17dc02a8059125609c40a18949209a39d20a1c3311a7e224c4a789550aee391414887a31d5e10043d0883f0f2620a4653852e8203015402c837f007e040403384f112c6159c4a740bd80aa016405980050d5200fc4958101083e069c0338f9b09e2298443688730f121e5437f8f9512c626141648255017902ce02a8e67016600fc02c806b216205840a182cf082e38520b0c03f00aa0dec733892b1e35050e02a80b3007e0dec733892b0202001428f86b511021bfc70386310aee288201fc03f02860bf471886f91a7a040402a8059000a058403381a70d8e3a7c1bd41618286001401f82fd216238c437c84dd0202015402c89851d0600444a786c706f6147c5c7403f82c200fc2ea82fb1e4a29c40eb8cf3047105860b0803f04d608941ba426b8202015402c81a7000a0f2c1604161807e17540a1826b082e058201fc1430202015402c803f131a26e44a08fab096a255c26e8a4721b500fe00282f100ce069c26e81431a7a015402c82b5153e21ec01f8f250d8e27841bd403f828634f402a8059056a19ac3cd8a5910362a7c41f84dd007e40fc46185f90cba164c20684cb19c10bc625a805500b20ad408082f1129a224c4aa84dd0bf22142178c05500b20ad4196837f09ba0bc2196c05500b20ad40a18a010f2e282c69e84dd17610c0649f87eb12610bc64c587eb12990a463ca8a9f0aee40fa11cc0b300aa01640d387bf00ce261419b8ae310e61bfc55b8f9c842705ec26c41658bde23742f6416181661b7455e414381663c142e788448203015402c82b50166050c4a98161020226c20b0c0b302ca03543438143956e050c0d3888f02ca035417d80550166) (ReplayFast.packedGroup 6 0x572055c0ab0192037a268c253000e18a40b24467821a37aa1c0c381170511462f0826a8607048c085810f021a1c5c129800700ce08a418182ef0c5a07dc233815f09de1142149cd3d1d8d026e198867310ae215442f835f05262ce43be84531af227ac40a820105922f0404d87ba892f453c50683be892b09a41c48157178109a6134852c84bb15542a984af091e0972230cd7903f9116e4b4906d11bd11560788a24889f26bc8a3897882ef0f0c1e2817102ed08c628f8c3080cb08c48858065022d05de0bb85688873147c59b442b8a4207da185c38706150a4e43086ff10a60a4a181c00704a617b418185ee850b0a14091441188221b5c287844e882309541898255026e18ac0c5800704a61ab443c879f0e2e302c111800509da03cc2728123020a0d74195437184aa2bcc34d435588aa10e219dc123000e17bc11485ed04a605942198067066a353c1da431d8b961c8a189c51f00090b36104818913690a9e27b892680a704fc13640338066014a151c7f1153e4124254428f896643d2136c4cd007a3c32097c435000e17bc3f68253024608ac11380f300ce11b429084a502ca152419d812e843f1b5c0a88d41092e31aa102c4ff072612aa0f3cf030d5a025c35741e18efe2014151806d00e214aa0dec6390c45059e7818a430c461ab20a8c6d720161a9c1538cc6827b0544029410387360e74194409d8326027430e40c5855a1e8c52c87491c8a20f443c881b106e197c20d89e10b2a145c2f784891b1a06f4388409d8dae059c310845b0139014e266803d03c2040c00780c5027a014a0f0c0d10ff5076601e85d91741059e15382612015021656d8371027500ce01e80850bc210442668137006610ac14784870cc6279441e4151807a176424a84d310663164416411d8a4a148c3558665048e36340f340a5831a07542ec821e813b1b5c6638574811f094c3cf815109ca048c082832a803f11842b240098b0a007a003c0090316001c29f82530bee17ec104809d04720294047869b0602320443d87f1023a058453284eb198e143c0ec8f6d015212a41fd85a6823b320444086ff10f2114c43d87950f1217f42ff82ad06aa2f043d18d79199611b41c1815f059607f43a7824b040a0334064915e81c30e6c0d740098012027600380a50bf6218c104401f8b0e11b2004c05f0246062c00382530bee08e41bf800902c20cc405285fb041217fc2fe809d0d3618ac6408bc710f61e246d48d83003e190a04ec58902460584198837f0316094c0b381370afe39d480b8469179a1e1405c81ed064a3082004c0a5024608e41bf805f000e14fc2fb85fb041217fc2fe8d070d36320443d887911021e546d486ff001239ac4f281368013048c11c837f00be094c13582a103c2438c441812507921c340ae874f03fa032481a4007859a0c7400284d1026e15fc2ff85fd04aa062c27685fb0412040412985f713ca29643a58a9f10521fb43bb8835000e12a405480090a42147403e809d070602e40b090291b263a2a04ec6290afe1d043e681af013a139c21a8502813b137c6ee869680130014276825309c2139404e811d0ec603a2003c137000e15fc52c878502020fec24f807d2052169c0708160800f15fc54f88350e961ddc52c87ed09da18a41299069094a13a4290851d0a5e001c004843507e2139c2fa85bb023a09b4189452f880e1f0c3e68503881e30a2274c4e109ca10d4203811d11b11376276873489b30b5c16d81d704e1135e00284ed0a36248c27284e11c02098c08687ae89a30b3408084cf8bee00a21d4c92d17550d861118ece81e309bc078431d87520b3408085f700be0ab40b0831d03ae17ec1048a6505ce0504061431d855a058402f831d075209c41b0842786c60f5e16b82d520e60af21d4c2cd020217dc02f82ad02c20ea41b040298b960e5c2098028875329941d480c100fa145422e902887530d8c20a43838bfe17f40ae431d80be0c741668101055a0584450807c863b0ab40b0805f0bee0c7453283618bf6082218ec2cd0202017c156816106ae301420a42cd8b12029215ec36106550206040831b00c90aee28180b9059a12a214cc50320190a1602f8aea84bb05ec0ba882e82a31e7c0a8843509c105463cf87a309ca0aec23d40a58bf2040204fc6c90149002e04f800a814b0f5c360400b82a217dc05289690016259c01b81670bf625ba0b3c5cb04b90546052896902c22524077803712c219c442e8c7d0f162fb2052c16101de25840058967053219c442b885d159631f444b8531013e25248358caf0c4e11ac75f916112dd027e2f08036812701f488a892280a3031c06882ed1ce23c7a005c093001639e462680508127001401b896309da14fc14281611826215c544809280f313bc03c400b80a2002c42b40518ce20582005c05101de25840028a890016058401b83a912c612f4049c4a307f60c12005c96920da0e0c0b0867110ba31f403f88610dfe217c40a8b350cd216540d08a150e2e1e7c44b800b02a2073c0fb87c70ee2027c213809309c217cc84a822c813f1e7c54480a5013e327404984e682a3058433888610dfe217c40a86690a7e225c0ba85210dd2155c272816702a21b8a005c67110be205450a82bd084e0c7421a843100150c7638b879f0cd217cc18e84e6884f12f4200864710b101460b0853f0752))))) (q (q (q (ReplayFast.packedGroup 6 0x21846038a890efa1e7c38b845313d6205437f84a30c8e12bc07c8f8312f605ec65d807b056a27946bc825704a207f419981f7070603a431782290be103e600284ed180e02a41b182e7057a041427384e5086210d428d8c7b063639ec1be807b083d028e8a3800501ea19bc42b8a8901462b1442f881510ba31f459a8855150a17e45e180f9089e1084289897300fe191c0e740f981ea0014051866f10ae2cd45e18401150a06cc2bc8a890a660b9c0548189094a13ac27c80211ad20f942a98952814719bc42e8a0b18fa215c59a8579150a2f0c0d980f7014625d207bc3fb001e0d8c17382d501f229940b481411a06116406182f91f7603dc212842d082603f207cc36305aa0b9c1fd8011130a0ecc2a980c3129e3eec07b8f5b195e266c2438f2081eb003c3648c25045e06140cc85f7000a03d407c88af13163e0c15a86731d92215c42a886115121df43cf871708a635e44f586ff197e2f6c12b832f066a0ccc35184eb1d8201ec07484e7062e14aa12bc2b50702362c190810f090903e600786c9184a03e4117c1990d920d8c3518cc704ae39ec19583ad022d03d600786c9184a2664542866f0366217463e80f501f3451c0c240f5801e1b241b180f50d4614d41178cc681eb261400781990bee0d8c2a982e705aa253c06180f901ea32bc2438c76844b2a246f38a89094610045858259038105ee0bd83350789070654481c083e72cd428b8a890af22c2c3d182b3087e129c1628f2282b715e4302815a83831e7c252869709c9056e0e085948033006c00b80191cfe225a009c40b112d003e0f98439026e001c00780130c5608940ad837110f21c5c473857f04aa00841898285001e095403a800509be05821b8c3710009056e0f98439026e15fc00780130c56001c0c582550472094c0808267083221ec43c887d10fe32a4604871718fa237c3018595185227e460588e721b6197c19c819f16ca084c3e787550ee21f040af83cf038e39bc0ad80b9068a2faa21cc1f3001e004c315841910fa31f4003823917da114220cc1f3001e159c00943f1991600121f0c985097a26221c6c717166a0e345e143a1887200121c6c15b09110d6622e8c7883e7003c009800506b207cc25e8c91131107ce009867310aa29dc0f98c8b131107ce33981f300250e16645896686b308c44cb42ab9a020e320b4c3630d41020e27c8cb0810310d41da400f82d21a6c1808083026e003c0b082ad1902279443c400f82d2020c09b83010d3613140408c8110f621e460489e51eb6017c007826a8107020c040429f933625ac65a894082d3020404181690507399c64789c51d96260a041c4c5072e172c20985c52202187c0418f7901a6186c56d8cc7031e08ea0f8c3f1083d05a60b481f1050627147e28970850f0ab452d428382d207c4648821b931a3f144b041f181020c142048df903e105a6262808106c607c40078fa10c5632444c680891299003e1b185d90fba075c26c907315de0cac1418f3716020aac811800f043605a425c8419191239b42d441f18b96104c2f085c1050d06765f681f08133012429b408b83ee06bc0af87090806242a040c081013208e434d862b06f6048c04583a102c1022e04080990d3608e4091837b020218ac0c580070a7e0afc1c28c71220e20ac43d887910fa32a438b8c7d0c06022c2ca4099833a264c4d089bf130617e42bc829f013239544b883311e922f8c2af8a128133264c15f89bf1e920264338835907f621742438c7d15a2436c2e9895c853f264c29f8b130c5a17844ae89bf0af217e445f8f490ce22f8c200840310ba215463e81b7195e12442b287e4833b18ac5888ba28117289432e83390eb5020629f808b0d3626844df85f90af202044b88ea50ce23d244ae885d0806178463e8a0b1626271432e85b1194e40b2040c08b13260afc0408099938a2c4c4df85790bf21a6c3388be31e920f8442b885d033a2cd463e8a0b008e436c2d88ca7038e1f4c5b2408b8116233464880068117022c04c8311053e058409b856710f20e3e15689e4853f143c3158d3d053e262c4dc867110922cdc58a885710ba232404b871718fa282c3b885ef067239bc2d9429f853e140c4b0429f8a7e2c4431586af22aa0e3c075c849142a2b0c201854c81330c4429f85e10132001c466867110ba215463e8a770c5617e42fe8c8122aa34e41c786651586153204cc0990472040471d826a813319c442b885d10aa31f453b8717166a18ac835865f18ce0a7c69c8b0b08a9022e315808b000e3bbc466408b810218ac69e831101d608e409b82670602320404c808b10f621e443e840f18121c5c63e87cf061e17bc19c87711cdd03ae647837d1cf6088c7e08c0b163220d2040c3630a5a0ecc04082e705aa030c07591651ef23d3403e40818a5a0ecc1b182bd0102045a296c3630a5a01f22b3c3011901158e42b885d10aa2cd438b8b0b18fa29dc28b84548abb2a145ef81a108a9154e1b182e71e520b52032c363198e019403e45378e7e1992299c4031c0514be27c91628a5b1a94663851100c914ae050814f0f65143e008899912c6140e2bc862488ab106c640862b1de6056422a44ff9802192459944e9a18e09aa26fc69b15e6220437f887b0f2a1e2411c82530602349c42982ad03da021c074409b86fe026a269c9b1143602244a940df8ede) (ReplayFast.packedGroup 6 0x12bc323810104a6001c8a5807f0ad2054c0d7817d002a114207cc00504aa13b411c8a890106379c25181011672015c585843e813f19cc42b8a8901062cd404f8b0b13a60acc21f83ba81b70b1455240d19512020c0f940bf8966153c3d1409f8cd219cc42b8b39151214cc7588b0b0af6024e23680bb05950046007800d00160ab4149800d0046003c0058093055a06642f0800f001a002c4cc894f0af200447524093801e0014049800d0046002c339801310ae0ab43d191570ce6217c40a885513d6215c5448d1d135e13b40c48e770c8e35e422984af1b7a083412881cf0e6238dc1074093801a003c00589990af20dba011c00f001a002c01182ad000a062c080823904a61b24003837b008604dc4f28a590e921e4c3c28837077e332c02b8e39169a0df4313807d178217b40cd87af019a03a202bc1c506863082011c0570086003c364802300cf38e40338b4c804712ec00786c91c722d348748cd1180201f423e917b06ca320c0c78cc70046045c885406787ea22c202bc00f008634f4006836f0015011e7e2899a8087003c01ac6c9013e015c7b08531032a2d32006c043001e011c01a8d07065a003409b87dd04d607a411c800716120c3a01ac043008e00140c5800706f6019c049812300be0f743a5874910761ddc41b803504aa13b409b810104a618a4512865d0a8e03ca049c043026e001c0808047097608e4007836301260cb48748629201e09ac01e82f905aa35d470f40938d92309411740678086011c0c58239001e024c02f803504aa104c2f0826b02460dfc1bd80070202094c00280d10542453419a833300ce1edc41e853880cf12ec0028b350f3e164c2ca860309ae127c20081b707ca12e423d8d3680af1b2427f809e808f010c0338137001e001402b812300be062c0238d0704aa13b42c48239000e15fc4f28a5920d21d2440787ed106e191c252862909a2239c2f7804b015e10d4115841e80cf010c007804700ae017c002818b1a0e0954276823901fa1fb43fb8a89017e20c44f5879d0ef61bfc407826b0c8e048c1bf817b000e094c6c5833301b6161c07c8bdb062e019c29540db84a61e2c0b240bf8086062c00780471a0e08e412a80051512203c32387f70dfe015c091837f09da094c735814115b6050c08d817d078a42f41e840578086011c05f8137008608e4003857f0c5213a4007800506c6010c0c580471a0e095427681d722a20b9c0549073094a0cac80a87ec808f010c080819d026e15dc002818b006a0954276823900ae017c1ee89e50e9219ac834881b101a20ec41488370ef21004323812306fe040409b8577061e18a40f680470675015e0218035033a04dc0808007047218a4807826b01b60d8c03e81cb00ae0b9a0cec04306f6001c002818b006a095427681010472094c049812300be0dfc2f0826b229a452c06883330e1a04cc12e8813101a206463e83e90dfe18b438e41338a3a10aa068c2a102460dfc6c58dc10f6e08ac11383031be9024e209800f06c617840b48093099a0d8c2098c7b0972034473885c703f6150419582e70266045a0b4c27107ad00d600786c9184a08bc5a680351c7214c41fa891b158222c207bd0c7026d036e021813705f20404002818b04aa13b41b18f5d05aa02a40d984a5104228ba021c043001e036c683832d001a010c0078d07065a1f7407284bd09a503964cd894f1e7a3b72006c3050812003407240db808612ec06d80f7033a0fe415a819900860f840b48004833b010c25d80db01ee0f84196800506c619c442b885d166a282c0b484bd135e26c47b283b1145e0be478941698ce2215c59a8b1f10ba282c63e87170f3e265c4cc899b0022242c81c862904b503de02185e101ee0fe415a8169033312f468e89ae82d30ad405140f780860f8407b84bd135e254c25a8d1d0ce2100c42e8c7d135e22ac25a83b108022fb465780270c5a1fa424840f7933215e4338885710ba2cd463e8a0b00222f8c46f81b301ed036e00786c9033214c471c8b4d006a30942b5822f04c2097c1fa83af1df2459445840a39a3a2662021c0db0086028c55180fc828339ac30c82dc81fb128c25283fb015201f47458d5d2051036e02180a30ce6215c42e885510be218450589eb16621bfc07e899b13ca266c4c2800f1a0e265c15a897506c63d6c4fc894f05c6075c8a882e701b624e207ec00f130a341c4cb88a3000a16ac05f89751f2a32fc0bd82b51af21c5c3cf877d08a61e8c12b833301f2043c086847b062e03a42fe87b281f3139c2f58322817f003c1b1807501f201f420a8699027e40a422e8d028087003c0518d07000a13ac088804309da13e427a88ab0ce6215c42e885510c21c5c2298c7d141627ac37f80bf143626c47cc83390afe3b240ae8021056a1dbc0748ff4817f003c68388ab0b5603e44bc914101fa309a021c0a3001e341c0028111057e228c4cb84f309de19cc42b885d10aa217c4308c7d141627ac59886ff0282266c3148f5b0672253c021816b0e561f7449c817d017d050600780051a0e04444cb84ef09d6228c2d580f912ea3e5465f80fd800a0ad46bc877d08a61e8c12b832f06661c34352847b0ebe17dc19182290bd2067207cc36314ca01f456d8619082a07446f280c101eb3bb413840a381ea003c00280a3115e262c4d78999182613b442b885510be)) (q (ReplayFast.packedGroup 6 0x3b244cd400180020044007800d0016011c11c80150046048c1bf8331000a062c12a84ed055a094c021813701f215fc0454043865a12ec0334023801e08e4006800b000a0c440118137055a062c129800701f215fc314879314b21d2400483bf0f0a20dc66588e700860d0c11e8c20808710c43d7815d07121dbc73782e8802b00540214047801a0004008800f0016015c19684bb008e019e20985cb072e171432487e105122f2202bc0570087010c00786c900cd015e0068001001e002c00a8023008f0ab401a84bd008d00d676489b08047003c00084bb0022104c01485cb072e171456d86490fc20d9c08a40158022003c364867880133f5c2f74001801e003400580050002062c1568239001213b403f8253002a048c198837f15162d0c05880230f261edc4078da5070212bc0e78733019e1bf2011c33109da2a243be879f08ce0c7c113822b045203cc28e86e6802b0004007800d001600140c582390012004418882ad09da01fc129858900462a2c05b80b1002a15fc2c28587026e094401a8793101e191c2578056806b0ab41298a89167200d42518c2101b20fec0d98c7304d5005615684ed00462a2c058800704a61d2454f866b002a20dc3dc8811154e191c2578c21010e08f40dc838701021eca011c2ad09da01fc1298343002a16142c380350e721e4c3db880f0c8e12bc01180791bce1fb43fb877b154e444c04d848f0862156c27383bd01420baa04dc15f02da0c2c0fb875905d207940e4403595121e7c6f384a5041a03a43a285a2802b0ab4276807f04a62a7c3a5866b0e6a1ff44088a910f36191c2578de7094a015c3a1815f0862168a004c0010472003c12a86c9002219e4091837f19e20cbc002800d00160ab40c58009026e15fc3a4846903b620dc05c84d080130004007803504a90006000800d001e002c0088589000a005429f867310ae21745448c7d141600244c28111131a36f425189e50c5230a4158839303e101ee2c1807984a2015a004c00d001e002c00a800500120004339885700f227944cd4079801e0034156800a802b0004006800f0016004400a8989131a1b2433c89730cea0abc52d401580020034007800b002a3f144d8401580f2003c00280110d9233c41978679001a24ac0058673196a215c5448b390f46020c16480b10022003c3648cf1065e003433c892b001619cc42b8b39058e068c0098005030a0dfc00a40798022003c3648cf1065e001433c800d1256002c45189750ce6284c1bf885710aa21843be89eb0dfe0c7c19086fd00f62ee4115810b01ae0052000c00f000a003400580430ce6215c5448079158a217c40a885513d600044c481111cee36f415684af08a635e4128806f80ae01b629081490aa9015e39881f7019e083a000c00f000a00340058079000200260c480b10ce6215c42f881510aa27ac156864709da2a2473b8ac51af2114c128820d0e621d1406786fd1bc604cc0e04001801e003400582ad000a19cc42b8a8900f22b1404188610dfe21544f5879f16721aa4229800100da01bc1c4849505d6021c0a780cd06e5000603c800f000a0034005867310ae114c1568d790f462a24562808310ba31f43cf8057086618b419c80011b7a13840fe83831de500060078005158a003400580830022162427a800902d6129c000820c80af003c006800b055a001433988571af22a24562808310aa27ac42e8c7d00ae02c46de8a1309d613d419783430d4a05742fb8ebb035d01e64c28043001a003c005867310ae2ce400882ad00f2046c1a28adb058e06cc56640798016265c00282ad0ce6215c6bc89851146218437f885513d616ac229807900da0e245df90e105d20a84066848480f30ab4451809b0ce6215c15687a310be205442e8c7d167201e428e8201091a18b42ac88491cd2199412583c1058d01e63398857055a1e8c42f881510ba31f43cf80ab00f213842aa84310bce1794109865e80f319cc43086ff10ba31f403c827b0362177c33240ab855a19cc43086ff10aa27ac42e8c7d10ae2ce4055811701fa0d0c84a82c6822f342c85e8a73101103f6339885f102a215c3cf81f7035e0bbc3d787430706156c0d885a30782284a055c4ef0a8a054a02bc20d03fa073c1c18eba804705f405590bd041a09440e78133091a156200ac77d0642043433988610dfe0f140c084610e990046007800d0046004402b80148117093c3db85491771015e12a818b097e040411c800b01fa045c09b857700160ab402b8adf1995015e02b82ad092e20f44148793000a094c0a0808b000e329a0a0c2ad1052203c3db879309da14840ba8389177e155c17586590cb6053c0668b5d110a14f41fb881b0ef6138a045c4ed01160bbc0fb81af039e208c654815f0e121ccc54884030e4a12a421780b11c6e086208bc0f9001503f625f81010472094c2f0826b055a070c15080fd0ece1edc41e820b04222efc0f280390e06001c0d7848d195d03f60e18b3515122ce471e82bb01b20b2c889815d093e165a07cc38f026d00560088101002a003c002802304aa08e4006800b026e062c2768253055a125c03f838f101e191c25781af00ae057404588210a65015e3858a8300ad0056007802300220034005818b01f21d9c3db880f107a001412a818b09da08e4156801500ff02e41a28a8a802b0954002818b09da) (q (ReplayFast.packedGroup 6 0x2940298832804b000400786cb0032218c00a822109d6002c002867310ae215442f8025167227ac40a86c10d7a43b41be88b1125629442318035001b2a243d1800d1cee128c6f38dc500da0ba40d48078806b0a1c4d840258002003c365801910c6088449183a701220a94131851b002a13ac005800510be205442a89eb10ae1e7c00083b9004a12bc2aa816f07da0fac17f832f06ba0b3c0368e01001a2e5c184402593ca26c200cc015001e19c442b8d3d1a86002a00ac00f00aa0002007c005001e00644ae8025046a19bc42e8a0b006a005461a800106da26dc4d0818901523a2c18e4035800a00940078235134226fc00c895d0ce2215c5448015136e000427681890a662cfc0158401128e0a6405683e515090066002801500020bcc0078025136e26840c480a916ed0056002801501aa003c4b88025055a26dc45f89a1046a062427686730162215c42a885f1af2114c4f5881504a212bc0374015801e005401289b7128e37cc42e8a0b003225747ad828113890066012800f136e25c44a38df310ba282c63e885716722a2426180150b1222fc10189a11ff202dc0988249050227145898ce5040a07243ac8d0102d9005600789bf12e2009402c8857166a17e4591895d046a1784026400f802a003c0168000801f00141188025003201ac00a80d5001e22ac87f8967132e254c1568671098e0a6c59b803510ae21542948b3908a635e44f581af00f21e94040811b15b600a200cc231004a259c15685e1006900560078025065a19cc42a8a77002a0014000836d013a01d421383d3064e41cc20a4015800a009419680150ce6215453b885715120e140cb899701060cb4339885f16620b8442a89eb14ee217463e885716722a2449e90ff12a6265c156878f1e0602dc51a829b1af22eec0454015801e000400a836d00d1005600a8025065a029a00ac02512ce0ab401a802512ce0ab449e800f0b9a0cb44cb86731422215c5448b390d6606cc2d283fb094d003e06b800f162208da007c015000200b406b801501aa0094495867110ae215453b89eb01b2106c28f8043097a021c00782030ce2215c59a8b39003221544f58a770efa3af47818a7b035e07dc0e787a50e861d8405d895f07f2019c4ba40d9851a25e206bc0d7004a26bc88783a081af0054000802d004a0c443388857166a1c5c42e8c7d10aa29dc06b80e90ce2215c42a8a771d7a3c0c52180d881d319c442b8b350e2e217463e885514ee322c06bd0ff0762259c28b8a2517c2067c22a406796722a241568d0113a602041db4057897a215453b88570a3e035a023c67110aa27ac53b8685055a3c0c42b8b3915122cd429385330106019a00ac025002a011c1f38056808f009400a867110aa29dc023841b0a4a147c75e88571e0603660d687df0719035e2768a4302ce1d0c0e04015804a00544d783e7014f19dc42a8a7707e1005600a80010ce2215c42a871714ee0286640862b06fa0d845124015814200943388857166a44f442a8a7710ba31f459c8a8906220004196807f0026106c2928523002a443c49f896912aa1abc05b8a3507362eec155401590aa29dc42b8717166a0054554906d08b6252473c8f030bda2f8c2f7815b036e1c42050c0a1004a0cb4339885514ee029a05dcd911aca27bc15a83950349028600080a105e6109a053c41b0626011a050c025000a0cb4339885514ee322c196867310ae2ce44cb89af127a259c50882ad0d6602ec4e9409d8836147c023c5b712f100960008863004a011c25d89a10982251c011895d000200ac4b882ad1c8626fa011c0230001009601288630001009605080470976000436b862b013a0094338885d10aa31f453b80a703262cdc06c851b1a8215ba053c67110ae2cd469e80a700fe13044a08ae51261009604e804700021b5c0088025014d027602384bb0002008c06b8047013a029a06bc0010dae0bcc06b8cc7090628e206bc8ad0001029e338804310aa130453b8d99126902860508047015619c442a8a7701ae366405340d78ce2215453b885d18fa215c59a84bb00021b5c188835d00fe130406b819301b318ac20d8c810a360df42b983eb090e365a06bc93f002a24ca03fc07f133102ae00086d706ea009617a81930049028602380a1013a24ac338885710aa1e8c53b890e80872c4402140a792f618d44af409d89760004188835d01da130404e893f0c6a24ca04ec001013a0542050c0010dae194a023c00110c6011a04dc2b5021e032405680a68117073c0fb820d02be13d46f340879bae257a032c62b150a2f0c2448c81083628945ef819f04de08f418c8710808f011c4df85f91342000403289710cea215c59a8a8916723d5c5f0855f20763b0475b40658022451c4c14047808e004c339885710aa2a2459c8a7700ca26644b49103221e2784357841b07360e740028527010607dc3d380811af2114c128408180020ee434480b122260b24124835280ff258c0768f0e80cb011c0bc80470ce6215453b885d18fa215c38b8311002a0192033c9d303ee06bc0e783b70b32144c8894065955241b4542865f04861572023c011008e015e4f38236808f004433b885514ee010c002841b0a5214fc31585f91e0603aa021ceab1901004600086d700221582011c09d043d00562fc856280231444032400f879a25ec48f8a84801b) (ReplayFast.packedGroup 6 0x3f92028c6170d1e09242ca404d8ce2215453b885d1416215c0268341142d01365658d7f0aee191437883951071011e1a58a16808b13c4642404380023d3a01ac61109f63f9200cc38b042d004626d8477226611d2006c00d0316058400280010202082430582ad06f60a9a006c001001a00444cb8999133e339c0024011800200440068019115e26f479689af12d226e425e8c130322226c42b8a891596379c34883db058602fc0b54019806a0c340024011800200444cf899912c63b8c4c2800d0ce2215c59a892d00fe11e2008c00d002200040224011806a003400c8011097a178402140358002003420b8857136a006400284bd01a10066000896f1dc2259a006c00d133200044cf82f712c50036000800d003226f47a98c5b09ee269200cc00d003200d4002800b061a00043388855138615dc5b840358002439c0298ee315aa264a00cc00d008e002c00c8001000a2644338885710aa2cd459c89eb1cb6027c26089450a62104c56082ad00a100660008ee3212e311a006c00d000226f400284f71e9e00047f289bc801b0034002800b061a00048968428801b00040268035077214fc338800d10ae217442a88af137a26fc4dc8acb18fa282c53b8e930f520f6c8318b1502be1ab40ac8019012a025c84185b90cca35240f481e0803301c46c68098801b0ee43388857166a2c7c0298019055a19c442b8acb1d26326c42a89eb14ee217463e800d0d0a3ab430583db02be16fc0de865e80a70004338885710aa29dc4ff89cb1386371c3578577206501360008035008e26f44df9103006619c400089bd115e215c42a8acb14ee27ac3d483db1e061a140af9083037a1ab42938004808f00d402384c1000a0c3400088bb139619c415685e110ae217442a8a5912b63e141e68b3516722b8461e8e3d052e444c05c8294808f00d433988571596001475c80010ce6215c5448ac5010614cc42a89eb14ee2ce459a89cb008e0a6c2378685055a353411281af13a60ddc2cc403592e200044b789690ce2215c59a871710aa311c01a849b08b500d653b8064802319cc42b8a8916722b2c64d80110cd200d2022c9bd1e5a2e944d74011802219ca021c8ab001a254a01ac57d0af601140494033869e142c05c90d680470d3c62d812b1425006668489c48023215c5858010802b15dc32286f0802319bc42b8acb1936226c4e982b3087e036c533400fa02e1a52006c1c30ce2215c59a8acb16722c2c64d8e9313d2444c0ae843f0b2d0006006800110c6003c006802300321a6c3158015000a0dec003810104d6094c008818b0246017c1428f7714b22a7c72280090a52149c09b87ed106a1004115822902ca02ac1da84f9015e1292006c00d00320014007818b04aa13b40198123002a09ac129869b0a3e02740268d4710f22204087810d0b0a161c3cf84e101e610cc13c83b48067003c019818b04aa003403a80350d36010c0828005009b13b428f8d8109c9010e000836d15de0af41e9871e8067003400c800f06f6001c0808255002a09ac129800d0d3618ac019804300be048c1ca8c3f1b32441c246848f10f621e45f48da9004206dc03b404380020db402181b31c9e0b5416d907315de0f4c61280c280872fa42ca9013014100ce007818b04aa00541358001001a0db4276851f08363cc45818879053a100c38b8b49011d0096016832c801b00340b082ad002a09ac000802500aa00ca012c00d004600940b082ad002a001434d8255065a09ac28f8ec5083604dc43d80290b960c141cb831d08261e542ce81f9220217147ec8791212100960068025004600041108161055a0054135813b010a3b1454a8359026d00d6000835d027500ce7628136804b003412a81610316008c2c4869b000a0ab4276851f083621ec43c87f11b521e7c2298de7094606ec20f4023801a058400a826b087a040200cc00f00020db409d40178cea2e5c42b84f909ea2ce40988ff904920c9200ac001002a0db4034800f00020054179837b06da04ec34d8031084e048c02f8018802b000400a88630bc2003c0c58137002a005c34d837b0c56001c080816104a60ab44f287931052453c5ac8ce5098a008c0a1878f000a002454f8e4511e620d4200823f0c7a239c2c6871101e2288200bc00102c20154724837d060e03e4156879305d6031c7bc4015801e05840008255002a001402a8137000e0ab42bf8629002e08840c5813b09d62a541ae8a9f14b210ec3fe8835025e239a00bc00f0002005402a81370c5200142bf8161055a001c12a8101031613b40048a9f14b2391411187fd106a100c4738edb025d005600a800f0d3618ac003816100020ab42f085d9002e0bfc20881d500c6063401940199542366200bc00f04aa04dc2bf818b055a050c26e8004802b003c080869b0c560dec00380c502c1003e0008015001a0db40078eeb10c6162c28886cb0b4239242988b4d116211f40468ef8802b0034000800f1dd609f428a813f06da1054030400d8002003c365800b004a005400c822109d6218c00283b9008601340728189097a005c05c80b7016219cc42b885510be27ac40a800d0a3600d2006c005095e1b041be800c806b12f42578034809b254c76289b080870004365892b074a024201ac55500da0c240bf8de30e9a1cbc0674025801e006401280010442218c25d832d05fe)))) (q (q (ReplayFast.packedGroup 6 0x29dc42b8acb072e189c00280290d5a17dc28f80879d66265a03dc5e1002501c614d8035105d004e00980e108ae01c4043806300de01fc03d80770ce2215453b885d141602340788067166e1abc0ac89eb14ee0ab40f481eb182e032422f408781c2080c038806f00fe01ec338885513d629dc42e8a0b18fa215c59c80130a7e0ee422b80f100ce11bc67286af00fe01dc59b8159001a1624046807501d213047fc8017049214340e48ac30eae1e0404340e180e201fc03082af00e23b2403740cf8ce2215453b80f100ce0254357407b80e2038403d4087848e2abc332407181c6033c009800508ae01c44e282ad0ce200d414d802310ae21545658a7713d61ea4781868505a101c600980cf08ae001418883b90ce200d442b885d10aa2b2c50589eb0f52245c04380ff12ba24bc45f81e902be0ab417487ad0f9e05541cf812100e209fa07fc67110ae2b2c48b87a910aa29dc59c80350c620a6c3568529055a1354527882e810f19c442b8acb122e1ea442a89eb10ba282c59c803508ae00342c48203000622fc15684b3010e01244a34087855a021a077c7a907b63a4c0af40cf819e038e4b58037000625c2067c0cf0ce2215c4968fd0819f00340098203000a24ac07180cf00920a7a071c92b077219c401a802310ae21745658b3918fa282c3d48a510c7e17ec314844a81c3004c006804985fe064c2ec813d04d9004e009807f009203f43378857151201dc0348005008b39dc03a401380920ee4009804512ce22ac4d8895319be24f433882ad14da2314454885710ba21540118acb141627ac17680cb019204845d88ce50b0208340b586110d1a111c4244013809200342c48203002600140778045115626c449e8671006a0ab442b885d10aa12cc0118acb1672282c4f587a9010f05b40b5815f0eb2013c0e4917f0419013e0f68ce505da032c1454013840601241dc80f90026377c4b3896b07de24cc59b8671162a0e741cd852310ba215442f81af039e31f45058a7716621c0c3e8811d007609fc2a582e501c5004e07c82030772004c4558d9b13622cdc3388b15055a056442b885d10aa0e6c0118acb18fa29dc3d481410c2200d42cf401381f20ee407080f90406040c0988df30026045c42b885d10aa25f45658c7d14ee18c426a8afd0f52044c0a04049809e012403dc0631e7201ba027c04901aa0ee403d86a9000a03bc02288ab1362254c66f8671006a231415688a914da215c42e8855004612cc50589eb02da013c17687b10faa0554090839f0b7201c42074045808a001203dc0f900f6259c4558d9b1362254c66f8b370ce22c5415688c502b2217442a839b0046282c53b85b903d60f6401a850c80f701ec6ef896b12922cdc3388b1503d21494291885d0736073c505808680f701ec4ab82ad0ce2131c0118855118a29dc5218ebd01fe0b4203dc6710c622c5442b885d10aa217c59b8acb18fa282c53b88150a4a148c57e87a9022604340098329009e09cc03d410d8a4614943188547182a04740e781e9010f1f4413f407b8faa09fa024c04901de021c034810d00de19c442f881510aa27ac42b8005055a12cc04680d500ea13b46de87a3095e01b403d410d897a01d2043c04901de0034043810d13620ab40118005006a22ac338885715961ea402787cb02d62a242c480ed09ee0a3c05880be821b021c00281330219021e02480ef010e29b44bc4087800a021c086c5b50ce5021e25e810d16dd012610180d5077203e40818049011a03c403f806900de2c5433882ad073a0e6c59b885d10aa148c63e8a0b14ee07dc08e8ce501da150c2a38dbd04661604128404987720354081831101f200341018049112e377c4b3896b166e19c40998b1510ae217442a8a89159631f453b8113023a121c2a181d90d1a2b3c1fd83ff025212ac4b1404987720354081808701f20bfc101813f1156366c4d88b150ce20ab41cd837d10ae217442a8023159631f453b87a9028210ec16f80488283057c2df81e70cc904fe07c83b901aa040c070c0e1026712f4076410381f204cc081809502772c54037413392d62e2c4af410381f2040c6cd83a912f1040e49580f90262045c009867312fa215c42e885510be18c458a8acb18fa29dc40a802302261ea4081413181f212f41fc8cdb075104be27b87f90d1900565658507140a005208dc4f1132d04360868962823311cc3564117925a2a5a08ac60902ba13ec34641118bee2d2a070c67300260382087cc991261043603a892d12e9038642b8855159629dc57e87a91bb2057452181190d5a1abc29180e080030004166410b800243da07ec001081902f600080bc807f000401f40f980020f2a079c0011f8503c600089fe81d7000452a40e98002411206dc001204d03660008ad481af00041bc40d180023742067c0012241031e000912c818b000489440c3800244da05dc00108f102e600084b68157000423840a78002447a052c0012195027e00082fa813b00047a04099800221aa04bc00105e102560008f86812700041484091800232f2047c0010a31023600088ba810f000410a408580020822040c001132101fe000896e80f300040d340778002251203ac001133d01be00089c280d300044da40678002272a032c0011379018e000895a80c300044c0405982960b6202ac9b9000626fa029c6150a0a) (q (ReplayFast.packedGroup 6 0x2c7c6bf8017002a007a007c00f0a7e00644dc89bf12f622bc4cc802310ae215453b89eb002e007a011c00b0ce61304016893e803f0e5415a8a7713d6007c46d4019801e14fc011800f0a7e0064459897d13360134339885710aa2a2456580251afe00dc23f404d8016266c260802d128100964be8395056a29dc4f5805d003f3ab457d804c8033003c3388857112a006429f867110ae2cd458f8895003d00660068b350aee2b2c0288b1f077225d42fd8fe50d1e142c29d4013801a007424584ac801f002c012867310aa29dc00789b9137e18ec7c8400f8ce6215c5658cad0ce6217c40a885513d629dc42b8acb002625f44d8899b1afe14042838a4300a636e415a800e802719cc42a89eb14ee2174505885715962cd42bb83c71e4e01443228019002600543b582b5009b29ec2864023938a268445f802280930cdc3388c7f10ae21544308d770a122b2c53b86ff1afe383c63889df0eca0f0a00fc04d0bf6007a01bc4c109ee12b430680ad0165008e4c185fb0aee19c442b8b351ff63f9427b801f8ce2215c59a85771596014442a8fe50d1e242c1a0836b0802007c0ae40198ce2215c56580992261005e6a482b51aca0a34259858c802701344d8851f00b9003e75682d0801b0afc005c00b001e062c0b080850472005c34d800509ee2d8c05b8143001a038c00940178d52002c007823902c2094c04280130b560c0400682ad083a09d42c487890f2a00643db87b5159629dc4ee8b950f52455457d8a7b0c2204ac417400b802e002c4b8800f196d005e007802300ea0204156867110ae2ce4665885513d600dc03380050f46004c046800d0b12172c20980e30b8a01dc07481df09822e5c0d18585182e13d400b80c908c900de011800f01020e2c009800d0ce2215453b876c8047008c00686710026172c20985c510ae2b2c07f89dc8047003c3388857159600140688c2c8027003c0098005006e008c042825304720bf409b82ad001a062c2c483df09ee132c436886f10e62d8c57485810b061e5463e86ff016207f412887530092160c03d81c9026a01ac24e407b98363c1c035c63306150126308861308d9008e02480230ce10126009803703a6003c10d404582ba1dbc01ec6290bf6302c31f8ce5045900ce2bb8b7b1739008e42e8a0b00de004c01b80eb18522d6c2d78bfc8027003c009808502c208e409b869b0c6228aa009c00f001a1624009806712e2271445f89930ce20d1c156885710ba2154430835f18b62c3c0118acb18fa282c4f586ff0f5227741df8611008a05ac0af8ce50eae07dc0e481e91f1239a2009c033002600f45ba88b31632200a01ec00f007a00ca022c3fd067e049c0af403d80062632019c00f01b604ea009c00f12d63c5458a400f8066003c2d0800f006600140098161010a095400684f10bf633ac43687f103162e7c0718142801f004c09b8033007a00140098161010a115c09185fb067a15fc0c584f7001d00f60098137000a021412a84f102c22d5c0424033802600f4002800d00661a6c01fc0850b96104c5a7818b060a171431384f7081201f42de835b19de17dc1be8b20807b003401980130d3605841608123010a24b43c985cd07520b4c6b24033802604dc01f8013031604dc01e81610092050c00280b704061a6c318853f04a602141dc82ad00660114293852900d606ac0e781f70ea21c1c0778183007621b4433873b08be032406e406b83de0e6c5e340498026027c024803c808b021427b80330d3618c412986ad01ae046443d8879069a18443c48a9f02d6092c88980be807f09ac01e869b0c6214fc0b08085055a07a42638bc7073a17ec05a826717f61644286403d8026095401e800d0d3618ac00980850d3600140888028807b004c01e813704d61a6c318800d0b1209540b08253010a0ab40f484c7178e0e740c5803303d218c401f887b10f2302456581e317621ea41ed858108da01aa01fc631120e00fc0e780ef0fa221b4604827e807b004c0c5803d0286004c042816104aa140405b82ad21ae0d34019869b026e00342c48253008a0f6c43687f10f7901ae2808631008a18442478c94808b057c0b5803f0f8e0a8c43d403d8026021412981610d360954006813703160ab401e403f948600fa01ec0330a02080c31883b9007a20f443c81131e060504309834d1d36090c574403d80661404318858915961ea407783db02d61f1c01e803f10f6302467287a305461604236403f9e06241c0fb403d807a176417f839d178e077c0e6821c8027011401f85a100250116022807b00c619c442a89eb14ee215c59c8a8900ce01fc04682ad0d0a3c0c03a8005053601ac03b80e9098241f40df81b501063714045404587720014047889712e201ec4a4867110ae21741cc8035159631f4022408f800a01ac009800d05020ab4338802310ae21545658b3914ee27ac3d48b251e061a14038406b8026003401f8193099245942e5839708260c1401490fd08120294047823a808b225c5548c2d018a38a427e853a807f0014070807f00d201ac07e8077007e215c544804480d703c400980e101f201a42f08075000a01ac02b867081c3004c070800d000a0cb433988571596133c043cceb010d03fe2fb861e81c30384078c013001a038e2e5807d072e104c2668b870c92248c63640e181f219c4009800d10aa) (ReplayFast.packedGroup 6 0x844d0800b13310086007801b006219bc42b885d18fa2b2c6168ad9025a2cd40128001062214240418245049234ac8878c528027003c00d80310cde215c5658013185a001406884f719222682009c00f003600c400083b901da004c002401b800a006c2fd80291fc9006e00083110036001401085fb1c5619c47f2812d10ae217427b80d109f61c5c50588a313360d2402240218002003c027804b010e41cc029401b8406006c2fd8d3d0032015401086711c563f945f1834b06922154284800d03422962010c0d91325004e3378857159613dc009868c80370ee400080ed1a7a17ec00083110ce23f9442b850b0a122cd45658717163e1a3c0418051047e26e44df8f351815004e27b8001062219bc5678b3f10ae093400d844d0025007e294839d0d61003e0158021001e007c338885d18fa00b4024878b014d00b6007802d012500ae007802d000a0084338802b01c6024a016c0950043003c00f80810ce2215c42e885510c22c7459a8c7d14ee1bfc01080630086029c6578627090e007c00780810542019406a8001000a00e41d58079099214c4362837d18020f240b7856d005a01bc1aa8ce8805b21a44858445005900e6040806701b6455466e8276805b007c00780810542023400083111aae049403640218086080c00f800f0ce2218437f885d141631f442a885700ca02040468075004217840374021966a15dc6538a2f121629640108401056e0aa412887590616016c02e402b90aa29dc58e800f003e020406a806701b6455466e86af0cae09da00cc99b00062682007c03709920014007801f01423f9433884eb09ee13ec27e80d110ae217442a88611146253c5658c7d14ee1bfc1508bed195e1a3c243846b0692057c00c830b0a62417c1e4402989ee0392007c0910bee00a40074019803e261445180711341003e0008037012217dc00280a100b2316c197800f0a6231ec03e81ff0116013404c8fcb00c23da2007c01f006e001406a80a100b2316c338885d15c2003c42b8a8903ba218437f879f049a14fc3088019069605ac0c387070ea200e401690bd005627145fb895c805719c442a8a770055006600f80191325003e12689851146253c4cd834b0c22003c5fb4059803e00dc29f80d509ee13ec27e80d10d16228c4a786710c260a8443081870dfe1d4402c40a1812a024601b853f003e001402180911fca19c427b80d110ae2174451894f159631f4657820717d902462f08005006e14fc00f80431fca19c427b80d10122215c42e88a31332266c5658c7d14160282048c01f09ee13ec27e80d11146266424087871336215c42e885517c62cd45658c7d141627ac0288ca702be0034185855080e3136c1a58f0300e1012602480908143329c8b04037806e0012005c0a10015026e0b4800a813340a4005409789b2002a04ac7dd0015024653c800a811f3b3c005408b882a002a043cab50015003600684368107003429d407f9882002a03dc00d07fd01b6006831480d729d4005406998ea002a030c0c10015017600681c680a70b5c005404f86ae002a026c1d10015012e179800a80930be400540378bf630cc043402d830205340a384e48033003442b8acb1d66007412684f71512077442a8a770f3e2c740008311131a006422184d51a92012c29481f70f4e0d4200cc00d049a00041888985131a14ec26a8d49088604a408f85290952139c0fa81f680272a2456580128003002c0008037005a001400c8061011a038c2e58413072e01dc1ba80750b8a189c33981df056a215c42e885508a61e7c6bc809b18fa27ac128809119760da425880630b7a10cc51a85f71de60f8a01bc67110ae006403082b5018e1e8a018c375001500b600c806700c2000401685cb012a0ad420987ff072d00b600c867110aa29dc42b806700c21c5c03280c707aa1f8c640402b89b601c200ac4fd002900965378a18804713dc08d40198bf6001400c8fe509ee456c068401980020064005802b06ea00142fd85a1002d0066005800100320dd4339885710be2b2c59882e1000a3ae44d0839912e9005e00b8672800300040308ecb00dd00060028001162e4562007c15f1d4d000600080050ce2215c5658eb9001603941d18ad880030014000867110ae2b2c7b984f701a225d45ce899880030004007867110ae2b2c3688005098a010c61684eb09ee320c4cd84870cc100060168061004601dc07e806f0cee217c40a885513d6215c034808d000a01d42768001095e02b415a84b3017e01b40128391039d00b60118005065a19cc42b8acb0061008e011801f005a002c3ee8096805b008c034802d00c1008e00f8023000a19c442b8855159627ac6878498806317ec04340238016001401887dd017619c442b8acb1ee613dc011402d80ea12f405e4025856a32ec17580cb01cd008e4c28f33132d007e015800a802f215c5658086802b0d04349400f8506033c00b8983138a19c442b8acb001e268400a88bf1b3a0f6c0b5815f056a21544f5885d14162a242c4800b0f8e22fc01589470982013c7638581080e124c10640179c0a005a00cc02d0015005e001897c802b142c6d5400f819e003c733801513722c544df4015819e003c00a898313260cdc0a24015819e003c733810b002a22cc4c6804913350056067810b0ce2215c42e8855166a2b2c5058a7713d6))) (q (ReplayFast.packedGroup 5 0x21b443782a9181231f441b87750c520ce401e400d8002000c0808009047204dc091805f0065002600081370022002400180010afe17ec002800f04d60004314857f1d8a2ec402f8829074a023c38b916a8013000c000800904d6040409b86290afe17ec00880050026115c7bb8122801300040018203020204dc314857f0bf60044002801308ae048c02f818b13ca20a41ee80091a2e39146728867044e100c00a800c80270004005800304aa13c409c8c951d32275c246848f080900460008003026e1a6c318809f000a15fc007816304d5003e00080030bf601ac02f800e800f0004003400f854e062a005c00104a5000e042800180020044005800f00fa03d403f40018006002c000800f009e021c839808a80230014005800f00020c44008808d00ee01bc03a84c100260204338801710ae217442f88610e2e31f45058b310dfe03ac2bf89f900420ce40f787af018617d48088382802700440378001001601ac03180eb011100460008003000a002c00780110ce2215c5448acb15b20cbc04b80a920e60c9c1d68c0101a63de41968023095a02e2008c0010006115c01b4003801e000c03b806700ea130433a885514ee004c007800300ee01d4260867510aa29dc0338f0310ba31f4046800b00020c440358063000a0a6c02b8017003e06bc0fb80f308360e0c51a865d0892057a001c00f0ce2215c5658003006200140088eb913410046007867110be2cc41708019008e003c338885f16620b8442a8a7710ae2b2c00881150c12224200cc0350ce2217463e8857159600041888ad9185a18ac0968f010105000e001867110ba282c63e88570e2e2b2c0008311117e27142fd8b131fca1a3c4fc8c0b11ce3c040968e6f0882037a001c67110aa29dc42b8acb1512002c00083111902000c1dc806b000a006c00c84f7003a3acc00b81dd0c0e01ea001c0031f810086007817107120fcc1e2832f0152025a00dc85d1416003c4a3810f1281002e002800b00ca01d40078077098219bc42b8a890a66217c40a8b3110ba31f438b8b3510aa02340008311002e010c055809d17be06842008513057212840fe83e50fd2090c381803b0cbe199c316862f0922073c2768172802f1304297401381b63202005c00f0036002c00280310bf6005c29f85a10ce2338c42b885d10c23f940968b35159631f437f84f709f60344012893913320d2408a80130542090401740138bf6003c00d80310016001400b85a119c63f9406883490ce2215c5658b35004a13dc4cc80410eb22194051400b801e006c018866f10ae2b2c56c832f0026000404d8001001e006c018866f10aa29dc42b87170772) (q (ReplayFast.packedGroup 4 0x38c1cb84130062192c2e28cab07f601a42a085a4800f001c001800100160014008837b0202062c27b8c2d192a275c436886f088a10046548c7d106e34ac6298a2501f60994121800f033e10cc188822d0eea1dcc013807302da0aa40668107015e1c6a007c003000a001c007800b000204040c584f7185a21b46548d2b002221bc63e8c53048620dc512826506f6275c2008c95088a21cc433812307d23bcc1158013092209a43f3815700be0422009c00300160014290842280230014001800b001a00240008007031613dc616886d19520404695837b054e275c301886f18fa219c316862700222f7428987e9002608e403c853f0bc21244657826a8027003400280070006021c1d281050d8a146c09740118002017a007c6a9001b0024000800700061a6c3158005031613dc59083950602048c01f8001000e000c005869b000a18ac0c581190a4e13dc590839b0a52073c759886f106e04041bd80fb0cfe0a9a004c0010006002c0c5800d0b12002411c81370bf6003c2bf826b012a050c00284f7054e1a3415c82b710da21bc43987f1106e1bfc31e88e7086a10c4128841f061612a460d86f302ed003e00180010bf6002407b8238801b002c0008003001208e409b81010c1615dc002800d0622062c27b82a713ae1a3415c82b70802) (ReplayFast.packedGroup 0 0x2001400680030012001c0c584f70b96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476231 : (runProg 6 (evenMask 217) (s2476231,get4 s2476231 0) p2476231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h52 h53 h56 h58 h59 h61 h64 h91 h100 h105 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2476231 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z950 u91 91),Z1701,(R u53 Z2758 53)⟩,⟨⟨(R u71 Z311 71),Z3886,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),(R u71 Z2003 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z578,Z3981,Z578,Z578⟩,Z1419,Z2341,Z3341⟩,⟨⟨Z761,Z4088,Z761,Z761⟩,Z1536,(R u57 Z2502 57),Z3547⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3780,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1003,(R u100 Z1839 100),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u1 Z379 1),Z3914,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u56 Z1181 56),Z2135,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u6 Z642 6),Z4003,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1451 u61 61),Z2386,Z3403⟩,⟨⟨(R u1 Z800 1),(R Z4122 u106 106),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1562,(R (R Z2589 u113 113) u122 122),Z3593⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3829,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1067 6),(R u6 Z1914 6),(R u53 Z2820 53)⟩,⟨⟨Z459,Z3938,Z459,Z459⟩,Z1274,Z2239,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4026,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1491,Z2436,Z3441⟩,⟨⟨Z858,Z4155,Z858,Z858⟩,Z1601,(R (R Z2642 u113 113) u123 123),Z3620⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3864,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),(R u70 Z1951 70),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R Z551 u28 28),(R Z3961 u109 109),(R Z551 u28 28),(R Z551 u28 28)⟩,(R u27 Z1334 27),(R (R Z2297 u41 41) u61 61),(R Z3316 u120 120)⟩,⟨⟨(R u71 Z721 71),Z4050,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1513,Z2464,Z3501⟩,⟨(R u27 Z900 27),Z1629,(R u53 Z2703 53),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z972 u28 28),(R u100 Z1731 100),(R u53 Z2762 53)⟩,⟨⟨Z315,Z3900,Z315,Z315⟩,(R u71 Z1155 71),Z2013,Z3158⟩,⟨⟨Z586,Z3987,Z586,Z586⟩,(R Z1423 u91 91),Z2346,Z3372⟩,⟨⟨Z772,Z4094,Z772,Z772⟩,(R u27 Z1540 27),Z2541,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u53 Z1019 53),(R u100 Z1849 100),(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨Z421,(R Z3922 u109 109),Z421,Z421⟩,(R Z1212 u120 120),(R (R Z2142 u41 41) u58 58),Z3211⟩,⟨⟨(R u6 Z650 6),Z4011,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),Z2398,Z3413⟩,⟨⟨(R u1 Z808 1),(R Z4137 u109 109),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1570,(R Z2593 u122 122),Z3602⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3835,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1074 6),(R u6 Z1921 6),Z2849⟩,⟨⟨(R u27 Z477 27),Z3943,(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R Z1292 u28 28) u58 58),(R u107 Z2256 107),Z3293⟩,⟨⟨(R u7 Z691 7),Z4032,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1496,Z2442,Z3451⟩,⟨⟨Z868,Z4166,Z868,Z868⟩,(R (R Z1612 u28 28) u64 64),Z2675,Z3639⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3874,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1118 7),(R u7 Z1967 7),(R u57 Z2927 57)⟩,⟨⟨Z555,Z3965,Z555,Z555⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2302 u41 41) u61 61),Z3320⟩,⟨⟨(R u71 Z729 71),Z4056,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1518,Z2475,Z3510⟩,⟨(R u27 Z907 27),Z1636,(R u53 Z2713 53),Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3760,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R (R Z977 u28 28) u52 52),(R u107 (R u100 Z1777 100) 107),(R u56 Z2767 56)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3904,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1164,(R Z2033 u36 36),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z601 u5 5),(R Z3993 u106 106),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1428,Z2371,Z3378⟩,⟨⟨Z781,Z4100,Z781,Z781⟩,(R u27 Z1545 27),Z2560,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1035,(R u53 Z1860 53),(R u56 Z2811 56)⟩,⟨⟨Z431,Z3926,Z431,Z431⟩,(R u57 Z1225 57),(R u107 (R u105 Z2207 105) 107),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4015,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1482,(R u107 Z2414 107),Z3424⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4141,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1582 u91 91),(R (R Z2615 u52 52) u59 59),Z3611⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3841,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1086 70),Z1926,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u107 Z507 107),Z3947,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1307,(R u100 Z2266 100),Z3300⟩,⟨⟨(R u7 Z700 7),(R Z4039 u109 109),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1502,Z2453,Z3472⟩,⟨Z880,Z1619,Z2682,Z3645⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3878,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1126 7),(R u7 Z1974 7),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z561,Z3973,Z561,Z561⟩,(R (R u27 Z1348 27) u59 59),Z2332,Z3326⟩,⟨⟨Z745,Z4062,Z745,Z745⟩,Z1523,Z2485,Z3519⟩,⟨Z921,(R u1 Z1644 1),(R (R u53 Z2724 53) u61 61),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3764,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z999,(R u100 Z1829 100),Z2796⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3908,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u56 Z1172 56),(R Z2061 u120 120),Z3198⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3999,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,Z1439,(R (R Z2380 u106 106) u109 109),Z3385⟩,⟨⟨Z789,(R Z4116 u106 106),Z789,Z789⟩,Z1550,(R (R Z2567 u52 52) u58 58),Z3578⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3823,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1057,(R (R (R (R Z1903 u69 69) u97 97) u109 109) u117 117),(R u56 Z2815 56)⟩,⟨⟨Z440,Z3934,Z440,Z440⟩,(R u57 (R u27 Z1232 27) 57),(R (R u107 Z2221 107) u123 123),Z3245⟩,⟨⟨(R u70 Z673 70),(R Z4021 u106 106),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1486,(R u107 Z2425 107),Z3433⟩,⟨⟨Z850,Z4147,Z850,Z850⟩,Z1587,(R (R Z2619 u52 52) u59 59),Z3616⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3860,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1095 70),(R u70 Z1946 70),(R u56 Z2869 56)⟩,⟨⟨Z531,Z3953,Z531,Z531⟩,(R (R Z1319 u89 89) u122 122),Z2278,Z3309⟩,⟨⟨(R u7 Z706 7),Z4045,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1509,(R Z2460 u64 64),Z3495⟩,⟨Z889,Z1623,(R u100 Z2689 100),Z3663⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3882,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1132,(R u71 Z1991 71),Z3096⟩,⟨⟨Z569,Z3977,Z569,Z569⟩,Z1415,Z2336,Z3333⟩,⟨⟨Z752,Z4082,Z752,Z752⟩,Z1532,(R u57 (R u53 Z2493 53) 57),Z3534⟩,⟨Z937,(R u1 Z1659 1),(R u56 (R u53 Z2754 53) 56),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3746,(R u1 Z7 1),(R u1 Z7 1)⟩,Z951,Z1710,(R u53 Z2759 53)⟩,⟨⟨(R u71 Z312 71),Z3896,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),(R u71 Z2004 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z579,Z3982,Z579,Z579⟩,Z1420,Z2342,Z3351⟩,⟨⟨Z763,Z4089,Z763,Z763⟩,Z1537,(R u57 Z2503 57),Z3550⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3782,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1004,(R u100 Z1846 100),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u1 Z382 1),(R Z3917 u106 106),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1184,(R (R Z2138 u41 41) u58 58),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u6 Z644 6),Z4004,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1454 u61 61),Z2390,Z3405⟩,⟨⟨(R u1 Z802 1),(R Z4132 u109 109),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1563,(R Z2590 u113 113),Z3596⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3830,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1069 6),(R u6 Z1915 6),(R u53 Z2821 53)⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3940,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,Z1275,Z2242,(R Z3261 u125 125)⟩,⟨⟨Z682,Z4029,Z682,Z682⟩,Z1492,Z2437,Z3443⟩,⟨⟨Z860,Z4156,Z860,Z860⟩,(R (R Z1609 u28 28) u64 64),(R Z2643 u113 113),Z3632⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3866,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1110,Z1958,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z552 u28 28),(R Z3962 u109 109),(R Z552 u28 28),(R Z552 u28 28)⟩,(R u27 Z1336 27),(R Z2298 u41 41),Z3317⟩,⟨⟨(R u71 Z723 71),(R Z4052 u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1514,Z2465,Z3505⟩,⟨Z902,Z1633,(R u53 Z2704 53),Z3674⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3757,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z973 u28 28) u52 52),(R (R Z1744 u97 97) u106 106),(R u56 Z2764 56)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3901,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1156 71),(R u56 Z2014 56),Z3178⟩,⟨⟨Z590,Z3988,Z590,Z590⟩,(R Z1424 u91 91),Z2348,Z3373⟩,⟨⟨Z775,Z4095,Z775,Z775⟩,(R u27 Z1541 27),Z2547,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u53 Z1022 53),(R u100 Z1850 100),(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨Z424,Z3923,Z424,Z424⟩,(R Z1213 u120 120),(R Z2143 u58 58),Z3231⟩,⟨⟨(R u6 Z651 6),Z4012,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1479 u89 89) u125 125),(R Z2404 u43 43),Z3415⟩,⟨⟨(R u65 Z821 65),(R Z4138 u109 109),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1575,Z2594,Z3603⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3837,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1076 6),(R u6 Z1923 6),Z2850⟩,⟨⟨(R u27 Z480 27),Z3944,(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1293 u28 28) u58 58),(R u107 (R u100 Z2257 100) 107),Z3294⟩,⟨⟨(R u7 Z694 7),Z4034,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1497,Z2444,Z3456⟩,⟨⟨Z873,Z4167,Z873,Z873⟩,(R (R Z1613 u28 28) u64 64),(R u100 Z2676 100),Z3641⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3875,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u7 Z1120 7),(R u7 Z1968 7),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z556,Z3966,Z556,Z556⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2329,Z3321⟩,⟨⟨(R u71 Z732 71),Z4057,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1519,Z2482,Z3512⟩,⟨(R u27 Z909 27),Z1637,(R u53 Z2719 53),Z3696⟩⟩⟩,⟨⟨⟨⟨Z35,Z3761,Z35,Z35⟩,Z979,(R u107 (R u100 Z1780 100) 107),(R u56 Z2768 56)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3905,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u56 Z1167 56),(R u100 Z2038 100),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z602 u5 5),(R Z3994 u106 106),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1431,(R (R Z2376 u106 106) u109 109),Z3380⟩,⟨⟨Z784,Z4101,Z784,Z784⟩,(R u27 Z1546 27),(R (R Z2562 u52 52) u58 58),Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1041,(R u53 Z1866 53),(R u56 Z2812 56)⟩,⟨⟨Z433,Z3927,Z433,Z433⟩,(R u57 Z1226 57),(R u107 (R u105 Z2209 105) 107),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4016,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1483,(R u107 Z2415 107),Z3425⟩,⟨⟨Z845,Z4144,Z845,Z845⟩,(R Z1583 u91 91),(R (R Z2616 u52 52) u59 59),Z3613⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3854,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1089 70),(R u70 Z1938 70),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3948,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,Z1312,(R u100 Z2267 100),Z3302⟩,⟨⟨(R u7 Z701 7),Z4040,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1505,(R Z2456 u64 64),Z3488⟩,⟨Z882,Z1620,(R u100 Z2683 100),Z3649⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3879,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),(R u7 Z1976 7),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z564,Z3974,Z564,Z564⟩,Z1412,Z2333,Z3327⟩,⟨⟨Z746,Z4077,Z746,Z746⟩,Z1525,Z2486,Z3521⟩,⟨Z925,(R u1 Z1647 1),(R (R u53 Z2725 53) u61 61),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3775,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1000,(R u100 Z1831 100),Z2797⟩,⟨⟨(R u1 Z370 1),Z3911,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1174,Z2128,Z3199⟩,⟨⟨Z633,Z4000,Z633,Z633⟩,Z1440,Z2382,Z3386⟩,⟨⟨Z792,(R Z4117 u106 106),Z792,Z792⟩,(R u27 Z1552 27),Z2583,Z3579⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3826,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u6 Z1060 6),Z1905,(R u53 Z2817 53)⟩,⟨⟨Z442,Z3935,Z442,Z442⟩,(R u57 Z1234 57),Z2223,Z3247⟩,⟨⟨(R u70 Z674 70),(R Z4023 u109 109),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1487,(R u107 Z2427 107),Z3434⟩,⟨⟨Z852,Z4150,Z852,Z852⟩,Z1589,(R Z2620 u59 59),Z3617⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3861,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1099 70),(R u70 Z1947 70),(R u56 Z2875 56)⟩,⟨⟨Z534,Z3954,Z534,Z534⟩,(R (R Z1320 u89 89) u122 122),Z2280,(R Z3311 u120 120)⟩,⟨⟨(R u71 Z714 71),Z4046,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1510,(R Z2461 u64 64),Z3496⟩,⟨Z894,Z1625,(R u100 Z2693 100),Z3665⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3883,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),(R u71 Z1993 71),Z3097⟩,⟨⟨Z574,Z3978,Z574,Z574⟩,Z1416,Z2337,Z3335⟩,⟨⟨Z755,Z4083,Z755,Z755⟩,Z1533,(R u57 Z2496 57),Z3539⟩,⟨(R Z945 u91 91),Z1693,(R u56 (R u53 Z2755 53) 56),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,Z952,(R Z1715 u36 36),(R u53 Z2760 53)⟩,⟨⟨(R u71 Z313 71),Z3897,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),Z2005,(R Z3103 u123 123)⟩,⟨⟨Z580,Z3983,Z580,Z580⟩,Z1421,Z2343,Z3352⟩,⟨⟨Z769,(R Z4091 u106 106),Z769,Z769⟩,Z1538,(R u57 (R u53 Z2505 53) 57),Z3563⟩⟩,⟨⟨⟨Z88,Z3783,Z88,Z88⟩,(R u53 Z1008 53),(R u100 Z1847 100),(R Z2804 u117 117)⟩,⟨⟨(R u1 Z385 1),(R Z3918 u106 106),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1194,(R (R Z2140 u41 41) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4009,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1476 u89 89) u125 125),Z2392,Z3410⟩,⟨⟨(R u1 Z804 1),(R Z4133 u109 109),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1564,(R (R Z2591 u113 113) u122 122),Z3598⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3832,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1071 6),(R u6 Z1918 6),Z2823⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3941,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,Z1277,(R u107 (R u100 Z2254 100) 107),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z686,Z4030,Z686,Z686⟩,Z1493,Z2439,Z3445⟩,⟨⟨Z863,Z4157,Z863,Z863⟩,(R (R Z1610 u28 28) u64 64),(R (R Z2644 u113 113) u123 123),Z3633⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3868,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1113 7),(R u7 Z1962 7),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R Z553 u28 28),Z3963,(R Z553 u28 28),(R Z553 u28 28)⟩,(R u27 Z1339 27),(R (R Z2299 u41 41) u61 61),Z3318⟩,⟨⟨(R u71 Z726 71),(R Z4054 u109 109),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1516,Z2469,Z3508⟩,⟨(R u27 Z903 27),Z1634,(R u53 Z2706 53),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z975 u28 28) u52 52),Z1746,(R u56 Z2765 56)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3902,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1158,(R u56 Z2019 56),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z596,Z3989,Z596,Z596⟩,(R Z1425 u91 91),Z2351,Z3375⟩,⟨⟨Z777,Z4096,Z777,Z777⟩,Z1543,Z2548,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1025 u5 5),(R u100 Z1851 100),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨Z425,Z3924,Z425,Z425⟩,(R u57 (R u27 Z1220 27) 57),(R u107 (R u105 Z2197 105) 107),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4013,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1480 u89 89) u125 125),(R Z2407 u43 43),Z3417⟩,⟨⟨(R u65 Z824 65),(R Z4139 u109 109),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1576,Z2607,Z3608⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3839,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),(R u6 Z1924 6),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u27 Z486 27),Z3945,(R u27 Z486 27),(R u27 Z486 27)⟩,(R (R Z1295 u28 28) u58 58),(R u107 (R u100 Z2258 100) 107),Z3296⟩,⟨⟨(R u7 Z695 7),Z4035,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1499,Z2446,Z3469⟩,⟨Z875,Z1614,Z2677,Z3642⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3876,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1122 7),(R u7 Z1971 7),Z3052⟩,⟨⟨Z558,Z3967,Z558,Z558⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2330,Z3323⟩,⟨⟨Z735,Z4060,Z735,Z735⟩,Z1520,Z2483,Z3515⟩,⟨(R u27 Z913 27),Z1638,(R (R u53 Z2721 53) u61 61),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3762,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z986,(R u107 Z1789 107),Z2770⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3906,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1168,(R u100 Z2042 100),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z609,(R Z3997 u109 109),Z609,Z609⟩,Z1434,(R (R Z2377 u106 106) u109 109),Z3382⟩,⟨⟨Z786,(R (R Z4114 u106 106) u109 109),Z786,Z786⟩,(R u27 Z1547 27),(R (R Z2563 u52 52) u58 58),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1053 u69 69) u117 117),(R u53 Z1869 53),(R u56 Z2813 56)⟩,⟨⟨Z434,Z3928,Z434,Z434⟩,(R u57 (R u27 Z1229 27) 57),(R u107 (R u105 Z2211 105) 107),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4018,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1484,Z2416,Z3427⟩,⟨⟨Z847,Z4145,Z847,Z847⟩,(R Z1585 u91 91),(R Z2617 u52 52),Z3614⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3858,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1091 70),(R u70 Z1940 70),(R u56 Z2862 56)⟩,⟨⟨Z527,Z3951,Z527,Z527⟩,(R (R Z1317 u89 89) u122 122),Z2268,Z3303⟩,⟨⟨(R u7 Z703 7),Z4041,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1506,(R Z2458 u64 64),Z3489⟩,⟨Z884,Z1621,(R u100 Z2687 100),Z3651⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3880,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),(R u7 Z1977 7),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59)⟩,⟨⟨Z565,Z3975,Z565,Z565⟩,Z1413,Z2334,Z3328⟩,⟨⟨Z749,(R Z4079 u106 106),Z749,Z749⟩,Z1526,Z2487,Z3524⟩,⟨Z928,(R u1 Z1650 1),(R (R u53 Z2726 53) u61 61),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3776,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1001,(R u100 Z1837 100),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u1 Z373 1),Z3912,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u56 Z1176 56),Z2130,Z3204⟩,⟨⟨(R u6 Z638 6),Z4001,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1445,Z2384,Z3388⟩,⟨⟨(R u1 Z795 1),(R Z4120 u106 106),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1553 27),Z2586,Z3589⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3827,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1063 6),(R u6 Z1909 6),(R u53 Z2818 53)⟩,⟨⟨Z443,Z3936,Z443,Z443⟩,(R u57 Z1235 57),Z2235,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4024,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1488,(R Z2432 u109 109),Z3437⟩,⟨⟨Z854,Z4151,Z854,Z854⟩,Z1590,Z2627,Z3618⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3862,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),(R u70 Z1949 70),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R Z548 u28 28),(R Z3957 u106 106),(R Z548 u28 28),(R Z548 u28 28)⟩,(R Z1321 u122 122),Z2285,(R Z3314 u120 120)⟩,⟨⟨(R u71 Z717 71),Z4047,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1511,Z2462,Z3498⟩,⟨Z896,Z1626,(R Z2695 u120 120),Z3668⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3884,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),(R u71 Z1994 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z575,Z3979,Z575,Z575⟩,Z1417,Z2339,Z3337⟩,⟨⟨Z758,Z4084,Z758,Z758⟩,Z1534,(R u57 Z2497 57),Z3543⟩,⟨(R Z948 u91 91),Z1698,(R u56 (R u53 Z2756 53) 56),Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,Z963,(R Z1716 u36 36),(R u53 Z2761 53)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3898,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1153 71),Z2011,(R Z3104 u122 122)⟩,⟨⟨Z584,Z3984,Z584,Z584⟩,(R Z1422 u91 91),Z2345,Z3353⟩,⟨⟨Z771,(R Z4093 u109 109),Z771,Z771⟩,(R u27 Z1539 27),(R u57 (R u53 Z2506 53) 57),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u53 Z1013 53),(R u100 Z1848 100),Z2806⟩,⟨⟨(R Z391 u41 41),(R Z3921 u109 109),(R Z391 u41 41),(R Z391 u41 41)⟩,Z1200,(R (R Z2141 u41 41) u58 58),(R Z3210 u122 122)⟩,⟨⟨(R u6 Z648 6),Z4010,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1477 u89 89) u125 125),Z2396,Z3412⟩,⟨⟨(R u1 Z806 1),(R Z4134 u109 109),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1569,(R (R Z2592 u113 113) u122 122),Z3599⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3833,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1073 6),(R u6 Z1920 6),Z2824⟩,⟨⟨Z474,Z3942,Z474,Z474⟩,(R (R Z1291 u28 28) u58 58),(R u107 Z2255 107),Z3291⟩,⟨⟨(R u7 Z688 7),Z4031,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1494,Z2440,Z3446⟩,⟨⟨Z866,Z4165,Z866,Z866⟩,(R Z1611 u64 64),(R (R Z2646 u113 113) u123 123),Z3635⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3873,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1116 7),(R u7 Z1965 7),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z554,Z3964,Z554,Z554⟩,(R (R u27 Z1343 27) u28 28),(R (R Z2301 u41 41) u61 61),Z3319⟩,⟨⟨(R u71 Z727 71),Z4055,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1517,Z2471,Z3509⟩,⟨Z905,Z1635,(R u53 Z2712 53),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z976 u28 28) u52 52),(R (R Z1768 u36 36) u43 43),(R u56 Z2766 56)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3903,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1163,(R u56 Z2025 56),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z599,Z3990,Z599,Z599⟩,(R Z1426 u91 91),Z2369,Z3376⟩,⟨⟨Z778,Z4099,Z778,Z778⟩,Z1544,Z2551,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3792,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,Z1857,(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨Z428,Z3925,Z428,Z428⟩,(R u57 Z1223 57),(R u107 (R u105 Z2198 105) 107),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z656,Z4014,Z656,Z656⟩,Z1481,(R u107 Z2413 107),Z3422⟩,⟨⟨(R u65 Z830 65),Z4140,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1581 u91 91),Z2610,Z3610⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3840,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1079,(R u6 Z1925 6),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R Z496 u43 43),Z3946,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1306,(R u107 Z2259 107),Z3297⟩,⟨⟨(R u7 Z697 7),(R Z4037 u106 106),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1500,Z2450,Z3470⟩,⟨Z876,Z1616,(R u100 Z2681 100),Z3644⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3877,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1124 7),(R u7 Z1973 7),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z559,Z3968,Z559,Z559⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2331,Z3325⟩,⟨⟨Z739,Z4061,Z739,Z739⟩,Z1522,Z2484,Z3517⟩,⟨(R u27 Z916 27),Z1639,(R (R u53 Z2722 53) u61 61),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3763,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z998,(R u100 Z1828 100),Z2771⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3907,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u56 Z1170 56),(R u100 Z2048 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R Z3998 u109 109),(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,Z1436,(R (R Z2378 u106 106) u109 109),Z3384⟩,⟨⟨Z787,(R Z4115 u106 106),Z787,Z787⟩,Z1549,(R (R Z2565 u52 52) u58 58),Z3577⟩⟩,⟨⟨⟨Z141,Z3806,Z141,Z141⟩,(R (R Z1054 u69 69) u117 117),(R Z1874 u5 5),(R u56 Z2814 56)⟩,⟨⟨Z437,Z3933,Z437,Z437⟩,(R u57 (R u27 Z1231 27) 57),(R u107 Z2214 107),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u70 Z670 70),Z4019,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1485,Z2418,Z3432⟩,⟨⟨Z849,Z4146,Z849,Z849⟩,(R Z1586 u91 91),(R (R Z2618 u52 52) u59 59),Z3615⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3859,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1093 70),(R u70 Z1944 70),(R u56 Z2863 56)⟩,⟨⟨Z528,Z3952,Z528,Z528⟩,(R (R Z1318 u89 89) u122 122),(R u100 Z2269 100),Z3306⟩,⟨⟨(R u7 Z704 7),Z4042,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1508,(R Z2459 u64 64),Z3491⟩,⟨Z886,Z1622,Z2688,Z3661⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3881,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),(R u7 Z1978 7),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z567,Z3976,Z567,Z567⟩,Z1414,Z2335,Z3331⟩,⟨⟨Z751,(R Z4081 u109 109),Z751,Z751⟩,Z1528,(R u57 Z2490 57),Z3528⟩,⟨Z931,(R u1 Z1653 1),Z2753,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3778,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1002,(R u100 Z1838 100),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R u1 Z376 1),Z3913,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u56 Z1178 56),Z2132,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u6 Z641 6),Z4002,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1450 u61 61),Z2385,Z3390⟩,⟨⟨(R u1 Z798 1),(R Z4121 u106 106),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1558,(R (R Z2588 u113 113) u122 122),Z3591⟩⟩,⟨⟨⟨Z188,Z3828,Z188,Z188⟩,(R u6 Z1065 6),(R u6 Z1912 6),(R u53 Z2819 53)⟩,⟨⟨Z446,Z3937,Z446,Z446⟩,Z1269,Z2236,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4025,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1490,Z2435,Z3439⟩,⟨⟨Z856,Z4152,Z856,Z856⟩,Z1595,(R (R Z2641 u113 113) u123 123),Z3619⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3863,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),(R u70 Z1950 70),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R Z550 u28 28),(R Z3958 u106 106),(R Z550 u28 28),(R Z550 u28 28)⟩,(R u27 Z1333 27),Z2291,(R Z3315 u120 120)⟩,⟨⟨(R u71 Z720 71),Z4049,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,Z2463,Z3500⟩,⟨Z898,Z1628,(R u53 Z2701 53),Z3670⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3885,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1146 71),(R u71 Z2002 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z577,Z3980,Z577,Z577⟩,Z1418,Z2340,Z3339⟩,⟨⟨Z760,Z4087,Z760,Z760⟩,(R u27 Z1535 27),(R u57 (R u53 Z2499 53) 57),Z3546⟩,⟨(R Z949 u91 91),Z1699,(R u56 (R u53 Z2757 53) 56),Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476231 ok2476231)
