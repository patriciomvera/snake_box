import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2474021 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1157563659344281792) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 131954281152576) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021021) (lf 51133398294557)) (node (node (lf 1187857) (lf 3342663) (lf 1187857) (lf 1187857)) (lf 129204361715875) (lf 5033746499) (lf 59930162520101)) (node (node (lf 6715326495144419672198) (lf 12214255623) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318524526761) (lf 129207314768067) (lf 62129722712109)) (node (node (lf 6375596059) (lf 131951596797976) (lf 6375596059) (lf 6375596059)) (lf 101717107974313) (lf 1744981) (lf 141303419363565))) (node (node (node (lf 73733) (lf 3244301) (lf 73733) (lf 73733)) (node (lf 127005875314855) (lf 128657088397396) (lf 127005875314855) (lf 127005875314855)) (lf 4362592315) (lf 53332690001999)) (node (node (lf 10134659219) (lf 3178861) (lf 10134659219) (lf 10134659219)) (lf 7315234853) (lf 55530505183301) (lf 16040927463)) (node (node (lf 7969714099905612644488) (lf 16107044871) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187619) (lf 13758980293) (lf 139104396091627)) (node (node (lf 53328528777241) (lf 16644374568) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184537) (lf 118761551593620) (lf 9445818464107209818288))) (node (node (node (lf 1122313) (lf 3162395) (lf 1122313) (lf 1122313)) (node (lf 31339370061833) (lf 131956025983066) (lf 31339370061833) (lf 31339370061833)) (lf 105015911309471) (lf 1008928926440472734)) (node (node (lf 86321931657363) (lf 12214255621) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 43435608825923) (lf 136905372803301)) (node (node (lf 120407060603027) (lf 1187912) (lf 120407060603027) (lf 120407060603027)) (lf 252230719546621972) (lf 16040730831) (lf 9298240007368016167084)) (node (node (lf 1335331) (lf 105565330604086) (lf 1335331) (lf 1335331)) (lf 103916399583387) (lf 136904298930389) (lf 17249018041))) (node (node (node (lf 647185) (lf 3162411) (lf 647185) (lf 647185)) (node (lf 32438747504683) (lf 2031846) (lf 32438747504683) (lf 32438747504683)) (lf 106115691389089) (lf 123709622460577)) (node (node (lf 30238247673875) (lf 1884165) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 1663051) (lf 495455339820105770)) (node (node (lf 4093878293) (lf 2031633) (lf 4093878293) (lf 4093878293)) (lf 12819308727) (lf 101553310987325458780586000) (lf 132507192058063)) (node (node (lf 55528894275619) (lf 119859250413626) (lf 55528894275619) (lf 55528894275619)) (lf 35738221977645) (lf 423388948615217178) (lf 17181941996)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 14362001480) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472877) (lf 68725987057749)) (node (node (lf 663569) (lf 3178833) (lf 663569) (lf 663569)) (lf 1053937981860438178) (lf 3615931174303144902723) (lf 468429893160960036)) (node (node (lf 7896026205551422750854) (lf 12886007872) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132503030849705) (lf 5436448843) (lf 68726792478797)) (node (node (lf 14966595743) (lf 100066832859176) (lf 14966595743) (lf 14966595743)) (lf 106115288719513) (lf 51132995510293) (lf 132507192074417))) (node (node (node (lf 1122437) (lf 3162383) (lf 1122437) (lf 1122437)) (node (lf 8486322021408760414342) (lf 119861129461846) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 4362592287) (lf 6510338079)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (lf 11611234469) (lf 97926681079912863791333380) (lf 1908841)) (node (node (lf 7969822190145161560200) (lf 16912449543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405331) (lf 15906480325) (lf 130307900350669)) (node (node (lf 87046200935750735069642768) (lf 105565196386356) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9150449853405433495704) (lf 51682885648406) (lf 811059))) (node (node (node (lf 684626317392527492) (lf 3178785) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3837174995301750308872) (lf 15436873824) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 864796144030826654) (lf 53332555735073)) (node (node (lf 117108525670547) (lf 12885991488) (lf 117108525670547) (lf 117108525670547)) (lf 7449468971) (lf 12027628456416746422278) (lf 1117024664621465828)) (node (node (lf 120409073901723) (lf 14362484822) (lf 120409073901723) (lf 120409073901723)) (lf 101716973625493) (lf 14966972615) (lf 9298240007367613317292)) (node (node (lf 2886000675) (lf 119858981978166) (lf 2886000675) (lf 2886000675)) (lf 103366643761306) (lf 1117015867454570708) (lf 141303956185305))) (node (node (node (lf 647215) (lf 3211569) (lf 647215) (lf 647215)) (node (lf 32438747488291) (lf 138554169589866) (lf 32438747488291) (lf 32438747488291)) (lf 141300197728433) (lf 1153045214564843680)) (node (node (lf 47832447000599) (lf 16107217008) (lf 47832447000599) (lf 47832447000599)) (lf 26941189365801) (lf 58829979639883) (lf 131407546245323)) (node (node (lf 10537361557) (lf 98966247473176) (lf 10537361557) (lf 10537361557)) (lf 35737953558581) (lf 1008921229322190992) (lf 1080995317913796814)) (node (node (lf 55528894341157) (lf 128655343566906) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311901) (lf 14899962058) (lf 140754468831420)))) (node (node (node (node (lf 1204359) (lf 3227907) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 16107044936) (lf 30239724199971) (lf 30239724199971)) (lf 7084401006900703232156) (lf 68725718556749)) (node (node (lf 1712273) (lf 3277149) (lf 1712273) (lf 1712273)) (lf 3288703019) (lf 111063963566275) (lf 130307766132901)) (node (node (lf 252215324504653832) (lf 14362402902) (lf 252215324504653832) (lf 252215324504653832)) (lf 132504104607917) (lf 5436448837) (lf 62129722662957)) (node (node (lf 12819095703) (lf 116559507521576) (lf 12819095703) (lf 12819095703)) (lf 106115288703145) (lf 46734747664404) (lf 141303419347153))) (node (node (node (lf 73735) (lf 3178773) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 128657222615126) (lf 26940786663461) (lf 26940786663461)) (lf 4228309039) (lf 6376054815)) (node (node (lf 46732801122323) (lf 1089553) (lf 46732801122323) (lf 46732801122323)) (lf 12685025453) (lf 125908377182403) (lf 62129453998121)) (node (node (lf 50031738740763) (lf 11275477032) (lf 50031738740763) (lf 50031738740763)) (lf 31339638579221) (lf 5436465223) (lf 139104396091621)) (node (node (lf 123708011454623) (lf 123157382692916) (lf 123708011454623) (lf 123708011454623)) (lf 32439015923739) (lf 14967054551) (lf 2040023))) (node (node (node (lf 9887797121271134814212) (lf 3178789) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289417) (lf 138553498501216) (lf 128104984289417) (lf 128104984289417)) (lf 292768064666533936) (lf 53332622835744)) (node (node (lf 117110136316053) (lf 14362001413) (lf 117110136316053) (lf 117110136316053)) (lf 11879702699) (lf 1035945575395639430) (lf 1117024664621449384)) (node (node (lf 1286173) (lf 15033573472) (lf 1286173) (lf 1286173)) (lf 101167217803412) (lf 1712209) (lf 62129856929839)) (node (node (lf 3615787041520735256611) (lf 128655075131446) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738222026797) (lf 1794139) (lf 1153058409375531192))) (node (node (node (lf 1695889) (lf 3277113) (lf 1695889) (lf 1695889)) (lf 10994520702001000833058) (lf 9445602264933595545760) (lf 6778806339)) (node (node (lf 84022336846697872777953286) (lf 16912523388) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 62126769446959) (lf 120410416455883) (lf 130857723322538)) (node (node (lf 12684861589) (lf 10201137176) (lf 12684861589) (lf 12684861589)) (lf 35737953558553) (lf 6107603027) (lf 1076488969238724782)) (node (node (lf 99517145063587) (lf 12885491776) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187765) (lf 14698496154) (lf 141304224686305)))) (node (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 119860995244116) (lf 100616656707747) (lf 100616656707747)) (lf 9298010295745849426076) (lf 105181121517887267174711324)) (node (node (lf 3422724115) (lf 3228003) (lf 3422724115) (lf 3422724115)) (lf 3288703013) (lf 46734412128323) (lf 129757943210148)) (node (node (lf 119307280490633) (lf 15301927012) (lf 119307280490633) (lf 119307280490633)) (lf 8855301943827497320592) (lf 7315497029) (lf 68726792429613)) (node (node (lf 1318945) (lf 125355600674856) (lf 1318945) (lf 1318945)) (lf 136901614280873) (lf 14497259716) (lf 132506789224625))) (node (node (node (lf 1122439) (lf 3326229) (lf 1122439) (lf 1122439)) (node (lf 31339370061861) (lf 123159932829786) (lf 31339370061861) (lf 31339370061861)) (lf 106115691405471) (lf 123710025162959)) (node (node (lf 46732801187861) (lf 11274616837) (lf 46732801187861) (lf 46732801187861)) (lf 15906349229) (lf 1026937276495052932) (lf 128108608659625)) (node (node (lf 87421711769747) (lf 12215001142) (lf 87421711769747) (lf 87421711769747)) (lf 33538930286629) (lf 4058707078566841499718) (lf 139104396091565)) (node (node (lf 123708011454617) (lf 131953475846196) (lf 123708011454617) (lf 123708011454617)) (lf 270248416591036442) (lf 119311441764505) (lf 1761463))) (node (node (node (lf 1679533) (lf 3162407) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 16644866148) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 292766964886405152) (lf 123710025179297)) (node (node (lf 7822230218758660702340) (lf 15033171973) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11745452199) (lf 57729796874309) (lf 59930565173323)) (node (node (lf 6241361947) (lf 1884305) (lf 6241361947) (lf 6241361947)) (lf 279253966913945638) (lf 53331750395977) (lf 7449960495)) (node (node (lf 93469629776035) (lf 105565599039546) (lf 93469629776035) (lf 93469629776035)) (lf 33539064504349) (lf 51133398212635) (lf 8389492796))) (node (node (node (lf 1433759) (lf 3227973) (lf 1433759) (lf 1433759)) (lf 102815948431523) (lf 1597507) (lf 13060772240729089523746)) (node (node (lf 118207768879251) (lf 11274616839) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446953) (lf 129207314784459) (lf 1941613)) (node (node (lf 2214846487) (lf 123155503644696) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 5839151171) (lf 508967238280806448)) (node (node (lf 125906229436579) (lf 123158187999296) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665325) (lf 68725987057755) (lf 141303956250817))))) (node (node (node (node (node (lf 286739) (lf 1157563659344150720) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 16644571200) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557138605) (lf 68725718605901)) (node (node (lf 139273) (lf 3162443) (lf 139273) (lf 139273)) (lf 129205167055019) (lf 5570617411) (lf 55531981545509)) (node (node (lf 7895918115861830975622) (lf 12214919222) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751783085) (lf 981897982156300482) (lf 68726792478821)) (node (node (lf 10805829787) (lf 16644243480) (lf 10805829787) (lf 10805829787)) (lf 101717107974297) (lf 51132995625029) (lf 132507192107217))) (node (node (node (lf 172037) (lf 3260685) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 131955623329876) (lf 127005338427555) (lf 127005338427555)) (lf 35738356211743) (lf 6510338135)) (node (node (lf 10403094675) (lf 3309933) (lf 10403094675) (lf 10403094675)) (lf 7315365933) (lf 55531042054213) (lf 15638257863)) (node (node (lf 7969822190145161576596) (lf 16107233392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3557187603) (lf 15906480331) (lf 132507057873101)) (node (node (lf 53330676293661) (lf 138549740404776) (lf 53330676293661) (lf 53330676293661)) (lf 136901614182553) (lf 1761367) (lf 9445818464106941382832))) (node (node (node (lf 40134926082057) (lf 3195163) (lf 40134926082057) (lf 40134926082057)) (node (lf 2066251531580122365960) (lf 16644784218) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 864796144299327662) (lf 1004422578034032798)) (node (node (lf 99516071190675) (lf 12214902838) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 47833655337027) (lf 132506789388457)) (node (node (lf 120409073885339) (lf 14227767313) (lf 120409073885339) (lf 120409073885339)) (lf 270245118056103956) (lf 13893198023) (lf 8855504637150434525356)) (node (node (lf 2617548835) (lf 12214403126) (lf 2617548835) (lf 2617548835)) (lf 105015911211163) (lf 123709622493337) (lf 16712016089))) (node (node (node (lf 253959) (lf 3260715) (lf 253959) (lf 253959)) (node (lf 58827026571307) (lf 16913318012) (lf 58827026571307) (lf 58827026571307)) (lf 141300197744825) (lf 1153045214564909264)) (node (node (lf 47830433718291) (lf 1884293) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 43435877294147) (lf 495455339819909162)) (node (node (lf 6241361941) (lf 2031761) (lf 6241361941) (lf 6241361941)) (lf 12819292327) (lf 101553901283135817486237712) (lf 132507192058031)) (node (node (lf 29140078370853) (lf 123157785346106) (lf 29140078370853) (lf 29140078370853)) (lf 35738221977629) (lf 414381199000682522) (lf 140754468831420)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 15301640264) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 53332555767837)) (node (node (lf 1187977) (lf 3211601) (lf 1187977) (lf 1187977)) (lf 1053944579064430763) (lf 13356277955) (lf 486444291670442020)) (node (node (lf 1253401) (lf 1105992) (lf 1253401) (lf 1253401)) (lf 132504104607919) (lf 5167996997) (lf 68726792478765)) (node (node (lf 10671579287) (lf 102265856147496) (lf 10671579287) (lf 10671579287)) (lf 136902151184567) (lf 50583239802948) (lf 132507191877809))) (node (node (node (lf 1220741) (lf 3211535) (lf 1220741) (lf 1220741)) (node (lf 8486322024707362447494) (lf 123159664394326) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4228341815) (lf 6376087639)) (node (node (lf 29138736029715) (lf 3187075) (lf 29138736029715) (lf 29138736029715)) (lf 12684992683) (lf 97926681115943859833552900) (lf 62129454227529)) (node (node (lf 1269787) (lf 16912539772) (lf 1269787) (lf 1269787)) (lf 3959840803) (lf 1062963875027697860) (lf 130307900350637)) (node (node (lf 87046201075363972919820304) (lf 116560312827956) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1531963) (lf 51682885550102) (lf 679987))) (node (node (node (lf 756683911430455428) (lf 3211553) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447402149) (lf 128657893703776) (lf 128104447402149) (lf 128104447402149)) (lf 860289795624386718) (lf 53332622934096)) (node (node (lf 117110136283283) (lf 1089608) (lf 117110136283283) (lf 117110136283283)) (lf 4228243495) (lf 127007486173379) (lf 1080992019110461608)) (node (node (lf 120409073868947) (lf 14630469649) (lf 120409073868947) (lf 120409073868947)) (lf 103915996881045) (lf 16040714439) (lf 1957999)) (node (node (lf 3422871587) (lf 123157516910646) (lf 3422871587) (lf 3422871587)) (lf 104466155389082) (lf 1008925627905638552) (lf 141303956185273))) (node (node (node (lf 9961593105864873607174) (lf 3244337) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827026554915) (lf 16644964464) (lf 58827026554915) (lf 58827026554915)) (lf 141300197695649) (lf 9445746397715736690848)) (node (node (lf 30238650327059) (lf 2031621) (lf 30238650327059) (lf 30238650327059)) (lf 62125695688749) (lf 58829979607107) (lf 130307900137643)) (node (node (lf 12684861595) (lf 100065759117336) (lf 12684861595) (lf 12684861595)) (lf 31339772813353) (lf 1080978823360118928) (lf 1080995317913796782)) (node (node (lf 88253503491431971867082756) (lf 131953878499386) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570810925) (lf 122060489179290) (lf 141304224751857)))) (node (node (node (node (lf 1335431) (lf 3260675) (lf 1335431) (lf 1335431)) (node (lf 10846892702916925472774) (lf 2031688) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 9298023808194401697964) (lf 68725718556701)) (node (node (lf 1204243) (lf 3342685) (lf 1204243) (lf 1204243)) (lf 3020251173) (lf 1613893) (lf 128108474179749)) (node (node (lf 252219172996694024) (lf 14630469639) (lf 252219172996694024) (lf 252219172996694024)) (lf 132504104607913) (lf 6241787981) (lf 68727060930637)) (node (node (lf 14966579351) (lf 117659019165736) (lf 14966579351) (lf 14966579351)) (lf 106115288703129) (lf 414377900465750036) (lf 132507057660081))) (node (node (node (lf 188423) (lf 3195157) (lf 188423) (lf 188423)) (node (lf 31338833174565) (lf 131955757547606) (lf 31338833174565) (lf 31338833174565)) (lf 4228309023) (lf 123710025195735)) (node (node (lf 29139004497941) (lf 1187973) (lf 29139004497941) (lf 29139004497941)) (lf 15906250925) (lf 125908377247941) (lf 1621357445551554600)) (node (node (lf 50031738707987) (lf 12080021521) (lf 50031738707987) (lf 50031738707987)) (lf 33538661834789) (lf 6376005711) (lf 132507057823949)) (node (node (lf 106113677893785) (lf 125356405981236) (lf 106113677893785) (lf 106113677893785)) (lf 279256166205636650) (lf 14967038103) (lf 2039991))) (node (node (node (lf 1286289) (lf 3195173) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 15436906596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 292768064666533920) (lf 53332488618016)) (node (node (lf 117110136348821) (lf 14362386518) (lf 117110136348821) (lf 117110136348821)) (lf 11879702695) (lf 1035945575865442438) (lf 1925227)) (node (node (lf 2214830107) (lf 15301640209) (lf 2214830107) (lf 2214830107)) (lf 103366241058964) (lf 53331750412361) (lf 7584211023)) (node (node (lf 11208532131) (lf 131953610063926) (lf 11208532131) (lf 11208532131)) (lf 35738222026781) (lf 52233044189211) (lf 2072701))) (node (node (node (lf 1302663) (lf 3277117) (lf 1302663) (lf 1302663)) (lf 10994736874783114616866) (lf 9445602264933595480224) (lf 6778806307)) (node (node (lf 84023517438318590189256710) (lf 1187847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416605737) (lf 129206509478091) (lf 1071986469458493610)) (node (node (lf 846764701413228692) (lf 116558433779736) (lf 846764701413228692) (lf 846764701413228692)) (lf 31339772715033) (lf 5704933443) (lf 1974385)) (node (node (lf 125905424130211) (lf 116561118134336) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187757) (lf 122060489179290) (lf 141304224686273)))) (node (node (node (node (lf 1597603) (lf 3211529) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 123159530176596) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808193998979228) (lf 1826911)) (node (node (lf 5570207763) (lf 3309923) (lf 5570207763) (lf 5570207763)) (lf 4094042157) (lf 55530505150531) (lf 127558718357668)) (node (node (lf 119309428007061) (lf 1884167) (lf 119309428007061) (lf 119309428007061)) (lf 8855301943827363070096) (lf 7315628109) (lf 110016382146554406048989228)) (node (node (lf 35736342749209) (lf 15436415016) (lf 35736342749209) (lf 35736342749209)) (lf 136901614280857) (lf 14497259668) (lf 9445818464107210014928))) (node (node (node (lf 1237127) (lf 3162391) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 125358956118106) (lf 26940786647049) (lf 26940786647049)) (lf 106115691372719) (lf 123710025162911)) (node (node (lf 83417800140907063963435012) (lf 11275378728) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8707709976289488486564) (lf 8412670172895966150788) (lf 136905372803303)) (node (node (lf 102815008792731) (lf 12483436602) (lf 102815008792731) (lf 102815008792731)) (lf 33538930286613) (lf 14027448523) (lf 139104127590605)) (node (node (lf 7084274890716363292816) (lf 16644472884) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 279255615845777434) (lf 136904298930391) (lf 136354878636214))) (node (node (node (lf 918828892453732484) (lf 3211559) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 138553766936676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421881) (lf 141302345490641)) (node (node (lf 7822230220957683957892) (lf 15033475168) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226795) (lf 360328107062231048) (lf 59930565173291)) (node (node (lf 2214830101) (lf 15704662122) (lf 2214830101) (lf 2214830101)) (lf 279253966913945622) (lf 62127843418185) (lf 132507192090855)) (node (node (lf 1351717) (lf 12482838586) (lf 1351717) (lf 1351717)) (lf 68723570860085) (lf 50033349713947) (lf 8389361724))) (node (node (node (lf 1695903) (lf 3342661) (lf 1695903) (lf 1695903)) (lf 129204227498147) (lf 4765294659) (lf 1876069)) (node (node (lf 100615985504407) (lf 11275395112) (lf 100615985504407) (lf 100615985504407)) (lf 91880723694654925561987088) (lf 120410416439491) (lf 62129722712165)) (node (node (lf 4228128799) (lf 125354526933016) (lf 4228128799) (lf 4228128799)) (lf 35737953443865) (lf 5839151123) (lf 508967238012370992)) (node (node (lf 99517413531813) (lf 125357211287616) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 53332555816989) (lf 141303956119745))))) (node (node (node (node (node (lf 548883) (lf 1157563658807279808) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 138551351017536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138589) (lf 68725718605853)) (node (node (lf 270353) (lf 3244363) (lf 270353) (lf 270353)) (lf 129205167022243) (lf 6644359235) (lf 486445941139456068)) (node (node (lf 7896026202252887867526) (lf 12483354682) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 132503030849709) (lf 1053955576194228418) (lf 59930565189709)) (node (node (lf 10805829783) (lf 138548666662936) (lf 10805829783) (lf 10805829783)) (lf 136901614297269) (lf 51132995624981) (lf 141303419363561))) (node (node (node (lf 303109) (lf 3293453) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 16644735060) (lf 127005875298467) (lf 127005875298467)) (lf 4362592311) (lf 53332690001951)) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (lf 3984766962290204688420) (lf 55531042086981) (lf 15638257831)) (node (node (lf 7969822186296669536392) (lf 2031623) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959873587) (lf 14027432133) (lf 132507057873069)) (node (node (lf 53330676293657) (lf 100067638165556) (lf 53330676293657) (lf 53330676293657)) (lf 7084382990303170461848) (lf 52232641470487) (lf 9445818463007429755056))) (node (node (node (lf 79790579942186610048679940) (lf 3244315) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3837174991453258285064) (lf 138553095848026) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 864796144299327646) (lf 1843297)) (node (node (lf 117108257235091) (lf 12483338298) (lf 117108257235091) (lf 117108257235091)) (lf 3154468903) (lf 47834058006599) (lf 136904835899561)) (node (node (lf 102815008776339) (lf 14228267092) (lf 102815008776339) (lf 102815008776339)) (lf 270246767524872212) (lf 14966972619) (lf 9298240007368015970476)) (node (node (lf 2885984291) (lf 116560447045686) (lf 2885984291) (lf 2885984291)) (lf 104466222637226) (lf 136903762026649) (lf 16712016057))) (node (node (node (lf 385055) (lf 3309867) (lf 385055) (lf 385055)) (node (lf 32438613270563) (lf 131957099724906) (lf 32438613270563) (lf 32438613270563)) (lf 106115691323553) (lf 1013431976446263456)) (node (node (lf 30238650343447) (lf 15704563818) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 58829174317131) (lf 486447590205374506)) (node (node (lf 6241624093) (lf 16912449553) (lf 6241624093) (lf 6241624093)) (lf 855785096552431766) (lf 132506252353743) (lf 131407411994831)) (node (node (lf 55528357437477) (lf 125356808634426) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311925) (lf 423388398255423514) (lf 17181941948)))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 1884232) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971885) (lf 68725987057741)) (node (node (lf 1319057) (lf 3342673) (lf 1319057) (lf 1319057)) (lf 1053944578930204834) (lf 13624713411) (lf 486445941139210276)) (node (node (lf 18143619768341) (lf 14228185172) (lf 18143619768341) (lf 18143619768341)) (lf 106114751766697) (lf 6241755211) (lf 68727060930661)) (node (node (lf 12819095707) (lf 105564391079976) (lf 12819095707) (lf 12819095707)) (lf 136901614297257) (lf 414377900465750036) (lf 141303419347177))) (node (node (node (lf 1351813) (lf 3244303) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 125358687682646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4228341807) (lf 6376087631)) (node (node (lf 46730922074131) (lf 3219847) (lf 46730922074131) (lf 46730922074131)) (lf 15906218155) (lf 117111747289283) (lf 62129454227497)) (node (node (lf 32437673631771) (lf 10201735192) (lf 32437673631771) (lf 32437673631771)) (lf 3959840787) (lf 1695823) (lf 139104127639757)) (node (node (lf 106113677910169) (lf 117659824472116) (lf 106113677910169) (lf 106113677910169)) (lf 33539064487979) (lf 423386199232135190) (lf 6577340466))) (node (node (node (lf 630789) (lf 3244321) (lf 630789) (lf 630789)) (node (lf 128104984289445) (lf 131956428636256) (lf 128104984289445) (lf 128104984289445)) (lf 1581121) (lf 53332622934048)) (node (node (lf 99516339658901) (lf 14227767301) (lf 99516339658901) (lf 99516339658901)) (lf 7449468967) (lf 127008023044291) (lf 1117020816129425576)) (node (node (lf 837756402579759250) (lf 14630920282) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366442524836) (lf 16040845519) (lf 7584211051)) (node (node (lf 6644097059) (lf 125356540198966) (lf 6644097059) (lf 6644097059)) (lf 1548349) (lf 1117012018962530456) (lf 141303956054201))) (node (node (node (lf 1302673) (lf 3260721) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 138554572243056) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 1153045214162190496)) (node (node (lf 47832446984211) (lf 2031749) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622121) (lf 12175256455500821782594) (lf 131407411765419)) (node (node (lf 10805813397) (lf 102264782405656) (lf 10805813397) (lf 10805813397)) (lf 31339772813337) (lf 1080987069898670224) (lf 1080995317913600174)) (node (node (lf 88255274378863047984037892) (lf 16644522042) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570810909) (lf 14899962010) (lf 141304224751841)))) (node (node (node (node (lf 1597575) (lf 3293443) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 16912449608) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9298023808194401697948) (lf 105180088500219139439820828)) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (lf 4094009387) (lf 46734143692867) (lf 130307497435301)) (node (node (lf 252219172996677640) (lf 15033491552) (lf 252219172996677640) (lf 252219172996677640)) (lf 7084346957107568115856) (lf 7315529805) (lf 68727060930605)) (node (node (lf 14966841503) (lf 119858042454056) (lf 14966841503) (lf 14966841503)) (lf 136902151184565) (lf 50583239688212) (lf 141303419314385))) (node (node (node (lf 319495) (lf 3227925) (lf 319495) (lf 319495)) (node (lf 57727112241189) (lf 16644751446) (lf 57727112241189) (lf 57727112241189)) (lf 106115691405495) (lf 123710025195727)) (node (node (lf 46731190542357) (lf 10200743941) (lf 46731190542357) (lf 46731190542357)) (lf 12684992677) (lf 954875284410613892) (lf 132506789404901)) (node (node (lf 10404224882845128286226) (lf 12080783412) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661834773) (lf 5302214727) (lf 132507057823917)) (node (node (lf 123705863938201) (lf 15436513332) (lf 123705863938201) (lf 123705863938201)) (lf 279256166205636634) (lf 123709622509781) (lf 1892567))) (node (node (node (lf 1417373) (lf 3227941) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 128658162139236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 292768064666468384) (lf 123710025179345)) (node (node (lf 6641530511650192507012) (lf 14630469637) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819243183) (lf 44535120453701) (lf 61030211084363)) (node (node (lf 1946378261) (lf 15302008932) (lf 1946378261) (lf 1946378261)) (lf 846777897163456660) (lf 62127843434569) (lf 7584210991)) (node (node (lf 11476967587) (lf 16644489270) (lf 11476967587) (lf 11476967587)) (lf 68723839311931) (lf 51133398278219) (lf 68726792364093))) (node (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (lf 102816082665643) (lf 9445602264933327044768) (lf 7181459523)) (node (node (lf 87421443301523) (lf 1187975) (lf 87421443301523) (lf 87421443301523)) (lf 62125695672361) (lf 120410282221763) (lf 129758144315562)) (node (node (lf 1302559) (lf 117657945423896) (lf 1302559) (lf 1302559)) (lf 35737953542185) (lf 5704933395) (lf 508967238281003088)) (node (node (lf 99517413499043) (lf 117660629778496) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187741) (lf 53332555817045) (lf 141304224555201)))) (node (node (node (node (lf 873787397950718084) (lf 3178765) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 125358553464916) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 53332690034775)) (node (node (lf 1812127763) (lf 3342691) (lf 1812127763) (lf 1812127763)) (lf 7315267629) (lf 55531042021443) (lf 129757741613220)) (node (node (lf 119309428072601) (lf 1884295) (lf 119309428072601) (lf 119309428072601)) (lf 3691421747) (lf 3984911095072614334532) (lf 110016824881924623227781164)) (node (node (lf 53328528793625) (lf 128654135607336) (lf 53328528793625) (lf 53328528793625)) (lf 106115288604825) (lf 118761551593620) (lf 9445818464107210014896))) (node (node (node (lf 1368199) (lf 3211543) (lf 1368199) (lf 1368199)) (node (lf 31338833158153) (lf 15436824666) (lf 31338833158153) (lf 31338833158153)) (lf 106115691372703) (lf 122610245099727)) (node (node (lf 83418980732527781374738436) (lf 12080021509) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1433647) (lf 1026937276964839556) (lf 132506789404841)) (node (node (lf 120407194837147) (lf 12885426193) (lf 120407194837147) (lf 120407194837147)) (lf 270246767524986916) (lf 14027448519) (lf 139104127590573)) (node (node (lf 8264866511433774596240) (lf 138550545711156) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105016045559979) (lf 123709622509721) (lf 17249018089))) (node (node (node (lf 253969) (lf 3227943) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 15705358442) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744829) (lf 123710025113761)) (node (node (lf 7822230220957885309060) (lf 15301640197) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040452267) (lf 468418346611163144) (lf 59930564976683)) (node (node (lf 4093911069) (lf 16107044881) (lf 4093911069) (lf 4093911069)) (lf 252231819058266134) (lf 62128917192781) (lf 132507192090831)) (node (node (lf 29139809902627) (lf 116560715481146) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860077) (lf 423388948615282762) (lf 68726725247036))) (node (node (node (lf 1695919) (lf 3162439) (lf 1695919) (lf 1695919)) (lf 129205167038635) (lf 5570601027) (lf 57731139264549)) (node (node (lf 118209782161559) (lf 12080021511) (lf 118209782161559) (lf 118209782161559)) (lf 91882494582086001678942224) (lf 129206509461699) (lf 68727060930667)) (node (node (lf 2080595991) (lf 15436283928) (lf 2080595991) (lf 2080595991)) (lf 11511056563710617518104) (lf 6107586627) (lf 508966138500743216)) (node (node (lf 125905692598437) (lf 15436611648) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021045) (lf 51133398294605) (lf 141303419248833))))) (node (node (node (node (node (lf 548899) (lf 1157561459784024256) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 14227767368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472885) (lf 53332555767885)) (node (node (lf 401425) (lf 3342667) (lf 401425) (lf 401425)) (lf 837765199746654370) (lf 6644392003) (lf 486445941139456036)) (node (node (lf 7896026205551489900678) (lf 12885426183) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106114751783081) (lf 1679437) (lf 59930565189677)) (node (node (lf 12819112095) (lf 98967321215016) (lf 12819112095) (lf 12819112095)) (lf 106115288719529) (lf 46734814781461) (lf 132507192074449))) (node (node (node (lf 565253) (lf 3326221) (lf 565253) (lf 565253)) (node (lf 6715398561535624495238) (lf 138552693194836) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4362592303) (lf 6510338127)) (node (node (lf 84672462880915) (lf 3285391) (lf 84672462880915) (lf 84672462880915)) (lf 11879686315) (lf 97926090784102505085681668) (lf 1071984270166769830)) (node (node (lf 7969822190145161576584) (lf 2031751) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3691405347) (lf 15906513101) (lf 139104127639781)) (node (node (lf 87045020344130017658339344) (lf 102266661453876) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9150449853405433594024) (lf 51682885648454) (lf 811091))) (node (node (node (lf 79791760533807327459983364) (lf 3277083) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3837174995301750325256) (lf 125359358771296) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 864796144299262110) (lf 53332690051105)) (node (node (lf 99516339626131) (lf 12885426181) (lf 99516339626131) (lf 99516339626131)) (lf 4228243499) (lf 47834057990211) (lf 136905372803241)) (node (node (lf 120407194820755) (lf 14362001425) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447573) (lf 16040714443) (lf 9298226494919463764140)) (node (node (lf 6644080675) (lf 117659958689846) (lf 6644080675) (lf 6644080675)) (lf 104466222637210) (lf 136904298930329) (lf 16711884985))) (node (node (node (lf 647199) (lf 3178801) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 16644915306) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744817) (lf 1153045214564909216)) (node (node (lf 47830836387863) (lf 16107044869) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 58829979623499) (lf 495454789460115498)) (node (node (lf 10805813403) (lf 92369177608216) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 132506252353741) (lf 131407411994799)) (node (node (lf 55528894308389) (lf 15436562490) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311917) (lf 122610245001371) (lf 16980476092)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 15704342600) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971869) (lf 68725987057693)) (node (node (lf 1450129) (lf 3178845) (lf 1450129) (lf 1450129)) (lf 1417261) (lf 13624729795) (lf 130307766132933)) (node (node (lf 31337759301653) (lf 14362001415) (lf 31337759301653) (lf 31337759301653)) (lf 132503030833321) (lf 7315497035) (lf 62129722662989)) (node (node (lf 14966579355) (lf 11274879016) (lf 14966579355) (lf 14966579355)) (lf 136901614297241) (lf 50583239802900) (lf 132507057856721))) (node (node (node (lf 1613957) (lf 3260687) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 15436791894) (lf 1384489) (lf 1384489)) (lf 4228341791) (lf 6376054863)) (node (node (lf 29139004465171) (lf 1089543) (lf 29139004465171) (lf 29139004465171)) (lf 11879686309) (lf 125907840311491) (lf 57731139051561)) (node (node (lf 50031738724379) (lf 11274616849) (lf 50031738724379) (lf 50031738724379)) (lf 1482805) (lf 5436465227) (lf 139104127639725)) (node (node (lf 123705863954585) (lf 119858847760436) (lf 123705863954585) (lf 123705863954585)) (lf 33539064422427) (lf 122610110881991) (lf 2040039))) (node (node (node (lf 630829) (lf 3277089) (lf 630829) (lf 630829)) (node (lf 128105521225897) (lf 16644833376) (lf 128105521225897) (lf 128105521225897)) (lf 35738221944865) (lf 436900847076114464)) (node (node (lf 117108525703317) (lf 14228168788) (lf 117108525703317) (lf 117108525703317)) (lf 7449600047) (lf 963883583311200390) (lf 1117024664621465768)) (node (node (lf 981871590655615122) (lf 15033171985) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366442524820) (lf 8781650092566125297862) (lf 62129856929871)) (node (node (lf 6644129827) (lf 15436529718) (lf 6644129827) (lf 6644129827)) (lf 35738222026805) (lf 1117015867454570648) (lf 136904835801273))) (node (node (node (lf 1433745) (lf 3309873) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 16913465468) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 7181475939)) (node (node (lf 47832447049751) (lf 16912449541) (lf 47832447049751) (lf 47832447049751)) (lf 62125695688745) (lf 12175328513094859710530) (lf 130857723322570)) (node (node (lf 12684894365) (lf 105563317338136) (lf 12684894365) (lf 12684894365)) (lf 35737953558569) (lf 5839167571) (lf 1080995317645164718)) (node (node (lf 95119098552483) (lf 138550948364346) (lf 95119098552483) (lf 95119098552483)) (lf 95507501207548606221221916) (lf 122060489179290) (lf 141304224751809)))) (node (node (node (node (lf 1335443) (lf 3326211) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 117661971955796) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401632412) (lf 105181121531399715726917660)) (node (node (lf 1812111379) (lf 3162467) (lf 1812111379) (lf 1812111379)) (lf 7315234859) (lf 55530236715075) (lf 129757943210180)) (node (node (lf 119307817394325) (lf 15301640199) (lf 119307817394325) (lf 119307817394325)) (lf 8855234388183685070992) (lf 6241755205) (lf 68726792429645)) (node (node (lf 8191210140627843104918) (lf 123156577386536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101716973658265) (lf 119311307415701) (lf 141303419314353))) (node (node (node (lf 581639) (lf 3277077) (lf 581639) (lf 581639)) (node (lf 31339370061863) (lf 138552827412566) (lf 31339370061863) (lf 31339370061863)) (lf 106115691405487) (lf 123710025195679)) (node (node (lf 46732801155093) (lf 10201636888) (lf 46732801155093) (lf 46732801155093)) (lf 15906218149) (lf 1026932878448541828) (lf 136904835916005)) (node (node (lf 10404368998033204142098) (lf 12214255633) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 29140480991253) (lf 7449731143) (lf 139104396091597)) (node (node (lf 123708011454621) (lf 128654940913716) (lf 123708011454621) (lf 123708011454621)) (lf 279256166205571098) (lf 136903762043093) (lf 1892535))) (node (node (node (lf 1679517) (lf 3309861) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 131956697071716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 292768064398032928) (lf 141302345490649)) (node (node (lf 7822122132367603810436) (lf 14630821978) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040468655) (lf 57729259987013) (lf 61030211084331)) (node (node (lf 4093878299) (lf 1884177) (lf 4093878299) (lf 4093878299)) (lf 1499191) (lf 62128917192783) (lf 7449960527)) (node (node (lf 11476983971) (lf 138550679928886) (lf 11476983971) (lf 11476983971)) (lf 33539064504365) (lf 51133398278171) (lf 8389492828))) (node (node (node (lf 1695879) (lf 3178821) (lf 1695879) (lf 1695879)) (lf 129204361732267) (lf 9445602263833815416992) (lf 7181459491)) (node (node (lf 100615582834835) (lf 10201653272) (lf 100615582834835) (lf 100615582834835)) (lf 62126769446957) (lf 129206375243971) (lf 130857655943338)) (node (node (lf 2214846491) (lf 119856968712216) (lf 2214846491) (lf 2214846491)) (lf 35737953542169) (lf 6107619411) (lf 508967238281003056)) (node (node (lf 125905692565667) (lf 119859653066816) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472891) (lf 53332555817037) (lf 141303956250849)))) (node (node (node (node (lf 1089541) (lf 3195149) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 15436775508) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244535) (lf 6510338139)) (node (node (lf 5570256915) (lf 3342697) (lf 5570256915) (lf 5570256915)) (lf 4094009381) (lf 46734412161093) (lf 1062977070777794724)) (node (node (lf 6789122479188201341064) (lf 15704580202) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959857203) (lf 14027432139) (lf 132507057873125)) (node (node (lf 53330676293663) (lf 131952670539816) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184553) (lf 14295793812) (lf 8892402629997261095088))) (node (node (node (lf 1630343) (lf 3277079) (lf 1630343) (lf 1630343)) (node (lf 57728185999397) (lf 128657491050586) (lf 57728185999397) (lf 57728185999397)) (lf 105015911309487) (lf 122610245099679)) (node (node (lf 83418980840616371454885892) (lf 12080685108) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3288719403) (lf 1630279) (lf 136904835915945)) (node (node (lf 102814874558611) (lf 12886089792) (lf 102814874558611) (lf 102814874558611)) (lf 270246767524986900) (lf 14966989007) (lf 9298240007368016167116)) (node (node (lf 8265006124671624773776) (lf 102266795671606) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105016045559963) (lf 136903762043033) (lf 17249018073))) (node (node (node (lf 385041) (lf 3309863) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 16108011632) (lf 1400875) (lf 1400875)) (lf 106115691389105) (lf 141302345490593)) (node (node (lf 1237015) (lf 15301910628) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 468418346611146760) (lf 495455339820105802)) (node (node (lf 6241394717) (lf 16107315312) (lf 6241394717) (lf 6241394717)) (lf 279253416822489110) (lf 62128917192777) (lf 132507192090799)) (node (node (lf 55528088969251) (lf 117660227125306) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860061) (lf 423388948615282714) (lf 141304224653501))) (node (node (node (lf 927837191354318982) (lf 3211591) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082649251) (lf 6644342851) (lf 59930162520133)) (node (node (lf 118209782145171) (lf 12080701492) (lf 118209782145171) (lf 118209782145171)) (lf 91882494649641645491191824) (lf 129207314800843) (lf 62129722712141)) (node (node (lf 4228112411) (lf 128653061865496) (lf 4228112411) (lf 4228112411)) (lf 106115288719541) (lf 6107586579) (lf 132507192107241)) (node (node (lf 125906229469349) (lf 128655746220096) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 68725718605909) (lf 1157563659344281824))))))
set_option maxRecDepth 524288 in
private def p2474021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63c1e34c358ace19a2619c7230e4a016a618c27d078920a6414806a985f0ab414444ab89ba137c23d84aa985b183c615c3ed0fb530a63ec87d707da0fac3068050859f0b3c1668358816702cc1f6833e984f058c19f4c2583aa0f12412c051112a2092611c62b184315dc2d34c1f8dfa1f6260ec5f91431306e33087a498331e7429387a2982f1c343ba4c15903620364068008951f0bec0288a8f10d1304e02884a7104221e6454887898230b0c1608358981f0f341e24c0d81520cfa605c7ab16e930261fb87e2980f028c0b480da980b075c1e24c038bf21f5a600c2a907892ffe14283c497fb07fc57b4bfb8306059c0de4197836205240cb4bf9879a1f625fbc70d0fb12fd6386877697e715dc50c4af187960f140b58a968e831cd4578473f8e7e01643a0487d915621f25f8c6870d1a19c42534bef8d5a2dca5f6c32508560ed25f5c05700aa1d0a5f4c7e5088b17b42f482b902d62aa402d4443888a01e42214acb932e29344f182f91595152e267853d0a961e7a310c6210ca214c42d34be780ae01642084be58dfa1dd25f1c351069a05c406b4ab3956600bc34d4be18a4e15a25efc1f30d312bae01e8aea93b727744ed89e10ae22dc25eec2b108212f6e18f831d137d2f662db859a97af19bc52e4bd582d617c2414c8ab10512f4e246850497a300ac0b88ae8979f00ac017859e979b0c7c19e4bcb8e061f5a5e4c1a508a52afe0f38abe978f1c345964b67873a11b249dc08f011a107449d8b6708e92e6e3a58b9b12b124ee047808d12752f1638687d697871cc4048808f0fd61b043d24bc183fe1ae434d4bbf84be0eca5dec66f0d0d2eee35c8696905b20b40354bb98d6a1a5a5dbc7af12b12ed62bb85a8976710ac5ae4bb18dfa1f5a5d7c1db0d0d2eb62bb8b74950b0024542884897571dbc3774ba981a204a25d3c3db0fb52e96046808b01fa2e8e1c7812697430c7419e4b9f81960d4a5cec3a701a20ea25cdc091011e1fac35d87a297331adc3b74b97834a19325cac0b706812e4e2af864a97230c743d64b8f83ce0cf25c6c2f908a12e2e251868c9713079c3464b8781fa0e240934b8582b619325c1c4930b152e062b78b7096ff02a45b04b7d879a1f6a5bdc1e7068101c6038806d0c812de606f894916ef15bc2d44b7581d216a25b9c2f90eed2dc6251858a96df0f3419e4b6d8e061a1a5b5c56f0b152da633786fb0d0d2d9e1c5893896cb0f343f34b638c46192a5b0c56f0b1d207602884ed097620725afc56f0c12163a037c08f011a01bc03684750f66112a5aec32506b52d6e2af877c92771074215847307ee24ea5acc57910112d5e20f835a96ab18243eb4b538fe21fa25a8c6f90fcd2d3e0d28b4d8842114a5a5c5730aea2a225a4c7030fb12d1e19287ac968b10941ac480d915a20325a1c55f16831d343ba4b3f83462a4e549806a967b157c3ba4b3b863a0d6a59cc0b3067d2cde05b8ad8966b20740284b338ade202e05b858e9013202c4044b3187ca1f6a597c0b7067d2cb625186849657099c13785df0bba04bc09984eb09ce2a22541c0b703ce0de41a04883950613b225dc8ab1105105624685210975104e20a805508252c663f98b18965319bc530875b14cd2bb62b38aec8443088412d4acf88162b3a593c5270a4a1a5a591cb23164b1cec3f04b2395a61f82590c1b70ccd2c7e3588a12963b291c2dd8a2c9423284458e898f0d5a282a58ec6b10d562662508ca1114ad2c5e3f0873b0e7a2c5a4a0cb1b0d522c64047809112821e94357873112a92c6e354802d005e232c357869b11bd2c663f087390e6e2c5e02d8b1588161f92589c37900860452508ca110d5e267a588ca0d0d5e266a587c407069d2c36170825a96170b5c3cd4b098df21a5a583c20b06b12c1647587af11c12c0e37c8778960303442cd4aff8332049a579caf311d52bf60ff8afb8d861a62460c8c10f72234257cc1ff0d861c7c34c4ad187222b4257bc3f106992bd61ed83b495e72bcc07487b311812bce3d888d095e31ccc02d4aef880e1f92576c7330f492ba639b8ae895d70b7c03f4ae98e72016a420c8ab10812b9e011802102292b960ca8448908722b44214ae3879a0d12570c31308e92b7e1fe83c695bb0d2c34e4adb804e008c56cc56f0b212b5e1ea87da95ab12b42cc4ad38e7a016a562c02700462b12568c31308ed2b3e204805a959b17e43ed4acb8842114242ec8a910b92b26012802306812b1e39387e2958b15c42c8458d8b1a2332561c84710c7229c4314ac1863e0f6c19e4abf863a0dac1a04abd89461a2255dc4b30b2e0d4c2028ab98806016a55bc31d067e114c086835a956b1a6c34c85290e6a016a559c69b0d3214a425a4ab1850a1bda557c66f0df61b82556c523055a016a555c5230be12aa629187e094ef29dc0044aa78152163a552c0a906812a8e1e38aa1832a17b254fc14b0bd92a76074835a901f203c058880d00112a6e34e86970d8a080a543c00903d22a1a54cc40115012a5e37886f70572148c02d4a9585be0762549c82b15230144547c80f103d2a3640580b1101320240044a8b8a021bd2544c009150f014440488ab10392a1645588089507220c455888895031cbc396805a94ff0fc41e34a7d8e1a29ee1f287d894f313ec2484a7780d62034456882a94eb20ac0354a73891a1bba538c1ff0d35) (ReplayFast.packedGroup 6 0xf341a18bcd076a02541b583790262203441e80f099770c7c2bb8cbb0f59330641a8820997f0c7c2fd85f7166a0f5c1a18bcd012a0de405e4cbb997632f63d78a62997719bc3d9842b18ee27444618939194532e604480850ca132de2d38c9b8c9621f624285310b161354288887c958b16241a149e1863e1eb24edcc9b158a278c4ee89e513c217d44ed4ca990222112562cc97158a26ac4d889b3117a26bc4d685f50ae2162c2ef85dd0946127409985a7196a1eb41958ca8996b19cc6544ac5863e2b1450e8991142e289c48689f3143215dc46789450f5a19bc659ca2119471f843f2840b15012b1618f8c97158a291c5168a3b0bea15dc3d6858b0bba11fc28585a71946329e29a887d895221dc43e84c89947169c26a864a958b328c64b8ca7158a32ba658caa9092214a43f04caf8f5e2922656c1a71957205c4274ac58bea15c418f87ad158a162c5b085dd0ce219cc25180b10b4e32a601b8535099200244404ca78ae228ac2fa858b09462822651ca39132a28a4651836b194b1ecc4e44ca38ade079c4a5891311aa328618f87ad06822f343388673017202c41eb8809166a327e3038c9d894a162a64dcc97144a23ac52789a1124a296452189ed137617d42b8831f121a1eb42c786710ce6177c326809702aa02dc40481311092069a64cc84314e924361e7890c992f325c51c862b1455325e30f86231451325619283589927293c2fc8a4299230a145784c8f8aba155c5494c8d81a610141a74c8b81d216aa644c48d0be106f60c481bc990f1d0402d84b30d39321616e82e103b1320e1428c330de1320661986ee98ff01f42a286f7120a0a1a63ec5490a8a124263dc193020d31e629f856c98ef108421589c098eb063c0a64c7397ae31c6381868498df229c44a8c6d8cde1a1262dcc5b14ca1c0c52b4c6b8a9a1dbc634c0790c81319e03b80730c811e363c2878d0ddd31960c9810898c71ab452c4c618116012a62fc04b0251317662e898906e2259a62ec37b06de25aa62dc6fd0e1a295262bc9a113da26ec48e8a58964728a42fc8a2a91ff23fc3eb87d907b626c42fc89ae96430c5c159892b854e1bc2493c48d095a247a48cc0171231248e02b814c923f1bbc482874892070754481491d83ce2b0248cc0cb122b0d441a782b50409244628084f9096e166247fc8ff0fad243618f8375171d242e20f836f08a124262808490920b1bbc15686f692070aa410148ff93c617e44f048fb863a315a47bc7f516450076474801c91eb234c48248f1919e240a462c8c911fd22ce46188fa915b23c447b48ab91b623d2454c8ed1159229e47288aa913b232c454489b917e229a44cc8b71139225e471889a912b237c44c48759176225a047c8c5112900e64598874805300a401c407f85a2023a025c0290095012601480488043020c010404581060112010c031004101160188044802b005403f4013802601fa008c01100fd0076491801c920b244400e4903921a007247fc909003923ee481801c91ef24ac00e48f5922a0072456c927003922ae48f801c9153242c00e48a791fe007244ec8f70039226e48e801c9133246400e489791f6007244ac905003921d647a801c80eb01d400e407380e6007201fc03f003900f601e801c807300e400e407780ee007201dc03b0039014643a8050801321d4004483990ea20e240ac895102901ae453806a902f229c40b4813914e204a436c8a710d9209e4548826902322a440848559152215241ac8a91069214e4568852906722b44194679915619e2430c8ab10c121664558858907722ac41d4679912e19e2417c89d0cf1209e44c86789047226c33c406b905e01aa028c82700a120864108050902f208c0284009902e002240ac8150011204e4098008902320440044abb805e2aea55bc36d156d25063f989408a9700fc2a545618fea2c82079c03301e50bfe04382fe85fb021c17e41a7810a069a0d5c085035506a604281a8817b008c05e40bf804602fa17dc08705f507ae01281ea83db00940f640f1806603c2109c0350425085601a8214899300dc26444a9804e12a2253c027094d011e0448560804300840234045804201122b1c0890ac502ee01180ba98ab0e5457b408f811e31525fec39117f92f860488be0974b16fc5d2456d812215b2267c03f099d134601f84d089a700fc26944b9805e12e2025c039009515a604885688ad702442b540d58056035206cc02b01b1035e01580d681b700ac06d4317811e0c5a18ac08f06290c6e047831a837702340dd4049807201220dec08d0379040601d8100820700ec08141078076041a082c03b020908ae01e822a844f00f411341098076042225ac02f0969037601580dc8633023c18c4209805a08220dfc08d037d08a601e8228845b00f411644b7805e12da25ec02f0979081e0168206840b00b41024203805a080a5fdc08d17f5301e0158c0697a714845e94415805e105262cc1f103f60a2262bc7a9064e07ac3434c55854e0c62629c7290d3131460d2837708a5313e27f85e8989b1ebc50f4c4b8cd2198c0dc85cc98930fdc3f24c47836611da622c54d0a7e1e8a621c79d0a821e92620c4ff0eca1bba61fc36d153930f650f87af144930ee37585f0985307f434c482b82ce11c240fcc2d0eae01ac41588ad103e30a4385870900a130e613a82e4986f)) (q (ReplayFast.packedGroup 6 0x193211acd17063e2b240f38d31046a1ecc64a8d33939a230c58b4d319a5e237c39888e91726232a697c6f915d22c5c48b895314ae34b63bb877505de323a695cd17063e2b2421083cf08a22f3419f83b507660bb4179823103ba02c409b8c95108a211c43182731a4e2044694c7b31201349e2b98d258cea1eb2691c6230f62264a498c27b0de121b61e7842111f222e449785d1179a22ec43684e291770f3c0cf845290db0f5c45d8931063e07a4149899907662c5c210898c89c7345c18f8421079e256422883b507662f3419f8069012e071409b8845108e2154408886d102e07b424e82fd0c0e138c387855d0a39263e5c9898e9a4315bc3d64d1f8346193268ec3691a371ecc4c44d199a062f3268bc31f07b2326605c833e92b30c7c21083cf076a0ecc19f8451012e04dc15f8c9880a700dc029895914dd34560c484729a270054008803c9a231c7c6314d0f8e561a72686c04309bd318e35a869892b3318c4ac4d0b834e193a631cbcf1342342c1ba89631406235c58b8b1914b229ac0f38c6316d1342e4d087e5079a2f3c2e8894d14062f344b18b1703ce2962683c40b159e2aa429485f11a0e167a029c03700a632f2659c7b1146d253618f84211299186602888930c312fa63d989d680a7014c4acc959132111163f284450fc125664678945063e17445f48a1d162e25644f94be9919e25140f3890d13e62c6451186ad16d232ca029c31f07562f543d8805297ab1f943f082b9179e2fa45ea87270e76016c0b581710be2167c038c54517a5014e3f287e105720f341d5805300e21044684c5ed127604ac1da4bd58fca1f8415c8bcf17d22f540b8805b155217c4683c0a318e92f5615c8bcf0b3e14a425b805b091a2f52682c5fd1939340e1e687e49943079c6504d018bea15c44054cff8c16181c5484cb7863e32da5a5c3410f4e161c34442e983ba078c5a542a5890e2cac33b84e709d21b644068809166a29d41eb81e305d20a92284c487121a19bc339880d0012212c44381a70c9e142429784ee99fb15cc2ba880899f7181c2ac4cf993f61adc4fe4cf799d21eb467ac57f102133ce37d8b4299e3255c48d8a9299df187c5214ce98cea15f43d64c9b8b72166201bcc9b19d200da676c5f70ab315643254ceb83b61a62674c7b514c1339e34d8697056e080a672cb270ad132de1eb8caf83c60cf264dc7b1006d0b26532855f141d043635b86c119a6157c52f4037992e0b2433d8037021a289c5228a51137a28dc2fa831f11a315bc65b87ac821b043451a810d1376325c0868a43149e0c7c33d85770f5a169c51285f51935043664b810d142e264c4688947121e28a44d68a2b0ae20c7c2fa8caf19c228c43d6858f0b1619d433b8b2b0bba177c32680b9016e02c424988131012139c36c81310d36213c59a81db034e0f5c17982a4995f1b04426ca3310732e4c504410d8cf6325c670884d136e26ac4d889af0ade17d42c7858b0b4e16a42ee85df0c96193404a847b09ce04bc26a810d095202ec41c887a909b22044268cae99c716441a0849303b61a6a670c7270fc1213664b85770cf6169c3d7831f109a287a66fc56f0b4d21362fa8c9b0f5900de4268037197933761e78c51130900de01b8cdb8f5e26d201bc037195d336656581db0e62335e360869899ab0be41ba845099a71adc5064cd187421f4201bcc97006e32ea65fc7b3138d32ee3d78a2e806f00dc440495988420dd44a6c3cf067e0ed4628845302a6025c0bb8137017a20d442248818f5e28f201bccc30aee0c7c2c0888108420dd41e787ad179a0cfc2d385a9076a314401281dd012a00dc242812f1179220665d87af129a238c4ac89fd11022c6452f48818aee16043a685a70b522834470891b12ae19dc33a85770d62157c262877511021b6409985e499771ebc471895913fa328c52e484d94de21344dd488180122024440883109922e4c2fd85f7197e078c59a484d946a268464b8cbb149e290c18f858111d62494426842106ea0f3c628833f076a0ecc5e68451025e04cc0e281e305da02f44188ccf90c2202433a8272909b1e9c50188d70cea19dc4264ccd819e1682426ca6114062584492896311da23ac18f85a9199a1edc58c89d514d60dac5ba80ef01da0d64408820f109a20b42ab86210c96057c0d34ccd8856332e3db89d4999312c424842c98592331e4ed8a58998b1ecc4e649db8f5e294a47ec2ef0ef50b261d589db059229bc51a89bb11fa32ee4a68a42947f10bc2168a92929b0c7c499c5770f5923f64d0890d140619bc46bc8ed12c622fe6518a668593160464b82c911a628dc4c988d11292251c4878a29135a28ac48681e7063e27d46518a310cde1eb42bf857d0f66271c215836b06b20d6c5e68341041a0f641eb88111012208441885f7017a043432642c98b020b2446a891311ae26544a689af148a24340f3831f13ee328c51f866f0f5a15e42bd87b3139210ac1b5835906b62f341a0820d01d20f6445ec0bd102620da164c5771976261c4de82c90f5a0c943d989a4859324d445f85770f5219c4339866f136e328c4d484210592169a29bc13315110b2649988fd117a1f943f083cd0df21c841da83b3137204c40998bef102214dc164882c997732ec661c7af133532ee65d831f0aee1eb465e86730ce2079c18f85770b4e16a401b8b050fca) (ReplayFast.packedGroup 6 0x36026c3cac9179a0cfc1da83b315222cd440b81dd012e35644458861106e3616032806702fa05dc05e82730dfa194408980430ac5360e5128a07940e0dac6b54d7f966a205c4108841106e120e6b080bd026e0d0c0be81dd0b5616a42418810940f250c46685d1063e0f6c6bf8c2d174e0ed43068d5902fa05dc0898043140d3606314831f07b62e9c3068d59076935fe4a188cd063e0f6c6bf8623196e0cfc5d38c2d10661834660ccc1017935fe3d88a16903f10ac40f8d7d93121ecc4d045598c1a156240fc81f1af710ac6bcc7b30f5e273a6b3c0a9068520ce04a857b0b51207e01b8d4d103e08f621589d5162a1084216842f063e0f6c5d38c2d0c1a0de44b0892511d608f45098d7510662a446b38d7783c60d0a6bac84b14ea069c6b8c5530ca108f65128961124a23ac6b480a90b32284c1a18493047e078c11e8a9109be154c53a481f89b610ac40f8cbf8f6624da40fc42b0ba235c469483db063e0cfc05580b3015232dc5e68ac9085a10ac2178ba70fb218346ac8d6507722b24059860d166a20a4313886103ba35bc13987ad103e1b742bc84830a72154c5038bd9197d35c62e88d708b6f16dc2e289749ae7183465686509ae30f6c5e681dd063e0cfc65b8ac9085a10bc5d38c2d0fb218346ac8b35102e218441b80bd01361eb41dc8d6f8db609ca6b6c51f0ad135ae3d989c489b72e9c616860d09b535a62cd8a2489b7258418f8ac9196e205c41b83db067e02a4548842d085e28944928a750c4e166c2cf84931426154c6b380ab0086359426084da9acf289405e8983013602542dc85a9146935965e68cb71ac707745444d618af602742d44d5f896216626acc31f196e0cfc40b8097108e04da6abc1a70c41353618f803707b6353469b88d9129e293c6ac80651aad35760c083b49ab3293c4cb85d11ab2356e1b58d4a9ab3253c46c8d549aaf1ec4515856f0f5a2e9c3ec83b30c22184c36d81cf052e209443282729aab0c7c1ed8d17196e2e9c1da86111aa2210459a4d5381720d0a6a8c31f1a2e0cfc6a7c0b1026d353601b842b1a7234dc6a5c7b31395352631785a89a8f13146a14d458e2a0bd43bb4d438c5e169a6a0c7b312d534fe3d88cbe9a73293c69bc609174d33664148cd914e900de01b8d2e9a0f1f843f28d07088934be66d89ba9a5726dc3a689b89a331cc43f04d09988615a266ccb3509322032650c6730ce2203246dc62316ed00de01b8a51132e0eac46d89f9079e0dd4527890d179a336452348db92a2236c58b8a4703ce2c643f08ca3149a1be452586ad177900de01b806297d3108403745738ae615d44064bc38c462e6e2b78b748b0f075c1434063997a29ba029c42b17d100de0298063006d01be1e78c5080c7018c4d0806f00c60dac1ba85871405255618f8a91101a0f5c4aa4b158c4622fe3dc8a348b0f0c7c4ea8b1512c623b43dc8a350ade1eb433788be80df018c03785871341020e04180870491161e5cd8586974b04ac2f64587962a258449288eb063e32842c383409737079c58a40819162020458b895296f311fc3d64b1591da258c58b8a588b0f1e9c2c3868b0df21f82037c0630ba224fc0374a0f8aea02c42c744998ae612642c54955813a0ed24a0c58b09261a7249fca0310db32dc68b831f159210841e788bb08a20ed41d98bcd067e0bb40e280b1026e2494431c845108e20444318d2704e501be436898c80c7330c031836b06ea01bc11a408b92821f82037c367075601bc18f8cc3011625543f08941127d25561b58d3681170de41b587e10116188c4aa8d3503ce25024aac939125a2e944a4408b86d60de43f086f906ce1f941e68955068602a4507808b011a24e4496811f174a2de24aac36b03ce08fc11c87771a6a25545e1895e941f34d44a0c6f9162a25043468687094619bc4658a81141d23263d88a3080c7018c66188c91a312b0e1e68bcc92b704dc56182729193079c4ad88c9085e18a469c495b8fc224fe684893f12aa2e6c393895f0e9a256a684c8df0e4e1cc4472874d11d124fe58a8b1716322a0452b874d14a923262e881e71a5627ec46487270e6227fc3a68a009193079c4fd81db19f21a62031cd191986078c0f3802500c6189c314861b063e345c46487e11a5e2c5449f87e5079a3422697c6f9115e22c446f873111d22c6c696493f962e2c645088d2e919324fc21088c8927f345c0f385d10fc234fc464c8c9127e111269fc3cf08a6114404282f912b2245c3988920846b1ecc4e04063998632dc11a80631a3134f63d888d29a771ec45164063885e0194031805d196e345c18f8ac903ba1f941e6833f076a0ecc05881770c9a333e3038585166a333c3d64d3983ba079c45d806300ba32dc68b831f159227ec69c87270e621f944ff8a01079a349c19f83b5016205dc40888210c0e15743274d3991760c7c3f187b3079a27041da817d06b508d66618235085623cc49d8d191a6f079c69ac7b31a6523ce3d98c76846b17446618d2b1a2e0c7c56487e5079a2f3419f83b503ce077405880b7026e211442388411092069c69b840b046a23cc4aa88110fc2349c393895a846b079c68b831f159208d469c8d350fc108d60f381db1a2e0c7c564802f1162237c40b8607046a1a7269ccd2f0fc134de49e88170c0e193269acae9162e28424a0c67b12822842698ccb9195a))) (q (q (ReplayFast.packedGroup 6 0x280421083cf06ea114c228833f179a0ed41d98cb703460bb404b81dd10ff02f44188861101233a41394843806e01b43f587ef17d227dc30f8a01127a0de465b8b39063e2b244f8881f8d6234320cec19d152514260368cbd006e01b43f78509101f1ebc4fe45098ba216046e544db97262852241c48318ed132618f83d71aed120e3db89fc83c736e42f4406d80da078c69c8a2483c701b40f18da0847b1c7c34b41e3934201b40f1836b149e0de46c5858107b60c7c5d38c2d0c1a08f46d48483076908f603689a103c6293c2c0823c83c7293c0f18d371449078e52789a103c63662152cd371321078e616858109b6361a036ca4f006e01b44d08a6f054a0d9c1b5837506f2275450187f3162a29ac0f18a6084cb240c37a41e3944a078c52185f51726284a0f1c5d10f6a28d451281e30c1602e45b041e3930628944b0892511d6268418f8a350ade169c5bb87ad090a037c28484c91086360c40f83d703c60ee41a18265101d207e67f8caa8a13157c63085c915fe1942152c06d144a258449288eb14de268418f8d17103e33bc52185710bea34043d685dd0bbe13840998131054a14245338a590e4e1bd44818940903f00dc03689a114de289440f8623146a258449288eb10da1ee44ea486d8c4e18a468b8cb7063e10ac1ac820d041e29d467f8a0f19b1207e53089a1144a174449f87f314d6345c18f881f144a26842e8886d1a2e32dc4b088eb063e284c5c9855f19fe194442581a7085e05e41ad8cca8993212c43f8d570991207e4b0892511d602dc1a081db03ce296417484930d361a7435486f90e4e284c5a18a6685d316542c8860705d101b618f80370756160440f861b0c3e26845378a431b96280c03685ed0fe6042c5e78a6b0b3e124c509855f1b79207e6968a6f103e29826dac55f1425207e4d08037103e1fcc50183cf06ea24345e68a5903b62c7e35a87310d31207e58f89a1006e201c5358db5089a207c5214b858bf6370a4aaca670cde296240fc31f0aee1eb44b0892511d616a42d38485103e0dac509855f19da365c262865102f2069c424884b107620a4078842d0006255240fc5770b4e16a465b8b85195617dc548884b10fe355c264855f103e19426abc0671aad32ae326864b02f2069c2ae8caa963f00dc5f48a030fe629ac4d08379196e2ce4521896111d60c7c58f8a131a1b0de42c080430abe33b46868821092621e42cf84ab01522dea696ca6f0ba2160418f8037134223ac49289611b92372c50187f314d6371c4ea842b06d60d6c1ac8a61041e284c6968db58f6a28d2696c6b106d632dc6e580ef170a34b46d687531b69372e1ba894c9b2f157c5c9815f0ca134b66968d970a3618625c2c31f07b2309c5c2833e9b9300dc4b0892511d626842e88581063e0de459c8cb7129a280c3f98a6b1b8e2754215835b06b203941078c8f1426192c3588d0d0a2e18626e3c7b714c137162ad86ff0ee9370e09785de9b83177c28685e49b7f0c7c1a180bd000a04cc27785e49b7b1ac46864dbb979e17c26dcc18f0be1342e6478d0a9b6f069c6dac06b109d36ce24285a69b6313843774bcf82d2028c06a406d8c3e290c3118a350c36362c4c1836b0b722f3c2cc859b0bda17a40548169014605342468521067e01ec03683cd0a0a2a043f34c27863e309a6d7c7270fcd309e1ec8c269b5b069c64786509b570f3c1da4bc98e4e1a7259cc31f07b22ce201bc03719b62f226d4c3dd0fb20a5c1d94da79b062fb247ec75511f93696217842d14e9137626284dc9b470c946cfc3731539365e326864b034e14546554d7f884224d25e4c037137524d61ea8bc8913724d400880150026226a40fc179034d00de40f80371b3e365c1b58d7f1b2e0dac40f80371b4636546524da3806e207c6d04c1d8c1230726d0cc93174d365e40f80371b2e367e4cb8d951329365e40f80371b2e293c1ed8bcd123a076c5238d9d875623fc37c86990d6e29226cdc5ff174d365e40f80371b3636545218d951b2e16046c24d9b9b3236542158ca49b3336545214d979a6e28646cac5f9174d360e0be809d026d35360bf8d58903f35342e88037103e265c6c18d9306d635fa6c9c94f11b2364618f83db174e1f6428d8cb71b1f22d40ac83b49b0710ac6bfc9cb0f66293a644c31f07b62e9c3ec851b196e02cc45ac615102e224240fcd4d0ba20c7c01b83db103e22d44c88d83076a0ecc095825f134232244b3836d1a3532262e2859b0b321ebc3d987b1191202a406285ed0be221d46bf83429b13004c43a4d83917224bc18f83db185a2f3419f8ba7076a0ecc14981c5012e18344108825102e2154432884703da04dc5a4806504e522d618f83db1b0636241b583791a7e0ed41d9825f0256174418f83db174e30b43ec860d052e120c69488b50f66166c2cc87af0f6232244b580a9018a17b42f88343116635fe2a281db0c82076403c822a916b17142db8cb9116a35fa241c5d113aa23ac49289611042205c41a88470f72120c51a4d8d802622a269fc6231a7e362e58a89d49b13360c2e88c2d1b0e3616616831f07b62e9c3ec860d196e36045648bcd067e0ed41d981dd012e32e45488821104a36126c0c31f07b6188c5648d81128e30345ec4d81985a36026c3c5d1063e0f6c5d387d90c1a32dc4b08d891b0d36166ac888b106a21946c24d8991d6) (ReplayFast.packedGroup 6 0xbfa4c7c31f07b2354a4b2c31f196e345c1a08959951a2cd24a7c4a50e1e2e224a6cac7081623da4a5c66f128f1bec342494191d2257c2b785771446341c520493d917624f4489c92914d6280c2108912927b1fd453749378b8617a433284ff09f215aa494c3751405244e1e78b8c921f243451d49078ef60f34173846c917700dc66d88ba833b157c5c985590ca2183c0ce48ff87ba23be38a87d891b31c2c3ec48c781e216a2460c37b034a115a45dc037137521fe2cc886d891a142629084b685d32f3c2cf42418ae2162a07cc675102101b626182e880d716e42cd4037806e01b403588d9129e265c07c8a5104821fe44fc84210a12286c1ba83db063e345c5d383b508a617fc30881771ab114262c083750842253c46c890d148e2b046c881db0ba23672120c06b006e01b407c8a51132e2934120850914360f6c4a788d9063e2e9c3ec83b5076636a42ff86110c261be437e870d04be28e440b88251496291c431c84710ca2a2c37a84f90b7e076c1a180b10b0a04dc3d680651087073c6b745099ab614242c083db1b26174e5d3831f0ba60ed2284c58107b6253c46c831f174e1f646d483b507661be438986fd0e1a056445a8821104a014452385d7106a219444387ad039e09cc0348a490d6e1a640ed8ac106f236fa176c3db063e16da152c82510ca0f6c18f82ec848301b4035842b1a9503e64cb83ab0fde1fac4fc83cf06ea2b2a035c06b04820a94120806b00da00dc2848d951086267c3fc898d0b0203e2421cd95132a22e449783db063e2e9c61687d9076a0ecc6d4860d0df21bf4386812b04be208440b8825133a215442388650de217b42f88547108604dc001809703da0d0a421c17500ca19041398bd9038a359a284c24100da10ac68d424180d601b412085091a6e36545038a188b7f12d434e45b786f22cba284c42b174e18246b542ed95823534176424180d601b4120858111e636546e58d85046b0dac11a42e98af2169a120c06d00d6090430f850905d235e41b58d8085d3188c2db842b0b7e0ba45d3481f804600941a145bf92021ee448742e98856188c30785bf0c4e0ba46d245bf926e1ee44a345098c3e0de46c08ba708560de4313860d0c8e2b9c65f8d29127e3692120c44d00d60f6c036831f0756142440f85bf174e30b447f860d0bf21c5446a894b166a210442183b51b061ecc12089c8908718342fc894b11aa2a444258913085e10b46d645bf806e01b403585090ff216fa40fc3db063e0de4616833f15922e9c05480ab0c1a17e45ec891312962c8c6b285791b661eb22dfcd9514811426036806b0ba216046bd8d8509c70dac6bc44db8112323a264c36b09071ecc4e942ed8772077413942e98c1a166c46080a909922a4207ec7b3139d01ae036803700d6268c07e89911a461fbc3f5899f05d226542fa898e85d3263447c88b9125e174468e831f079e10841d98bcd11760a4c27140fd8b0201ac01b806d13461fbc4c688f911722fa407e89951a360c7c1e78421076a04cc09783b306d22d145e6833f058a0724149887e81fb16042e880f99a3a2532035c06d006e1424035892912ca289c07c8a0506ea03f430f86290c4e345c4ac40fd86ea10841e788ef12ca24a418f890d196e345c5e6833f076a0ecc22881dd012e0bb466788d1196503e63fc8a6d01f2291430f85f509b503e63fc8a6d11de259449480f90f66275c1b5886c81f31134477896512520c7c1748985074203e46308a150abe1ac45c98cfb0ef6194430582ef05ea06645488d75085e05e45bb8a370b7e049c07e824113ad03e64c288ef12ca24a418f874b0ea61d543a68a690906318450a855f172633ec328860b033236dc0bc817716ee0ed41dd8a3707ae097c2df88250dee049c432850101f209cc0e088ac89071d543a98965125210bc414884910862852174c8ef12ca24a418f8379016e2ce41a081db03ce0ba452d84930d361adc531406b8fde1fac0358483195627cc4fb861f0bea2e4c4f84483863e288c520892111ce2574500861f0ae217d421083cf121a295c1d98b2b0bba097c53284e10e4e1bd2035c5d1103e218c65589f300d6188c3d889f484830dac1ad406b863e120c035836706d6270446389f10abe1ac45c9877b0eea090411c86f90fce137c1e68ac4918f25bc483893d0ea61d5463089f10abe2e4c328860b033236dc0bc8b7713ea03f42df812680d7241c49e88c7063e32dc68b806b13e2157c3588b930ca21dec3ba8cff05de1be46ba87e702ee0f341da406b92de241c49e88c70ea61d540358c6113e2157c328819902f22ddc1ad89f5138203f42df8ba280d729d40358cff109e342a431c31f144624844738a0108420f3c1ba88bb08a20cfc5e683b5076632dc176809703ba218c6a848438abe19446cb81a6903f0c7c1bc8b3917d227cc05b83791592241c49e834105d2124c0f389fb03b633e434d4509863e16042848843125223bc522881f140a10841e78375179a0cfc65b83b3076a2fa422881dd025e04cc176887e903f14244218a450c3e01b401b87f914da207c4c285c50742318450a855f196615dc2d4865101be2bfa40fc7f914da187c4778965063e0de459c8cb7103e285249fc379167232dc54848438b0201b401b87ef0fd6210c49f89411957108458ac3cf19a925063f7880e927f0c7c520892111ce)) (q (ReplayFast.packedGroup 6 0x258447583db063e19146c885b71aaa260c31885bd146900c64b0892511d600c40408379130616f42e18a35144a18bc46f4031884210b42178961124a1914316862b105228d442485bd0b6a284c4c18031144902064b0892511d60f6c18f808111be18bc152408192c223ac3228a250b8632244c1404b92c608e426e8929010218ac025408194d60dac4ea861b0f7228d4318862f148624a41bc89830372258449288eb07b60c7c5d387d911fe1c4c37e866514ce15441238613102e2a444238081047e0d0c6a783b489bb08e426e854387b6174a26ec96111d60f6c18f86451b2235746aa423994d6258449288eb07b62e9c3ec88ff0dfa299c26e8421140610ac4ea8961124a23ac30d82470472234a26eca430c5a233a123ca251ad217b45e781b9126d08e631788be80d3007c1ed831f11761914489823914d623ac4928961048e2e9c3ec88ff07660ed437c87130dfa05645488b35107a2104034837906d6260c2de85c3146a28944638d8316ed091e4b0892511d6091c1bc89830b7a170c5098a35144a15bc2d384c511bd091e2b085b50b86284c51a89830d62010c123855509b9091e4b08925048e3692152c5b7146a16f44c1424792c223ac1ed85c3130624fc38987d88473007c1ed831f117619145358239054a2e9c3ec88ff07660ed437c87130dfa150c034c159063e0f6c40f83ab15820cfc0ed81dd12c2315c5488b35102e222c43088370d3209cc354806500d20bbc47e82c51ab2011c12385ff00860232152c2a50a87258c025ca3500962522152c42d07b60c7c564833f196e02a45d387d912c2309c38986fd054a17fc6b442399176007c53583db063e19142a1837906d623ac492896104722e9c3ec88ff07660ed4389870d0dfa05645488b35107a210446388b51b0615bc2d687ad090a073c33c48c78aee04c409987ad01e2073c2d68485101108e6216842f0a860de44b0892511d60dac1ed831f119228942b78ba70fb223fc46f86130c221bf43a98817104a211c41f8865118e17fc11c8342918f15bc05888c684730c7c11f81dd047209cc3bd83b90a62360c2d648df974e23fc469c6130c2228fa464c54307b60c7c46448cf8c06181451f48c986d627542cd80a90686076c0f38a590fb21be434c88b18f6e1b3a2a1c3db063e2b2419f8cb70a8615845d383b512c2289430986110b0a17fc59a85a91082360a2b0c561174e203e2ff8a248ac310b465b831f15920f6c5d387d912c2289430986110dfa0a922a1c3db063e091619f81ab8152166a046c133025e02f200fc245003e330a045c1b90ccd00be1bb8b2e803f091445d801f005e203c30d83ab0fda023404585bb0a8606ac65589f48a871f843f28be7057210440b5816f0bde19a41abc53b0ad506ae3158cab13ed023618f8a01079e022c2e385c1130216dc511408b8fda186c1d586670fc21f940b7808385721042017c02f1979020647e8a74806302dc1bc8d1703562c4a017c31f0c8a00bc2b085c70b8216ec0408a1100622c744ba8a83142d00c604085610b82171c3fd861b011a00c41bc897b12e6079c045403191be0c7c56488b10062020c4bd8a1d0a86282a040c5610b76171c3fd831f119e0de446483571592234c30d808d0101233e49688b7162d232633d87fb0c36023469a45618ff61ecc2b088e506d61fec3d98561119e232469d88e98d5a22c2464c7fb13e2232469e8ca291cb27c446189cd19461ab445889d0919f27c430d831f0c6218bc467842b15920d6c64a80330b4a03b4107820d0f5a237c337867512a629da46fc8df0fca079c56148df91be328c52a48cf93e2230c3f087e50cc6149c56745618ff61ebc30d856113e2238c47b40818cf618c4317808111ca34cc215835b192a00cc2d280ed041e083441680f90f5900be3fd831f12be23a401785c713020de458b87e514ae0f345c7402f8ff623a44af8ca314ca0c7c1d5802f14ae19bc3d88a3312821eb2017c61b0ac223a44af88f6803f091400f802e901f29b46558a048a87010c2b780b706f20c7c3d6859102220d0459c8cb7093e11fc0718d62891f123c2a184ce805f203c01748cb8cce19b429f856a901f32ac407402f940210841e78375179a11441188c950905007e12288bb11ae32f40178a11003e22bc4ed88b183ce2da2457c7af14b9007e3fd831f003e24f4651401f863e232c46f81e7003e171c2e088b7119e0de45ca401f83ce22c4457801f0f6600ac461894f157a0dac4b2402f8ff60c7c017893d93e2171c2e0892d128a340c2db402f8ff60c7c1d5802f162e2f5447287e50fc22c6c467874d079a1be42db8775116e15440dc85c70cd900be3d7802f122f1ec4517402f8f5e245c3d9831f14ba1d344e7842b06d60d6c64a8ac9141a255c48d8a3d01da03bc107820d19d200bc53b49178ff6338246bc7af14bd09164d08913127a29ac46b8a6e806300c401a891703ce0912044c089010e1dea51dc73b15a5020e04181e712a502460dc838908e1023604680910cd1239601688e5162d25261bc836b130625244ea4a0782da19b24a6c6770f59235e50986b1129a29640f38b6911ad25364b188ed162d00be2aa84c509d214e2016c94d0e4e00b4017869c805700ac01785a1119d27c604680910cd92596338867312c925260dc85bd170d234e4698949162d0bfe12482450582) (q (ReplayFast.packedGroup 6 0x32060058c8080e7002c0394077801601da01fc00b007d1d06005874095e3002c5784c33801630ca5f1c00b17c52ba60058ae8962f002c58b4acf80162b3a58cc00b16312ab60058aac956b002c55a4a9b80162a6a02dc00b00b52a5e0058a969503002c5404a9980162a62609c7ad0fae30b423e860d0c12304a667c529096d332e25b859e91c71484281431985620c6246fc16b029923063f887e0807b0aa4143403982da11ca014c8a9001600f43d988b300722a0420787210e5e1c9c03a802911c6231418c842511820d3410288df04b52306207801d07360e6444c887505f21f943f688c11155238e20788e311512a260058a888907129424e848299871d6c3534cbf81ce18c42d44a898fea328a0f2c1e503be2a2249dc56f0b22079c65b849d06820d143d4832312761a1c40882a3104132de0f08321068132ce05b8c5e995f1b1c3e84cab8ece23f264cc71907ce1f623c1c7830cd1317e3578c5e991f0f840f48344991311c423687970ffd2e8e2bb8ba298bf079c5bd87a91579315e2b2879a97ef18244b287ab10152e8e31585a8970f15dc30e85a896d318245b54b398bd22cae2a686ee96470e240dc846c963b0e041a842cb85962c720e5c1cb03860cf258ec2c108a12c6e19485750f5921ae42e886a8a67194c2998562962712545444ae7829217b2569c3fd06a52b2e2ff87da958f15c42ff858e958b0f846574ac387c20cf455cc29908a12a361e683c6950f16e42ce4a838c122cc2532c85503d92936171844893b70f94212831d06d20cf41ac823113b529062ff8b3093e3083c1ac49db87ca1142211c31d06d2108c077835a933f0f8c64c4993830a04224b2c3e5165d257e2bb861d16e925763f687e491df0fdc471c7ef0fc921de43b8819004202dc25340e5812e04d2007c3eb11dd003621980e506b5002e471800f001a002c45449538f5e225a4a8c42b064a2a72471c7af11c5252630887d68473171c11c445b86a2116c1a9487381de16a21f7c81710e60fba4a2c0b7048d25061f883c4927f30443bd415d88ae057422845118a22144c5b5493d9276114c0af815b16c124ee0b2816116c10b3e17882cf0eed24de10f830705c924be30e8b9292431fd43f24913843a10ec1b248fd85061bc233fc67f0fad16262c483408cff1eb433f858a91f3037c0cc811e91ef0f545fb48f385f22302476c6710ce62022473c3e5171d239617c890a91bf1afc44b48d3894a127454448cf8a8a17c20dfc189037d23262da859a918f07a45de48c38e561ca402d48bf81a20d3a45cc05700aa1d1a206c40d081e016a45bcbd50fca222e3f083ff080214a402d4863878e0f2c155841a904f0f1c15583ca903f0b140e482708c5b0f1c1e482db185d174e0ff86988ac31a1c2a1c7a90679138e2cd8bcf122217c226ec189037513264a88013002222aa241c1e1150d0bb61f582a58e321f62134c67306421eb2123c3db067d08fe1c98af6838f0d6c165835c81f702ac191833e8123323455c40538d221a4c295402b8056007c45d809100a60eac3e984130ffa10ac20e88ed12c627540e389830b7a170c0dc838918c2289423a82b1061610640b8811f01f603dc5d385ff148600ec2b28635189500ee00980150075071e1ed831f0b6e08fa029c01f11760eac01587d30122104c3fe89f10856107402989d5038e260a11cc1b90251014e01583db063e16dc0294091884210ac20e801f117608e450187fd012108e611c82ed005508e6015801f117608e42108a03085610743fe8091047f28942da8a13146a0de41ed831f16720cfc0558ba707b619143ec8cb712c22494475851b116a359451f85770982350a11cc4211406007c45d87fd08561074029809193aa02444c1405386f200ac1ed831f067e02a46b4402b803e22ec11c805308420c7c02f83cd0056091c2e3823f0b6e25ba11fc5c7079a1fdc49d823f0b6e22da11fc40b0fee2ba43f0402b885608fc01588f30fee27c458c424791e61fdc4f8842b0f66230c58c423f8b8235aa11cc01f14de1084501896311da2c620eec4b31771071e0dc838908ea0ac420c817118bd02362b3866c80d315c42ef406186221e8202fc7f10fc9007e45d801f0062267c030805f0b0222e449783db063e2e9c3ec88ff07660ed42ff86110c261be438686fd04be265440b88251332218c4ce405f917224bc32289a100be01a2040c1c5052609ca034c99111f222e449783db063e2e9c3ec88ff07660ed40ac87130e1a22d440b88251042175c099883710ae1eb40e781ed10222b041a18485015202345ec810f0b56264a030c42b1af9012e0e381ec8063007c45d804b0061017e1ed831f174e1f6447f8543076a1c4c0ac88b480bb1ebc4ab404b87b60c7c0258d7b103e2e9c3ec88ff07660ed438986fd02b20174271806880bb017402f80610f5e33c2034c31f07b62b040ee8159103e20944328273058a32546bc404b87b60c7c322892111ce25740258ba70fb236a41d983b50992056428d8825114620841ed831f123a2b0419f871b03ba025c36d881119ee349c45a404b8856120a018c01f117601a453588eb124a25840258031047202041bc89830b7a170c51a8a250c6218bc2b783db063e2e9c3ec88ff0c26184438686fd102e2084548884714ea1eb41d983b504d204dc0028826847300c42a140818062) (ReplayFast.packedGroup 6 0x39ae0fc83509c53080469e869c90a318dc71442c583860b1414988509cd30e740dc81229ccf17c42f4818f0c813996066834e9cc70ff46ef834f019a2ba2730c5ff0bc5100e202840300b5397e2f685e9028613e402d4e5d87ca0b2c228833d158608c4428c21310a207b272dc3ff1861137633684dd0cc518762fa861c9cb307c41a64e578fca1f8472ac7370819394e1e68b4e875b1eb41d686e0844b0a040094219844a086436747958f2a199a728c3c9031a053a727c3f507e6016a726c7e71c971004724c3ff00b5391e3f287e1080228ea722c4e71525390e1a68b9d06a539063f88d2c9b030a8c6c04ab9853e2ae271fc36f064e08345a24e3d84f20f126aaca4f0bea290a4b1c9631aa92a564b18a949a7b258c69e4d4d92c63532696c9631a59350e4b18d429513258c544400b92c6002a445c963111502464b18090881b258c2064a3b92c628ea461c963118500b64b1802c888b258c2224bd592c62f5266ac96319a9321e4b18c869947258c6514c8392c6320a648c963192132064b18c808027258c009401192c6004200ac96300291d064b1874095e3258c5784c3392c630ca5e8c96317a12ba64b18ae8962f258c58b4acf92c62b3a58cc96316312aee4b18aba955b258c5564ab592c62ad2024c9630091016e4b1805a952f258c54b4a8192c62a0254cc963153138ee15183ee9c7305bc45f4b6d8cde2db271bc2b5040d38d64b1804904a536364b180151b1938ce4068a9106422b12718c96303fe174c34d85291a79352e4b18d4a9c5f03341c9834e9b1318245e5478392c62a0437847818f021e0a080c963002a3622050c0a1020130de0ca8c369c5b1bd437782dd050d34a64b18d290fc138ae4b187ef194532be1cf87f9195d13f600d84fd051138a64b184f900b604f42f64c1d831630723c8c6670f221992713c6fd136d38960ca818d0bd9388e0a183c89c431ff46ab485190b22142167cb35104220a442a88fb059d342e40a88568303342c1ac835b0f5a02540e6880881cb178c2ee818101c9387e0ca86689adb14ec6b64e1d88560c941af4e1b81ea01ca70cc2a70629385e4b1865d036e30cc3d04e1584be1b82709c2b5078938466c889a698e319bc6384e0f934e0c944d2461d8c3a192a706c9e503ce262a705c36906ea262260ec0a5029900ee4b1801100752fde50f89b5149227f45fb897c9437307450d85ff147138260b8841a9c0f258c0098015002222b266cc2e112c6336243ec7a710f900ae197802a806308bc0184037865e00da6c2c3711b0931ce3698c72918f1c1c463476b92c605a402d47698ed201f43b54d0b8f52342a015c22f005538163558b3c978f1aac5e341e5804a0792241c0250905091e18f8246803f0cbc00f4db7810a36da678c8e119e135463378d5092cb0ddc4b24ac586ea2b120eec73303b9253e356894e996b121c65a4c7f8a9a31fa699c66f1a65244e1c3891290870a5c421458785b2161a01ec1d50079380e4b180130022005444b4e0192c6004c008801511892bae4b18aea99b3004c66c4dff885632526fec6090ade2c225d0c369174137ee30f85f50c952cfe0cf8b3e9bf31fbc3f04df78c3e17e43254df592060f126f9c6b1168537c605b836d067d37be1ea88e49bdb03446f5c39706a137a606885ce9bcf0f6c3ec4de5884a34026f1c7f919a137860ea82049bbf0ff43f34ddd81a2167a60ac2850de12d7620f8b5c88b301140588c148587114c22c82c305f90d7618e835c9bb719cc0e186869bb31d4c3ba42a587ba0a926ebc31d187d375614e82a308b1374e28d85150ca535c63138d7097ef0ddc5fb4dd18e0619bc5a486871b9f0f340ed834c9b9b1c4459a4dcb8e9a2fba6e4c7c30b31370e39087e09b7f0f946dec31d067d249e25889269b731dbc3784db3802e05326d6c6130fb53696308849f0b1522de17888b69b4317743eb84e10df21bba6cec371063a36126ccc7150fb20a6c3bb4d9383f20d4a584cb090b1536461ea87d89b17035c1a94d8787ce11426c2c42515392ede28085e892c72edc4b14d81853a11426bec14b079135ee38b87d681bb046c06e4d778c061f5a6bac5ff176135be38686849ad717fc3eb4d678c122ec2699c6ab1a6535960a585f09ac7128c2ff858a9abb04a409380a102112c262498b090fad35661bf834e9aaf0c4c3ce4d138d72344a6aac40b1501354e1fe83c49aa31bec36f450994e614226a7c2850de934f61a8834d02e234f26a6c34d1a970fe41fd805a9a870d441a686990d3605c42948d3d8572016a54ac6e9056e2a545784d3b85060f1417186f09a730f242f386f49a6b1f5c3ed871307be2cd2699c6fb165933d62be8cf49a5b1f943f0840115d134a6540840f0fc9348e2cf869506a534762a18688927324e40098011002a22ca68dc7f306261e92689c6bd0e91343601380250d19342e58d83271021341e02888a50e35340e3408542919f233c2f6492d925a004c00a80111131340618e836906b133ee2ae860716c533e60d1860b0c9903560b880d499ef28bc1ad8cef81d225f245bc2f71525002e00588b69117002c445409180160242206c00b081900ee005803a9477002c51d48c38016230a222c00b088933660058d1299ab002c6834c878016321a651c00b1945320e0058c829923002c6484075801601d2633c00b18cd))))) (q (q (q (ReplayFast.packedGroup 6 0x31c600a8c709c1b1ecc788445f97a6123403b445d928e389422f87e71d1a1f841b1845d0b3621b42f48657088e3c0c221445f928e389422f8f1508963bfc7068f0b0b823c22788c4931da538367128f15089601f43208e0d1e222f62706ce251e2a112c03e864114af1ed43644a558d7e3b22505ce0d134d26663468a0b14aa26645238df314ad3c5624986a90f6e3b22785c4931e0f1aa47694f059e0e17aa22fc9471c4a3c2c22582e31dfe117c16a8f049e27275c787c9bd146e375c4c24f0b88be3c2c712821909261aa421d8f0d0c6a00540088c719c0e225463888a688bf3c2c4a38e251e1e112c03e82e305aa3c4c2cb845e9e2738947844f1186c63a32787c4931e1e1ecc75c4f0f8d521aec7694f0d90da17a2785c4431e161ecc3db86c89e0701f47814f0b928e389422382e305aa3bfc221807d1e063c167828f099d1a3c1e1b1859a9e0b195432b87a09e071ee43204eff80fa2f4c2f44ed78916133a22fc4930d523bdc3d0845f0f9211741a78ed71dc53bf61cb834e9def14942b44ee987ee1f9a4a3ceff082a3ba44a38415143a124c3548efd1e063bdc25c80150c6a1ebc62d4f0384323bfc4a38efd082a287477984930d521b1c35d84b9097a005402c85e90a9a08143de87a11db20c5277ec415143a3bf477bc4150bd1251e77f841505c610dc16a85f1077e1f9c4a34edd93aa0da450149479de6124c3548f03128e1ebc35486cb1dee3b74762494792aa251a781c6a90f421ef47694f0198ba280a77fc415143a248c20a85f09dfb3bf400a84b89dfb18d45128a5914ce29bc6c48a4e9df7237c3f3494794b2299c4a38a6a86c7028c1b14ebf944a29bc51a856f1d7d316e5eb8ebb18b61f2a77ccc5b0fb1248e25c84bd0032248a779c52509793bc629287a09d9f015c02c84168433086471280131de23bcc7738ece9de71a4c7774ecf9de2086471280131d1a0efc3f3843705aa0b8c2498ecf0f5e3bcc77bcbd70d523b043638ebb18b61a143ec8ef593f60f944d94ef38f5e006c3de8ef31d961b2a779c7a10a4a12da767cef1043238940098eef1d1a0efc3f38ece9de30864712801305b62bac778869303b116be2d784ce9de33b9c03c801b002e12dc02b814d1d193bae62d8eeb14b53b3e0ed86a91d9d3bbe16f8eed84fe0762775ca690df629b2774c7e7077e17c2773c2e305b61bc2766c9a113da00c44dd4eb78dfa364250ec195031a17aa1b1c1690299086603d821900fa112c2238a1d002e3b3434984b31d6e1edc773863d0a8a18d42a686ef1dd2233c1b1814d00aa0a2a774c6c51dc93b9e627807b00fa112c3db8017119e05343d987b900aa0a2c1b14ee59176279a771c8bb13d93b3603d82190036005c25b8057029a233a75cc6a91d992bd618f8af4943b006c75c8a1c80df29244f389fd00de26d2770ca230ade28ca76fcacf0fcd3ade2018eaf86fe0d325a1c9df0ade277250ec07b0432006c00b84b500ae05342f847cb8d0a1f5c7578a1c843301f410c88cf07861f2c34986c30d6a2d0a3e5c2190036124c3548eb70d7612dc02c85210a4a353c3e58edd83b63b6e5eb868914a51f2e2f486bb0a9a353c36388cf077e1f9c35487cb1db3315476047cb8d761b1c03e86a9062a1e843e5834d1d83294c531899d97ae1a2463989b703ce267275bc8cf077e1f9c10c84930d523adc2a28d4f1d823b5e35e8ecc9d83233c1df87e71d6e15146a786a91d823b560ed8ece9da7299c52c8c7114dd3b0676086cc88bf118c22f87a09da30e4c45f4ecf94ce29645b68a6e9d9b299c52c8c7314dd3af618a88030f410d8e0ec83630f75086603e8219119e0f0c3d78ecd0d261b1475e4ecd84321ebc46783bf0fce124c75b85451a9e1aa4764cec914c53b2e1cc8e589d932f5c62d8ec78d0a294a762c39906993ade00d8eb70bd13b0e51b862314a13aae5248623145d33be4fe8a49133623cc4be4bf79d5616a45fb843519de273a75ec7b30456076275dca6d14d2251c52d4bd797ae294a5a1c1d906c608aa10cc07b16861a4c75d88cf09660f0c1df814303b2016c35282191d2e0aec18686ce9d772d0c3498ebb0c7a15147608ebd0be13b062f886a50786076275fca251d52293a75ec7bb07860d8c0ec4ebb803617a475cc4f109692d0e00d8b431d6f13c425b4eb5946a188c5274b43919e0efc3f383c30926353c2f4863516853ace35281d896871aa436486d1043607640ed8a6f14d6316c3468a5514162d0c5234eb18fce1f841fb88069d5f18245234ead869a0d4c1cb80d69d5728ac50b8ea98c12162a753c52509693a9628988b49d47050c0b883c89d43050c3d885ed0c7e3a7e0088d8c9d3b016c27c8c809d371bc43918c331c47352c7114e998322062c1e54e9785be1122052c18b014a042274ac5050bd13a4e53185ff14793a4602b8059083102363fe808c9d1f14943364e8d919e2f4c2f84e8b8fca1f843938a3b02d605c4744c8cf0be22f4c2cf4e87990230cc2844e8580b6100c7324e838d7207cc5594e818b722c02543c0d1150d14de09785369cff0f6c60f44cd8cae1662037c06f12f900fe266803e9cfb10d41e34e7b8ad619b272ac2d50f41017e3f08e5500bd39e642a88209cef0054008801311e939d637e8776974b2e941da4e7380b639c625985989cdf0abc18b453d8a7a133a736c5c30b35) (ReplayFast.packedGroup 6 0x3cfc3204f5f819e166a79fcf5f0b6200442cd8f5901923cfc02d86ed05ae0aea13bc63f0bda3d7c008814104ed3d7e6b789129e973d8c2b58f4b1eab18cc3dd4f53819e39b27a5c8011e96170c331463f8c7e1eea59cc4ff16710c0e18182ba9adf08946b74b2b89fe2caa180cf5306c509de02d827706020aea7a5c8010bda19a40b38f4a8a130e041a64365983a0d9453086b91882142471acf1703c63d7a284c4b308063b32209c2b10831053678b84b50a121bbc37a8f5900ae005c0a6807b0edd0d961b283cd183a104c35c89ed134229ac5018db991ca27524c9ce6d0751104e7678365183a1a4c25a84131d9e0f343dd863f1b72032c2cd85b10bda04ac4c94db991be233c7aa491380ea363231fc07b1ea618fc2f643658f6e36e460e8693011e38d436783871ee63a441b287b9122613fc3778f7598d617a21b2c07b00f23d4c3b785ed0de2064c155858706c938d66dc8c1d0d261b3c7b98e911ec63dd4489cf55070e004410e8913060e03dc71a4f759ec618dc7a985ec9ee7100c58e85211e793d8e27f86350bd13d566b7822505563d8a6b7c6f119b235bc3b74db98f6e104c7678c1d0d2612d43678b1d1e7a05c406584ff082e0aac7aa8db89ee30ecc0bf81369edf28bc7b6cb7512f93dae3bd829d0ee909ce1dc83b5058e09ca7b4c3e513b120ae0b5882a9ecf0e9c08f403982e200e27b2c0c71e293d8e03a82869ec328ac3048a169ebf3c5c2848f5900253d5e73c81ea9e670c944ea4e0d9c1a26fa60ecc1d0d923ccc60e8f570d913d765cd89829eaf3d5c3f38e8d079a04ac3db89929eb71824524414d829a08942a685ee9e7f3d6427c8f430de209dc79f4f598dde0b7437a4f579e16307479986c89eab09dc03a821703b13d4e03c876f12613d4603c876e828f051c0394f4f8e1a379a799cc4110da12dc78686ef0be2015c3b3818f1e653d360fd834c9e972004334818303753d2676e89ba9e8f3cdc7864f4185560d4a792c9d9084a26fa60ecc1d1e823c9402b80590a423c342f88c75002e38b27a2c3db07713d0e11286f0926304f40a3893100b53d0679d8c1c9e7f016c14380c900e93cf62f48f350be13cee43686cd0eb61bba498c93100e53ce61b183529c1f2f6c7074f379d1a166c79ac18f06c530767858f0d011e21b425b85f100ae1f9c58c812b18ea30741e68be70146092c4c9c9ed17da2752125c7b70d9a0e0458e824b06c92466094891913260492505c9e513d2282c33786889e6700440a64f3188063b445fd847299bb27bc5288a0519ba26f2797ca5f0e9a2972796c6350a9d3cae36084b69e5318d400a4c4f85b60b5415d4a738dfa28021e1c48d0dea3b9c53983c30be60654627421994b2299c33782189e4b1b0c25b4f2394ce284c5358a4f14de1d3437e8b3c9e073b9c13e86f10dea13fc3b74ee1832200ea750c9d10dfa274a72ac7ef162d36ae4dc8bb1136d110e03d84429adf076403a4c4f8a9a00525ccc3db07aa26a2503c0a700e520e6201834e8f130b8c72a40618ff20182221c07d0895086652c8a6f1ade29aa048ca2516d628d2047c2190886023c04886931dce20e42588e2509661e2479080771e461b0435b856b0ede1bc413e805b0f7a3a843e18641140e166a3c4cee7153e397c2f6807704fa0efc37882bb0f121a843b7483988ba065422180911dce086478b86ef0a9a00545cc8f2288bb3c5c2f444479a960d4a048c08f088621b42f883c30de9023e22e8c4f0962086471284431dce1a4c259808f18fe112c3d98f22811f3b9c20e85ed0bd220e4095814d09fe023c0b587e7115a111c225809115ea226a5ccc6c11731313e2218ee70432313c0ca8c7f002a1422627c44304322edc2844839989e0042284cf17107212d222ec45d088638947868dab002215342844dab8432110c712886d0be2053402a8e2c8a131424377445d88860b8c284845c90730164716445d85c61bba221c44308ba1f9c1df8e8c88bb086422e8443107212c4746814b11522fde35b88969073086422e869308863c0c6d584931e4a1b0435b86c518c23c5c6b287b30892315444b80151e3e17c431a861b0c7a31946038a630f8a1f0c0928a4917ee287c5b4860910723b82792c21908ba1a4c2218f031b56124c7928f1f1e4222a4793cf1900293c9678f863d002a3c8e00888a89e0701f416d82d517a635942f88075077e050c2578f029e4300442a28d649e3f2a7c22f85e89cff072c72e4b9f93da299c73f8a6e88b7100c5cf409186fe02441a64443888636ac22e86931dfe112c03e8bd31e3e1b0435b86c50be20d8c22d89469443292453187db0c12288460f8a229e3f36ac77f844b00fa2f4c221845d0d2617c41b1845b1e363b3478ec6b914c13c6e35a8a609e3318d475f4f178a42123425a4e7f94d639fc4dd4f1588060d4a784c9ed13760c7c1da4f038576016a221c4431dff1ecc6e34edb818e029a706cb4313be2dd44b64dab80f62f4c50e4c71863e36aa4a3c9b5003e279a22ec21909261aa44a38e2508ba3a340a583bf02861f9c22f85e91c1a10dc6388f111db618d400a8e07114e22543d78c729db7124c354864118ce153429f84ad00b61ebc3de80611d9131c631e8c709c1b251c22e82191d1a052c1df87e702860f0c71284930d52383422482d500ea12b402d82bb1e0e1ebc0ed86a91db5)) (q (ReplayFast.packedGroup 6 0x1edc35c8c410206023c43a88a90a42179c1e383cb0556016c1fa81711226064c50349139e42226c49c8e070202276c70048a99aca22a243ac14d153e22a2126c14d020621d412686bd10da12dc7468d6500b2082445489130fce0f04759491390ea3c2a126c875029a023c24986a91d1a05240a588a90da23c341268eb11da523d63a68776849b086c31a8013116609fc1268f04916738d4111801290eb053434988751d1a12cc0a4814b0286016c35288b3118b09e40ec48b380ee244a43ac6b918c205343db86b50d26040c24984b51e2e015c6b285f103c617a406d861b0f6a1a9443a87e10fce3ac432b87f50cbe0f041d3812903b2226447888f5173622ca43ac7b51e32244a3cbca5f049633ba07cc0f9105913763fe8c4a849727f421289ce837b0a141e5411d9a963004223410382061f0c08187af023a166c065824b029a040c0de8f0d0f62319c0818493029a04746ef81bd10da353c354845f94a629746398a628497040c3d7811d020617042cd80cb01a6023c127814d037a21b425b8f0d03c6149431a8897002609fc1e283f10f7a13720dec69309661f146a64103829a377c08e8493037a165c22f886d096e3c346b280590a4a040c12588a903c6377c7aa85cf0d42190403e86cd0f2e07c46f547979d7a1b42366c3f11da1092e6e78eb8820704740de814d0b2e117c78684b70a4a016443681e31aca377c04786a9049e16d408186350496298436686bd1e761e5c102891506a60fc41d447979daa3bb2366c6cd0da1117e34984b3088d06f608e859b037a023c0a68ddf14c2117c0658f0d10da078c249879700ee20063da86408f2f1aa46a78ed288bf034c34984b30d6a1ae43db8d4d1a96016c5ce87ff078a0f1c1538f30837b04742cd80cb01a62c040a6808f037a117c400886d096e3c340f18525115218d479180130f2e0c2c26e4801811e053408e845f0b3606f4065886d0da23c340f186350d9b22a40f8821b1c69117e2cd81bd01962c0422f886d0d9a012478681e30c6a22a40f8801304fe085c18483c5068e094a22fc6c9037b032c06984b31a96016c1e2827911510476047814d08be1aa46ef8d65037a3a9c25c84b50d26015c02c8d8b1eaa3d2c35b86b50d7217242e6831b18d23634400811d10ea007445688c5114e0be4735c74d1ce9047608e86690c6a3c8a08ec117023a39aa6c6cd65188236327a5c14d011e117c0de8f551e961f0c2e44f558b6217a27a5c1bd09721a4c0a6808f08be359453087cf0b8e2f8a79fc35302360d32776c6350cae3bb20dec1bd09713c8e009822304fe3c1635082e49ddb004c71a8c8505a61e82634c1490c6e17aa0dec14d011e117c6b28693037a1b0435b85bf00ae22c41e68d651bbe31a475fca5d14c6307c52f41bd8d260534047845f1aca377c53084b500ae14946c581bd09261ed475f41bd8d26318c400814d1aca198c0de863512271a944898e359dda004a6c6cf591b19373e6a788a89b170fc411f8d8a98d3353c03b8a0b8dde3d643b7445f8a4210546a58693078a0f1c223814b0ed609f413c845e93d33bac505498b917627a44dc89e5131623a44d349999df2373c4cc418b97f211b2081c18b02050c0603e8c68829b053471a830110da3b8e3e18e959e7a166a505c9e9141631b400f89b29c6b12e4180c301029a389e3de87e086030c040a686c50d6e1b044a34db99e7a3a345e98c8980f60d8a60ec01f13690c0660e84b3029a1a4c1808417872a100c1a64301983a053435b86c106022eac0f1841697573d6459c8baa8603053434986c10d6e3074259830117a601ec20bce8d06c61f0c2cd430189fe15ac3e187b10f7a1f142cd8b01069a034c180841709ba17b41558c6b0de130760a686930b7e3c5c36286b70d821a4c60e89471e2e1a4c1ca8f3d06a1307636286b70d823b3c4a38f3d06a52436529899b13fa24344da4b2193d6287a55dcf61146d27ae7ad8a6291630d4c1a6839b01ad1b3e5cc8f69134d053660e814d0fc21f9c53086b50d721b3c40384071dc51b3e60e8a61029a1f843f387f50d721ad41e689ed14d6268450187b71b710d5e18f83b284ef1e6423a424f8b862c020a6cc1d1e36093c0a68c1d116209dc78e835688d7379c4da43578f6a1b3a13bc9eb1e3a1aa479184b304ee1a4c4f6801f13760d5c31a8bd31e7a3c521abc4b31576100c78283571d2a14ec332846b069927ae78e84b50a0e1a4c249818191d624944b089ed14ce29bc5128a6b0122275451a8ecd064a10ac309856f183e23fc1e68b351042349c2c880a903020d9c1aa43578cc60d5c78248b1983a3c7445849b993d6007c4dc49e993d2007c4db49319c4e26e231fc9e7084227f2127c14d049d062e0c9818a86cb10944ec427793da299c5378a6b1d6e280a0c5c18b0bd5093e03d8bd303c5053660e8f1b183a1a4c1b28dc7029a1ae46208e35096609dc620824f0d423d0c766845b115109de60e869306ca371c0a686b91882023c71a84b3049e09dc3ff86a100f224c45908d150bd909de31b85ed0d4224c2127ce431d9906f631b85ef030619a20a6cdc706ca3074349808f0d9e05342598b3904ee18fc79f87ff049e1eec64485ed0b62166c0b6805b037a0c341ce846e99130d8c0358bfa849f322412784729e7f18fc79f8f550bd93cfe1b188c90f7509de31f8f4b04ee) (ReplayFast.packedGroup 6 0x18dc2f64cd38c26184459a4c758d221ca469e4c6f819a0d5262dc0d30b3d0d5e1ed83568d1f1a3c00e4c4b94c630e64fe8a7b136930c60a185ec980314146b24bf79e422a7a56ccd4b078d29ce6a7828503b213fc37882e10edd29a62f685e9028613d402d4a55803a1a72510c3f3180a23124f4c3931d0923f63af88fc936f384c101499989fe1d743774801886e200246cc3eb11b1262e1f587da928f16646f4859e91bf080434e48a989f600523e7c3c707920b6c14447cb856a106a3ccc015029217ca3cbca0307ca26ea364cc611ecd1afe6a588b08d6f298c3ed87d71b561adc1f28a728d6f26dc59889fe8c7b15947964091849633da047c3111c9e0aea00ec01d091a0244713808f0bd1105e2e28b008637170410c428d97de268a047c8a90c7a0074246824d0122006c00c808f11be0a3418d84930d5212f435f805900ae1aa410284171d9e22c44c54417882e3bac4f483951331105e77586c914d90c6e34986b7095e0c6c20b8a6313ce28841ea89fc86371adc3628946851b237c3e5848d051a01e43cb428d8f96123400d8019095e01f42b586c50d6e1e643b485f118ea0154146831b05ca1ecc11447998be21fec63a879902ce1f3c33648df891a006425888df096217047a347cb8c3624543e58915091a006425888de93a715343b648df89261aa42f881e31e7a3d1c46f87cf14aa0d3c4c549158c6a18dc00a46bf8d7e316a454c8a9003a123431e824d012224544e94a33939618244e246c994d2285452d86c914a1274e30d87cb8f5e124c3548a6313a63bac5eb87ca93a7292452f8cd3143e27ac5c94915803a123431e824d0122124c35484b1122926065118a3313a62e6c4c0495387e20e5444c48a9803a1234126808f012218f424986a911521b1452a492397ae3b1a454c48d03c618d400a85f10286124c35488a9122b1ebc76448a980361adc25787b30ed208a402d827505ca0ac41e24899878a0b442374801861611ca31ec01d00321234048863d0d823b8c25e805718ea17c23ccc82b18e918f6048863d0f2b1fac3f0463d81221b043ca84bd00b2007424681e30c7a1e643d886c70c8201f43de89528f33024435d86c1003a123412687950d8e006c25e8059040a124c3548ed88f2b007424685f1028612b402d809103c6093431e808f09261ec435d86c70d821aa43208ec11a961ef41e282a7113118f604887f70fc20074048863d091a18dc36087950f2f248c2f847958b823a5231ec01d0c6e18d400a80910fee12342f881430f2e023c7ac86bb0d8218cc363801b09261aa431e8795097a01641028ed903761e641cd89150152287c56c8a2e8f33106c1e24795892612b402d82750da206ec1278ec08da3393c1e2463d891a17c40a186370c6a00543fb86c10c7a3bcc3e1866c8c7b1fdc35d86c70036170425687b30cda016c11487990f0e30e2181c8df1e710246048801d091a17a210cc7950cc9024600e848d0032086404885f103c63bea0c0ca250ade28d2048c493003a0864246824d1e0e124c34984b11e36298435c87b50f6e29bc51280910c22060210cc2190c7a0c0c75846c98e9a3812181c219011e007424685f102860c0c31e87e70782229c6ef801901b6078c31a8633002a186c36486d1043e1f843db86570cbe1a841728251115118f600e848d0be2050c10c8303114e377c0f18a610d7a1f9c720863d00fa200231ec14307ee06fc630801901b6005431e85c90f6e02940908f0114b2284c51289a1137632cc4c148a78fce12b4724481d99f22072181c4af1c921f9a10cc01d091a09342f8814303c6124c35488a714c2086404784930d2612c435c84af0f6e016c1818d4b078a09d43da8f26860726ec5378a67144a26844ea8a6b0dfa276c3eb8a030c120fcc1818f29149d0c0e13a8302946327542128a0293a32e6c4b7497f83ce26824a9c015062a22623cbc2d10f2d229e00e848d0d52093478d8f10913314fc2a687a08f2f09d416e8ef100b509360f18b391eb20052081c307122500761268e27049a00744a983cd0f5e124c35481030f2e2f5c77c8eba8f2f0f3435b8ebe829b27445188b9b12fd040e4a981031802093200ec953049a0534081808f0fce007478f8e3d1131007603885f10286078c6b284930d52300400e83c504f209fc009863d0c6a1ebc76487bd00b61b1425987b3062e318406d81090f861f14092846f0f2d00760388d6509261aa445388ad003a1bf46378d6517ed300624986a90d821b1c35d8ec0973b359444b4953849a05344a98c01153e17a42f68e5f02920f0415a85211e5613fc0a68b9d116635ba5cec5211e5613fc03a8b9d0de130061268e2712a6023c0a6824d0206281c78b85210bce393c3e1886302e2166a4a9c14d011e254c6188e5e973b1dbc35b886c92a7023c0a68bff049a2e744368d6512a52e76600808f029a093435b8b9d17553006047814d17fe0934360814d10da359435d8896973b179c1e34a078be20f0437a4913842e0b92454c0a5024228944ea8f5d146909361268a60913317a42f6852110eb050c02d424d849a21d443686a10ddd21d6126814d011e21d43508c9090eb09340a68cab0f6e1ae463086b51882040c43a8daf0fc23ac41fb83ff08020e9c72f805b0c36195c32f86330c6e12cc79089391cee35744788b9b113121d6126814d1956))) (q (q (ReplayFast.packedGroup 6 0x171c668438f885628bc50f897d1f1e266c59b89b5112a17b406b88388717294c4f3838514be23dc4fe43858b760d9c50f838507160e541cf83a11c1e33dc4f289b3128a25ea1c2c7b10b762a741c7838d070a287c5298cf7936a266c4be8cb314192a764f385bb06ce27f44e78a2f083e0c9454e897d07360e8c48645bb8b76279a659c379196516ee6c787b30b75306e189825b04ba074c71b820708ee0adc60d45bb822e04343fb87d10b76171c0248df9133633dc4e74df98626096c12e81d3045a0b8416f87a30cc211d26c7c7b3022e04343fb87d10b76171c4fe897d139e28bc681c41f1a0536261b4836d12dd340e192837115392f1e6d48d8e822f045c7bc4aa7978e1e9c5b84117822e172e75d8a628a3f0ad402d41178f62045c4f38a63143e294c59089b5145e0c7c1b1c56f0cfd045e3fc810d072a1ec43e885ed0bd2172c08b840309f2148c28f84f10f361e9416b877081af028c0b480d6822f0d3c08b8363031a11c2167c7ab154e0d3a086ca61021a0b3c5ea87c90b3617b42cc8169003a2a046dc42cf94c204341678d030fda1f943f08a3b02d617b2681c10d14c20b3c63ac6c51dca1ef447cc7e5164a1032167ca61021a23e416787ed0fca1f8475c82b918ea2f9c20887430bdf05ac0b785ef0cd213fc2b54c758fca2b3c55485e8859f29843d88f8d11f2383c0868a610d52362411786c714be279c470891b12ae287c52989cf136a29245178a0d085615bc63a8d4713fa1eb41e78369193e24f456184231a060b3a6c4c8f9021a1b2c58c890c8083164402084de98eb1dcc6fc87ef19461be47978e0491f3043453086a91f2a3e347ce8c750732362450f8a531492273c5068a2f1d56128c2af856f0b22137c7b7804191b61944054804111f13e76530810d0306297a7cac7ed0fca1f8420685230bd1372e3f78aee98eb298408681830d952f9637d8dca83071fac72b410d94c23e744f38f950d1e1b147c9810d006e26d2086cf9514c23e743478f93149204340c18a6314be1aa463a8a5d1e5e2f9263acf9514c2060c3d88c749f2b3e547ce4f9f943e2c845c04f9d830629847b98a6114922c847ce810d0f622d8c5174f9d83063de67bc8a629f370dac1bc896a81171fec2e3808a9f3307844ad4f9782562fb27a8c07b1ea13e567868dc914c13e4e2e085989f23100c79584709ee71ef43e185e90a77198c29d851f0ad50eb637e83ac98eb29843d986c518c21a3c3e287c3176e362c63a869d03f238b427f84f91ee6016c03c80751e56031c0a08d5d020e029a7b9c76f1ee53e363d98a60912b13e42f44219802222520c1ca610d821b1c63089e7133608640c187b111761ecc4e7891919ef10ac67b421994c23e343d889e7136a29843608a53141a287c25186c7145e22ec59b897d0432243648689e69f1b2984363899b13ce31847c687f70f621ecc4e7842b1f1e0e6c2e385ed0cce02940d7836302493e3e4f38cf7864a25f41b98cf69f1b298c53087b1143e29845068a490d82294c2518b69145d2466068839b0b8a24626d1c42b1b453e2e70787ac84ef1fdc3638c61074206e42e381270cd635740c88276843306e42e382189f1306e42e381271aba06442384d898f6229824ceca531492297450f8d8914c50c6e251899c830717b42e0831b0306166a7c3c4a312453bc65eb8a5d14c6294c50f8ef114193e162b384029f070dac4dd42bb83fa0aea7c0c0ed06b53dfe6908a3495bb167c62d8a3b15ba1f9a7beca3b0fce1a7415a8410963b07fc58e495b88a2114c15f817712b537a628b8de89ef713fc48f4839872220e27bcca5f14a62c845e24f77861a11b275dca1f13d63aea0c1c18306c53dce378803d0d393da66198998912b004c00a88949ecf06dc3344f6197321f62126c50104993d760668efc9eb705e40d44cd5989233527aac7e50fc20ff420685290a463d2e79e859e95332a643f24f47979e3a3279dc2d903ae08b279cc1930c813cc654087e69877050c61d8e2298271f641998c128c2f014444986169e5b0a140ec4f2b82da05bc1a74f2997a21f82793c09b01793c8e3f987e908ee06cc5744eb38e463aca790c20503aa392278cc2d10f413ae63c78eb915d134560ca8d149c2f0b6c1e3454f89e2153c295477f86161d7c70b454f8efe153a788c27507893a263f28dc30fc22ba45e8816b1d11132600a84c896972d2c3d64f0b802e035a129c39103f6094a783c81b1d7d3c163908e4c9e0310846384efb9aca23c2778c70316593bb67278e12866f0cdc2c84ee386260e443fe840308dd36b62b38dac9db3379c4f64e3d8e4a38f276ac3f91e993b4e436859e9d9f0bb459a4ec99332004c3af8f429d8f1ff45684ec183de09ec15d4ebf808a137a75ec39d037211da75dc9e715ae27f275cc16f0cd13ace27c8d4e9d0b23c430488aa9c93388c27c86f49c47388c02d4e3d87f20c3c13e81fb057538a662d805a810f352c7094085810a021c22b410180220402713c40d0fcd384e1e383c5028637826d6c723003a36b26f5c6270c5229d4548860f07d21f6a6f4c51b0d09378613e805a9b5b1c8c6d64dcf8fe2370a6d6c4f90a55361e1798d869b570fb46d64d7b8c1a35ea6c6c2a91bc1017e3f8805e82cf060c0b381ba875b0eb460f4d8b80b238a26b7c56700b5292e065859e8593292c164877499df) (ReplayFast.packedGroup 6 0x23841178a0d0abe1aac251856f166e11624f5c9eb14bd31d6178877697e326d45f88a628f3314043cc4bf19492287c3048bf1166227ea5f8ca2f1f3e28324f5c31913d62f9e3f58d2c93d726d453189fd119b2c845984895863a34822e5c0410c6e18d43d983950ff61b043e888950cb219542e5830b08ea0b8c3d145cb8ee2112c2e5465f808218dc31a87b31b960e543fd861b0cbe380c50f8a2f14a6298c4e78a5f0ade1c345ba87d912fa0f340dc847705aa11c232fc0410c6e18d43d983950ff6287c5178e030ade197c5eb88cc8cbf0c2c3af865f08ee100c6d68c18874b171c6ae409193ce010431a89b5074a27ac4fe8a631b221be40488a5f19ee093450584f90b7e07fc4cd87b31bde273a4f5c7ed11f102463fb86c11d6e02421d2c9b5143e28bc4fe856f074a298c3f687b31a52273c5eb8b46874b287c5298041145e15bc31b86351c06255c470891b15ae364430886130df21c343818719166a297c52e8ec9049a01d43d9809311da233218cc31914c10b4e0ff89bf04b3097412c82d304590c661d2831917e23e544da8395143e28bc4f58a6316c21f6c05483cd069d23365f389e68b971b043fc83950f361ccc7c887408633010430d83a50ba22fc43d3891b1492287c4708957145e279c4fe89b5119a297c2e588db0b4e33ec67c84850f66273c0768c7514a60c644cd8e3f11ca20441e8882098eb19cc4768811166a21141e88da697e3287c51789e70ade1ecc5f3cb47139d23360c185ca86330e64020830118ea07fc4df822d04aa0c641a6463f906202ea1d2c0fd14c105be3fe830b0e3e1d7c3ce40fd9e6e32a47c789e70c6a18dc0b78f9514c60f6c07e8a5f003e1f6460f86f90e1a29745058a531e2e1b1434b40fd945e287c30d832f007625f45cd80fc82df1ea431a832f074a1fb43f287e1079a0ae45f3841102de18fc50f89fd005e25f42e38e7a8c7f2d0c6e18bd6874b1ea431a86370c8a174446688e112ae380c4fe8a63057a18fc56b8d910c22184c6d48357104a219442140f78fa21ecc1d2403b8ff616ec0dc83a10b8e1b1c6308d5d0252049c07b803b01b60c2c21d8038978f0e7c5f88cae92870c247a248cd863e27cc4a188cd144e0f3c56b84211b22146c5e34ca99e6e186c2e88f8f0f4e1ea448d8a49143e238451789e71f423e544fe83cf0c7e33e446d85a7076a0ecc2428d611b06073c6544fa1943e279c4f58ba714c53e7601e86f09f2b39547158bd697c31e8c5f0879c9f1f28bc50f856f13c2279a7b2c011002a3d9244ec011002a004c44e4f8d86d20ddc4b54f65802623c245ec36917420cfc0f088bc9e8b1b1c3ce4f3780822982741cb351042202442a80b1067e0d0c1ba81ec9cc302e4305858e9c5f29bc7bc8a58982700946094d3591fe34d261dc4051c5d306e2b88e60964b1fd44908b25159d24ee56d893a97e31ff460d4b0f9876016a54ecd0d17e12a5602a8e5e91f7343447d427784ee16ea44cc4371131277e79b85988eff0a1454a4031865e00c232fc65f0efd254e21b8952811f0164047411d80b204724ccc0571ec925b600d8e8284a70c3412948e3863e3d122f7c44d15390dfe1bf8b0e8b5f15242d744fd80fa13f2016c7f50059137e24688e2888b1c9c34c41178e3e2662086c09704e5010608b89df088a04343d88040821b38ac3f68f950fca1f845f385ef1501010608b84451c56277c0868f7909be297c50f8a49145e3aac5068a5312da157c2b786ab09460e6c020496d8f663dba26fc96d0216297c51789e711c2246c50f8a49136a3aac5068a530ade00c42af84a30d561166134859109be01b422c4f798e4e0e2e34b838b0d3125b63d9896c9edf287c5178eab1dcb273c2b78f6e9d770f3c5d0496d92da31dc03744458f621ecc08b84450fda1fbc4ef89e711c2246c4ab8a1f149227f45178a5f0c7e3aac52e89cf0ade0c9446d85a719f633e407780ed0bda04ac1da83bb07a209b4137882119e2131c4084eb997ae1eb2702cf6f139d350e29187429a13080434c4445888a045a5ccc6fb1c092d0e3f58d1893bf277c08b49e39a121e924efc7eb088925b64f189df168625b25a6c841026d045e3d88116938f06941bb8b4c822f045c0868b99138e0e546a185bb1d72100c2f48f170a461a5a75cc34f01ae17b26a1ca631d7228ba5bec7ad059f2df41674c3f83fe14225acc57b16b126fe0fc8d4292db26fc4b689dd8c462dd24e3c7b3173204344ee85bb138e27be4f78a37137a275c4c28abb86da25424e3c10d0b76383c55d8a1713be271c4d6897507b637c255dc9e7021a16ec70789b5139e25f42158c3e93bb298c08b810d157627744f18dfd13bd2aee55d8eb9822e043450f8dfd14912aee55d8ba713592e665cc8a6299a3171c6684b998f66279c4fe810d022e172c5cc8eb9128a273c52f8def13352e961ea8ba49d7304343fb8eb713ce02464fe87b3128a31744e7832501213ade2e3839b0fa1363e1f2833e97331ecc4f389fd1732383c2108ba499ef297475b8a5e84cb1c7c34b86991e2e0992668c3a30fa111763a0845d0d2d2a766c4837112d127963a5877a928b0e6471848958e3e1a5c34c8f17040207e4716438f83f22aca1c5cf17070b3d6401e86f4822f298c3d88a5313ce1ecc50f8117070a0e2c50684a314be1aac08685bb139e0e3c77845bb8ff6)) (q (ReplayFast.packedGroup 6 0x442536c0210bda05245364a73863a37c2043c02113ba2b9c0438a6d1dd62f5c79785e909c21b7c52e4a6d953e17a47b18e5f14da004c3bf8d3b056a29ca043ca9f0042277457387b3010e17a454c8a9b003607e47b98ab295373c5c53186b718961be475087d50d3a27fc0ed8ba113692a6601089dd0f662b9c04388971e3e29a47b98a14810f021c2248ee70b7f1cac72f408792762a7c7098087176e225c0de814311861f2c2df4a6d976e225a4ffca01183e27fa52dc1bd010e209c1e586eb1535285634d82b70d2d282e0a48cee8f331e640a48a9f037a01ca3ccc07900f61e624eec7ed0fca1f8462484011c96149c55486690cc631a42e381ba81bb0b8437b40118296004405389a302e2037210ec309043a096a4d1ce17079126763d2879b05ae0c524b2ca27130a26f452d89a3196628524abc30904b5254e4f989c5084a254a103c20704b1254e4b98a2713560f9455b48f1863a25921b2c35b17660d92456cb4f12d10b4e362839905a500863d880209157297c4cd86b1141913264fe8a531e5e297452f899b0df62fba23dc36916750c664d28b9512d50a3615c841a83eb2a643f04117975607d42f84021945e0c6401040f598b23632010c0f500420a3458c8116851b0a3418cc021072a0c641f8834f0152372c50f8b2116c10a3607a828d16a200844778318851b03d40108e2b022f292450f8a630f6618242b789b514a6273c18e867e81eb008418c8e55051a31541f881f9040211ec36087b30ff2254c07a87cf13d6052c3998b270d2e1e6c25780770ee103d610081f9022e116438f849301ea22b42648b6911e2282c7b244c99156282c26448ad915a282c703447b8042395418c828d18aa08041ca83f1069e255c05483f11276384c3b58439086e0fe470384c916be3d921fcc4ff0be10f0e67287a4851b287c0108e550f6619ec52489b5139e2c84755831d11a107d60a188c28043008451740f5895e0f0c043402188f600840fa818301ea26720fac0f508f600840fa8a49143e27747758f2f16aa281452d828d14d907d623d81f500420c641fe80f514a6005c5eb8ddf0df22fac45881db07f107d607a847b03ea2d467758a49143e2d5453149dd943e2f5c59083990ade2df453143f98d0e297c1a3c6ab141907d618c802107fa03d40fa814b1afa1f3c31682a913ba1f8a0fac31900420ff407a847b03ea0d1c0a188b1040a0adc6ef43478f9e0f2402c80551b1a1afa0fac31907fa3b140fd89eb0f9e377c2948523029217a45a88c6681eb0c6401081f501ea08ae14289911d361d74009814907923acc6a540f5804207d423d83190f6626445ce83f902962fdc11580f517e20d1c5514bf19a9a13e46b24b9d863200840fa89910f660e6471e83f917ee282c7628d4d0e4613e45034a0b829603d4505834b186e397a505c14b014e31ec54f40f5818603d405343f9863200840fa89910f660fe444b49918ebe0a0c74d43f98a0200840fa831903c600542248f6900ae021a1a3c14b1a960d1c27c80a718f617ca115cd8d040a0ad46be41f588f60c640108991050a07d40ec83f90f6608ac16f82e115e10fe618c8ec507f20fec54b8c6b1cbd07d618c802108f62644505828503e207d43d98f211c461be42918ab118d617ac0a48a4d17fe2aae1e68a1d8fb2298a505c285002e0ff46a98ecb0792050c54088b11e063c824c8c31900421ecc4c88b9d14160d341a9839b01ae0f241e382831c4a1122505cd4b07f213e450e889702962aac2f98b2b14152e7618c8b9d040a363415b82b51e060f125cec31903f6287444b814b1556397c5958641141630dc27c8d4a95572aac3a44a1d8a0228743a48529176e078c5a8cc7d0c8128762808baa93230ff4694899113bb1f041a649919322081415b8f031cb526460fd8ddf0e5a2c3a47ec05700aa1d1223dc319004211ec47e89910d821ecc51189dd003607e455a805707f6050c71183c704fe112403d85051439277651189dd13d5288e02a8201156927ae6a5805b02861f3a4eec7330d2e27ac39989dc93d714842578efa93bb15bc34b8521095e35944568e851611264647e8319004211ec4abca63143e292452f86091762297247ec31900421ecc4ab86c108b21c7c47e869903f226440438d4b0786112461b8a9f00e5264627c84af1739255e0108319119a1ecc4e7893b010e10744a28a4912ae27cc511899111e625ca4abc56f13ba25f24a2c39b0c4124ee39484f91755233636289448c43352c6a6834f0402033402d44db8e52388a23dc47b0f66131e1fe8ddf14761cec39e81431c462b7c316827f1542112223dc7271bbd113e34e801d0d3100865178021143e26d44fe8319089e11ec3a58b431e5e1c9c37784f91c99113e524844f08f72334531444f9686297c6bc862319f2255c48d88e10ade109418e8369084634041ad85a719f62b0c0768821089e08441788811127611ec5b5444f92ae238441085a7123633c426d84c70c42192c408893b089e072a49dc45108ae0f343248b030fcd1ab6413828888b31b0411e4021936a294c4fe8a2f143e2fc44f58a4908b2266c1ba86ad0042128c0f38d1d17160f345a840219336188c67c8957123623840104249833e1942010c6ad05f2079c1ba856f129e24ec12485a7016202dc0108819103623b4719847b0d11116652486231236) (q (ReplayFast.packedGroup 6 0x9446a58567045109461e383c50286052c6c688b0845300843fb87a30f360b4411480f794c6283450f80f702cf2c4452940f794a6128c6398a5c81b70efc04280410042390404380db0ebe2f5c3d98a63141a287c1698b110632273206dc3bf010a01040108e41010e059c128843f05aa0b7c16d8a6301b61aa407b8a1f0de208261698a0c81ef1aa403e84d30df21f641e68ef51afa03dc506831b143d03de6d684bd0411036e0108e4114c631843fb87a30f3a197432a86f901ee036c5fc8d7c84a3059c1df808518c201040108e41010e1fdc128865d0ace1954146807d01ee1ecc17280db0032300206dcc650242301c06d817113450b961418af084a30efc04280410042390404387f704a20a36354828d05c30a0c11486f084a31e8c3cd82d1045222e412842299866050c1e54167877e021402080211c82021c3fb82290d52059c53182e51de61e3c170807d09a601e47a18909153e01d2172c789042e0b820b3c2290d520efc03e84d3010a01040108e41010e2a7c0b38ef30a760a361708a6284530efc04280410042390404387f70f66298c11482d50f3a273c10b8a0d143e2f5c18c8b110635082603c807d12121c9403a82091c6908a601081670ace1ecc72087f7099217b40a1805b060a1e74172828d180a08a229dcc91121201d21dfc02100820efc0b385651416380a22ec2b70d7d0c66516889513650b865068a1f05a70c6c52941678fee059c2e3866284ff30bc556801b00260866268863c842f2a54619411d925a040410c889d1eca32cc44d411780f61e643b84085808200843fb86c719a2012404286350c6e380c184811707321f4412d865505c21e8a08bc041004239043fb87b30d8e3344042861b0c6a18dc7018049010e047420e8a4d12861be408b89f3144e29ec4d54117939e3c3c29d8116823b39043fb83090d8e04744a18c1904fe218c1e582831171021601080410fee1b1c6688049010a0c24169839904b6097410b81fb153e1172169c041010a0c2403c80210fee1b1c66880490f66021c72082d3149a3a5c4a18c1904ae0adc72f874685a7010404280210fee1b1c66880491c820c24363811d128630642f6827f8286016c1468f10823b01e403e82dd19b20f2c1e2825702861f2a042c02100821fdc3638cd1010a0e6454f8be303f607c45348896810b008402087f70d8e33443d9811d010a15940b34251851a0f1208eca0b0041045e4fa89ad11e225d2043c02100821fdc36087b304a218d431b808704fe380c08b811d149a0b5416d8aed0f3a1cd4711411d85a6050c06b8741023a016c2b38b0b15d90b4e1e383cb1a960b4457641178c6e1b043fb80f70caa045c52682d50f4509fe043802104a218dc31a87b300821b043fb8eb704ca380c08b8a4d05aa2bb43ce8741028617c478b85050036339a08bce41022e050c55a87cb1be9045e1e5827f0be23c5c67340878042094431b86350f66010436087f719a20124169808506122bb40438143022e01040108e410f66094431b86350fee1b04668804905a60214184861b0d6e3a5c12d831904ad1ade02080211c821ecc128861b0fee1b04668804905a618dc31a808506122bb404381430be20f2c78b82d90d36096c18cc1db06ce0c643d487ab0d6e27145c889aa8d6f273c18e8969173626b218cc953063214ec4d68b2f12e914ee5cd897c82cf19a40b385ec84a3094402044c9953e09fc13a845d94d201d2128c6c10bda050c22e408786121b043a0805b128607f466c8256810b380473b8939125a367444d40418042021407e8091136a1ecc32f802101fa024402086370991021601080870c6a18dc04287b30c3614ec7018a1f139e10dc517856f1eda1fec2dd83a10372171c6ae86cb04a211d229dc021010a021c31b87b30993186c1d28a1f1dca28ba1dfc6370c6a380a1d2c5bb074206e42e38d5d0d8a31820f7c3a103720e920a6c7fb07423e2208bc3cd1345021601080870c6a134c31b861b010a1ecc08b814d1c06287c77589cf14c628bc61c8a1d0ade0f344d18b7514ba050c0a585e712fa22c41cd81db03de225c0f888ab1ba2294a0f7cbd70922124c3458a52829b021c30d81170f660214010863509a618dc3f687e50fc210041fe8e4b0a46359463280db029a171c65885f1077e0f043b48897002613241d189130fa20944092414d94a6287c0a689811a6628244e18b9b12e1045e3d980850042021c31b86350c36045c7018a1f139e0a0c5318a2f03de15bc5ba897d073614ec6a58e231a9a0adc69c453b80b213e472486f70df229346078a1c83df26d44fe8a5314fa297a08bc7ed03e90216010867b02061ecc08b8a631e5e021446688ab14be27f452e86fd16e6266a042ca630d6e30e4750851b12621f5418e89ff084a276c68083691742070c2298085159236040f6815f1cf1045e3d980210206021c31b893b022e3c5c2f38a5b08923b9c4d186f91555040e3f68e46810f00844ee853b143e29b40438a9f0bda17a40a481430116035c08188ab15cd040e3d980210ff60e7c08183f1069d040e0248a1f0ed22b9c35481031c9e016c44c830d115209740f788968207016427882071c0610dc13f810295cf2f5c7758a53165a283229dc021010e1fec29d4ab78092097229dc5ed0bd2050c78b8a9b0f8614ea54dca150d2e148c02d4a998086) (ReplayFast.packedGroup 6 0x3ac442583cd080e27b44dd8bed14e605dc0d3415f94d6186c5338a6f164a293c2268581058a26ec18e830305ee1aa4535861b14ce293c3a6896111d61744509855f14c2192c328815f04a21de43da8301146a173c4e9810b098e116c0d382eb057e212c548850d0dc5131e0ba843301de19041af854904161a9a22dca13124a186c51a85cf021636dc29684c50c8214e427081e2860716642cd89df1d1a3ac40b48a3a85ef16043a6896111d617446da82f70c9505ee1c88e3082f305ec0bc835a85ef1dd4328815f04a10b162038add0fce12cc0388e8d0d2a28ec22d81e302860c0a128c6ff0e021862050c01514ce27545378a590cde094431987f5014228d45778a250ade2e444dd425194ce29ac3a68a59149e2e6450940a18fea335200aca6114d629bc00a861b014209444758925144a299c4ea8a31140627b419282c5100e191431986350c6e28d474f856f16ea0af417b835b01da03bc19283591a4e2d1c33b88151026217c427821305f205740d442f7940627541b38edd06de26ec4d082c98d7238c2162c9d5064a280c518867b0fca23e41e689bb0766239476e833d058a3402128c01501420eac72388070c6618d431b84c711d624944b08a2514ce27545188a03146a3a7c4dd874d0ade0af476e831d0f5a0d6469386771586267c23d842301da2054406881110ca29d4410881f0dfe139437140a19d16201c32b84cd13be12cc746868f02860a3200aca6b0432296400a80a10c6623ac4928a2514ce27545018a350cde1bec4a58be50ade23d458d87ad093a0bdc2e540a18432296430d8a670ba21bec4758961149e2894501874d129623d405082f70eea129424e852f103902162328a24802b005453789df04a2195c403401594d6005453780851eaa08a43f285990b3e392c2e18aa91b75021626684930432299c4a58a58802b29ac53788071eaa08a475887e50b32167c37c83cd1c9602a455481e30be235941e08bcf0b720c0400a8c670592076c0ec821b01090b2610c8a590d5a2ef416446ad9a563b741a2437186e2260a32fc72512561e7232ec6b90ba518f6384870b104118963898948835306a422b45cb91f60c9c685459d91fe334c69a454f83ae089a116c1d3045913264108b351022132407681c687af20244088b35108a099c1eb853b826e0ee2269c2a9051102260448adb0eee1dd428888b689a3050c51d44c9905220240768d48897b29ac10cc2191425119650984a314b111765e98a9a88b32ad40fe805a8827189443943d187a22a421dfc72714aa111213fc55f098a2d6c13f865081071f9404187e0874b0c443ce431b83fa095218cc03d1e810ba61008d0e85c30ba42f642df90da12dc379852505a21e7a16ecc61023d0b4e0fb8698851b28ec02d87e7056a1a6213fc19f116d09de068835484cb11c4209847484a31f843f28f5501072fac041422991161f9210cc6ab14b102165358a6714b2268447489ba802b021400a4217835a2d9a104ca6714b21c0c53741978346114a0a6c0c50b39047643686f68017002c2cc41179eaa1f9400580d50b3d00e601c89f2820b1d9c37b41019552359207ec6ad079503de3d7804081b709f439286f0814319bc3a686de81230b8c3b640878e9a3542042c4cb14f101863fb86c719a101063d88010807713d4295403993ea27444e040118042010400880fd012226d42e5865e8023008402087f7010a004462a83f1072a0d3c01c84350076018402480d707923634363808680c316ec0a686c718c100ee3fb8395007210d421c83f118aa0e940fc820101ae1f3c2f88f1708b100e61f88a7f08e206e406b4011810a01040108e410fee004421c8435086e00ec01c8c6114c608a408e80a1143e065c3ae821700c2036a01dc0210fee1b041d28049010e00ec31a80f701b500ee01d8f6481b7159431a87a308ca19a201dc92d1cee227444d8939020203a405b836d1531004602080211c82021406d807d00f200ec008803912ca287c082875f032d0416020808501b60044010803900fa01e401d8e41143e2594170819680230c2c01087f70d82004457682dd0da1036e02080211c82036c042810500721ecc63082290142045c08e875d14c6287c0cbca5316220822082c0210f661b042dd8049010e09943b8863501ef151c2f440db808200847208085002200e463080db0f66086411480a1153e04140cb811d00c222e413f86d100b203da030c5650fee018400e8a690cd213440db854f00b508a613b863703dd08666d68eec81b7008400880391c821fdc2dd87b301422a7c06d8105032e04742b287a30f360c443a380f794d213c410c40db81421e6408e8565042e1e6a050c6350c6e047201cc7f70d8e2f1c6688048802300843fb87b30d8216ec02480870022159c72780391bea335a01cc5671c9e1d043c981b7028600e40b940118f361ccc3a08e4f036e050c0b986690cda11c467780d9014218d400840878fee0e7c6fc8cae810b01040108e41010e02141df80db0ebe03da06dc02100821fdc043808501b60efc720822905aa0b6c12886a913220a342b3878f1a96388c62781db17ae294c5068abd143d0a3602080211c820efc06d8087010a1fdc11482db05aa09444c886a90f121be45298a0d1f0e287a128cc190f3a352c7118d7d00aa1172114c2290d520b8477842298042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1a556c7af136a0c746bc4aab945e18ac51e4a518532294434c4aa983721ff423b46b7996e323c35b8344953f0e5c6374a998fea1fa254ac54709bd2a160cc845493bb103c4ee4a7f8fda33421c7c01b071d29b6257805a94b707fc32e8a3b0fbe31ba52ac1950c81294616282af0629293614c82c5062928ce0668a32948b1fc44ce87e90ace1032519c383069d28b60638072943b1ac45b94a1b8a9a19023b4c7690699282e1cd8e64822b1c7c66b41138d2e1a641c2890309be151c37840bf8226045404a80be94131d743af88fa940b21440f149ff8ce6084a3e6c07b0f9926ae4d78d6b1355126e406849b152127d637885470de927ce0ca88fa824b17141cd80d10249277e1e483c5031a11224eecbeb0fc5276626687ac93af1704739859b1abe274e064807293a3393c1e349c387ee0f1249dcbb7153e01ca41cc3e513f91a8e603881c878729241e18a1e816b35ac50f40ad8ae22b1c2c58da5016a02b458945cb850a0f22263c7fd1ecd105634c8697040212cc02d42539a1a23720a7c439078904e63b2876711f503d621c88fa805300a409c80f513222a0209cc40707220c4c79140f58722101c1a78aef0fea0e4401487af080e00fc06680c3098e1edc51d87d30f6a0d3415b8d43027218b407a80150bd103d649d814f00f203d209cc0a91e7a172a014caef0f6a1edc3d7813900921ae43fa87f3080e00fc1c886a5069e1a8c1a682530152035c0f885cb0be217b429184151a860c042a28c7b00b6242401441398fea1fcc3d78407007e0e443db87b5069e05ec1a680a901ae0adc0f885cb0be217b42918d430602151463d805b0a0200a647d813900511e4e3fa81b11c3e11c203ac74d14d500fe03b85291496148c1c8807507e200fc0f883511bda1ebc79e87b70f6a270a22dc6bd0626095201fc07507e201dc294852300e6124441c803f01a21edc3d78f3d138501d603b85290a460e441a7834d019607c403984910d46116a039c07300e9116e3d780770a520e4445f8523069e032c1a681f1092200fc024845b099623ec3db81e3138501de1c88c8d08061e4a03ac07700ea23ea4e1c9831486275451a89b38c562eb241cc839135b14a42cf499180ae10347ae425b9c9e10e4239422d8d8e17143d98049045a096a4c0ca250bfe290a4bac7630ec223ea2e6c5cd0ccd25663fa8acf08e1253e4f389fd139e340c4be49018fb629ba18bc2a7062d0d7600d80590a5238b2113c73115f9074e0e9822682c307840018cb7067a058466040358bf21e9c3eb86d90bb900ce019803506ba24024a4c39d15c124e62af8dfa921f27dc48789948f9b01f4224407f92721fb44a4807f0f661ebc3d88f6e82ef17d45b0407f9bbe24e41fe807f14761cec069817715a61f343e4c6950b4101fe4a78ddf12b201fc49c8ddf0fd61f243a189718a5216623e4c943150101fe49c87eb0fde01fc4a483fd0f9a1f241a68177009207546c6872d05120b6412d49599272253c6ef83fd12b205dc29489658f7e16624acc3c90f9a254e2cc859b0a521daa4a7cddf12720ff402c87c102ed25261fe87e507fa0e6c1a780cd117e03dc061893b069a075415487ef0f66252403c82891502377a4a4c14f134611241e3493b87fa24ea4a1c0d30b3524ee7288d5292730ff43f249318e121f5a496c6bd198523ee47d8e9e925715c46b149138bea162a47dc7af1c0523e61b48dbe91e316ec3fd8bcf072a1f423c1c05504fa1e0a474c5791a4908b6116825c9133226451b48e58a4a19a245cc5c31abd1ab61ba82f903ce109418e8b4508a208343d683e107c6253c1a0867112b119fe0698d228c330e4476a44a98ae22b2c3eb858b0546058428c8b35102e014441b887b114a22e425480bb066a186435687ac8953001404c867f095122e62b8858b0a32128c24a871b0c3202ec04c80970f5a1b6460d46198b1614645078619101122c62cc87e10fca14a456748ab8d1e3e4a454c193024d22762e0859a87a30f4c1e84899930a281444c89d6913728cc4eb48999d86225244bc623112b302c6c2488b930a275c5ba8a36909f0f241e2818d1499133642784cd142d21ce63b8f2490d719bc431c4a30d5e1a12427c4cd17e5209e2ff8b08903f01f418a413982723b6a40ec8271c120f1a3e5c33f07ca0f6c4ec4799884a11ea3c9cf4d00b505362e2814c8edb1c3c6e647698402016a379c6970f921fa2368c1db06891afe50d8a4514a217d451346b790120f8c59a46ad91da19d438d461984d20c844a6871a81bb161c06e45cb944a3554266858e8a731c3460144e584a6016a1e1c4cd0786163a266c5710ade28a2263c1f1080e3ab222dc21f060e096a1e1ca1b0bea2912181c01902110bde5b681e1118e19bc5e58b491bd20ccc1f687ad104233d445a42d7872a3232094c0d30736171471c8128858b0a6403e82d719ca1e6a14ccc43078509463f687e082ef0d3c6a680d3056e016a0afc1c305820a64109886b05f502860b88a3a802b005405089d514de057c0bb89d50d522894535861b164a293c2268a130d62157c5c98a611342194430587b504a205ec4dd425194ce0c74693892511d6186c1808a3513a615bc5bb84c716ea1eb407681a70cee2a120bbca2514d6186c5338b250e9a27545098a4f14d62584475844d0abe2e4c32887751ed6182c37c8cff0fce) (ReplayFast.packedGroup 6 0x92631482488e9f17146f146bb8b8232bc630808a8d231fb42e088b0835706ac47c45bf882e01021fcc1e107f209a226dc171150112a6576873109372b3c3f4446b89522b1a1fcc7a70f562d2a1e1c85f04250b7e65086870d0a078424d40f98dc61b943a8874f01f10b5e2e1859b1abe0312140c4d50b1508e62d18e048447188c2d5414b8ebe0b7a0a2c31d1f01032e3ad8c8080e7032c039413f827e01ca0a0c14500e503fe07f80728183030403940c5818a01ca061c0c300e504260a580728147028c0394093812601ca00bc017021102d64b989771596261201cc0390e4e004c46187290e3e1be40a08a63044602d451e42258bfe2cca0a0c0130e4e1be40a042238ff617040b6c1b7119505065318a490fae17e451e40398e4e1be401c8c4a820b31744b7898d06e6270206ac1f903b100e63d980390e52004c46187270df203540828a63143e3a4c3eb410581a617043e4844681ab04143948039128a1c9c6a587b11132004c46186f90cfe0352082c039119a1ca46a587270026230c38f82d7072a3154795834f020a02a43fd87b10785031e7498a1e8073004c39588c30e521c9c38f86f9018e34f434a8c5b1e5623343d987b1099a00e420189e9020a1fec64b80d51115041623b823908e1035635f87d680731ec45318aab0f661ec43ec83cd141638346c88038818f1ecc3d8839b072a00864a78a2e8027230c0098105018e03540108c5b01a61a542cd87c706a103563d780c79232041400980d511861ca437c89ed149e2d545128c5b01a61a5478a80c6820b050439380d5020905063d7872714c6035437c846b13cd041637c822481930bbc3bb4019828201ca009c0d914c2006406484ff0dd61ba408287b50026088c00d81d90d22133c353410581921cac42840c9803203247b181e3002503261408104814f05b4009401981aa230c00c8f5301ba01cc0a080c90bda23243db8c7b014d037628084b11e95006606c872b01aa00640398bb70a02245430d863301ba1d9c1fc89090d1e1a9a1fcc4bf144a337c51a4225844a29ba00cc72b1ec6230c0a080d90be21ba4393871f01aa1ca437c80191a261a445378ecd13da2664063cd91140500660a085ed0c6e23ec31987b70032031c0538107036a05cc1e686370c66186c3ec85be8033006426786a7043e3b32112ced91375036639580d9002e275c07b40d99186089406c87af0082034c44e42258e561ca43b5889d01ed05b6112810481b3230c2f686330f661ebc0208f53113a230c0b680a91ec6035439487270e3e1be406c85c10ad619b43fd83f90d7626f21fccbdb10e617bc3e58f1281ab1cac461814309b60fe407b88a91ea622744eb80c901aa172a2dfca3701be041c5bb8e6d144d0fe648c85bf11861be43ec8143079a2a340ca83f9134623ea454c5bf1186050c45449198e4e29ba454c5f1119e1bac1e58ea3032a166c2d8864089b7230c0a1872b09b61bac2f9872b1186050c3948d4b134630dc45488fa89b7136c72448a996561ca458746d18fce1a7c1e686d08ba7187c2ef451f8f4e1f5c2c1868484730b5473741ef8d7200a42e94185807e19720a6c8d714d504a6630823881171ec41d081b903de22a4045412581a20e6c6308129024a1ec448c84b3117e147c1a84125824a0e6c2e28ba9030a0534543810892cb21b44938ccf0ddd239e0988a9290730dbc18e88e6900b0f9419e425980661b1c07b85c10fee1f4407b83a3073209621c6c6c7073e32bc3fc8313045a01f45f040338f5e03dc080873f00661aa400e81011f26292401dceeb1e5e283459e8a5e806703dc01983a3073200ec12cc89d1e8e3e4a01dc1010f5e00cc1c68399136a0e8c1cf8eeb0f6220e444c403381ee1ebc4b5803b136a1ec43d98101145e29247758a630c46283477c83eb006617142cc84931246297c0fdc6ab14a500ce4e7831d12fa0db40748ac90066071c6458cb914be13140ce403b82021ebc07b896b12ca3b2c0fd87d10f66171401d41fb92ca040407b896b1362201201dc0490e7e09640fd89eb1496167c62d807300b613d401d8c790ada29a464485ea93d7165c1a749b19d961efc1a7807701962b54039496b92ca03dc2e0889d1f261f446dc8e8d014625ac7a68ecb13d612b4039496b82021ebc3fd8eeb189520e641c87d892cb04043d78a6302020f3477587d8915f25e41b689ca8fd725d435345ef8bde25ac4d2837713811aee70889a88203040407b434782e20ad41a58410820304045ea83471b721efc2cd4347820225945ea4101915e04040c188d6822f16642cd80cf022d040608087bf0b32124c7468143022e1ebc52983471295045e2598a3b1c99040607b800b0fca17147258101022d17be2f78d891351081e2748e4483071ecc0c189b1040e1aec4da87eb139d26c64d882070d76245c4ecc57714791fae3f58b43040e1aec18e89d919463ae24eccbe7040e1aec3638b43121926c610386bb0fd63a2402049a78fca3ca42cd49138ae2244a456c07b00f21dc23cac9b1134e22b44d44207840e1e543f587e517a2395c69687210df22d0c3d789d90b3e059c249892293b31ecc70789d8840f1e5439087eb1a5a395c3d98e0f16861ce43f28bd1040e27663d78bd70f6200444ec42078f5e166c2cf87c70b8a0124667801b040d2b76053807295b72f5c7c54abd83ce)) (q (ReplayFast.packedGroup 6 0x10b62c280b10f5a03dc216842f108614ea07bc35715ea03dc421437587b6007440787da80df0f6c3ed86051bce146c02e831f00de0dd2040c08106ad0b1e1ed831f076a238c163808086eb007c3d6428791922602017c05d07b6379c3ed86050c7a146c02e83db063e00bc03787ac805f19dc385802e848b19543b64235924a23ac53b414b803a23ac492805d06ae2bd4136812f11cd00be67486db005d01be2eb8cf5038a238a017c5370771007e1508e79009500761ed831f00de00742e08245003a007c3fd806f0f66052c2e083db06ce1f443d7802f139e10ac1ab825f1bce3be437c86f50de23e4c4b58a94805f17043fd83670fa21ecc3628c61011602d200fc14b00de00742e0802f065e28046f3870d0df227ec6af8235003e1b143d986990bde07cc5494235865e2b040ed86990d8a26120a5c06f003a170401783db063e1fdc143823513f61b043e88367029508d600e806f005e0a1c1ed831f06ea263411a891c86eb170419780610f6617bc1224287803a01bc2e083db063e1ecc65786bb016a052e19f80a9113902d6197896913120db44b3401d80de00bc1ed80b5003a27e40a58a47050e2f346ad89970d8e1ecc3a788ae850f076c0f38961132d052e05a802f003a27e403786c10f661d3c3d889cb12f22aec515401d816a379c37c801d0d8233ac05a801d07b6379c37c806f063e2f341a180a9065e167c2cd84b30b8a052c3d985ee82971b043fc89e3062600da00ec3db0fb6379c28d8c2d016a1dcc02e831f0e061b4c00e88dd1a0e36a42158cc4803b379c38186d307b61f6c28d8c2d159a02d4037802f00ba0bb400e88d513ee209440b8865106e052c0ed81e712c226520a5c58107b60c7c5e68343021a0db4652401d9bce1c0c1ed86f9016a01bc18f83ab049a0dd41a180a90b3e2f6400e84b710da052c786805700b2399c2f881e30a9a36cc143811c86eb379c1ed87db00de0bb4369851b185a2b34017805d063e076c01281e703c21a04412881710ca211c13983750f66226a1bac42b168e0d5c04f8374913727044b0898889bf0db45d940b5816a3d3c46b4375810203de0328136816b1ebc52487af07b6379c37c806f063e0eac5668a53006e1b143d88a3d0a16167c25984b1016a2b8434c8c6b06023e7205ac06f07b62b343d98a3d063e379c37c850b0b3e3a845f6812b1d1901be07b87af147a366c50f402f94f6108437c835704be0dd444d867b0e0600bc3d78a1f084229ec44d867b0e0602d418f8ba515ea04ac2f886f906ae097c1ba87af0cf61084226832f0de2282431b89110756171403740b5863e29ec37c842106ae097c1ba889b0cf61c0c1ed87b30de21bd43ae84df0b32167c2e280a91f1a0cfa017c44d07b60c7c2c08d37005e2b2c05a8a4b008102d61ed87d3121e28e403080b491370dd43b98b3108422bd40ac8a7b0a361be418f8da900ba1f4c44d8ac9158220940ed88a30e361b4c3818c631372160402080c6937329ec1ba8773063e10846d48b310a36017457a815911362b2441288a30e362b041ab86db10ae07140f6822f00a2224c4cccb3108422bd40ac8a7b0a360c7c01b87ad0c8a175c30a489b93322cc453d86f906ea226c1bb8369063e0f6c6a080610f6627144e689cb0b8a36544e4850b0b35226e1bb83690fa616044cc8d4100c21ecc44d49998f66382a1bacb3108422bd40ac8a7b0a360d5c18f8da900ba0f6c1ba8023012e20944108b3510ae219441a884111ae29f44dc8bcd06ee02f44cc8585026e019442187ac937307140f68421065e0eac1178b1513710dd619f834306ea00940e288d7104a29f45844961995e1b1c1cf83130b8a2ada02ec05d12c12c8635e8d568a1702a41a181db089d012e340804a88fb11f45bc447f88fe177466f850b196a329a589c10907912c4665588fa961f3c7c03885f096171af45304ae195c2113a584c85703d9281e27c872d140d2b9e15a817100b52b860f981fd00b600642f64aa383ee016a453c59b0b32033c54088a6952703142cd44418de21bd42a38502887f32143b7400b80160102128c3c50453110421f88fa81071fb43488f930452020a073c7ed1f261f9412885290819038e07380e314ed2a3603e8ed694d31ebc797483993fa20e44e74a4b8eb61bc2516ca2d15b91bce37989a30bda17c42a288fa8de70524551403b942200ea086c0bd00060432207c6f31476034c2078d228de7292c51b85990d3a0d2c3798a029497167c51bc4b31c4d289e7238ddf0e62201a4c5c5f91315282e0fe825693d70ddc19f49bd85c63b824d8c1b111f526662ff8ad692d33e6c4b48373134902b62ff80ac930b007c4d449778fee17043e849738bfe11aa4b5c01d1f25253e3d9874f0d8e04924a6c60518551c0e38187d30f5e082231dc6390c7623ea4a2c97515d61a9a48cc0f704b20e323b8c79d18861dc2381ca530e06297248ac8bb0f91232e3fe897518ae232a484c7fd0c7218ec465c97511f60c2c3ce48b1864e253222dc1f108b510f62e3808a887710ec21e88fa91531ff4201847108de06dc44cc31100b51db676b85988a27192c3268515167d0b7e59a876d03d21a32027c04f0a36144c16f8b891e0d222e3e489ec90a31af41898d570f3e1ff46b647e98b861682341c1b90ffa25222c4c6830b111f2e34c820103f2275a3e4c7af13cd) (ReplayFast.packedGroup 6 0x199a254c9b5133620e4531411393522afc4c640398f76171c630808b035e18dc0ca8193031e048440e890d0072044a222c1af0fee171c09384450fa111d60d787f70b8e0e6c75b8127088b1e1c0c9866a88771c0c3eb442f831e286a216cf3313d90ee6061834e862f0b4418b4387880e30ec798437d87660eec0ab8d8286f30654321437586261af42544357924a1ebc48d404180ba17e460187db0bba177c151850f02ae341a005c0410b821fb400542c780322b72150c28504fa050409d84f700b5094603c807b04a2277a149c7f319450a1e20387e284e71f2400e89ee84cb221c277421d8c2232720f6c731159e2d4a0c0c59f096610341a9417f827e016a0b1c5c31cda05660678e7282971b0c5764137880e3aba087c71f1495043622287270d2e0e142908e2681ff1c345ad40fb828e33ba07bc5330c9902ce1c98aa8813f0e4457b409b861a016a037c06f0d31020634387d903b60f34762406f83e607f44eb404b83ea2f52017cf530e81003600e800d1bce0f6c3ed851b01360a84012804b00ba0c7c4928a0308420d5c57a81c502b2209440b8b351146224401787ad0bae33f4040822f133100be15086810db61c6a015c5c30b7a0602006c01d00962494006809b004a01741ed8de70fb60a8428d809f00560d5c0e2806f045e079c68386db013600946f383db0fb6146c150805d166a0c7c197802f0f5a22ec67e850a80df379c1ed87db0a36026c150802500ba208400e8925063e007c03780810f5900ae04d80251bce0f6c3ed851b05420174006809f102e21c441b801d0216113418f842b0056007c1be833f0f5a1614793409f803a012c53583db0fa60c7c19783ab02a2183c0ac8c27149e0ed41b387fd0372107413240818136379c15083db0fb6146c02e8025104a21944108855102e211c18f81ed169209cc04f813700ca05fc040400d80960074535801d001a0f6c3ed809b03b6260c6498a4f0ba2052c61680b313420c4c07b810d13a903de04d80251bce0f6c3ed851b0542017440b884717da360c26f40b3865e08bc45d400d803a260c0068dc7003a0f6c18f85b706f20cfc05489d5144a23244a88a34801b00744c1810f01fe268405989d506da0032059c7fd070e03da006c01d13060f6c18f833f016e03ec0598925021e03fc322809b004a01744ea8bed08560d5c0e2829302c61f740068821116a215440885d703da19c43d6400d87b60c7c02e801d013603fc0878983016603ec19f80b7144a27545f6842b06ae071414981630fba02a42838603043a21140068136843b24940128855102207b423c867b1995058e4d08313124a1ff40ed86f91aae012412b8cd902ea058c38b869914b1058e01288171042007c42388110f5a15f409b410f803a043c58589a0821f0074087809a82973c6c585897f14b1043e0f38f1b14b103fe3fe856501fe0074492852d00f6026c012804b00ba0f6c6f387db0df2146c150810f1486181451f814b14ce341c50481e70f420c4c4d0410f8df23c6c5308c410e0503fe04d81db003a0f6c18f898301fe289405b85b7067e26841b38313156d03fe00e89830aca01ec3fe809b03b6371c4ea836d021e03fc52c891d13420c4c3d1897514c1043e4c1861b0c6a18e45218bad146903fe2b287fd01fe310c34f83110966131c02d410d870e2ada07fc4c70e8103760dc80dc81ef0c4c21d8475036223ec024821c81bb159462187a3188a1e0204dc05d00960f6c3ed8de70a360c7c1a1802301ee19ec0b180dd1a0e026c00e810d13aa1eb421580fe821b00746e340ff8db60d5a06ec01d063e36a42158286813703dc18f83db06861f6c0b18de70a361be408780a9179a012c00e805d0756161404d80ff0e160a5c6d483b902fe04ac2eb8137108a210441a888f017a185408583790c8a299c5128a43134203746b4844f0bda07cc2e785b315b903fe04d85850cf6058c28d86f90152008c1b388171a0e20dc36980bd02160db41bb8379144a275450189a106261b0c2cf859b096212cc02487b7043a09743b881fd03e61ff402d8c930b9e006407f8adc81ef0c7c1ed83430fb6058c0118bcd003a03dc2c2809b021a02f41b682879b8e2752086c3db0fb6379c28d805d063e20c441b8841102e0a5c6d483b9085e175c09b40f7863e0f6c1a187db02c6379c28d8023003a01743d680f70156249452c88ed1d9d03de18f8de70e061b4c1ed8343003a29641ed87db02c6379c28d802300ba0c7c1768269102e2094423883710ca043413985ff01ed043e025801d14d5012e00e805d07b60c7c6f387db183e003c28d83750b0210b42e8860500962f341a180230152205c412883710ca04340878c93050e2e8c51a404b885a0f6c3b98c1f001e1f6c6f3851b00ba1814012882510ca0b1c2eb8857063e1eb4018804a8a17191445a442d87560cbc3e9801d0ee6379c37c870d07b61f6c1ba85810a36003c60f805d063e23ac5218b9f14b23b341268f1d0d321a5c28581db096635a41a18ae102c6205c41288b5106e2194322810d021616c42e7437580ba00744758773144a167443088411b560dd41ed87db1bce0c7c018853b085a0d0a29dc0251bce1c341ed87db0a36003c60f805d063e205c412801f108e215c43287ad03da0b1c04f81c51ee103de6d583db0fb6379c18f858501621eb409b817f01ed))) (q (q (ReplayFast.packedGroup 6 0xd5c044438d80ba1672187c35716b10c061ab805d1d050b861ab88bc859b017454742c786ae017445b42c580ba185a15bc05d07dd0ac602e8c12855301741ab8dea854f0d5c02e8536851f0d5c476428b80ba38ea144c35719e907961ab805d03c909ce1ab805d090506761ab805d033909661ab8572849b0d5c67e424780ba33fa116c3571941078e02e88b483b30d5c6db41bd86ae2052004c357001106261ab881282cf0d5c406410186ae204207ec357101103ee1ab805d14e9036e1ab805d1059036602e83571051028e02e881680a30174412403b80ba0142019c05d1041004e02e8a908023017459a400b8f621ebc00887b3002622747c985c100663a346dc814900161be44a982b9056e0ab41e2803b1156357c47880a31d2e076201dcf93092609640b3892280171ec43d7801100263e4c0198e8d0926170444e800b12d600ec12c816708bd00ee0b48d5f1ce60b4c05140338f621ebc00880131f2600cc01d80d910da2eaa06cc03b002600cc3d787b11ec600442e08f93001614a43a482b901b21dbc37482e31c263a5206cc01300661ebc005803b0f620044025c9651f2500ee00980330f5e1ec47b180111f26227406c88ab096601bc22787cb12062b9c378876f1a7630743e440338f621ebc00885c11f2600cc06c88ab1abe12cc08a806f0f96240c07d40338f621ebc00885c10066018436389770732138a019c7b10f5e00442e08f9300663d7c01c8e8680671ec43d780111f261704271886d1286078c5048c8080271ec43d780110066004c080804b00761be439a82b9055a0adc1598a6301b60d341a987c5072a285425884de81b71ebc4da80db0792007600e87c881b71ebc4da80db1bce1f2206dc7af136a0f1420e8a7b13fa036c5e78bfb0b361efc3e3847681b701743d787b10fb20fb453d87d71af20c74147810b0b8a235c2cd8d5f01462314105835f160a28345178eab1492157c0778d728077012c019844f03ee0abc10081fd00261ec43d7801100761a3c74684b1014604242cd87c90f7e0a6460e404b802600cc3d887af00221ecc02580db089e00ec3478e8d096612c402d876b0032050c09e859b03e61f243df87c7183a0b14528844b1055036e019801300961ec43d7801101b63a3425984b10d2a254c02d87bf0f8e171400c814301fa2f4c73340fd9af21f2421587b31c1e01f4221828b105607642f78b0681b700cc009804b0f621ebc00881010f66167c2cc80a90f7e1f0c3e385c50d360b845e783010be2233c47d85230a0a06540c48ae7003603f423887c910e633742f786cf048e1e52025c7b10f5e004402580db0be23a342918e2881b71ec43d7801112a61f0c3e389bf01b6316c2cf8a9b0146399c63e85e881b712cc34a8d3c80971ec43d78011089e07e401d868f1d1a12c400c84148077372434b401380661ec43d780110026113c01d824d1672399c27c805b0096034c0fc82c700323ce42f6404b8f621ebc0088033002600ec59c8e6709f20934227853300b6080c48a8e5f028629540de403b8066004c22781fd04020aa40fb82b515162c4c48a40338f6200cc01d80db0eba399c019803b01b62824376804b02922a841e5404b8076036c43680330eba012c02c85690e4a1ec43d780110f9216643df87c30f8e1e9418782af05620d3445d404b806600ec06d8a0900961ec43d780110f66078c27c886d0dda3b4c02d8c5b019e3a8c13989b481b700ec01987b10f5e004406d822d1cce17a4377853b1e9508b601d8033045a3a743d887af002235e406d87c90856012c6b6886d1da6166462d80cf0f7e1f0c45d879b071a1be47b08cdc845b1c9448286f11ada0a9c3d087bd0f3d036e3d887af0022036c74e81430be21bcc0b88ed280771ebc0fd803b149107ee3d789168077012c3d78a6300ba0d5c3d78bd700661ec40088d790f661c0c01d86a902ce08bc11682cd03f616fc1d18f610fae1f643e4860f0c1a0f3477a8599092621b43458e6703b6009414f807d166a277c79d8255061e0a240e08f5716b22e42166c5c503f725f444b89fc80771c0c3d78bd700661ec40088a53007608b4491808109261f641e6859f0b3217140fd86ce845b1b1c6578919073e0c4c3a7822d00922c3201dc7af14a600ec3e487030f5e1ec400887d912460f3452e84930de6167c2cc87c70b8a37445e741fb979e1bca01dc7af14a61c0c45d8d9113fa0e546e88a5c8067012c3d78a4903f600cc01d41fb80ba0d5c02587af14921ec45178a0d0c4600446bc85850b8a25f444b80e913fa16c44f3822314be13142af88e114c6294c70e82a5033a07ec1668c168b631ec43d780110b62016427c85f11cbe2eac7338c6b0a9214a4558859f14f2028a2d8c7b10f5e3bb421b843911f63dec27f8f748b0b012c3d887af002216644b2886d1ee9012e3d887af0022060c080804b0f7e16644368bab0be21cbc4a9438d871a32bc1cf83130ebe08b229dcc7f0036333a299cae103fa07cc79c85e700b6274c56e44418f661ebc15a82af109e0f1421b877081f711043788a0901f60b4c50240398f661ebc01c8a088a171b0427bc7410829137e0398db90f66277c77783c4898f1f2426f84c7003a269226fc01d130d131e4da89db13f911d62a68642888b298c1b38ac1136900e62e38c610fee1ec40c188ad035e11d422287c50072) (ReplayFast.packedGroup 6 0x8400586bf15ae1f5c3ed8b31079a0f9c1f480a1135e28641cd8b7f069d028600b80210096002c35f87db079a1f243d884cd00fe042c64b87b30bbe1774095850f078e268c2248175014204d44228847106a028c05d80270b1902860fd8d790f5e03b446d8a1e80ff01fc3d7897c80ff01fc0fd404b8f6232ec010804b1979020e13d805a80ff020c6bc800b0f62005c64b8bac8097020c2bb800b0f62005c64b8d7916ea005c3d78a4901062384025844d00161ec464b8d79141a17e42bb8413185a262c6768d308097002c4408cdb00421ebc531800b0042005c02587b1192e15dc6118b0511ae01fc20b86bf17621f5c3ed85df0bba1c543898157090214d401d826480ff1ec40058017192e1ecc3d7823880c33634378404b802e1ebc524800b00421ec46bc87af14c617e4470877308ea042c4a7846b143d00866bc8021064a1f2403f8aac80431ec40058021099a1eb40c187b10016005c64b804b145628a450b85f51099012e0c180170016235c3d884cd192e1ebc6bc88e1149228f450f88db0bea244c076892f08fd00863d9804b0f621ebc030807f082e0082030c04b0f621ebc51787b30f5e092c3d8800b002e1ebc0308a4919b62c143d680170f62002c64b8d790f5e028451e89fd1bca11ec0e680ed01fa121461140a181420da44fe40a19bae16041ac835b039a03bc07689fd10622b0c0378011017a0cfc1e78a3d0bee37042ee8135090e022e0c4884680df0f8c0cb404b8f62002c3d7804b00c32764517404b8f5a1fbc58b87ef0f5e328c5eb40178f5e005c0308b2515121fec3d8800b009613343d988ef15de2b6a030c0610016005c02587b10f5e28bc50f80c7136a2ccc4be85bb0116266c362806f1419022e50f8a2f018e2ccc4be822f0742298c50f8a3d158e02a4094406180161ec43d78aab0f5e1ec451787af0f62002c030804b18c2022c26687b30471022e00b87b308790186030804b0f62002c3d788cd145e2834063806f9702294a030c04b1899007607e8010802f1ec40058d790f5e11d400b806111ae0e8c3d8800b009613346bc87b30f5e28bc51e8a0d143e27f41258d471746037c077801d14a61b144668a7f136a2904531401d943e28f447085c709462dac2c880c70bfa1804054895d058e048c1e68a84802f171c085804b001635e43d887b30f5e005c1cd801d0ee6060c53188e1147a132450f403981b2004200ec8d718c228bc51e89fd0496266c1b782f91746037c093819908ad005e025800b1af21ec43d7801711ae26d400e8a3d143e27f44cd8a410062298c08187c8803b294c26688e1143e27f41eb899a802f1ecc3d78183002e12a4529401783063184025800b0f5e1b0400b8ab3156a045434c86f9007200745314039836a060c2e3804b00161ec43d9803902421a8c3c887cd06f100e600d87b10f660c0c03c8c2f1d31007600e89aa802f171c3fb86c10fa20d9c005818300961ecc3d7890300721be4399801715ce02a460383c91c1e298c367833f135500e636087f700961a5c01c82af133a080c2b3801b0969005e48181db0b8e1fdc36087d1030631843d887b30f5e1d0439a81b50406048400b8e99088a1f2201cc7f70d822bb4481818300961ecc3d786970f3a12d401c801b040611042638a628097022c025806f0d8225dc1b3867b0016060c6bc87b10f661ebc5318a2f147a2ab44da80a10d7608d2050c9fd04962d1440281c31cb9022e037804b0b82250c285406f8f5e01bc6bc824f12fa1ec451780e900162e8c51e406f8f621ebc51787af0f6635e402585c10b3602a4037808b00c21aec08989fa81171ebc3d98d79009617042cd80a900de2f3c05089a90bde022c4b740a18b82166c5e787af009602a465780a11369022e074808a81431ecc05a8d79063a022c074896716f625ea045cd79063a0cfc1ad8bb3079a10741e387c88107002c440406f8306298c47c89b4809717046bc87af009601bc4fe8083136a0c741b4859b0152363c531408380961ebc3d8800b155635e44fe8a2f082e22544be408192e2016a037c06f0b82166c3f680e70fc21f9426d808280df1704037859b0fda1f9405087e080df012c3d780810d8a233403786f9189502063d7804b1af2022c040804b0b8235e43d98943024a166c739810500b2362c10084b11a9a0d3403987c910e60aac06a8325160d022e3d7804b001635e43d887c10f8a022c75b847481171ebc6bc8081936a298c4fe89db1335012e0058d790f621ebc02583a108e9012e045804b0d223bac2e087fb0fa21aa43d7825317ae160432286cb14c6294c52e808105ee26d2045c5c10ff61f440058d790f621ecc3d786c50115012e025822f001617046bc87b10f661ebc045cc61011611d65178a3d046b26cc4be404b8f5e266c2e087fb0fa21aa400586910f621ebc3628a6314be294c025874b1ea211d43318551182d017602e8234803f017400f44e380ba341a1abc05d1959013e1ab805d009d137e02e8ea489930d5c02e897281c70d5c02e80e285bf017416f448386ae017428940f980ba0d5c07c420780ba0d5c103446b86ae017423543d180ba0f420b0c05d02c1117e02e83570d6d02b61ab805d01590fbe1ab805d11a50bde02e835705ed0f5e02e83570d590e7e02e835707ad0e6602e8f56872b0d5c02e84c884ff01741ab827e8113)) (q (ReplayFast.packedGroup 6 0x9b41378131054e0a2407d8497098212222c2c88b06561612275c63709d6177231bc7ad00d20cac15346358b82053437d8cc68c67170437e814c8be317fc2b88da0873f063c47d436f8b7e0dbc2eb43038b860c0a027c7a7073d0136026804e80030c8400045d18c1e347a2c4c7a90b11163660a858c8a071744281447f8be211fa2f4c5e908fd17b62f6847e828f051c23f4109821211fa00cc01908fd13ee27d847e827b04f423f4143828611fa0a4c14908fd13d627a847e8b4318dc23f45178c6a11fa280c63308fd13fe27f847e89e313c423f44f98a0211fa22cc4f908fd0e7e3d485a0809f145c0274161863e0e7a000c00102c10fbe21889f082ab15c40aa40e395e6038a06ec7fd01b9091629f824482db015c0b643038fe2269a128c6c308b1008e0118302829f053c12840358c3e00d21ccc39714b5009e01383ee804b00941cc44a9872612a200fc025003d0d76290835c82ff0a140bf46c98e563422363c48b1d4d17ce2f9847e8d8b383c35d888b0b9e34bc2e385bf079e1e645a28643076601bc228809d052207244ad46c18c122a9a35fc3cf076513360068d2e8017002c26646bb80163d2203fc00b00fd1ade0058eb4818f002c063442d801610b202ec00b00b900ae005802a8d5b002c4aa46a38016289a2e6c00b0b991a560058900897b002c25e408580160212232c00b08c9086600582188413002c1044691801638ba347c00b1efd1a0600586c88cd7002c518466380161e5a32dc00b128d137600584dc8cab002c76e464380163c2231ec00b173d18e60058e428c2f002c76645ef80163ac22f5c00b1251179e0058b288b93002c2e443a980160ea22ebc00b1341173e0058a4e8b8f002c50145c58016201a2e0c00b14cd0e9e00583a68b7f002c4ea45bb80161ffa2dbc00b100516ce0058a128b63002c2e74535801628d228ac00b1305138e0058a608457002c5278a6f09c6002c527861f08fe186c5378a250c122cc456b89bb0456222a271c00b144a182468f88eb0da61dcc59887d70fb62e5c32583e70a2a138c29a867b0109134626881348b4319c4339839486e3002c4ea837114051676191853a8b1b1bc40bf86ee8b0b002c47589ed14ce04cc097853a8ae7002c5ba8a348ad317e4497415f8462057a2a7c2a7014302842fb85e0840f1b8410386de839f0c945f683b3039e0404153826101b5134e0ea84d285c30c74170454d890e04022a0c54d0a821992268c84100210f0e0cf83c2802b187c23f800b0c3600543f384d10bd914ee27584e700390e8e3a88c748303167c0c084b30d2a389a04cc099074514de1c1840d14661da229ac58b0b2a1e9c2ba80bb106e028c14f82a30d1514ce0688efc877f0efc276451d83c20402289c3230201143e1ab86508a171bbc6b6879e8a0b0fc41a9834f07220812279c03d18c513962da8e7289b7015c2e180cf0b42229c25b44cd86a60d3c0ff899289931e7432d879e898f0f94680831d1cfd0a863fe8c350471052e189814a82ff0a0c13e82a111f613cc27e817e81371fd4567895908de06dc04d40f5886e03d225ac0a905b9020602c80810b32148437a41f795aa07da254c1b90b8602345d484031d8e318224fc68709370ce43ec448d86262aa2242cddb064e0d62240cddb042511fe0058a428243031409044759442016a235c1810b2e1a72055c0ab068111a62598ddc889f1cc458f86b504022912224c1ff1476103454f41c38066070c53241878aca159c3fe8ee308062b440c381b715d6139212dc31104b5071e18e81c6888b167c05486d0845708ac49d4441873a311a21ec3131d79105e191813487ff1834498419b83360f0e2148452877f040444243a3812a0d6a1d0c6f11c321e821c2c6ff07090e6e0ed8b8a870b17f424f855b09ce14720a0c141078d0556300858f02aa177a1bcc1d90ca10b6616c854e86d3123434b4303816202e400e42db8e063642159c1bd078509de1c9827684cb2a247158b191d62328c3938a810e5a3234069807708c62b4c6c68d5283af38ac53041ab8b7206ac5448e2b1d62075c129c8bb1115075e1ce8ca31c561f9c2cc859b08d22b3c25684b30a42031437a838503ae295c12a4029880e00a43f340c98eaa0322125c75301f506be48189b6824306bc70d812084732b3c54c42358e621fcc0ee849a840f09b413382068407186c2f58c9683f7183c32641f780e6166a0d5cf5f1501065e2cf84b30805060e2038920825303441cb81ff06a1049e4ce89e3103e15a2092c2b31415048e36183811c61045606988df00b5044e067817281c709b413780e2820b1a542cf407594d201d204fc1f1013d040e6a589a281cf05940f1407580ea299a063ca6f1692296200ac3ab07fa0ffc073801504063c7472387df1c96281c34b8b0f095e042200ac9ed07fa26ec07381f31342371c4f687d3018e113c1df8a3b0e620052073ce470fbe113a063c9d5063a0cbc117807f03b62dbc19789ed045e1f9c4818e470e761cf43ef80c70405005600a8c30818f07dc43a83c8816b1c2c3848010814317942f082890bf600ca03fc9a11f062752025c8fb15d60b6c06a402183f208fa00bcb4d0021002e3d7802114c6005c3d78a4900961ebc4fe87af014202d400585f9166226d2005c0b500fe17140058d79035626ba05ac41700fd02860fd807f002e) (q (ReplayFast.packedGroup 6 0x173c58285350d6e1744019806d020103c603187ab0b9e2c1437c831f03421dcc07841a18bde222a0bbc7b90cd503c67308136804304bc085802101e234bc000801700c61adc29a87ab0df216a46ef80df0b9e14d40cf80630d6e16042e386f9111610b4210838319f205dc3b985c50fc105de03185c7198e2c140a68137044e0a7415185c918c22bfc22a40f180021adc29a80170b8e1eac2e785c1160a33e40bb88891142065c0cf871d01e2169c298856309aa0a042c8864906623752078c6b70a6a173c124832306420c743d58b050b5203c441e816700da16ca0cfc51b0a322daa0cbc7010dfe00420bbc31d0d6e005c2e385350b9e33e4191832100022c1407e817707c20a740cb8429033e11520cbc83b01e2236a0bbc31f1116018c58286f9011e04dc28d8498826f00ec452871c811f1dcc2f740218d6e14d400b85c70b9e1704582870b0e1217440518837150618242e8810b1a5e00842df832901762d82010c6090706065a00bc001198e005c0478021111610b409b8063187a173c304831f1a5e0e241674137885a222c18f8d2f071230f42e7840706fe04dc29b80a903f20ee43dc853502ee13d41d840218df206842df831d1a5e0fc43f381a10b7e0c746978001198e005c1c983f10df200841dc8621095e1a5c031836b0c6506860478c3d002e173c37c8ee900c618241c481978f561ea45be858f0fb60cd4697408f8002331c00b808f111610b418f83891a5e22fc0688196811f005c2e786f90d9a34bc18e8321064616fc69f87b9011e3ba4031408f8a6a173c2e08b05185a02d42d9806d01f9005e1368001198e3bfc21685bf063a34bc1f88329064e145422685cf0b822c1437c8ddf00c618cc00b828b0342183c05a80fd08f2023c1e3847f0bda151407a408f828604240fc8c8704f2023a145c61b0bda0dac0a1841483431704384831d064a173c58287db051606840fd40178b82113477f85bf085a0c7469786f91bbe018c2e785f90e120c9458280170fb6055c145436b8d6a138a056c0ad0b6509b677f826d0b7d005e00b85ce84db30f428a812f0a6a1adc5cd40178f56174a000c6f90cf6082431a80171116084413687ab0002170438387050b9e2c142e384d1063a0c84191836b066a0cc405c80b70786028c41f80f111b60f66097853486d7173c1b583d889a31be433d8209002e13061da888a87b319ec1ec44898792268c26943d988ca164a1dacddf1a5d0dae30580270b210a1e1fe8d5315be035c1a7835307023632136c4e300021704337826b8f6a1a3a108c7f318110746337826b03c208440e84017802e138c12cc7b50d6d005e2e0867b041218d400083b509c61edc00b412d8ae217d45b885b2802f1c1c382866f160a1be42df842b050e34bc00b848904da1eb42ba856f04b2093441e885b00220f6468b8bed14e60dac096821301e60d7a244c0171a5e16fc215866f160a349c58d80fd07660f6400844178b7e10ac35f85c6802f34bc2df842b0cde2c14001826f03c22d1c2b88017082e120c75d85c689071fcc59044178b7e175c03f820d1929005e4ba8175131e005c1dd42878b7e1c1c382866f0df20a1c137842b16ca0eca143c6f90b9e2c143d6824d050e004467c85c6876b138c1d5832d8f6e10b2143c7f3050d000633d863504122c6433d8209187a18d437c80010072138c110c7e70cf60cb41d883af0b3205c4054888b079a173c1da80d10232046c5ee88bb05121af411043b5879a171c28a8b4f0f6e0dc21d8c5e91e6a11fa1d7c07117a632242f6432d8fce0f342cf886d111606fc17ec7b70b7d06fe7cb847e80731f9c1e6867b1bbe392c20080390a2a04bc27182fd0b3e166c43684ad0bd211fc0df85af029204243db80a50d021af410d87ea85fb02a43db82899a5e16fc35d8dbc825f1ed427140398b8e00e4050ceff0cd500e66978c510b9d000633d82090b821c1c38285cf0df200e409782fd0142173c30f85c7084e222c337832d1dfe0002037c7b90a6900066ef85bf0b8e2c1469786bb17220004037828900650cb62e38b970b9d028630f888b0b822c142fd8ddf014600cc69788470bf619bc05085d504d216743d640a180ca1b9c13582890142105c3d642fd825e19ec10480391116173c2e385c10e0e1c143378b050df20bf427486e7065a17ec3f38ddf014601441e68d2f106e219413880030642071419e834306ee02f2196c5c10c3e13a40338b050bba1784196857f03461342196c61f0c9e0cae2a985b285fb00e444585cf0c3e171c33d82090b821c1c38286fb160a1be424185c7160a17ec3f38ddf00a2004c1e68d2f10de03ec214819f078611542f582fc825f17043ac84e30eae19ec104803911161c1c382812f02631edc335412f8b9e1be46ef85c7160a34bc0978d2f0f6e1952097c06f002603ec5b283c28073171c21085cf0b821c1c3828b05025e187c3ab87590dae1b5401c85fb002603ec09885e50f560eea097c5c70842173c30f85c10e0e1c143378b0506561b9c097826f0bf602841d883af076a16ca195c5c70842173c30f85c10e0e19bc58286dd09122e1426085d907760cb4195853a8983173c30f85c7084212241d585df0b0a1eb2244c7ab0bb60eea097c6e70bba09bc2be854e80731d5c3ac86d50bc204c40978038876b1c143838033002619bc1d983b50dba) (ReplayFast.packedGroup 6 0x11dc07a8367053b254444541d3826e000437c829d09c612c435a8c63119606c403c87fd0cce19b468a89090f160c4c29e81d30d4d0a760008137096607b403182999c9e100c0cfc4cd111504de00086f90412230431a41278a6a02de4d98514804324cc29a4017869e0d4c0ff83a88003000400b8021187a138c09b8d2f033e222c0938299029a096405b85ce8533000400b8021187a138c09b8d2f033e222c66386f90d6a1a5c24981270f6a06865b58534824f173c58286f90c12018c3f384070b8e1084093419f826e34bc2718021187a173c37c8279034218240cf42798ade0a8a0d0c001198e138c37c81a10d6a1a5c24980210b1630f20d0c1371a5e1be4319819f9bbe018a09bc6f904f2222c09b8633029a023c031413789c6000400b80210342175c13c888b0f6a30f42e785350ade067c730829d0ee62c1437c860900c604dc1088ac50b8d09e601b81a18df209e431980630342170413c814d0df2000401084e3198e1ae434c86ff0cba34bc00b829885471ed429a42998b82076c61e898f1a4e173c58287b70b7e1ed429a829d0ade236c07780ed0bea22c40b042798002138c13c8021002e1be461e85cf053218243da829d8b9e14d435b88d085330c4c66386b900c61fcc14c42798ee6138c0008cc70df21974697822f0042005c2e387b70b7e1ed461e85cf160a14d435b856f19f223440cf8b910c1209e400f8ba0852f1ae43b1821f06121a9c3cf86c70d2d0a063618bde83fb2f7c2f6810906d217a2093c7d30df2146c30587e10fce17141e6877307660a5c09b40218002331c37c8021024e018c31981fd09c60926445806303ba092403b84cc8493318c445824903f222ea124c6b50336077444587b50a6a22ec20a8a2300e6100c64689e91ab20d9c28a89510b7d07f609380630c6600840008cc7002e1be427187b5027f1ad40cd81dd1c9e1edc2df81af062609445ef854b027e274c1e38add083a10e406f87eb04160d7a0d7c1dd0d6a066c3db8e4f18c606bc21c843712ea074c3f5853d0a96119c3cd41af8d6a318c612819b035e0f1c09f8414833712c434b41778c3e02da093c0210002331c37c80f709c5048e66380f78fce0f342038acf1a5e12cc2cf86970d3a02a435c81db0f6e01fc1a240b7972616ca050c6b91851008627180a10a2a00840318001198e1be405b8e470b8a03c60ee8e4c816f171c44580b71a5e0f3c37c87e10b8a2c7c0ed87b7174216fa05fc5b30b9e2c1429a806d19da0a9a05bc0d10301028601080630002331c2e786f9014234bc35187e11116171466380b70b8e10840d2845307a6374c05f40a18b8e173c07880a118a103c601080630246222c2e08001198e03dc2e38b0501e209e2091c5c717d2173a07bc5c70b9e1dcc2e28e4717d2222a05fc773160a02fc1518136817f171c66380b7169d00862e38001198e160400b85cf0b822c1437c86330e161c2407b87d50c1e00cc41a8021034a049c69780b708a619ac09185d7017e16ca093c10b0b8e173c0d28377024e02a42cd85b102ee114a093c9eb0b8d008666380211a5e138c3e985b70b8e16040ee86b518c61a5c4f184b1055e049c0f98093017a23e417e40f78c66171c0008cc70df200845988d2e80431f4c2db802109c502fe3858709006620d402180be816f042c2e3837106f6048c2eb40218cba092200bc0010b82005c010851503fa175c05b82810336171c2e781a5198e2c1407b8421084e222c35180f100c61c2c154864c81ef0cbc2c085c706f6173c0d28cc7160a0a7444586a301e2018c37e870b0fb60fa4019803b106a223405f804301ed0a762e781a5160a374c14e419b8042145400b85c703fa175c00085cf160a146c0cd888b08420a761bd81a51baa23cc49a845307a604da0cdc001198e008428d82810a2a005c2e381fd0bae0dec2e785c1160a1a8c031870b0faa183c0cd80108493318c0ee86b50491066e2e381a508a6066c21380d90c4e0cac32842818502138a145c3cd07ca1f9c03142819a5e0c7417e427987c20f8c09b426d9662171a078c6f90a0e1c247268062816f008428a80170b8e07f42eb837b0b9e06940008c3d04da34bc05b8dd501e2146c28c859481e3173c2e38a8301e109b600b86f904da18cc2e287e100c509b60008cc7187a173c3d586f909c61ad434b849304da3aa4031426d9bbe0cb20fec0170b8e1eac0008cc70b9e1be413686330d8607f461e8a830c1234bc0ff8b830d3d07f60008cc704da18cc37c8afd0002331c13686330d86005c11785c7004214542e086f91a5e198c1bb8afb03fa09e402d84b30d2d09e6384870b0dfa173c28a81a5160a0544028886f058509b601080170002331c37c806304da09e4445842d063e34bc0ff850908d639c420642798b8e391c35185c50a2a34bc1bb86c30fce392c259844484db000403180170b8e008428a8cc70df230f41368d2f063e0ddc05b888b04f2076c57187e684f32bec2f7426d804230f40008063002e171c2e78515034a1eac6638b050df207fc6ef888b085a108458e850901520f3420684550a0e163c14e860b0fc204dc3b985c4844f0d3c1a680d70911008677f8021187a005c2e38001198e170437c85bf085a0c7419383291a5e04a406886a300c618cc38587090b6616dc1368a87044d09b625984470d2609261008126844f))))) (q (q (q (ReplayFast.packedGroup 6 0x11b4225801506361e9c33b87b50a6a0cb45b184130ca216a41758357057e03b428680f8865b14d4209837886370544582844d0dbe13843708291057e0b34273828a80ab173c02a84e30662230c2e08a3b00c61aec2df8d2f06da14540dc831d029a1be403f83670d720dac02c830d06360cb4105821b0fae0d7c60f83ed05ae16fc6978b05187a18441bd82a286d7230c2e08a3b00c60cc42df8d2f06da14540a6805b0a4614a419d8c3d06d605346ba85e886f715bc18e80ed1a4e22c407e800f00210dde2b7831d1762184c69388b116ee003c076801c86d735d428b433b8b86166202ac5cf0d760cc437c805700aa2c9419d43698816110219dc7450676018a1b2c16318790cee02a833a868b13fc2f4433b8b7e34bc1b685150602058c19acd6b18790cc637c85bf00fe1aec18986c30e621d041988d2f0b9e0db406e851486631aec2df8d2f00c60db428a81b3180604bc195432d883a10ac2368e4f11150cae29a87d9079a0cec1ed8b5f111630f40a18112864b13fc377430189fe0b5628b85e885431ff4567840b07ee2ba42b384430f1227cc15042cf80fa0b8c35387b5099d0abe3fa866c85331fcc1898d1b0e6e2ba456784408517050c23f425b8c02162a118c1090bd908465208c3c84130b5417184c8829716cc5b88c3c815b15c458284eb00d2222c09583c8812f0034445404b8ffa052a00fc6b51195002e77f80010df2025c00f800b00962c94031863306d606a405641ed81ea11c20eacf17153506a60a485a10bd9065e2b285170cd1055e47d814f82920f1a03ccd2f0ffa16fc03f836d0d860c4c28a8c4301ea1a0a025c00b012e1be410482110c69002e04b8001001608247208634801716fc0258d2f063a1aec33585c70b82025c0058c3d00022c1437c867b00f2018c720828b029a1c0437f83591a4e267c16740799a5e0c742e38b050e161c243318de511f2349c0e580b90601012e02586f9012e007c6ef80630c6608246a581ed0a4212bc23f810903f20aba025c6f90002025c00f8ddf00c618cc104807902ae0f140a783c90f9a012c0a1810900b613d42b384af0a55055e03c86f9012e007c6ef80630c6608242718c631772075424480e1828629b408440798df2025c6ef80630c66082410082ae803f025c0058c3d0b7e000432285c1160a1be403c806302ae171c12d814d0cd60ed42b888b10dfe1c0418e86551bca11ec3d68ce9133e008c0cb8013068203f4425801f046203ac07081a884b7025c03c80631c8200020abc09700f2018c00086f907ee2a62072c80111f501e600086f90e0618cc072836b00f206c4056c8cb09c501e62e085bf0016025c1d58c3d0ae21c0c319870b0bfe01e458280b510820dac07280010df2138c4658175116202b428a81570a6a18ac2ef85dd026a1b6458d41579212055a056cc3d160a02b20abc7fd0b7a199a03cc4e302a218cc00080e50ffa1c0c04b86f90d6a232c0d8807904b6016a03cc0e5000218cc38186f9012e1ad44658439036201e43fe8c631772134c472818f079503960ab800b187a17043198703012e0eac2e3836f0cd6171c2ff870b0ae216fc58286f90fb6138c1f48bb9016a22c424988410b26026429d80e483872e44697415787b21c0c00585c109c618ac61e85ff0ae216fc37c865d1a5e0c742ee86d90f59025e0e1806304120a64216888b001616fc2e0832509c61eb433a86770db61ad42158c3d160a1be41dd83b302ae1f5434b80b5092603f404b8592827b04f42f94325801630f4187c56f07b10b0e1b6851483871be400081c305321ff43f04299838618d414c8000838710b4445800b187a16fc2e08b050b8e107c0e18d2f0d760f3c1618635029a19ec38086ff06b2349c68b82cf83960c02161c1c31a5e222c161800d00c50b0e00086f91181074e57d8cc6838700040e1820900be18d20e1c6f903860abc216800b187a000432285c10df2053438086ff1a4e074c32e84e283a716fc44585c7083e10b458285d706de0be471f81d2838716fc44585c7083e10b40058c3d000219142e08b0503fe175c1b781c3029a1c0437f82f906b2083469381d386ca242c0ae845707a2004442580fd01c23d6a0e1c4e30b82222c21681ff0402000422781d30b8e018c1ea836f03f216fc0e180c316ba037c7cb8adc83a7018c37c8bb90b8e0dbc2eb85bf083e2c1423c84af0f6a016c29a8151016a2d7407680fd041a0d620e1c1ff0a2a171c1b785bf1116107c216815386b603a4151400b8b7e000437c813703a6171c0a981c309c6077435a8c630cba066c0fc836f00e623240058e6d0a6a352c28a80e9111610b45ab42a9861e1eb20e1c6f9000204dc0e981531182018c2e38d2f0d7616fc18e86f9100a076c157415383a6171c09b85bf00021be431980630cd60aa42cc84b31c4e04dc37c81d30c66018c00085c1029a19ac2df85c70552166425986ff0e0219ec69786bb1bca166c05487e71a5e2c141e68e4b08a61144321834505f2054c0e142a98b6a170c29a85151a06375c26041d3826e00040e982998c662c9403141d38df204dc0e981ed9772138a0cfc19f00c5074e09b80010df212cc0f6806303a60a6415482af98c6138a154c5c30a2a16d429a8597096616fc34982a90622016c0db81730d2616fc07484e311962e8c09e42a98ffa310c3d2866108e6) (ReplayFast.packedGroup 6 0x3fe18683f304fa0aea05ec1b9060203d405e83f31eed02f60dc807b08b2393c048805a80f73d6447d85a10bd1011603185b3029a16fc6978015034e1aec226807f0b9e157c05e8535008a03fc30d861f048e00344458653029a16cc2af8609187a084c354807b097905066558c150dde13fc27c845901ea23ec7278140848f18a430f861b029a1d2c03a81fb0dde13fc22c8247174e222c2c680f513a1091e582860f0c1a17b4009858d0e2a088e6f3888a81ff05342d985cf0abe018c5828c2d0c9e182430685f9187a03fc007801281ff05342d985cf0abe018c006888b01fe084c3a5807503f6138c0ba8cab064a23ea109c5b90eea305c3bd800b198e0b9c6af8c9b00d612cc06780c500b6393c76041fb8eaa092a022c5350b9e018c61685cf00c60534582810b089a011432386290fae1c4c38a8356808b018c0a6844d001e05342d985cf0abe2c14085822f008a03fe0a685b30b9e157c35484bd0c96182461e85b90336166c5ef80c4817b05342d9855f063a2c14085822f0b46188c2718d9701fe1aa425e8b931bee19442ac8609033230f40cd800f01422f7c34c8697012600cc0ed84b3106a016c05e832b0faa0d0a07fc6231b2e157c32886230abe003c022cb930ab2004c019860906ae206c434887900ca011417d80ff095507663b2832483a31bbc22c805a80f7066c5ef823080571a143468673053e009200ac6bb00fe069c03d81d90056173c0318d2f0df2005461981b30fb20f341ed888b1806024200ac0150d5a074435d807f034e01ec0ec80631a5e331c37c80558fb20ce4345402b83a21aec03f81a700f607640318367002a0c4c3fe81b90d062aa402a81fb187a084c0158223083203d42c585ff032d088e0d383670d7601fc03d8d2f06260764554806307ea025a109c31315521ff434181b9011a1e443368e4f032a15943c7844b15d6095471b801b059e138a0fdc1b90b8602347a9805a83a301fc0d3801500f61aec249808503a21ff40dc85c300aa0234666805a83a304bc0e841ed898a16aa0e8c6b70a6a1aec03f81a7002a01ec2df8d2f063a173c2d98cc7092e12840ec8063160a1be40e88199036607ec3288c3309b2170435688c70f5a00cc2bd851d0d0d074635d81a7002a331c03d807f03b234bc2d980630b9e16fc18e86b703da14d424b84a1160a1be4085844d0fb2308c11183eb07da0cac07780ed006600446198357020217046b881d101b107b637c84d709aa37dc3288199065630cc356849e83b30c4c57487f306d1069e2df82c31a5d057e24d868c81370214342407b825e01ea02ec0ef01da017203dc6bb089a01fc11785bf002a331c6978535034e12f42d9831d029a2c1437c80db02ce026c219863101de0d7c6ed821310b6216403d88670efa0bec0af829b0d0e0d0c419822c82cf15546ec40db8df21d5459e87770b9e0b9c15f87f5155e3af44b185c081371aec226807f045e16fc00a8cc71a5e14d40d384bd063a2c1437c836701f601ec04d87ad0af215ec0b381e10d0d026e085822f01b6217407d8535160a1134356822d13fe2a0439680ed02a207640f6809b083a0d7a0f6c5cf0d6e194203dc6bb002a12f42d98d2f029a2c1466386f900fe157c2ad85cf03721fd402a807b0b8630f404286850d5a2a040a88b8b03d2004a0d3c4bd0b66053458286f900c6062c0d340af960a036402e80af0021069e17687d70fb20ce41f6868d171612840738013167a2d6c434875505f5062e0318b0502da180c30282ed0fb2004419c8ba30d0e03b4147416d8fae018a060c1b901821cfa0a7c1b3012103063fa80550e86149c15740918286172c0b980c109f211fa03dc7f5055e05b4293805a802b00542df807f0d760d9c697836d00f61cc43a080630a2a01f40d983130df2062a03dc5bf1a5e0db428a80150df201fc35d836700f602442dd814f035a06cc47d88c3060e018c3ec863d079a03d4237414f80f602442dd80631a5e005437c86bb06ce00343ec888b079a07b2048c07b00c616fc697836d0a2a005437c807f0d760d9c0dc809111f60c1c089c00d0fb2222c1e6843708d9024603d80630df22fe435d807f0b7e0054697836d0a2a01ec031807d03721be41b38f770122230c02d85290c7a053c6b5833b1879024635d8d2f002a01ec031807d0df216fc697836d0a2a1aec0dc800d111604ec0a78113066901f607a809680f716fc697836d0a2a005403f86bb06ce28ec39d840b00f61fd475e830711f615ac3c9407b8e4e005403d80910d7628ec03a840b029a1be42e785b30abe2cf43bc86a909c61ed42e786bb01ea222c2df8d2f06da145418e8b050a6a1adc5b1865100fa2bac32086a7097e123c61085e880fb107435d81b302a211340ba818d034e044c424884b187a210412388db0c3a0a441be407b8e4e1aec2df8d2f06da145451d81b300ea102c39d814d00fe0d9c04d846d0b9e0b9c581855f0b65015618682b91d7900562d98d2f00aa1be400a88c30e4e018c60184ff001a0a2c445401580aa0cc40a6855f0b7e34bc1b68b050df201fc11786bb089a0d9c2e08075002a018c2718bb10c1e01ec03e40f996aa30f203ecbb10c1a003c166877880f7157c582864500ca1f5c30687b5001e1adc2874015829a157c28a8b050a5a01f403d86f9045e113451d840b02a206cc3bc82e709c6)) (q (ReplayFast.packedGroup 6 0x4bc29a86b7084a015c6638b05014a377c71387e7085a222c28383cd168a16cc5f683b309c601b40e48267054e088202bc0570b7e171c0c0824f0a2a07b429a8d85085a0ff46ef867f147507b646485b501a6166451d8a368303171c05285cf0d46171444587e5079a10345a784690a29015e3988e2703021f9c02b80590696321a0d6c5b10b35029677f8371035a0344740859f10da14d410781ed1746029423f420f81be07b61b3837103da070c06885bf111622fc1e6840d17da04ac2cf84ad06a207c456e41ed87fa22fa0e1c36f0b8d06b61b8840f02520dba0d5c62f03d902360dc85c30119069e2cd859f0cae14842f4418b977612cc76f415f80b6166c0b887e682b3175c43585b282af2c640ab818d03162c640a68cc702b216cc25e815f031f33cc2e0415f80b2015c7988a8107ee029a0acc18d1632015c0af85c11e622a041fb888b0f6e05642df418d880e3b420afc5b31632055c0c5815f198d062e39d84b3177617bc30b415f829a1aac679814c82af1fd40dc8064827f002c2e085b3198e21ac61e412588562d1c3388c951766083c02e412381a6197435c8bc1096612c402d80730436049207bc5e70de101fe37286e10eae13b202ace5900e5011622c86f480830fc40ec8035995603d40ab401d828603fc6418108802b011400a801d0eb6138a00ec0150e960074010807f0d7601141898d2f034e170400584e312ea1b7c27080350fe6018c00687d911160f3407b4035835a25240ca818d0be5005600e812f0082011400a81a7021616fc03f86bb006a138c00585cf062634bc18e844d0d7a120c3cf80630aa22d5461e8055198e04fc12440558a6a173c58286b70b66015425081230b56135c24f412381de1f641f583ed0a1d00d6022801500fe048c35d401d808a01fc0af801d0d86062a00ec01500821aec2d987a7025e1adc2e78535008a34bc58281a70b7e01fc2d4806d09c603b43ad85c1006a19dc46c83ff185a00720c5c0450d76005403f804106261e7c6b685b30f4e04bc35b80210a6a16fc37785c10cee19d42d48d4700ba17a423f82bd0a7e0e7a0afc045002a01fc35d8cc70d5a179c091c4e300f3214437740418d7601141b3807f034e12340dc80210d060a840318d2f02461ff4748819701e9008609786bb00fe069c00a8045004200d429a8577038616fa01ac0630fe60a4c18986ad0d86138c5dc829918860dd477b4021825e1aec02287730b7e34bc0d3810b089a1334445802100f2173c2fc85350c5615dc5828413006a300c616898b00821c5c6984079808a00540d3807f0d760d9c246868300f20ef407a89f50d5900862df8d2f063a04bc01041239c9e025a07fc4f90ddd03de21c8216808b011407b85cf0d7600543fa87e0814f076422c8e2d08fe17a40c780a681ef138c02285b3029a00540d386bb0c8a157c07f8c3d02461f9c56780f70b8206ac22c86ef08fe10bc2f440f78da61d3407b800b04321dd2091c645008a005407f8c3d0bde222c0a685b30abe138c2df81a70d7605642e0800b16821aac0914159829a187c21585b30abe34bc18e8b05021611340d587e70a6a0f346cb85770826351c3288ced07660cb4130835681ff05342d9893909c6011400a807f0d7603fc0228581029a191427185b3002a16fc03f85c100ea2e646638bbb0bde1f9c78b888b02270f340df40ff8b0219142f781d90ada1f9c567840908b214ac716835d12da12e205ec4ff01e901962e18e8f0b3101162df8d2f002a069c03f86bb008a01943a5807509c602f40338cc700c6053438687b50a6a062c0a0822280cf1ae403340bd8d5212f4033c6ef0d2e028478b4065808a018c0a68015034e01fc03380650d5212f427180a1187a184c2ff861100fe069c00a80a1187a018c6978b050b7e1aec1b3800d111602f40fe85c10c36140429a837b16ed02862e1859b01420562032c067008a018c2d9814d1a5e057c00781a70d76018c697801500fe0d9c006888b00ca1dd400580bd01fe17fc1b2406580c634bc006888b034e1aec0dc80150b7e01fc1b385510aaa156c15d82bf0bfe30f42e188b90cca019400580ff02c5019630d85c3160a028c4238033001a06e418e822f089a1ddc17382cd0226019421882c10c760d7c29a80df0aee03b44998e69026a03142f281c10a990afe582803b110e191403185bf1a5e0c7400a81a700fe08bc35d844d06ce02f40f185c10016349c73a84ed059a0afc37142bb87da18143ec80bd0015057e03381a70d7601140dc8063029a34bc00a8cc709c61c343ba80630e1a19142d98b050aa20aec3ec83ed07b6222c0af849f010a119426a86ad0b86137c6558665184618ec29a42bb801e018a033c04500c605340338bc5198d019e0a680630b7e34bc00a81a700fe1aec1b38bb10b8219ec03342af8f4e1b7a125c1f304360952033c063174e222c18e8b050da602f434a87d707d60fb438980a30076211c033424783e6084e10d8f2c80cf221c27182130f6a14d42bb85dd0bbe1eb424384ef105e019c001c0030269084e31582a281272e9c44581b9021608bc3ba800b0e1a331c05e80ff0126241c3ed40938eea002c5d3888b0e2a1c4c18e8b05089a107407a87db07da004c051877b107a211c16682c100ca0d7c4fa828501261bbc3b284e28127138427e8093026a03cc2f185a50bc1) (q (ReplayFast.packedGroup 6 0x1343f383cd0f6e222c582842d0b7e24cc07781ce809b0cbc37c87df0d0a2e2c33981db03ca00941aa83671571011600d8039029a30f425e8465198e0114026870f0e22006c61e85351a5e15bc58286450fa6164405c82c50b150136342801b0b6630f429a8d2f0ade164405c87b70ce219cc6978b050b7e00546eb814501fa2dac02682de808b006c2d9814d187a12f42328cc70a6a046c4458d29024a0f343ef840d03b211640228f5904be23ec2d085f302560eda092c01b0b66053461e84bd08ca331c29a811b0fce3cc437c81510f6e222c2eb856f1a8e16fc0e186850ce604920a8c7b70ade171c34286731716076c0a88a9f06e22ae20a8c22f02a20cbc0ed802503d62a7c2ad88530a2a1dd465f81fa823715bc582811b1a5e05a43158c2302aa130c1348591037e20cc0e4c0fd05bd05a60b481c90b42145c3c1816b11f610040a189a2823715bc1fe859101521f9c08d83528407116471341d187fa0a1c5198f3083931d9c3b281c90397168447d416983921e0c0b441c98ece1d9447d81490be611643748e4c837f15c4682416b950207420b4c5e908b213e4725805b0462050c2e540bf8e4e0c043f3807b08b2392a01cc5c1025e00e40b4814d0e9a006c2e3800b0b6630f429a856f1a8e03c429a84e30f6e1ae42e3801b187a10b42df80bf1b0a29c432e85150a5211220b4c01b097a002c0b48c3c807304bc01c416988ca086208dc6f9073503c650e85d68073006c01c800b0b8214d40a68c3d0b6615bc6a38eff017f15bc3a68d2f0b8e2c1400a866b0b7e0c7447488b1127a2b0c211847b072a01742888c110ef100e601c8e4700360ff42e385b30a6a053403a80bf0d521ac41c784e30bae0e6461f865d002e28ec0b4862c817f138c2d98c3d0ade17046a3800b160a391c05f862b16e6055447a85d7070a0b1c1cc80c5997e145205fc00b07fa377c05f873d0f9e25b410b40bf818a377a01cc01b198e17042d9814d1a6630f2018cf0b01ae18b200dc031003634bc2e38039017e1c9c67085c501e2222c18f83cf0842046c1d9825f0dea1bc44fa878503361a5c2598502823703c40188039017e33842e2811b09c502fe27187b50b8e03c44458421003634bc1e7831f0b8200c42e780390d6e271c28a8643076604ac133826f017e01c42cf80cf1ef903c601880391c8e171407884e282bf0c8428940f180721cc4078411b8d6a1cc40cd8b1f03ba1f9c14682b5039205ac0af8a4b0eb617b42d785870d4d04660de8822822f19c415940cb82860f1a040c86d076100e609780810072045c00d80cb0e42171c6978535198e222c18f83cf084224cc5df80f68197032c040c1bf0072045c018801b1b861c843f3808108222f7415582b5040e167c2cc85b10232046c54b878504ba094a0dfc039022e00c400d81810b62171c6978cc711160f3c21084e304422ba432180cf025606fa065c01b1a5e14d435685770396138a01cc11700721c843f383cd0802080c054859f10da032c271420380363bfc14441ed88b211fc00ec01d0292282201cc01b1a5e14d435684e3007215dc0e5cb9105f900e60188cc7022e056c5748038834f1af40b8c21b0d4d056e0a180710b3e166406785b0822f12f401885c5022e1f943f086f915020544040817102d6167c4368203160a171c2d9814d0a6a173c2af8c230c9617dc13f4117806212f408b41338d6e2e4a08bc5b3029a331c2e08cf30b9d00c677f8030818b050c51d408182e205ac035c59f10da11fa018c031060607b2018c01b1a5e171c0f6866b002a170c2df803100d634bc44583cf063a3034736406b8b86229c099853500d6326c08b80cf018a020425b41338b7e171c2e1801b002a04cc6d78e711c9504ce0fa85c3114e34bc18e8b050216160466384db1e622a041e68e4b034e24cc3cc867101da0b8419f815b08a500c618e8b050b820d641078181111633a41e78f010062072c16581330565083e2e0800b041e326c08b8493097a08666368cc6841f17041ad800b0a6a23a408b820e842f2dcc2eb420f829a16cc25e8cc702ce0e8c242805c840f21b437a42058a0221fc2f44081850a02020d3c459034e353c06241ed8cd604bc00d8d2f0b7e14546eb8534839305c40b581bf80e2167a0ddc1270b7d068e4d98534830306042cd407188fe01c42f6418187620ebc2cc405f89f60b5202bc4bd19e5006e77f8181049e145400d8d290302017c02b85bf0346034c7988a8107fa10341a381bb0a6a03a45d18459076106ee2da859903ee21b437787b5087e3d440dd85408347232429a80e91746166c2cf865710da17a20c0c05f003602962e28d2880bf006c36985c7014a373c390866b00be03442e785bf1bbe1f9c035842d11160f3429a86b7176603b41ac8bed0766114c22881c903460a4405f895a80bf006c6e785cf0e42171c05285151bbe1f9c729888a8037170402b8cc70b8e006c0a6808700be093c27085bf0a2a060429a8d850f5615cc30d862b0bd1060600585c1198e16d42cc8493097a31b202fc01b00ea015c663814d0b8216fc2e3808709c2002c35680a50b8a1f942e78425160a0f341fe84530786222c0d18207037d006e02f801a80db1abc2d9401b8b8e16fc2e7812f0a6a225c28a80571cae01b439c8ae90fbe0344580859f199e006c4c882051e7d01b62e085c70b7e) (ReplayFast.packedGroup 6 0x29430b402997361452010c131005204bc0008021005a170477f85bf09c6024435c8d2f002a2c9418e8535187a15bc33d8b05029a173c35b88db11a203bc07680e91a4e22c467185f50c0e182c28a80a902c2222c086808e805b008461e80290cf6053400087d3005a173c27186b90b661a4449c80a4804300a40978001089a03dc005807509c63bfc04885bf1a5e005418e8021006e14d431585770b6605342e7855f1746351c07487791b2e30441964021805204bc07b85b31dfe138c04880150b7e1ae403a800b029a0004010818b0b9e28ec2af815b111606046ff87790b62082c173839d019e041412a402989c61edc014404f960a17d43d68cb50bb900a602785cf198e053425e85b3031e16cc25e85bf009e173c663812f0a6a2c140a680010102042c032815700522b3c00a80e3014a1f9c798888b0df2036c0678bb302ce167c07780ed0926027407d40e3805234bc18e812f0a6a15dc3d6814d025e14d425e85cf0b66157c0148d2f063a038c2bb8d47198e19cc338814580ba2e8a071c755127d01962e7814d0b66157c09784bd198e14d4582822f187a0214032856f127203b4052888b168e0a3c40c8ebe8103013c2df812f0a6a145407480650b9e2e1c04040658b9e04bc29a88db1879013e25e80650b6612f400087f51892222c663812f0a6a1454027800b0b821ab403a809b004215dc31586851a8e1b845da849701c50196027800b0d5a026c2e180648137026c663413196320002096c0f508e5015e02b8cc6824b34cc2d94057829a015c2d94113927216ca086c00107ee28ec0d9814302e5006625880188103029400081d7010203f63da85b081ef1c9c000818b03ad03ce00087b503ad032e0c680008053000401481d681832a042f740bf80020fdc0a740b1868a17b40a488fa814b00041fb87e71e620a2c27f86eb01ea270a04ec22d0d0902062cc80810b35019600087f5037203040328238812307bc000407f8b220b7c058828e809f2a2400040398306000201bcb250001008600087f518922a243f08b250fca0ae46a18acf076226b200dc3a9044d00261c082c880033bfc01b80210036002433d8001002a2c142e385cf187a16fc697861f0bea15c418e880b0f322e444688b45039a17740348487013a05f40c4883f01e500060008009006e00e43908021003634a42e78c3d0c3e17d42b885dd09c21e3434b8493122501166d885dc8013002401bc001008a00e4010801b009e01fc697888b006e1b0c7bc408b821e0a5c01e407f8e4234a408682030f19011677f8cc7003630f42e3803900021c84369866b0b7e01146978015063a013c44583cf082e097c07b8ba1133e2b0c5f68b1b1f31013e01c80010e4207b40008f05007101162df803900021c84022888b009e116408987e6809f1c8471340458e42377a000ceff0b8e00e400087310cf60084027888b085a0114697801511760f3c19e81db03a501162e0801b187a013c2168d271116000401c85bf0cd600842e38b050e620cbc57e85d70386138c71f8b5d17721ed424985350d6e24f444a856f01da0112027c001007216fc00d8c3d00fe34bc00a831d09c6013c135407f800200e43988dde809f1cc458f81db16ca150a000c0010013006c01085cf187a04b4663400189c6006c61e8279004200042e086ad02621ed4663801b187a008401c8773009e34bc2e385cf19f22e4458287ad04d202fc64f8323093a128c139802702be00240de80fd0d0e221444f885f0d6601fc2f582f304c6117c10a88770485013e29a8cc70f5a1edc00d8c3d007216fc2168b9b0a2a05641cb8e62808b03f431f85908073138c01080390b8a3384663801b187a00842e7812d014a008401c86d30b8a01140fa85c7111610843dc86c4808b04c40528d2f198e006c61e814d0042173c2e380390a6a33e42b788db19f609a4022804f0cd61084048888a809f04e40ba856f1a5e2c140278091111631c44f08d611b0619c4045409182721d940a482290249013e6978b050b7e005418e8b911586013a022c0390b8e011420e84210196222a022c0210072006c61e80a5023634bc663814d0b9e171c02282f108a2115c1e683cf0332069444585150f0602440b5413180420962092c3cb0dda11fa022c4e30a6a15bc13487b70089046e27181178f6e0052065c78302d6100406540a58072008405240c587fa1f8a010c4e30f6e008205fc7ad066e1a2a04ac323004e0cdc34440218042373c01087f11a32138c356801b187a0254151842d1a4102e635e83a0812b3904010404d987a14d42b780c4808b15bc2e38b050cd616fc23d8d0107ae2e4407681168043138c3da8039008a171c00d8131187a16cc29a8727029a00847bc86b90bae0be444587e7079a242c17e40218ade1c9c05f862b184605542618ddf009a2dac2fe87b71a5e2e8c58285bf00420c745c88d0101de2b0c0e68394809b1c9c24984d709aa2f245dd89030bae1bc417c89e4808b138c3da8cc7003630f4232814d0b66171c58280390a6a011420e866b08521084213888b03a234bc271856f097a05a43158d4701b205540df82de808b138c00d8c3d0b6614d42b78cc708ca12f40a685c7160a00e408d8d47008a2e8c611825b098616440df8095009a34bc13481c8809b14d461e8ba30ade164404a80a9198e06fc61184c31a52)))) (q (q (ReplayFast.packedGroup 6 0xc43da800d02b6222a03fc75b00fd023605a8d770021022e3da81af02b61d02027c10f12063442022c75b0e3e05040458d1080631ad43ad80308087002c5aa40318e3e142a010c14300e100562718001008a34bc00a80210f6e010c2e34021808a331c00a87fd00da1edc2df81171116008404687b5024e00c2000c0010b8e0114697801509c63bfc021c5bf00c623e405487b51cda14d46ce85148063011469783130d7a044c44581a912ea232c60c87a30182159415680f5126e23ea000c0450c8a34bc6638063160a00542c080e3025e14d40228d2f198e018c58280150b02010c0a684e30e1a00c40278097015a175c0f3856107da02ac2df831d07de2af400086730ce2180c008803b051e21ec0768a9d06820d6c0b38433015d02ae0318cc7029a1c3405685d703ce15841e68b05086a39f41e2827d062e05fc59185150156141c06e805b027604e2055c70d0ac20fb4018801101721a1c055828e81731c343d48686815b018c663814d0e1a00c42268b05045e1edc2df831d0002180c302801310b604c204bc1a9060204e447d80f505c9013e0318cc71a5e010c05c814c808711340228d2f198e018c00a877309c6025c02780ad111600842eb85b30f6e16fc6bb831d00c6079c2b083ed00622c14009886917120bfc1a08493008602a43f4851480431d6c3fe83130d7a2c843d18021186502b66978de700c5013e3ad8cc700c61be402785d703ce1bbc43687b70b7e0c74552859e812f018c69780ad012d038e17b85c081733d3c44540918b6a0812022ccc7008a02442e380631a5e29f40a64091808a032c03186631a5e138c00680c70fb2222c2e0806f8df201963ad8cab0dde02446b680b8808b019425e8065025e14d435b85cf1a5e331c0318b05002a160427181171116011409685c10d5a031c1768d7b185a00ec051801110f620dc037868b0f6e16fc18e87ad11d20d0479384a709ae322a032c12f0b9e34bc6638063002a01940a684e3017a04ac29a86b70b9e018c0a6870d089a2c142c082ed1af630b43ec8c030022004c01d83cd10b221ec07185bf063a04c40f38b8907de1a1c54e847d0f4e19cc0b3805d0b5104c643481310eee304417d41318eaa07ec240843306b1038e21a8e7d17fe0f140a4817f02120a0c09c85e911f6038c63e4065825e1adc2e784e3022e222c6638d2f00c614d4022812d0b82231c3568b05018e35ec616801116da0784032404580c61be400580390eb617e42bb8044825b300c056412b8b821ab403a88c70e1a1a1c6368b3d056101b603685d6822f34bc089c00d00c50006000816c821b000411540c78002031a082c00112c903de000869481e7000447e40e38002249a06ec001123d036e0008744819700042db40638002018a062c001083503060008746817f00043a440bd8002067a056c01d015a02f423f40ad814a00744e840a58e4607b204ec29f0d0d02363fe843d011a393a04ac1d9162102463cd8d6d0ddd023e18484c881031be4381875b0de21bbc6b68f19074101fe378865f0f3a0b4418a407d89f21bda01cc6f900721c0a037c1e10cfa019619982a8809f1af437c87030eb63882010c565036e0082016c1650d0e37a414f81e2802b138c08b8015097a00046638063002a053461e8d2f160a189438687d71b56147c016858900fd00562718015187a021469780650b7e30f466387b5009d019600085cf00c62da4037404f80020c7403185cf0c120d8c29a40398eb6050200ac01509c500c61f581e90ac100b61fc87ad05da36ac04a401d828630cc00e40158f6a0052011c5ff048100560008c3d0a6a15bc6978cc700c600b43db80150b7e0c7401885d70072171c6c78b91100a09a433881e9004500e600086bd1a5e018c189868301ba01f2018c001010a16cc61e856f198e018c3578c5f006219cc33880390047087401140398e322e22018c0010b66331c3578c3d0ade018c5b88b8f0faa026a016c7b51a5e30f428a8535010a2cda010c3f5025900060008021164a008401c804e804300b401880cb0a2a00b4018800100ca09944458eff0b7e0084271842b0bae10b41b98152806300040168407006236bc032c5cf0042175c00585c102620202018c4e30f6a1adc77f802d187a00c4000830f09c60e1c2df85150f6a15ca01bc12b00d100c635685c10016331c61e85cf0042175c77f85bf160a00b4098814d142201d401b8031085a2d0404385570aba1a1c6938b1b03be0efa018c02114220004203868703b608fc1a6835301ae2b7c23189dd0062031201bc131029a30f42e780210bae000401684070bea187c47a894b05ea129470a80ac805b0084000804f005a0a4c39380370c2d00b6027802d0b9e00842eb800b0b820204000823509c5013e6978eff0b7e0c7401085d7002a0004663804f052603cc30b8535014a15dc1f78b910ce219cc29a85770b66351c0a2404f9a5e1ab40058cc70042175c0368abc805b30f42e78001009e0a4c0a681130059013e01082530b9e013c2e0808f029a00842eb800b00c9023e00087f30e62023a027ccc7187a34bc2e780211dfe16fc0008091052603cc0a685350d6e185c5e18515009e02fc060404f8ade0c742fa8939141e013c6104091998e1ab40058c3d0042175c43185b2811f30240004081829a01966f985b2806f3ba4000402d8042) (ReplayFast.packedGroup 6 0x37603b800081b700045fc8ed081b30004292865a81ab28b400040cf8002086c22d40c5941230cc3d040c1800212a418580bd01423e1426e40bd8a2e072a05cc00108063b8c763844305c626c2004c0010cba00fc00440b581962932004c001001219745e0812901e614a4024805b02460ae400b40ab93d20002039c0010d7205ea007c001082a0164039805b001e09ec35280d48107000433f88c28097000402c8403009601cc0078d930d4a034c04180d480e7000408a859e8097000434c819b0d9207e403987b513d206b200fc6b50d2e3c5c35a869700a61ff400f85a10362012c472805a814f000435a817a806f00040ee84030d6a014c02d80d31b2600dc1a7859b072603f201ec6b500a61d6c0878d11047a161c01e87b5151a1a9a016c0010b0219bc636802d0926191432d40a180021ff41c980b303720c2c188819708e223ec0c885a1023e13740668d6e81273b44000408d8eb6076437780ff091e069c496821f11f6051c2f6407b80021d6c03d8c330e4a034c2cf8ccf023a122c2c3892c80f700043da875b0dde1bc407f848f034e24b4039821f0632161a03cc00100b21bc407f8d8d1e2a034c041807280cf00043ad803f00f1016602c80a680a7288c000404b8b4204f2022c7fd036216842e64043849e000201bc019006a1d0401b800f800212cc2588693001d00de000869d0b3e0454039856709ea014a00cc001036e101406981730b3e364c00c403589ee0002018c34d0001003e0398f14801b1be43818a090f410016197800182363bfc000867b000a171c69780630b7e19ac2634005823600340a68d2f160a018c27180010cf600c405e83ab025e14d43158005187a35d42e0800f0b7e0c746d58002801f18ac01b4005806204bc29a80350bae02f400084e3014200340a68d2f160a018c2d986b1001e253400286330b82059c47a808d05de03643db85bf063a03bc219835a800b018c6978535129a00340a6800f0b6618ac2bb83ab0da61edc2df831d0ae61eb428a80050fae177437c84e11a9e0b5a002c5770cf62c14031860305ae00440e088410cf2001426184870b5a1794077813480071b4c2ff85711ad61c4c38a805101461eb42f8884700d2177409c848702ea000c4114035817a00c4000867b09c60284006814d1a5e1edc2df812f0a6a15dc31585b3006a15cc28a8045008630f2022c39d0aee0c743d6862b00c617fc6b58cdf16d61be443e84d7012500d600680630e9601d409380670df2012c19a4031801a05346978b0500c600d42e0812f0a6a01142eb80ab187a15bc2d98d47016a0c741f7807b0c6200c205ac2fd09c502ae02285d70142003401a80750b8219140a68b0500c616042d9804f8d622ec473582f5009e307a022c12f0a6a02842718001001a00d405e85c100c618cc0a68d2f160a1edc2df831d008a30f42b78dab00f618c43eb8d2711621844007839480632c14018806280f72ec43088376808b1edc35c86450b02011403d861b0bd202d4247854709f605c4118407b8a2a16fc00680750b82018c319814d1a5e2c145d887d907d6039c2b9850d055d00d600084e3014202f403d8e4f01560c0401a40ab80f6393c46181430155000600684bd000101ee3948459060201ea055c9a3005d00c601880fa806f018c2ff80f7079a00dc73e40a18b9e00340a684e30b66157c6978b0500c611343da85350d6e1edc2df831d185a003c328855902f20d5c07481ab038e0672027cdc501cd010e02585c30085012e12382d6808b0e7435c82d704960c340b1404385ae1664050821b03e6231425980da8063003c3128dab002500be0d4830111f500566c8888a801b046c006802f00620112006c02f025e011400680631a5e145461e82250a6900360218045005e138c00680150096013c0554043805e0114018800d09c601140178015008602ae0318c3d001635aa018c0631a5e08442e3402f9dfe02ac00a84e3025e0114006803118c20e9c0dd802f03ba1ad42e18d5d036a1d0402d82d305ad00c677f8015025e01140068031037502ae00a800d008a138c09780ab0f6e06ec0ee85c3005e3d7c128402f8b861ad4630802f02c6066c16981208157003400a84e3025e011405587b7037502ae4ba87fd0d6a058c01783a4808b003400a84e31a5e02f43da80ab008a14d42e385151b3a0bf205ac5ed0bd2050c22e40af843e255a022c1a9008a02d44ba86b511f61edc05680ab0f6a02bc05c81430516123c353894505b20f2a05cc6b50e821324104830505a203141e240b58d6a145c057c5ed0bd2050c0ea40ad8f6a1ad405688fb043e0a5c3f58741091e0a2a056c5170d6a07f42f681430e8102ae0d487fd0d6a25d405681b7015502b63fe86b512ea022c055c7410f361e742b3889881171ff41fa819701c9012e3fe804b1c9e10f2022c1dd0b8600bc2cd8c6305ae033c55140438d6a043c38f816f09e500c6017828105ad00362e7800d00c617e4697801509c609b42e780630062013c02140318b9e018c18980310087002c601400d8b9e34bc031800d187a182413680630b9e003461e801509c601140278042808b018c2e78c3d002a0114021400d9a5e018c00a84e30d6a00342e3811311161edc2df831d100a076c688869b00422ad2006c01509c6003445d804f0116222a006c01503ba34bc031831304a2)) (q (ReplayFast.packedGroup 6 0x18c012800b003e00542e34025803e138c01b800c803f3bfc2df801d187a04bc29a84e3001a1ad400f862b02a200a401187fd09c6003405386b500a603340dc80e70ec225d407687330ace2ee433484af0326030c16e401f9dfe16fc00e8c3d025e14d42b780230ffa138c00680a718c2007c3a08117036e02842e685150c362dd2011c063003a30f42e784e3001a1ad40978dfd0a69008603185f11879003600e808500c6007461e802300c6331c00e8c3d001a171c01080390a2a04bc29a856f1dfe16fc2d980270b82002c356815b0f5a18443098329064e00f400e822f0049009e29a8077005a00d42eb402580c6171c61e8c99004a009c345403d90d6175a01cc063004200342e3801d09c6042c0978535010a3bfc335803d0eb601dc445803f04be00e4378403f80c6171c44583d5085a0eca01ec063187a171c66386ad02b618443098c99160a16fc61e856f006620d458d80bb0b2100b60318077111600b401cc6f91b2100b6271875b0d7a023404780bc8043018c00685c7003a30f408685ce801b007477f8021025e14d40068515009200b42eb803500ee04fa01ac5bf06e60a72016c7fd003a138c35e831302da1e8c0228974801b018c09780210ffa331c00e84e3019a03942eb85b318c21abc06080b3022e048c2b384dd0b42003406286ad01350086031801d187a173c3048085025e068200ec01d09c61ad4029802d01b214d40108577006a18ac77f85bf0ae639b428a402d80c600b42e7801d09c61ad4029802118061be40a780b48043018c01685c709c600740ee86b500a6016c01a859f0072002c0108014807300b4271801d006f01fc01e402d89c6007435a803503ba048c0ac85bf00a600dc0558038803b3bfc2df802d003a00e628a812f034500b60318039007e00b400e8cc709c601dc3db80910b8216cc024805f0bae0ea4357813c80bf138c3db81a912ea01dc005805f00ca03cc0d388b3091e15242f4406580ca042408a405f89c61af402f88fb0612087c05782570fd603fc245859e80cb2fe40314039803a145401c812f0a6a18ac2bb8eff16ea16fa01cc063007e138c0168cc7012e1ed401c802b0d5a01b40328baf0352022c3fe84e3023622cc28b81970bd21184278847480cb06a40458103013e1ff4084805f01ea23ec1e2880104ea016c0a2865902dd01860318b6d0222076c054403f803a145427185cf1dfe16fc01f85c7112e0a8a01fceff0b7e173c00e8515025e14d44af8063025e11342e7802d0756331c2718039025a1704356802b0bae16cc3578d7b00c62c1466387d7018e183c04e8140805700fc015402d80c200b4445801d0a2a01942e38eff0b7e04bc681853480cb138c35e83130f6e00fc3fe8e210f4a159c05c402d805a01862eb888b003a145477f85bf06e604bc4a88534805b018c2e7888b003a145401685c71dfe0dc46bf402d89c603bc06787b50b62038a00ec04300c6173c00e85f900ce0184065806f09c500760318b0500ce018406580650bae331c27187b5010200742d985c10d5e1f5c01687d880cf018c4458061019601942e384e301023642032c04300c6038403084e30196019c08f83cd0fb21be4032813680cf018c03085cf0b8e138c44583d505b62b3403d406180c605842e784e300ce01e42fc8c030fb610ec37c83cd0eb601840ab407980c6019c09880db09c61be409b875b00f1019e03184e300ce002c06d401380c62c1430286030026145429a8577197e03ea0b4c063160a1844309801282b710ec03141538c0a17543d688b10652326429d410d821a182421d414b987a15c42ff814a822b268c1e38ae50bd902a60548114811706dc045403581a600d20a3c7b7029e048639488c30242050c4d1803080ff1ad40b9871f00ee032c03f40dd824203720a2c4f50bd103761e383c50286378206cc5b502a61392058c147005d027e4d180bd0bd9015607982128057040c077809f01ba00ac0b780550b2e13d429584910bd2091406c40a5807e0102018c0b108fe2b9422c8144803b029400e812107920f1c6c6812906c200c20a3c4370506056a015c14702d5006e07081688003006c0004005800a00aa020c0410001015602a8000802f005c000417395f200020b8c533000105be0fb800082db061c000416b8a0a00020b4c2c9000105862548000813f027c000415f85d200020adc941000105666ac800082af09dc0004155830a0002059c0b30001030e061800082a7250c0004151871e000201fc03f0001053e32e8000828f1864000414595b20002012c0050049050600282b6827b3744000413b8cb60002098c6cd000104ae2238000825318e4000412388060002090cd4b0001047e45f8000823b2ff4000411b95ee000208bc4050001034e069800081a30344000411586a60002089c34f000102ee00280ba821f0fec000410387e2000207fc349000103f6100800081ef07fc00040f383e20002077c391000103861cb8000819b0e4c0004071819a2ee403b80e100e10336000871f0e820fec0a180cd1b2618b203bc001003a01da037c7d700de10ea03bc47f005e11640814059800200fc02c807681db00040dc88a900b626f406682dc81cf1ad43fe80e70ace1ccc3cd40e780021ad402989e881cb00043fe83130d7a12a4341848d0806159c60c8975032a1372071c00103ee) (q (ReplayFast.packedGroup 6 0x16cc00485d70d62004c271800100060014582800b00c6003400780071806173c0218011075611342d980090bae1ac460f8bb102ca180c0a0829b1cd50046000800309c6145400780090bae3bfc2df888b1b460a8a007c003000a00340318b050016001c77f85bf198e1ab400785c70fae054c043400f8002113425e800b00060004582800d00c6003c663800700ea2f2c77c86050c0636640a0400f8002000c0028063001600343568cc7000e01d41d687d70baa021a003c00500c6002c00684e31dfe001c00785c71b22222c60f83cd002216cc00a86b10bae006c08a80d7002d005600580010006018c002800d09c6001c00785c700ea1ed429a8011187a15bc2d98d47183e0fa45b980890bae006c02640118006138c0008005001a01d400785c7000e16cc00480f0801f0034003800f023a175c00886b100290046000800300c62c14005800d000a004461e800f0756113403a8c1f1762359c312816502820a5414d86e30dc219d43bc852f1106011a00ac00100062c14031800d0016004461e8007001e04742eb83ab089a01d460f8bb10c4a05946a2814080232c140008003000a018c006800b001e001c08e85d70b661ac403a8b3d0b02013a007c0010006018c006800500162c140038eff0b7e01d4445842d0fae23fc60f83df001e30f40b48d270c220e3401984bb0022175c2d986b10eea032473a855509da03ec36f8677020203ac70e82371765004603984e2801f0004001806309c6002c582800d000a01d460f83df11fe1f5c003858102aa16cc2eb8df30d62137c3ba4007800600040318b05001600140068eff0b7e01d466386ad0022222c00785c70fae021c2868c991df22abc1e683e904be014401d89df10ca21ec15e8271000e22c40e286870d161aac2c184a6801f002c006800f09c6000400280030022222c08186ad198e3bfc2df81310a2a1ed429a802b01d2175c50883730d0e0004001800d000a002c28a80750eee08ec03040118006018c5828005001a002c00086ad198e01d41d687d7010e143477c82a5155e0f7c01d801104de224c12680570c29004e5b985c6801f30f40928cc68017000c2e040058016000e03184e3160a003400783ab002619ec00285d7002a171c17c812f0a6a00643158eff0b7e19ac0e1815d1b0e007461e80210bfe189409c80690146000c0ba8847065204d200ec063001a00542e38eff0cd600140e185d705f204bc29a80190b7e11441e685770c56004c09485b301fa15cc28a81630ad2173a00cc4e3002a003c00987b70242138c00787b7002a02546558022802b018c0078103025e14d477f85bf002a18ac00c8c3d0bfe2e6c28a80cd16fe044a00cc0151dfe16fc09785350052003a00ac4e300c63bfc097800f0206004c02080b10df21ca4461872b0b9e03740a180ab087203d42e5810709fe03542658cc901f1003e0068063111600142eb8eff0b7e003c6f785c6801f018c4458eff0b7e10b40028015001e006461e85710b661eb400e81b9019a04bc29a8ba3158e037c25a401d80c62c1421585ff0ae2004c33d80050bae1b4c28a8373158e162c6ff8099092a083408c4019803e138a007c4e3002a3bfc2df888b002600142eb87b50a6a003c6d1851500321ca439580aa8033006427180130d421bbc22c8f1702be02aa00cc38b0025003e27180130032230c007401580c600342e780150bf205da00ac063001a173c2d98015187a18240978132802b138c009804b0e52048c041401380c6331c2d9801d004a138c00680630002007401385cf0b66331c38680051422175c3da8167002a171c5b987d70fb21d2c3aa83e7020a0cec009401589c600543da85351dfe16fc00e8029826202da012c92b187900760068015000a175c01480b10b8e007420e83010452070c0178b8d079a0092014c4e3001a000403185b3198e1c340028a110b9e1b0461e87b5167a1d2c082813a804f00340318539198d0096271876709c600046558283134601f437b810908b21dfc05f401d8002003403180050bae0be45088cc7003a1d2c5fa401d95e20a0c0174015802a04bc29a8eff00c60034000888b000a2844663870d0bae03242d98167187a16fc216842b013619c43398b8b00ba3874119835a802b003427180630b66222c663870d0f6e10b4097801d002a36442e3401d89c6001409785350f6e16fc21585d70086367c28a40158002018c0068b05198e1c340028a1102ce222c2eb80c90b9e1adc3ec83cd07ba024c0ce8514800b138c0318015000a1ae40a780f718a601cc461801d028e04ac0698334803b138c031800500e6171c44583d5002a1f62002c063000a331c0a584e3000a331c77f85bf003a173c00fc0430f6a049a00ec00d0a72018a002c00100c6331c00a822f097a007461e808500090076271801d0f6e029400f81390ece008e0a48030803f138c00e87b50a6a02942e387b70b7e015400a801f0a2a225c2e78065005e0a0c03e401f81a205c4035810f07822a5a00ec001097a007461e808500c6331c00a822f000b1f5c3088613000a1f6200ec063001a222c663801d11ee171a00ec05909c50056006806309c61be4386814f198d00360a6800180c6003427186b5003a30f409785350ade209c031801d0046007c00684e30d6a014c0a88eff004a002c00a8071035202b45fc8000802b) (ReplayFast.packedGroup 0 0x28063000e0cd400184e3000200140068075001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474021 : (runProg 6 (evenMask 217) (s2474021,get4 s2474021 0) p2474021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h44 h51 h58 h59 h60 h61 h63 h64 h100 h110 h122 h123 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2474021 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3312 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z889,Z4098,Z889,Z889⟩,Z1517,Z2336⟩,⟨⟨Z315,Z3651,Z315,Z315⟩,Z1043,(R u1 Z1653 1),Z2548⟩,⟨⟨Z521,Z3949,Z521,Z521⟩,Z1190,Z1895,Z2757⟩,⟨⟨(R u7 Z701 7),Z4028,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1403,Z2117,Z2887⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3375,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z933,Z4118,Z933,Z933⟩,(R u63 Z1538 63),Z2387⟩,⟨⟨(R u65 Z396 65),Z3810,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1076 6),Z1705,(R u123 Z2625 123)⟩,⟨⟨Z575,Z3971,Z575,Z575⟩,(R u57 Z1225 57),(R u70 Z1938 70),Z2781⟩,⟨⟨Z752,(R Z4045 u60 60),Z752,Z752⟩,Z1420,(R (R Z2169 u110 110) u122 122),Z2909⟩⟩,⟨⟨⟨Z141,Z3441,Z141,Z141⟩,⟨Z968,Z4136,Z968,Z968⟩,Z1572,(R Z2433 u127 127)⟩,⟨⟨Z448,Z3909,Z448,Z448⟩,(R u7 Z1116 7),Z1747,Z2684⟩,⟨⟨Z613,(R Z3992 u100 100),Z613,Z613⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1994 71),Z2801⟩,⟨⟨Z792,Z4064,Z792,Z792⟩,Z1462,Z2261,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3517,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1006,(R (R Z4155 u51 51) u60 60),Z1006,Z1006⟩,Z1619,Z2479⟩,⟨⟨Z477,(R Z3927 u51 51),Z477,Z477⟩,(R u71 Z1155 71),Z1852,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u6 Z650 6),(R Z4009 u60 60),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u123 Z1355 123),Z2033,Z2838⟩,⟨⟨Z854,Z4081,Z854,Z854⟩,Z1492,(R (R Z2300 u61 61) u173 173),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3317,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,(R Z4103 u100 100),Z897,Z897⟩,Z1522,Z2341⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3689,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1053 u69 69),(R Z1661 u161 161),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z526,Z3954,Z526,Z526⟩,Z1196,(R u6 Z1909 6),Z2761⟩,⟨⟨(R u71 Z721 71),Z4033,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1407,Z2135,Z2892⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3382,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z948,Z4123,Z948,Z948⟩,(R u63 Z1544 63),(R u63 Z2392 63)⟩,⟨⟨Z421,Z3854,Z421,Z421⟩,(R u70 Z1089 70),Z1716,Z2647⟩,⟨⟨Z579,Z3975,Z579,Z579⟩,(R u57 Z1232 57),(R u70 Z1950 70),Z2785⟩,⟨⟨Z761,Z4050,Z761,Z761⟩,Z1426,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3469,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z977 u148 148),(R Z4141 u51 51),(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1585 u127 127),Z2450⟩,⟨⟨Z454,Z3914,Z454,Z454⟩,(R u7 Z1126 7),(R Z1769 u51 51),(R Z2694 u100 100)⟩,⟨⟨Z622,Z3996,Z622,Z622⟩,Z1309,(R u71 Z2002 71),Z2805⟩,⟨⟨(R u1 Z804 1),Z4068,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1479 u89 89) u125 125),(R Z2270 u100 100),Z3095⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3546,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1015,Z4160,Z1015,Z1015⟩,Z1628,(R Z2485 u110 110)⟩,⟨⟨Z484,Z3932,Z484,Z484⟩,Z1164,Z1866,Z2729⟩,⟨⟨(R u70 Z664 70),Z4016,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1376,(R Z2059 u100 100),(R Z2853 u127 127)⟩,⟨⟨Z863,Z4085,Z863,Z863⟩,Z1497,(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R Z3210 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3321,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R Z4109 u100 100),Z909,Z909⟩,Z1528,Z2346⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3746,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1060 6),(R (R Z1687 u105 105) u113 113),Z2580⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3960,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1204,(R u6 Z1918 6),Z2766⟩,⟨⟨(R u71 Z729 71),Z4037,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1412,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2899⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3412,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z4127,Z952,Z952⟩,(R u63 Z1552 63),(R u63 Z2401 63)⟩,⟨⟨Z431,Z3901,Z431,Z431⟩,(R u70 Z1097 70),Z1727,Z2666⟩,⟨⟨Z596,Z3982,Z596,Z596⟩,Z1272,(R u7 Z1965 7),Z2790⟩,⟨⟨Z775,Z4055,Z775,Z775⟩,Z1445,(R u123 Z2202 123),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3488,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z996,Z4145,Z996,Z996⟩,(R (R Z1609 u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z463,Z3919,Z463,Z463⟩,(R u71 Z1139 71),(R Z1796 u100 100),(R Z2699 u100 100)⟩,⟨⟨Z633,Z4000,Z633,Z633⟩,(R (R Z1319 u89 89) u122 122),Z2011,Z2810⟩,⟨⟨(R Z814 u145 145),Z4072,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1483,Z2276,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3585,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1025 u5 5),Z1636,(R u57 Z2496 57)⟩,⟨⟨Z495,Z3936,Z495,Z495⟩,Z1172,Z1880,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z676 70),(R Z4020 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1381,(R u57 Z2070 57),(R Z2858 u127 127)⟩,⟨⟨Z873,(R Z4090 u100 100),Z873,Z873⟩,Z1508,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z4114,Z926,Z926⟩,Z1532,Z2354⟩,⟨⟨(R u1 Z376 1),Z3769,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1069 6),Z1698,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z568,Z3966,Z568,Z568⟩,Z1213,(R u6 Z1924 6),Z2771⟩,⟨⟨Z739,Z4041,Z739,Z739⟩,Z1416,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2904⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3420,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z962,Z4132,Z962,Z962⟩,Z1563,Z2413⟩,⟨⟨Z440,Z3905,Z440,Z440⟩,(R u70 Z1103 70),(R Z1743 u100 100),Z2677⟩,⟨⟨Z607,Z3986,Z607,Z607⟩,Z1280,(R Z1979 u167 167),Z2794⟩,⟨⟨Z784,Z4059,Z784,Z784⟩,(R (R Z1453 u61 61) u157 157),Z2253,(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3498,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,(R Z4150 u60 60),Z1001,Z1001⟩,(R (R Z1613 u64 64) u160 160),Z2468⟩,⟨⟨Z471,Z3923,Z471,Z471⟩,(R u71 Z1148 71),Z1811,Z2706⟩,⟨⟨(R u6 Z642 6),(R Z4004 u51 51),(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1344 u59 59) u155 155),Z2022,(R u63 Z2821 63)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4077,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1487,Z2285,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3635,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1035,Z1640,(R Z2511 u51 51)⟩,⟨⟨Z504,Z3945,Z504,Z504⟩,Z1181,Z1886,Z2753⟩,⟨⟨(R u7 Z691 7),Z4024,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,(R u57 Z2078 57),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z880,Z4094,Z880,Z880⟩,Z1512,Z2332,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3313 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,(R Z4099 u60 60),Z892,Z892⟩,Z1518,Z2337⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3661,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1045,(R u1 Z1655 1),Z2551⟩,⟨⟨Z522,Z3950,Z522,Z522⟩,Z1191,(R Z1900 u69 69),Z2758⟩,⟨⟨(R u71 Z714 71),(R Z4029 u60 60),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1404,Z2122,Z2888⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3376,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z4119,Z937,Z937⟩,Z1540,(R u63 Z2388 63)⟩,⟨⟨(R u65 Z399 65),Z3816,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1077 6),Z1707,(R u123 Z2628 123)⟩,⟨⟨Z576,Z3972,Z576,Z576⟩,(R u57 Z1226 57),(R u70 Z1941 70),Z2782⟩,⟨⟨Z755,Z4046,Z755,Z755⟩,Z1421,Z2170,Z2910⟩⟩,⟨⟨⟨Z161,Z3443,Z161,Z161⟩,⟨(R Z972 u148 148),(R Z4137 u60 60),(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1582 u127 127),(R Z2434 u127 127)⟩,⟨⟨Z450,Z3910,Z450,Z450⟩,(R u7 Z1118 7),Z1748,Z2686⟩,⟨⟨Z616,Z3993,Z616,Z616⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1997 71),Z2802⟩,⟨⟨(R u1 Z795 1),(R Z4065 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1468,Z2262,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3522,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1008,(R Z4156 u51 51),Z1008,Z1008⟩,Z1620,(R Z2482 u110 110)⟩,⟨⟨Z478,(R Z3928 u51 51),Z478,Z478⟩,(R u71 Z1156 71),Z1853,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u6 Z651 6),(R Z4010 u60 60),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u123 Z1366 123),Z2034,Z2839⟩,⟨⟨Z856,Z4082,Z856,Z856⟩,Z1493,(R (R Z2301 u61 61) u173 173),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,(R Z4106 u100 100),Z898,Z898⟩,Z1523,Z2342⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3690,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1054 u69 69),(R u65 Z1670 65),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z527,(R Z3956 u100 100),Z527,Z527⟩,Z1198,(R u6 Z1912 6),Z2762⟩,⟨⟨(R u71 Z723 71),Z4034,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1408,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2895⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3384,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z949,Z4124,Z949,Z949⟩,(R u63 Z1547 63),(R u63 Z2394 63)⟩,⟨⟨Z424,Z3866,Z424,Z424⟩,(R u70 Z1091 70),Z1718,Z2659⟩,⟨⟨Z580,Z3976,Z580,Z580⟩,(R u57 Z1234 57),(R Z1952 u110 110),Z2786⟩,⟨⟨Z763,Z4052,Z763,Z763⟩,Z1428,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3470,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z981,Z4142,Z981,Z981⟩,(R Z1586 u127 127),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z457,(R Z3916 u100 100),Z457,Z457⟩,(R u7 Z1127 7),Z1784,(R Z2696 u100 100)⟩,⟨⟨Z625,Z3997,Z625,Z625⟩,Z1312,(R u71 Z2003 71),Z2806⟩,⟨⟨(R u1 Z806 1),Z4069,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1480 u89 89) u125 125),(R Z2271 u100 100),Z3096⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3547,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1017,(R Z4162 u60 60),Z1017,Z1017⟩,Z1632,Z2486⟩,⟨⟨Z486,(R Z3933 u60 60),Z486,Z486⟩,Z1167,Z1869,Z2736⟩,⟨⟨(R u70 Z667 70),Z4017,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1377,(R Z2060 u100 100),(R Z2854 u127 127)⟩,⟨⟨Z866,Z4086,Z866,Z866⟩,Z1499,(R (R Z2324 u105 105) u110 110),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3323,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z921 u51 51),(R (R Z4110 u60 60) u100 100),(R Z921 u51 51),(R Z921 u51 51)⟩,Z1529,Z2348⟩,⟨⟨Z368,Z3749,Z368,Z368⟩,(R u6 Z1063 6),Z1693,Z2583⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3961,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1207,(R u6 Z1920 6),Z2767⟩,⟨⟨(R u71 Z730 71),Z4038,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1413,(R (R Z2142 u58 58) u170 170),Z2901⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3413,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z953,Z4128,Z953,Z953⟩,(R u63 Z1553 63),Z2409⟩,⟨⟨Z433,Z3902,Z433,Z433⟩,(R u70 Z1099 70),Z1736,(R (R Z2672 u51 51) u60 60)⟩,⟨⟨Z599,Z3983,Z599,Z599⟩,Z1274,(R u7 Z1967 7),Z2791⟩,⟨⟨Z777,Z4056,Z777,Z777⟩,(R (R Z1450 u61 61) u157 157),(R u123 Z2215 123),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3489,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,(R Z4147 u51 51),Z998,Z998⟩,(R (R Z1610 u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z466,Z3920,Z466,Z466⟩,(R u71 Z1142 71),(R Z1797 u100 100),Z2700⟩,⟨⟨(R u6 Z635 6),Z4001,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1320 u89 89) u122 122),Z2016,(R u63 Z2814 63)⟩,⟨⟨(R u65 Z821 65),Z4073,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1484,Z2280,Z3158⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3602,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1027 u5 5),Z1637,(R u57 Z2497 57)⟩,⟨⟨Z496,Z3940,Z496,Z496⟩,Z1174,Z1881,(R Z2750 u125 125)⟩,⟨⟨(R Z682 u110 110),Z4021,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1383,(R u57 Z2072 57),Z2859⟩,⟨⟨Z875,Z4091,Z875,Z875⟩,Z1509,(R (R Z2328 u105 105) u125 125),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3352,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z4115,Z928,Z928⟩,Z1533,Z2382⟩,⟨⟨(R u1 Z377 1),Z3773,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1071 6),Z1699,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z569,(R Z3967 u51 51),Z569,Z569⟩,Z1215,(R u6 Z1925 6),Z2776⟩,⟨⟨Z745,(R Z4042 u51 51),Z745,Z745⟩,Z1417,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3422,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z963,Z4133,Z963,Z963⟩,Z1565,Z2415⟩,⟨⟨Z442,Z3906,Z442,Z442⟩,Z1105,Z1744,Z2678⟩,⟨⟨Z609,Z3988,Z609,Z609⟩,Z1281,(R u71 Z1988 71),Z2796⟩,⟨⟨Z786,(R Z4060 u60 60),Z786,Z786⟩,(R (R Z1454 u61 61) u157 157),Z2255,(R (R u123 Z3050 123) u127 127)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3500,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z4151,Z1002,Z1002⟩,Z1614,Z2469⟩,⟨⟨Z472,Z3924,Z472,Z472⟩,(R u71 Z1150 71),(R (R Z1821 u44 44) u164 164),Z2707⟩,⟨⟨(R u6 Z644 6),Z4006,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1345 u59 59) u155 155),Z2023,Z2833⟩,⟨⟨Z845,(R Z4078 u100 100),Z845,Z845⟩,Z1488,Z2294,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3641,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1037,(R u1 Z1644 1),Z2541⟩,⟨⟨Z506,Z3946,Z506,Z506⟩,Z1184,Z1889,Z2754⟩,⟨⟨(R u7 Z694 7),Z4025,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1392,(R u57 Z2080 57),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z882,Z4095,Z882,Z882⟩,Z1513,Z2333,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3314 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z4100,Z894,Z894⟩,Z1519,Z2339⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3665,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1048,(R u1 Z1656 1),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z524,Z3952,Z524,Z524⟩,Z1193,(R Z1901 u69 69),Z2759⟩,⟨⟨(R u71 Z717 71),Z4030,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1405,Z2124,Z2890⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3378,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,(R Z4120 u60 60),Z939,Z939⟩,(R u63 Z1541 63),Z2389⟩,⟨⟨(R u65 Z405 65),Z3817,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1079 u150 150),Z1710,(R u123 Z2629 123)⟩,⟨⟨Z577,(R Z3973 u60 60),Z577,Z577⟩,(R u57 Z1229 57),(R u70 Z1944 70),Z2783⟩,⟨⟨Z758,Z4048,Z758,Z758⟩,Z1422,Z2183,Z2911⟩⟩,⟨⟨⟨Z162,Z3445,Z162,Z162⟩,⟨(R Z975 u148 148),Z4138,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1583 u127 127),Z2435⟩,⟨⟨Z451,Z3912,Z451,Z451⟩,(R u7 Z1122 7),Z1751,Z2688⟩,⟨⟨Z618,Z3994,Z618,Z618⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1999 71),Z2803⟩,⟨⟨(R u1 Z798 1),Z4066,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1476 u89 89) u125 125),Z2265,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3524,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1009,Z4158,Z1009,Z1009⟩,Z1621,(R Z2483 u110 110)⟩,⟨⟨Z480,Z3930,Z480,Z480⟩,Z1158,Z1855,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u6 Z653 6),Z4011,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1369 u89 89),Z2045,Z2844⟩,⟨⟨Z858,Z4083,Z858,Z858⟩,Z1494,(R (R Z2302 u61 61) u173 173),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z900,(R (R Z4107 u51 51) u100 100),Z900,Z900⟩,Z1525,Z2343⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3696,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1055 u69 69),(R u65 Z1673 65),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z528,Z3958,Z528,Z528⟩,Z1200,(R u6 Z1914 6),Z2764⟩,⟨⟨(R u71 Z726 71),Z4035,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1410,(R (R Z2139 u44 44) u170 170),Z2896⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3385,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z950,Z4125,Z950,Z950⟩,(R u63 Z1549 63),(R u63 Z2396 63)⟩,⟨⟨Z425,Z3868,Z425,Z425⟩,(R u70 Z1093 70),Z1724,Z2660⟩,⟨⟨Z583,Z3980,Z583,Z583⟩,(R u57 Z1235 57),Z1958,Z2787⟩,⟨⟨Z771,Z4053,Z771,Z771⟩,Z1433,(R (R Z2196 u59 59) u171 171),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3471,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z990,Z4143,Z990,Z990⟩,Z1587,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z459,Z3917,Z459,Z459⟩,(R u7 Z1129 7),Z1786,(R Z2697 u100 100)⟩,⟨⟨(R Z627 u69 69),Z3998,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2004 71),(R u63 Z2808 63)⟩,⟨⟨(R u1 Z808 1),Z4070,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1481,(R Z2273 u100 100),Z3097⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3548,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z4163,Z1019,Z1019⟩,Z1634,(R Z2487 u110 110)⟩,⟨⟨Z490,(R Z3934 u60 60),Z490,Z490⟩,Z1168,(R Z1874 u5 5),Z2742⟩,⟨⟨(R u70 Z670 70),Z4018,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1378,(R Z2062 u100 100),(R Z2856 u127 127)⟩,⟨⟨Z868,(R Z4087 u60 60),Z868,Z868⟩,Z1500,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3325,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z924 u51 51),(R Z4111 u100 100),(R Z924 u51 51),(R Z924 u51 51)⟩,Z1530,Z2351⟩,⟨⟨(R u1 Z370 1),Z3756,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1065 6),Z1695,Z2586⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3964,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1210,(R u6 Z1921 6),Z2768⟩,⟨⟨(R u71 Z732 71),Z4039,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1414,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z955,(R Z4129 u60 60),Z955,Z955⟩,Z1561,Z2410⟩,⟨⟨Z434,Z3903,Z434,Z434⟩,(R u70 Z1100 70),(R Z1741 u100 100),Z2674⟩,⟨⟨(R Z601 u5 5),Z3984,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1275,(R u7 Z1971 7),Z2792⟩,⟨⟨Z778,(R Z4057 u51 51),Z778,Z778⟩,(R (R Z1451 u61 61) u157 157),Z2250,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3491,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z4148,Z999,Z999⟩,(R (R Z1611 u64 64) u160 160),Z2466⟩,⟨⟨Z468,Z3921,Z468,Z468⟩,(R u71 Z1144 71),Z1800,Z2703⟩,⟨⟨(R u6 Z638 6),Z4002,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1321 u122 122),Z2017,(R u63 Z2815 63)⟩,⟨⟨(R u65 Z824 65),(R Z4074 u60 60),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1485,Z2281,Z3178⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3613,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1032,Z1638,(R u57 Z2505 57)⟩,⟨⟨Z501,Z3942,Z501,Z501⟩,Z1176,Z1883,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z686,Z4022,Z686,Z686⟩,Z1386,(R u57 Z2074 57),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z876,Z4092,Z876,Z876⟩,Z1510,Z2330,Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3372,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z4116,Z929,Z929⟩,Z1534,Z2383⟩,⟨⟨(R u1 Z379 1),Z3774,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1073 6),Z1701,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z572,(R Z3968 u51 51),Z572,Z572⟩,(R u57 Z1220 57),(R Z1926 u166 166),Z2779⟩,⟨⟨Z746,Z4043,Z746,Z746⟩,Z1418,(R (R Z2167 u105 105) u122 122),Z2907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3424,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z965,(R Z4134 u51 51),Z965,Z965⟩,Z1566,Z2419⟩,⟨⟨Z443,Z3907,Z443,Z443⟩,Z1110,(R Z1745 u100 100),Z2680⟩,⟨⟨Z610,Z3989,Z610,Z610⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1991 71),Z2797⟩,⟨⟨Z787,Z4061,Z787,Z787⟩,Z1456,Z2256,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3501,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,(R Z4153 u51 51),Z1003,Z1003⟩,Z1617,Z2470⟩,⟨⟨Z473,Z3925,Z473,Z473⟩,(R u71 Z1152 71),(R (R Z1824 u44 44) u164 164),Z2710⟩,⟨⟨(R u6 Z647 6),Z4007,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1346 u59 59) u155 155),Z2025,Z2835⟩,⟨⟨Z847,Z4079,Z847,Z847⟩,Z1490,(R (R Z2297 u61 61) u173 173),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3642,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1039,(R u1 Z1649 1),Z2545⟩,⟨⟨Z510,Z3947,Z510,Z510⟩,Z1186,Z1890,Z2755⟩,⟨⟨(R u7 Z697 7),(R Z4026 u51 51),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1400 u60 60),(R u57 Z2081 57),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z884,(R Z4096 u51 51),Z884,Z884⟩,Z1514,Z2334,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3315 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,(R Z4102 u100 100),Z896,Z896⟩,Z1520,Z2340⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3670,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1051 u69 69),(R u1 Z1659 1),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z525,Z3953,Z525,Z525⟩,Z1194,Z1905,Z2760⟩,⟨⟨(R u71 Z720 71),Z4032,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1406,Z2126,Z2891⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3380,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z945,Z4121,Z945,Z945⟩,(R u63 Z1543 63),(R u63 Z2390 63)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3823,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1086 70),Z1715,(R Z2643 u113 113)⟩,⟨⟨Z578,(R Z3974 u60 60),Z578,Z578⟩,(R u57 Z1231 57),(R u70 Z1947 70),Z2784⟩,⟨⟨Z760,Z4049,Z760,Z760⟩,Z1423,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z163,Z3446,Z163,Z163⟩,⟨(R Z976 u148 148),Z4140,(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1584 u127 127),Z2439⟩,⟨⟨Z453,Z3913,Z453,Z453⟩,(R u7 Z1124 7),Z1757,Z2691⟩,⟨⟨Z619,Z3995,Z619,Z619⟩,Z1307,(R u71 Z2000 71),Z2804⟩,⟨⟨(R u1 Z802 1),Z4067,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1477 u89 89) u125 125),Z2268,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3545,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,(R Z4159 u60 60),Z1013,Z1013⟩,Z1622,(R Z2484 u110 110)⟩,⟨⟨Z481,Z3931,Z481,Z481⟩,Z1163,Z1860,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u70 Z661 70),Z4015,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,Z2051,Z2845⟩,⟨⟨Z860,(R Z4084 u51 51),Z860,Z860⟩,Z1496,Z2317,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3320,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,(R Z4108 u100 100),Z903,Z903⟩,Z1526,Z2345⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3742,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1057,(R u65 Z1679 65),Z2579⟩,⟨⟨Z530,Z3959,Z530,Z530⟩,Z1202,(R u6 Z1915 6),Z2765⟩,⟨⟨(R u71 Z727 71),(R Z4036 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1411,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2897⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3386,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,(R Z4126 u51 51),Z951,Z951⟩,(R u63 Z1550 63),(R u63 Z2399 63)⟩,⟨⟨Z427,Z3897,Z427,Z427⟩,(R u70 Z1095 70),Z1725,Z2663⟩,⟨⟨Z590,Z3981,Z590,Z590⟩,Z1269,(R u7 Z1962 7),Z2788⟩,⟨⟨Z772,Z4054,Z772,Z772⟩,Z1436,Z2201,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3472,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z995,(R Z4144 u60 60),Z995,Z995⟩,Z1601,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z460,Z3918,Z460,Z460⟩,(R u7 Z1130 7),(R Z1794 u100 100),(R Z2698 u100 100)⟩,⟨⟨(R Z628 u69 69),Z3999,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1318 u89 89) u122 122),Z2005,Z2809⟩,⟨⟨(R u1 Z811 1),(R Z4071 u51 51),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1482,(R Z2274 u100 100),Z3098⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3550,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,(R Z4165 u60 60),Z1022,Z1022⟩,Z1635,(R u57 Z2493 57)⟩,⟨⟨Z493,Z3935,Z493,Z493⟩,Z1170,(R Z1875 u5 5),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z673 70),Z4019,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1380,(R u57 Z2067 57),(R Z2857 u127 127)⟩,⟨⟨Z872,Z4088,Z872,Z872⟩,Z1502,(R (R Z2326 u110 110) u125 125),Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3327,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z4113,Z925,Z925⟩,Z1531,Z2353⟩,⟨⟨(R u1 Z373 1),Z3765,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1067 6),Z1696,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z566,Z3965,Z566,Z566⟩,Z1212,(R u6 Z1923 6),Z2770⟩,⟨⟨Z735,Z4040,Z735,Z735⟩,Z1415,Z2158,Z2903⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3417,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z956,Z4130,Z956,Z956⟩,Z1562,Z2412⟩,⟨⟨Z437,Z3904,Z437,Z437⟩,(R u70 Z1102 70),(R Z1742 u100 100),Z2675⟩,⟨⟨(R Z602 u5 5),Z3985,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1277,(R u7 Z1977 7),Z2793⟩,⟨⟨Z781,Z4058,Z781,Z781⟩,(R (R Z1452 u61 61) u157 157),Z2252,(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3495,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z4149,Z1000,Z1000⟩,(R (R Z1612 u64 64) u160 160),Z2467⟩,⟨⟨Z469,Z3922,Z469,Z469⟩,(R u71 Z1146 71),Z1802,Z2704⟩,⟨⟨(R u6 Z641 6),(R Z4003 u51 51),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1322,Z2019,(R u63 Z2820 63)⟩,⟨⟨(R u65 Z830 65),Z4075,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1486,Z2283,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3632,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1034,Z1639,(R u57 Z2506 57)⟩,⟨⟨Z503,Z3944,Z503,Z503⟩,Z1178,Z1884,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4023,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1387,(R u57 Z2076 57),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z878,Z4093,Z878,Z878⟩,Z1511,Z2331,Z3307⟩⟩⟩,⟨⟨⟨⟨Z35,Z3373,Z35,Z35⟩,⟨Z931,(R Z4117 u51 51),Z931,Z931⟩,Z1535,(R u63 Z2385 63)⟩,⟨⟨(R u1 Z386 1),Z3800,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1074 6),Z1704,(R Z2593 u122 122)⟩,⟨⟨Z574,Z3970,Z574,Z574⟩,(R u57 Z1223 57),(R u70 Z1935 70),Z2780⟩,⟨⟨Z749,Z4044,Z749,Z749⟩,Z1419,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3427,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z966,Z4135,Z966,Z966⟩,Z1571,Z2421⟩,⟨⟨Z446,Z3908,Z446,Z446⟩,(R u7 Z1113 7),Z1746,Z2682⟩,⟨⟨Z612,Z3990,Z612,Z612⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1993 71),Z2800⟩,⟨⟨Z789,Z4063,Z789,Z789⟩,Z1457,Z2259,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3505,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,(R Z4154 u51 51),Z1004,Z1004⟩,Z1618,Z2471⟩,⟨⟨Z474,Z3926,Z474,Z474⟩,(R u71 Z1153 71),(R (R Z1825 u44 44) u164 164),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u6 Z648 6),Z4008,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1348 u59 59) u155 155),Z2028,Z2836⟩,⟨⟨Z849,Z4080,Z849,Z849⟩,Z1491,(R (R Z2299 u61 61) u173 173),Z3199⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3644,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1041,(R u1 Z1650 1),Z2547⟩,⟨⟨Z516,Z3948,Z516,Z516⟩,Z1187,Z1892,Z2756⟩,⟨⟨(R u7 Z700 7),Z4027,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1402,(R u57 Z2083 57),Z2886⟩,⟨⟨Z886,Z4097,Z886,Z886⟩,Z1516,Z2335,(R Z3311 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474021 ok2474021)
