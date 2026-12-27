import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3277149) (lf 548883) (lf 548883)) (lf 3154468903) (lf 56630687948871) (lf 123710025162959)) (node (node (lf 10256777044239291965458) (lf 126456722931776) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 279253966913945622) (lf 15906480325) (lf 1044962122311188646)) (node (lf 10537361557) (lf 105015911276699) (lf 121510599237781) (lf 132507192090831)) (node (lf 99517413499043) (lf 105015911309487) (lf 122610379350219) (lf 141304224653533))) (node (node (node (lf 1695903) (lf 123155503644696) (lf 1695903) (lf 1695903)) (lf 4362477613) (lf 15637995717) (lf 436900847076180000)) (node (node (lf 1253401) (lf 1753174) (lf 1253401) (lf 1253401)) (lf 35737953558581) (lf 16040714439) (lf 59930564976683)) (node (lf 10805829783) (lf 68723570860061) (lf 119311441748119) (lf 132507192107241)) (node (lf 126455515504802) (lf 141300197744829) (lf 68725987057755) (lf 141303956250817))) (node (node (node (lf 14161207443) (lf 128654940913716) (lf 14161207443) (lf 14161207443)) (lf 3959873587) (lf 1663051) (lf 9445746397715736690848)) (node (node (lf 7969822190145161576596) (lf 136354475212896) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4362543129) (lf 1080987069898670284) (lf 1062978719843958954)) (node (lf 10625756950164884652056) (lf 139100906021045) (lf 66526426882073) (lf 9445818464106941382832)) (node (lf 96218878664867) (lf 9445602264933595545776) (lf 139103322218715) (lf 3244301))) (node (node (node (lf 117110136283283) (lf 105565599039546) (lf 117110136283283) (lf 117110136283283)) (lf 270246767524986916) (lf 1679437) (lf 56631493189671)) (node (node (lf 120409073901723) (lf 138555109113976) (lf 120409073901723) (lf 120409073901723)) (lf 1116998273120780440) (lf 14430134467) (lf 139104396091597)) (node (lf 2885984291) (lf 1564735) (lf 136904298930389) (lf 141303956185305)) (node (lf 3288703013) (lf 13624729795) (lf 9298154428528259072156) (lf 3211553)))) (node (node (node (node (lf 1597603) (lf 3342701) (lf 1597603) (lf 1597603)) (lf 12819243183) (lf 13893165251) (lf 1008928926708973774)) (node (node (lf 100615985504407) (lf 138551351017536) (lf 100615985504407) (lf 100615985504407)) (lf 101717107957927) (lf 5436465227) (lf 66528037642343)) (node (lf 12684894365) (lf 855787295844221082) (lf 990910679573217428) (lf 131407411994831)) (node (lf 12081004709) (lf 864796144299262110) (lf 121510733373595) (lf 140754468831452))) (node (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (lf 132503030849709) (lf 15638143175) (lf 123710025212121)) (node (node (lf 84122774184073) (lf 136353804124246) (lf 84122774184073) (lf 84122774184073)) (lf 4362543159) (lf 62128917192783) (lf 131407546245347)) (node (lf 12819095707) (lf 68723839311917) (lf 122609976533143) (lf 141303419363561)) (node (lf 3825524773) (lf 106115691323553) (lf 68725718605901) (lf 1157563659344281792))) (node (node (node (lf 1220629) (lf 102266795671606) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 12175328513094859710530) (lf 6913024067)) (node (node (lf 1269787) (lf 1966192) (lf 1269787) (lf 1269787)) (lf 106115288719541) (lf 5704933443) (lf 62129722712109)) (node (lf 123708011454623) (lf 106115557138589) (lf 66526963769369) (lf 679987)) (node (lf 129204227498147) (lf 9445602263833815416992) (lf 121510733455517) (lf 3162383))) (node (node (node (lf 117110136348821) (lf 123157785346106) (lf 117110136348821) (lf 117110136348821)) (lf 101716973740181) (lf 5436448837) (lf 468430992672604198)) (node (lf 981886983952629915) (lf 279256166205636650) (lf 8043744303020015894674) (lf 1080994218401956012)) (node (lf 6644129827) (lf 4362592311) (lf 136903762026649) (lf 140754200363224)) (node (lf 11611234469) (lf 15235375299) (lf 53332690034767) (lf 3260715)))) (node (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 15503843527) (lf 1004422578034032798)) (node (node (lf 118208171532435) (lf 1736788) (lf 118208171532435) (lf 118208171532435)) (lf 105015642841239) (lf 14027448523) (lf 136905372803303)) (node (lf 14832607389) (lf 1548349) (lf 1761367) (lf 1080995317913600174)) (node (lf 6912663591) (lf 35738222010401) (lf 999920078253867210) (lf 1153060608667254972))) (node (node (node (lf 1812127763) (lf 102266661453876) (lf 1812127763) (lf 1812127763)) (lf 131953275027628) (lf 15637979273) (lf 123710025179297)) (node (node (lf 101715094462601) (lf 126458467762266) (lf 101715094462601) (lf 101715094462601)) (lf 8120639543) (lf 14027448525) (lf 130307900137643)) (node (lf 14966841503) (lf 95507501207548606221221916) (lf 999917878962077846) (lf 141303419347177)) (node (lf 3825606693) (lf 106115557171361) (lf 53332555767837) (lf 3162371))) (node (node (node (lf 46732801155093) (lf 119858981978166) (lf 46732801155093) (lf 46732801155093)) (lf 12550856883) (lf 129207314784459) (lf 13060772241828601151522)) (node (node (lf 10404224882845128286226) (lf 131956831289446) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184567) (lf 5839151123) (lf 68727060930605)) (node (lf 123708011454617) (lf 139100905971885) (lf 119311441764505) (lf 1728691)) (node (lf 129205167055019) (lf 5033746499) (lf 139103322218709) (lf 3293461))) (node (node (node (lf 954862087519248530) (lf 131953878499386) (lf 954862087519248530) (lf 954862087519248530)) (lf 103915996881045) (lf 14027432139) (lf 131407277777095)) (node (lf 4093878299) (lf 279255615845777434) (lf 414379549934632980) (lf 62129856929895)) (node (lf 11476983971) (lf 4228341791) (lf 16711884953) (lf 1153058409375531192)) (node (lf 12685025453) (lf 13758931139) (lf 53332690001951) (lf 3178821)))) (node (node (node (node (lf 385055) (lf 105563317338136) (lf 385055) (lf 385055)) (lf 8781505959783715651750) (lf 127008023044291) (lf 53332689952801)) (node (node (lf 963857191877664914) (lf 136353669906516) (lf 963857191877664914) (lf 963857191877664914)) (lf 828762948696850582) (lf 13893198023) (lf 136355549880550)) (node (lf 2214846487) (lf 33539064504365) (lf 396364601467912214) (lf 508967238281003088)) (node (lf 127005338427555) (lf 292766964886405152) (lf 999919527894007962) (lf 141304224686305))) (node (node (node (lf 12013707411) (lf 119858847760436) (lf 12013707411) (lf 12013707411)) (lf 3691421747) (lf 1044949476048404616) (lf 9445746397716005191888)) (node (node (lf 101715094446217) (lf 1835104) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023605) (lf 15101206733) (lf 129207851638955)) (node (lf 53330676293663) (lf 106115557187741) (lf 66526426882133) (lf 9445818464107210014928)) (node (lf 1400875) (lf 106115288670369) (lf 68725718556701) (lf 3227907))) (node (node (node (lf 99516071190675) (lf 128655075131446) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 129207314768067) (lf 15772442819)) (node (node (lf 102814874558611) (lf 136355146301546) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280857) (lf 14698586323) (lf 132507057873101)) (node (lf 1008911880453079192) (lf 9298023808194401697948) (lf 16711885015) (lf 8121024568)) (node (lf 1053944579064430763) (lf 13356277955) (lf 139103053717709) (lf 3195163))) (node (node (node (lf 47832447000599) (lf 117660629778496) (lf 47832447000599) (lf 47832447000599)) (lf 846776247694688404) (lf 14027432133) (lf 127008828350631)) (node (lf 4093878293) (lf 103916399648939) (lf 121510330785989) (lf 7449960551)) (node (lf 15235113123) (lf 106115691405487) (lf 423388948615282714) (lf 8389492828)) (node (lf 15906349229) (lf 116561924366530) (lf 6376054863) (lf 3227975))))) (node (node (node (node (node (lf 141841429446674) (lf 3318163) (lf 141841429446674) (lf 141841429446674)) (lf 4228243495) (lf 1468220762757849154) (lf 123710025162911)) (node (node (lf 87421443301523) (lf 128655746220096) (lf 87421443301523) (lf 87421443301523)) (lf 252231819058266134) (lf 15906611405) (lf 1071984270166769830)) (node (lf 12684861595) (lf 105015911211163) (lf 119311307415701) (lf 132507192090799)) (node (lf 11544076450) (lf 105015911309471) (lf 122610379350171) (lf 141304224653501))) (node (node (node (lf 1695919) (lf 1245208) (lf 1695919) (lf 1695919)) (lf 7583703085) (lf 13356277897) (lf 436900847076114464)) (node (node (lf 18143619768341) (lf 126458199326806) (lf 18143619768341) (lf 18143619768341)) (lf 3825655861) (lf 16040845519) (lf 58830516477995)) (node (lf 12819112095) (lf 35738221977645) (lf 122610110881991) (lf 141303419363565)) (node (lf 126456052375714) (lf 106115691389105) (lf 51133398294605) (lf 141303956119745))) (node (node (node (lf 12013756563) (lf 131953475846196) (lf 12013756563) (lf 12013756563)) (lf 3691405347) (lf 58829979623499) (lf 9445746396616225063072)) (node (node (lf 7969822186296669536392) (lf 138553498501216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8120705081) (lf 1728595) (lf 1071985919098699946)) (node (lf 123705863954589) (lf 139100906021037) (lf 66526963769429) (lf 9445818463007429755056)) (node (lf 102816082665643) (lf 9445602264933595545760) (lf 123709890977949) (lf 3260685))) (node (node (node (lf 99516339658901) (lf 116560715481146) (lf 99516339658901) (lf 99516339658901)) (lf 270246767524986900) (lf 5436448843) (lf 495453140528414790)) (node (lf 120409073868947) (lf 1116998273120764056) (lf 14430134419) (lf 139104396091565)) (node (lf 3422871587) (lf 35738356244535) (lf 123709622493337) (lf 141303956185273)) (node (lf 7315267629) (lf 14161600707) (lf 9298167940976408625308) (lf 3277089)))) (node (node (node (node (lf 13020446866) (lf 3285391) (lf 13020446866) (lf 13020446866)) (lf 16040468655) (lf 14430036163) (lf 1008928926708973726)) (node (node (lf 118208171548823) (lf 117661971955796) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091751) (lf 5436465223) (lf 7584161895)) (node (lf 14832378013) (lf 855787295844155546) (lf 972894631594852500) (lf 131407411994799)) (node (lf 1368103) (lf 864796144030826654) (lf 122610245066955) (lf 140754468831420))) (node (node (node (lf 1812111379) (lf 136349643374616) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 15637995657) (lf 141302345490653)) (node (node (lf 101715094462613) (lf 138552827412566) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558553) (lf 62128917192781) (lf 131407546245323)) (node (lf 14966579355) (lf 68723839311901) (lf 999917878962176198) (lf 132507192074417)) (node (lf 2617548809) (lf 141300197744817) (lf 68725718605853) (lf 1157563659344150720))) (node (node (node (lf 29138736029715) (lf 105565330604086) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 120410416455883) (lf 6913024035)) (node (node (lf 50031738724379) (lf 2031736) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974297) (lf 5704933395) (lf 68726792478797)) (node (lf 106113677893785) (lf 139101174472885) (lf 123709622509781) (lf 6577340466)) (node (lf 129205167038635) (lf 4765294659) (lf 139103053766861) (lf 3211535))) (node (node (node (lf 810733705035423890) (lf 1523770) (lf 810733705035423890) (lf 810733705035423890)) (lf 103915996995733) (lf 7315529805) (lf 495453140528185382)) (node (lf 981886983818403986) (lf 279256166205636634) (lf 1744981) (lf 1135037413930401964)) (node (lf 11208532131) (lf 4362592303) (lf 16711950553) (lf 140754200363192)) (node (lf 12684992683) (lf 8338874188302428700867) (lf 6510338139) (lf 3309867)))) (node (node (node (node (lf 1679517) (lf 98966247473176) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 15503909063) (lf 1843297)) (node (node (lf 118209782145171) (lf 126458065109076) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 14027448519) (lf 16175145191)) (node (lf 8117414157133615939732) (lf 35738222026805) (lf 423386749323591750) (lf 1080995317645164718)) (node (lf 56628540137507) (lf 292768064666533936) (lf 999920078253867162) (lf 141304224751857))) (node (node (node (lf 3422773267) (lf 105565196386356) (lf 3422773267) (lf 3422773267)) (lf 131954281685166) (lf 15638143185) (lf 141302345490641)) (node (node (lf 119309428007063) (lf 131956025983066) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136281) (lf 15101206735) (lf 131407411962059)) (node (lf 8191210140627843104918) (lf 95509714816837451367415836) (lf 999917328870719638) (lf 132507057856689)) (node (lf 7046832165) (lf 141300197728441) (lf 68725987057741) (lf 3187075))) (node (node (node (lf 46732801187861) (lf 123157516910646) (lf 46732801187861) (lf 46732801187861)) (lf 12282388643) (lf 120410416439491) (lf 15772475619)) (node (node (lf 10404368998033204142098) (lf 136354877866086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297241) (lf 6107586627) (lf 13429734148749316948012)) (node (lf 864779649745649816) (lf 139100905971869) (lf 15101272279) (lf 15168323762)) (node (lf 129205167022243) (lf 5570617411) (lf 123709890928797) (lf 3211543))) (node (node (node (lf 954862087519273109) (lf 136351925076026) (lf 954862087519273109) (lf 954862087519273109)) (lf 846777897163571364) (lf 13758980293) (lf 131407277777063)) (node (lf 6241361947) (lf 105016045559987) (lf 396363501956268052) (lf 7584211051)) (node (lf 12013854883) (lf 4228309039) (lf 9150593986187843240088) (lf 1153058409375531192)) (node (lf 15906250925) (lf 14295802051) (lf 6510338127) (lf 3342661)))) (node (node (node (node (lf 647199) (lf 116558433779736) (lf 647199) (lf 647199)) (lf 1450033) (lf 127008023109831) (lf 53332555800657)) (node (node (lf 963870386017198226) (lf 138552693194836) (lf 963870386017198226) (lf 963870386017198226)) (lf 855785096552431766) (lf 14966972619) (lf 1925227)) (node (lf 4228128799) (lf 33539064504349) (lf 423386749323493398) (lf 508967238281003056)) (node (lf 127005875298467) (lf 106115691421881) (lf 1810525) (lf 141304224686273))) (node (node (node (lf 14161191059) (lf 123157382692916) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 1044953874094915720) (lf 8302034753247350751392)) (node (node (lf 119309428007061) (lf 126458870415456) (lf 119309428007061) (lf 119309428007061)) (lf 3825639449) (lf 16174948557) (lf 1071986469458690250)) (node (lf 53330676293661) (lf 139101174472891) (lf 48934106603545) (lf 9445818464107210014896)) (node (lf 58827831877675) (lf 141300197695665) (lf 105180088500219139439820828) (lf 3326211))) (node (node (node (lf 117108257235091) (lf 131953610063926) (lf 117108257235091) (lf 117108257235091)) (lf 6863008549520194945170) (lf 981897982156300482) (lf 15772442787)) (node (node (lf 120409073885339) (lf 138554169589866) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184537) (lf 14295916739) (lf 132507057873069)) (node (lf 1008911880453062808) (lf 9298023808194401632412) (lf 14564384921) (lf 8120893496)) (node (lf 1417261) (lf 13624713411) (lf 139103053717661) (lf 3244315))) (node (node (node (lf 47832446984211) (lf 119859653066816) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163456660) (lf 14832771277) (lf 131407143297191)) (node (lf 6241361941) (lf 103916399648923) (lf 121510330785941) (lf 7449960527)) (node (lf 8338730055520019054755) (lf 106115691405471) (lf 423388948615217178) (lf 8389492796)) (node (lf 8707709976289488486564) (lf 1630279) (lf 123710025195735) (lf 3260747))))) (node (node (node (node (node (lf 1335443) (lf 3309923) (lf 1335443) (lf 1335443)) (lf 11879702699) (lf 1468229558850871362) (lf 122610245099727)) (node (node (lf 100615582834835) (lf 131954281152576) (lf 100615582834835) (lf 100615582834835)) (lf 279253966913847318) (lf 8707854109071898132676) (lf 1071983720075411622)) (node (lf 14832345243) (lf 102816351084699) (lf 121510330671253) (lf 132507192058063)) (node (lf 12080947362) (lf 864796144299327662) (lf 121510733439179) (lf 141304224522429))) (node (node (node (lf 13825851550) (lf 126454038577176) (lf 13825851550) (lf 13825851550)) (lf 7583834161) (lf 14564335815) (lf 436900846807679008)) (node (node (lf 3246879176145877778440) (lf 128657222615126) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 31339772813337) (lf 8781650092566125297862) (lf 495455339820105802)) (node (lf 14966595743) (lf 35738221977629) (lf 122610110881943) (lf 132507192107217)) (node (lf 126456052433063) (lf 106115691389089) (lf 68725718605909) (lf 141303419248833))) (node (node (node (lf 14161240211) (lf 136351522422836) (lf 14161240211) (lf 14161240211)) (lf 3691405331) (lf 58829979639883) (lf 1859683)) (node (node (lf 7969822190145161576584) (lf 1884262) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023577) (lf 5839167571) (lf 1941613)) (node (lf 106113677910169) (lf 139100906021021) (lf 53332287332377) (lf 811091)) (node (lf 129204361732267) (lf 9445602264933595480224) (lf 121510733455565) (lf 3293453))) (node (node (node (lf 117108525703317) (lf 117660227125306) (lf 117108525703317) (lf 117108525703317)) (lf 252230719546621972) (lf 5167996997) (lf 495453140528414758)) (node (lf 837756402579759250) (lf 1531963) (lf 14698569923) (lf 1135039063399416012)) (node (lf 6644097059) (lf 4362592315) (lf 16711885013) (lf 141303956054201)) (node (lf 7315365933) (lf 15235342531) (lf 1826911) (lf 3162411)))) (node (node (node (node (lf 1245321) (lf 3252619) (lf 1245321) (lf 1245321)) (lf 11745452199) (lf 15503777987) (lf 1008928926708908190)) (node (node (lf 118209782161559) (lf 119860995244116) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091735) (lf 5302214727) (lf 8121032807)) (node (lf 12684861589) (lf 846779546229620890) (lf 990909030104334484) (lf 1080995317913796814)) (node (lf 3691307043) (lf 860289795624386718) (lf 122610245066907) (lf 140754468700348))) (node (node (node (lf 3422724115) (lf 138548666662936) (lf 3422724115) (lf 3422724115)) (lf 132504104607917) (lf 15638077637) (lf 123710025179345)) (node (node (lf 119307280507029) (lf 123159932829786) (lf 119307280507029) (lf 119307280507029)) (lf 66524816023607) (lf 1513262256791076940) (lf 131407546245291)) (node (lf 12819095703) (lf 68723570810925) (lf 999917878962176150) (lf 141303419363537)) (node (lf 7046750245) (lf 141300197744801) (lf 53332555767885) (lf 1157563658807279808))) (node (node (node (lf 46732801122323) (lf 116560447045686) (lf 46732801122323) (lf 46732801122323)) (lf 12148170915) (lf 120410282221763) (lf 7181459523)) (node (node (lf 50031738740763) (lf 2064508) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297269) (lf 6107619411) (lf 68726792478765)) (node (lf 123705863938201) (lf 139101174472877) (lf 14564384981) (lf 1859795)) (node (lf 102816082649251) (lf 5033730115) (lf 139103053766813) (lf 3227925))) (node (node (node (lf 954848893111279762) (lf 126456320278586) (lf 954848893111279762) (lf 954848893111279762)) (lf 103916265447589) (lf 7315497029) (lf 495452590436827174)) (node (lf 2214830107) (lf 279256166205571098) (lf 51132995624981) (lf 1135039063399170220)) (node (lf 11476967587) (lf 4228341815) (lf 15101272217) (lf 140754200232120)) (node (lf 15906218155) (lf 1613893) (lf 53332690001999) (lf 3277117)))) (node (node (node (node (lf 1679533) (lf 100065759117336) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 118211393151171) (lf 53332690051161)) (node (node (lf 118209782210711) (lf 128657088397396) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552530086) (lf 14966989007) (lf 16712016103)) (node (lf 1302559) (lf 35738222026797) (lf 3468384250458863616022) (lf 1076488969238724782)) (node (lf 56628540203047) (lf 292768064666533920) (lf 999920078253801626) (lf 141304224751841))) (node (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (lf 131954281685164) (lf 1044953874766020804) (lf 123710025113761)) (node (node (lf 88520954912905) (lf 136354072559706) (lf 88520954912905) (lf 88520954912905)) (lf 4362543157) (lf 16174948559) (lf 131407411962027)) (node (lf 1318945) (lf 106115557187765) (lf 1777753) (lf 141303419314353)) (node (lf 7046897701) (lf 141300197728433) (lf 68725987057693) (lf 3195139))) (node (node (node (lf 10182836931263069331474) (lf 1490998) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12282388627) (lf 129206509461699) (lf 15504007363)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703129) (lf 6107586579) (lf 13429788191944845393964)) (node (lf 1008894837821505688) (lf 7084401006900703232156) (lf 136904298930391) (lf 2039929)) (node (lf 837765199746654370) (lf 6644359235) (lf 139103322218701) (lf 3277079))) (node (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (lf 846777897163571348) (lf 14832738507) (lf 128108608413863)) (node (lf 2214830101) (lf 105016045559979) (lf 414377900465750036) (lf 7584211047)) (node (lf 15235080355) (lf 4228309023) (lf 1794139) (lf 2072701)) (node (lf 12684992677) (lf 117111747289283) (lf 6510338079) (lf 3162439)))) (node (node (node (node (lf 148439304618014) (lf 117657945423896) (lf 148439304618014) (lf 148439304618014)) (lf 4362477615) (lf 1035945575865442498) (lf 53332555735073)) (node (node (lf 963870386419859607) (lf 119861129461846) (lf 963870386419859607) (lf 963870386419859607)) (lf 855784546461073558) (lf 16040714443) (lf 59930565173323)) (node (lf 2080595991) (lf 68723570860085) (lf 423386199232135190) (lf 508967238280806448)) (node (lf 127005875364007) (lf 106115691421873) (lf 53332555817045) (lf 141304224555201))) (node (node (node (lf 10403111059) (lf 1474612) (lf 10403111059) (lf 10403111059)) (lf 3557187619) (lf 1044953874766020744) (lf 9445746397716005191840)) (node (node (lf 101715631349897) (lf 128657893703776) (lf 101715631349897) (lf 101715631349897)) (lf 8120639541) (lf 132506252353741) (lf 1071986469458690218)) (node (lf 53330676293657) (lf 103916399665325) (lf 66526963769431) (lf 8892402629997261095088)) (node (lf 58827831861283) (lf 141300197695649) (lf 123709890978005) (lf 3178765))) (node (node (node (lf 99516339626131) (lf 136351656640566) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 1053955576194228418) (lf 1053968771877191842)) (node (node (lf 102815008776339) (lf 136355548954736) (lf 102815008776339) (lf 102815008776339)) (lf 864792845495992472) (lf 14295916691) (lf 139104127639757)) (node (lf 1335331) (lf 9298010295745849426076) (lf 136903762043033) (lf 66527433523256)) (node (lf 3020251173) (lf 14161584323) (lf 8265136760400524181660) (lf 3277083))) (node (node (node (lf 47832447049751) (lf 123158187999296) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 15906513101) (lf 1071984270166999238)) (node (lf 6241624093) (lf 103916399583387) (lf 117112149942421) (lf 7449927759)) (node (lf 3557072931) (lf 106115691372719) (lf 423388398255423514) (lf 8389361724)) (node (lf 1433647) (lf 47834057990211) (lf 123710025195727) (lf 3211601))))) (node (node (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 1468229559387742274) (lf 122610245099679)) (node (node (lf 118207768879251) (lf 136352327729216) (lf 118207768879251) (lf 118207768879251)) (lf 279253416822489110) (lf 1695823) (lf 1908841)) (node (lf 10805813397) (lf 855787295844221098) (lf 990910679573217476) (lf 132507192058031)) (node (lf 98967590576290) (lf 864796144299327646) (lf 121510733439131) (lf 139104127525053))) (node (node (node (lf 1204243) (lf 128653061865496) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 14027382921) (lf 436899747296051232)) (node (node (lf 88520954929301) (lf 131955757547606) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136309) (lf 1712209) (lf 495455339820105770)) (node (lf 10671579287) (lf 68723839311925) (lf 122609976631447) (lf 132507192107185)) (node (lf 3288653861) (lf 141300197744825) (lf 51133398294557) (lf 1157563659344281824))) (node (node (node (lf 7748434236364146507923) (lf 138550545711156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959840787) (lf 58829979607107) (lf 7181492323)) (node (node (lf 7969822190145161560200) (lf 1917034) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639513) (lf 6107603027) (lf 68727060930667)) (node (lf 123705863954585) (lf 106115557138605) (lf 66526426865689) (lf 811059)) (node (lf 102815948431523) (lf 9445602264933327044768) (lf 139103053766869) (lf 3326221))) (node (node (node (lf 117110136316053) (lf 119859250413626) (lf 117110136316053) (lf 117110136316053)) (lf 270245118056103956) (lf 7315497035) (lf 4058752127208773959718)) (node (lf 981871590655615122) (lf 33539064487963) (lf 14698569875) (lf 1135039063399415980)) (node (lf 3422904355) (lf 35738356211743) (lf 14564368537) (lf 136904835801273)) (node (lf 11879686315) (lf 14161633475) (lf 53332690034775) (lf 3244331)))) (node (node (node (node (lf 147339658756124) (lf 3187075) (lf 147339658756124) (lf 147339658756124)) (lf 12819226795) (lf 14430101703) (lf 1008928926440472734)) (node (node (lf 100615985488019) (lf 123159530176596) (lf 100615985488019) (lf 100615985488019)) (lf 101717107859607) (lf 4058707078566841499718) (lf 8121098345)) (node (lf 14832345237) (lf 855786745484361882) (lf 990910679573102740) (lf 1080995317913796782)) (node (lf 6912532515) (lf 1581121) (lf 122610245001371) (lf 139104060407996))) (node (node (node (lf 5570207763) (lf 100067638165556) (lf 5570207763) (lf 5570207763)) (lf 105564995961004) (lf 15638143173) (lf 141302345490649)) (node (node (lf 88520954929289) (lf 1785946) (lf 88520954929289) (lf 88520954929289)) (lf 3825655833) (lf 1513271052884099148) (lf 130307900334251)) (node (lf 14966579351) (lf 68723570810909) (lf 972895731106496662) (lf 141303419363505)) (node (lf 3288653833) (lf 106115557171377) (lf 68725987057749) (lf 1157561459784024256))) (node (node (node (lf 29139004497941) (lf 117659958689846) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 129206375243971) (lf 7181459491)) (node (node (lf 50031738707987) (lf 128658296356966) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719513) (lf 5839151171) (lf 68727060930637)) (node (lf 123708011454621) (lf 139101174472861) (lf 136903762043093) (lf 1859763)) (node (lf 129204361715875) (lf 6644342851) (lf 123709890928845) (lf 3277077))) (node (node (node (lf 954862087250813074) (lf 128655343566906) (lf 954862087250813074) (lf 954862087250813074)) (lf 103916265447573) (lf 7315628109) (lf 128108608643239)) (node (lf 1946378261) (lf 270248416591036442) (lf 414379549934633028) (lf 1957999)) (node (lf 15235063971) (lf 4228341807) (lf 136904298930329) (lf 136904768684216)) (node (lf 11879686309) (lf 178125984538690) (lf 6510338135) (lf 3350935)))) (node (node (node (node (lf 13691617436) (lf 102264782405656) (lf 13691617436) (lf 13691617436)) (lf 16040583343) (lf 127007486173379) (lf 53332690051153)) (node (node (lf 819742003801809042) (lf 131955623329876) (lf 819742003801809042) (lf 819742003801809042)) (lf 855785096552530070) (lf 16040730831) (lf 16712081641)) (node (lf 2214846491) (lf 68723839311931) (lf 423386749323591702) (lf 1974385)) (node (lf 100617059360931) (lf 292768064398032928) (lf 990912328639266970) (lf 141304224751809))) (node (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 972891882010476680) (lf 123709890961617)) (node (node (lf 101715631349909) (lf 138553095848026) (lf 101715631349909) (lf 101715631349909)) (lf 35737953542169) (lf 132506252353743) (lf 131407411765419)) (node (lf 35736342749209) (lf 106115557187757) (lf 53332287348821) (lf 132506789224625)) (node (lf 7046733833) (lf 141300197728417) (lf 68725718556749) (lf 3219847))) (node (node (node (lf 10182981046451145187346) (lf 126456051843126) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12550824099) (lf 129207314800843) (lf 15504007331)) (node (node (lf 120407194837147) (lf 131957099724906) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184565) (lf 14430150867) (lf 139104396091627)) (node (lf 1008911880453079196) (lf 9298023808194401697964) (lf 123709622509721) (lf 8121024600)) (node (lf 1053937981860438178) (lf 6644392003) (lf 139103322218653) (lf 3162395))) (node (node (node (lf 30238650343447) (lf 116561118134336) (lf 30238650343447) (lf 30238650343447)) (lf 828761849185206420) (lf 15906480331) (lf 131407143526599)) (node (lf 6241394717) (lf 105016045559963) (lf 414379549934518292) (lf 7584210991)) (node (lf 12013887651) (lf 106115691405495) (lf 423388948615282762) (lf 68726792364093)) (node (lf 15906218149) (lf 14295867589) (lf 6376087639) (lf 3211591)))) (node (node (node (node (lf 1433759) (lf 119856968712216) (lf 1433759) (lf 1433759)) (lf 7583703087) (lf 14564253893) (lf 436900847076180048)) (node (node (lf 963870386419851410) (lf 123159664394326) (lf 963870386419851410) (lf 963870386419851410)) (lf 1515577) (lf 14966972615) (lf 59930565173291)) (node (lf 10805829787) (lf 68723570860077) (lf 119311441748167) (lf 508967238012370992)) (node (lf 100067236438178) (lf 106115691421857) (lf 53332555817037) (lf 141303956250849))) (node (node (node (lf 12013723795) (lf 126455917625396) (lf 12013723795) (lf 12013723795)) (lf 3557187603) (lf 1044953874766004360) (lf 9445746397716005126304)) (node (node (lf 7969714099905612644488) (lf 131956428636256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119897) (lf 16175079633) (lf 1071986469458493610)) (node (lf 10625612834976808796184) (lf 103916399665309) (lf 53332287348761) (lf 9445818464107209818288)) (node (lf 10994736874783114616866) (lf 7121298999747529801888) (lf 123709890977997) (lf 3195149))) (node (node (node (lf 117108525670547) (lf 138550679928886) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834773) (lf 1053962173398212802) (lf 1892455)) (node (node (lf 120407194820755) (lf 138554572243056) (lf 120407194820755) (lf 120407194820755)) (lf 1116998273120780468) (lf 14698602707) (lf 139104127639725)) (node (lf 2617548835) (lf 9298023808193998979228) (lf 15101272277) (lf 66527433523256)) (node (lf 7315234859) (lf 15235326147) (lf 9298167940976811278492) (lf 3178785))) (node (node (node (lf 10256632915856673923090) (lf 1572928) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 279253966913945638) (lf 14832738501) (lf 1071984270166999206)) (node (lf 10805813403) (lf 105015911276715) (lf 121510599237829) (lf 132507192090855)) (node (lf 3557138469) (lf 106115691372703) (lf 122610379350227) (lf 68726725247036)) (node (lf 3288719403) (lf 56630687883331) (lf 123710025195679) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5a574c4110d010e1e096813112750e161c3801f0709293e32b8a4e95cf1d1c331495b844a256a530c2510ea60c1c186838314c12b962ed85d9002d2b8e2ea85d7002d17b62f686250916144a570c013002a0d5256fc13107112b7629b8a5a95b709dc139810d00d92b661bf8089052d2b5e11d823910912b5626b854f0a112b4e2c9859507ce11723e4c80f0f912b461ed845c959f04344cd4acd84760982565c24904e92b262cd8778958f1e844cf4ac58d721662561c76d0ede1a5c3d64aaf8a9a2aba560c5530c812afe32386f914ed2af60308274948b001c01e8a4495771ae41874ab98086039255bc2490ea52ad6128875295671a543b74ab18dea198a557c4d712092ab61d0827295570b0c3ac4aa989ae14aa553c3ed09dd13a6002800909d12a963a3827e92570a04495827e947b0db451e4aa3800e038c5224aa18d8e1de254fc75108b2243c1828598953b133452f4a9b8d0e1d6254cc7130d752a5e1258308952b0c743be4a938d1e1d62548c76f05a21eb2547c2d301892a3612883069517018413c42df85be019c1704a8994da1d4a543c6b5061d2a162ae89c69507150c3ab4a818f2629fe34b896a94fb104c34a8559087929ee2a28a79827a188253bc1910cc929d611c874a94e71a543b44a718a8e1d72523c547148d29be05d80b3008d29b600280070cb929ae1f283df087129a60248a5294cf0c443be4a118a762842532c0790a76145a531c4c50a2d298602280e694bf01e428b4a5d844a1c6a52dc4c509dd29660b7875294af139c0724a558bde187a529c4c509e129460cd8684949f066c3404a4d8b821e32525c4c709e12926374878e948f0b143ad4a4588ba1662521c45d0b2d290626285af09e128fe11c8a26947b09041404a3b859a09241394a39899e1ec251bc07906c60a0251ac7990f2128ce14f875c94631a443c9876a945f09043a54a2d846e1d2a515c31104e528a61fd8438944f0da413f491392260072512c3fb0a31288e03c8282944308e41404a1f809e098a4c2c0511309287637c86649437062c3324a198572285e11d831304c128562628a138bde144a3dec7bd001d284626287b380a213c23d8c7b30f61283e193877c92ff014413141bd89be25fa0ddc1bb037a15e42bb80cb019e2836223844312190d661ed847307f10d5e1ac801106ad282e0b5828f04ed282626c859292f31e6c50389630dc225e2503c78d0f16176c4cd4a05807e025a4b1c34f12c5280e0cc86809403137c26b85e093ff1c1c0cc867e93b3106c4ec49fd8906005c2eb86ea93f7002420c89f98cfa1a04383819e93ef11fc1fc49f58e0e1d024f9c9ef0dc61b8448c801713e30d3c3c649ef8f121e2c1a6891893db048409683c49233173448c49eb8ada19024f4c34b04e9279e208867c92db15444b649e58c0218e24f1c2b90eb527863a1820b0e71277e0b5827293bb1804207853093b710444ecc7050cf9275e210850a93ab062c13f49d38c8a062c33f49d185b21daa4e7c5af0ef127362b8876e939715c43b649c98ae21dca4e3c2d90ed927061a98351138127162af850893870afc3ad49c18dc2005a4dfc24b066a09ca4dec31d05d526ee3a786bc9373038c2cc499d89be26724dbc2cd0edd26d6071830e93671a343ac49b186961e324d7c2d10ed926b609889ab84260e224d4c6c50ef5266e370899a93170ddc4c549a7882619f24d2c2130049268e348876893430b343b6499f85ae1db24cec5fb0a59266e371801693331a5c3b449978df219b24cac3f70a0d264e120827e8faf203c3eb47d990221f624c8c25106760c224c7c4590b2d26361a083089317094414b49898f2a261e166856b0ed9261626284f293070924166829693030c5c3be497f8c0a115c2cc497d87ea141a4bdc40b0a5d25e62ec878892ef1e8c3b449758a9e1dba4b9c54f0ed925c649d854f093e14ba4b7c2d70ed525b626b852e92d715643b4496984920b2414b49678c0e14ca4b2c4590b31251e2aa894692c70d3400b49618f2e1db24afc5590edd25762d0877c92b70d941c9495985a21daa4abc413129525561fd894a92a70fec289495185ae253e3d0876a8ff320343fc494d8c8e1d2a4a5c4d70a9a14ba4a4c249059a0a624a3c79f0ed1251620986950ab21a043a6852e8fd3202c3f4494384760c7413049418222177c23a84830d8124fe1a38016927b131c3a5493188ea24c249dc4d70a9e14b249cc4a1126924de0e986c2926b085c012493388ee165a498c4770f1124be3a882fb0b2524b60e1830a925701f403d8929832606543dac7b50005249e02484f0924b04441844923861204c42c9492181c6164a48fc079050124760c8827e9237194c3a949198b96005a48bc3451215245635e86c303f211dc00b49138f961ede00787b70f7d244637886648f631ec4001490f8cb21164360490d8006003c3d8880f0f79242e36f86dd002d242612583350611241e193877a920b104c29549038812240622983ea8f6b00743da88110f9523fe3e5801c91fb0f7c1ed86ba91f7023429748f991c61d6a47bc0670a1523d6156875a91e70ae442548f185620b0c42548ef91261a2444b48ed91d6212c15c882e91d70a9c156883291d3232c473c8c50d122322472c8a10a7a22e2471c8e311ca222c29e888e91cb150c29c889e91c7226445485371181) (ReplayFast.packedGroup 6 0x308a3e8cbfd0ed9167e11d836506260ad45a682eb159a098c17483930196033c0be817f043a06fc3f587e70fa21f1402b859f098e15dc3a583d70f7106ee0dd8c238ab21db444884c70b3a1ecc5fec87f05b6208a0ddc23b06ca0c4c15a8b4d05d20e4c56681a704fe2ff42ae881b098e16740dd4c218d0e25aa3d9c5450f65303645c8c0d1079135626a87b8983f2f1c3ac4c0d88ca307c465854f0ed21db434b869511922314604885513f60b44606887e983f153460b86870d1a23145578957183a04bc32a86570c1a002c5e080870019306626b85511433023429648d389a61d2a15cc31311a6306415c81b3943206cc1c94c1d955e255c4d384a3025e183260dc225072530664698c17857a1d6260ac2cf1827023414b4c118632303e0bf8260981b0c4c11288048fe314dc26287f10e95302e08885dc98130db41518c078322264a602cb971325300e11282b50725300616d877297ff0c4c13182eb169a0e54076802b022e034c02b87c70fb52fd63e187b10c9a06fa5f1c2bd0eb511965e282e508ca233445c883d114222bc11d84cd17ea232c3a58be310fe0d9415a8313169a2b341c98823034e15a413f8bfd93f61db25f1cbdd118e191c4628be5104614fc52f8be310a92fee1b8836f12252fe6266874a97ef2f245dc4bf5857a2ee25f9c8a705a2228c5f8c6910ed52fbe3b682d105a620625f6c56917d70b4c3b64be9819e24325f3c29f04c52f962b48bd097c70b444074be18aca29ca5efc2d10aca1db25eec7f50bb617645edc90b12c61e2a3f8c51308d2187a001c3ef00061fca234c3d5091613c4277804d08d21fc25ecc23b0e951196232886a97af046401880ed01a12f56169876a88cb20f423288908feb1e243c6834f1215119611d8bc511722284457859d099a14dc3a584ef14a615dc1e7804d08ca144c24687f187de1fc43fa87b10c9610125e9c25303412f4616d876c979f04fc3f1c7bb0fc51f663ec88fe979b1d6c5e5c2bd10792f2616182bd10652f1e15882bd105d2f165e288ad0bee227a5e2c5eb0bde22725e1c1c50d7d2f0624a849f08792efe00583e50a5d2ef61b1831707252eee0e986e6977323943ad4bb7895612a44894bb580d20d2413a4bb380f2146a5d8c2b1058e20525d7c3db0b2d2eb6108821502f52eae0cc86849753074c59886bc974f2cc435d4ba58046126c5d1c6c3101607525d0c6930cf92e7e24f849b07d52e7632b800a973704bc04e4b99893e107250ec64714392e5e1b2836d10952e5609580e49727195c32a800a96eb2dd44644b9189461c4c5c7c01f0c1d182e32d824d0ea5182630580210c112e3639487310d752e2e26d8b898cb21d4a5c3c12f01312e161fb843696b70fcc21b4b5396b62d4a5c1c6550cf92e0634788ca96ff09343a9816f04e52df613a827b049a060a5bdc50b0a1211fc2ef810b16f310c40634b7785820aa440a4b758d8e231a5b9c0e50b2d2dc629f862096df22e42a4882296ab2d545b6c8b916d716844574b5b96b6227c2a0882096d319645afc65b00151fee5af87fa96cf2d942ef850696cb142c087850696c7093c26e875296c3024c14b4b5f96aa1dec18e883b0b4220e25aec1e70d792d6e29e854910392d6603380c096af0f6c1fa8b5093230014127899096ab2a5441e4b53918222a429f882a96a31aec40586ec93f72154169882293230184433c27704ea07d40c147fb8ff61de2407c565156520361b182a90725202e35d81ed0d85201609e82c10731200e1208363055224723fdc8690b42219a3f7c65513f51f961bb8990801f1fbc00740038fde000a3e8c8030fa11eee40587ba8f9b202c3fd47b9901a1ee23e3c80d0f991f0e40787e48ca32014328400f8f8e003a3e0c7c1001d1eee3e1800e80071eec00147b98f72000a49bc65b126d01160218044948b139c5224a71857e29c2551c4e7154527ce3cd89f29417094c50549978c8e265a579c25315e52b661678ad8931b092c4c649ff8cae27fa501c6571405278e29e89e2830f07a40c34b178f2e2c5a5a7c2d7137d2b462398ad0969b04f415b8394969704442f18b49802a0d7a5a3c53d0eb52d1622b86c096871b5c3c54b418e76125c3a149d593aa1a0259fc4570ca61c2435d4b3d94be206a59dc45709492ce6152891e964b104c2a9843490231ac42cb47cb8a92270a3dfc0ff07851bee2a0875a803b2ca437d801d0f9620443df8b250d9a1b2c0074b378386086259ac10506112cce095830896631b6436d8016965f242c3c54b2d83960c1a3e4c7c900392cae0f681d6965316d4593c32f0ef92c963bd8779065e0cb42d9800e809f013c19782628f8b003c40187c4964717dc590c4cd0a252c7e2d0888c962708e403c8b12954316845504b1d853e1d624ddc9bb060d2c6e3a48a5e96331bd438d4b1786761e2a0c3c16d030d2c560b98171060d2c4e1528282962316843bc4b0f80f2206a586c6c70ef52c2e188877a961307a41834b078326192c3324b05897218ea581c1d3060d2c06205852a95ff137c3a94af987f62be257ec11f01fe055257dc14901c204ca57cc4a7086d2bde266888c95131e9425f87408dcf0c3c183810312291b9637280150dcd01160228a888feb203c3fa4af584820db41754af383360a72578c01300221ba2577c4d90b8e1e345048aed8b2207e4575c1031262)) (q (ReplayFast.packedGroup 6 0x287a566c4df1431200641688190f3620a23fec08d12960df41bf849f00491f5618f877b03be0ba23e9c37106de23fa350c3650d3d007600e883c8d3f0c5c63146678146188230ec5af163d007600e88b8835b169454a401d803a06b406988ae8c2b135c28545ed9046215445089c91189034e2d08a94805f047401880d2803b31b42ba81ad003a223c26c802f0c2a0af415a82bb118217b443e461584760c7454a877b08de30442ddc5bb01e60baa017c88f06ca21f401782bd057623042f6cbe5104100be1b2887d06da214c447802f17be23022ddc5bb0f762002017c88f063a08ec54a859b187d007663681ad003a00ba08bc5690ed900be11d831d1122045c14f82a3057a0aec01782eb05d215d411d831d152a2ca43bd85b303be232c3b6851b8a6a1a743e087bb0f8e1f741e9448f86fa0092017c5ef005e1a743b6402f90ba00bc4154117912213642ba801b965208ec18e8a950ef6166c2d98c11095e2b3413182eb05d205f402485090a6a1edc3e28c750ffa1fac00c801b022e06fc363848e895f2ca40db40578aea08ec18e8a950ef616cc60881b7159a098c17582e90f6e1ef43dd817d005631d43fe87c30f9e006400d811700ae06fc363848f0a92232a247c4af0c490f4e63b805701a6099c08e817d0a36145c1e987b8836f17d411d831d152a16cc63a82ea809f1544027401d98da06b400e81b711220db415d848f172e2f9440a448f86ca15945f7407f8f6e1f4c3f088ff027e18942f6848b09a201fc28d41b7835a31b4621801c835708b43a1408182fe099a027c08d052e25b412982550a0e0f64005402f8bca17bc60c88a8803b101c00e853504760c74131804911221364284859b152900762ba802f063a08ec131804b009e01246088acd06ca0dbc1b68371152a1dec2d98c7518f60bbc02785b30f7a1f242f987c30f761f542cd817d0ca206fc3a5801d0d8e1a8426783d30102123c30e80a5035606dc333889115aa1854427402f8aea00ba34ec54f0ad22072017c31d159a05f411d826318220dbc1b88a9516521dec2d98c750f7a1eec3e187cf00ae00bc3a582ef0ca31a7c0df461597e621e2203c36f06e208ec18e8a9516521dec2cd85b3159a3044131817d0f6e1f143dd80490fee1f3c63e85350c2a186c328854900ae0004017874b080e23fa328c89909b21422203c7590a7a1a342038651003a1a742474c7d8eb6232a63dcacd182231e60be890c98ef1344018851698eb08ec60882630f7600ac3ee80d298e71f143f581be98e31f5c3de4c6f89be157450c4c6d835a31ae63388b898d317e428b47718d2e1dc2633c5af152906b60d6883c9873171c3c4878d09b230e45764c6590861bd441f4c63827a0e52630c693134d317e2f78a62835b22e40d688cc98b70d9462d4c5d8ab214b261ec4c514bd06ee0b881d4835b30f40d681ba98b70c4c5a64c598aba2faa4e4c08d189106b64e481ad1885315e26f8bf50a66314e30280249893156c610c4130a5d2fd620d8024939306b43ef47e98816002a3efcc2711950136265804d09e1087e046855b0a5906b60d682a3056a0aec42a8bef0ae2208a0d6c21f03591f462ac8a72843f087c3ef83710fa1087e4f7834f13e6242c0ffc8c90de6231a0d6c1ad0bea17bc0ff821e8fb30b6c1688814843f1f646088acd06221e343c585cd043d07fe0bf81ad0bde17cc2fa87d903fe27bc10f834f8b9a27c210fc21f18422282132c36510fd07fe3ec857503fe21fa0d6c23b18220d3c1b88c49035a2b34132831100a21e342cd887f0fe2208c2cf88a0835b0dc4624801918221f6411d817d0fa227bc0d6878d0622098c17582e9009a014408b811d05021fa4310853517de21523f4c5ad09da1ef45fa874a835b08ec2cd85cd0fe206b436288a113e6242c46488c70e36069c2ac8a1d14e623123e8cc4910fd0d3e3ec87d106da1f7c4f7885512b21a1c3f4878d069e087a3f4c5cd043d1f7e2ba87e910fd1f462ba87e90fb208ec4e4831104c60bac026805101a61f743eb87df027e1eec2d686210a6a1f424e4c5750fd21f6411d878d0f16173443f8c5304ca014410f868710460b6c4e44c558ae229ca629c7d9043e06b634381ad12b2264c42a4c518ab210fa10fc6c51336232438d8719043e2eda3f4c7d904760d941898393159a098c17582e9043a08840be804d01a61f6c3ee87e9037e1ee4627c4c9189b19343a54c4b8cb6072435e4c498626311e09c8394988313143a547d984760c6c029826283ff08ec1b2831305d60ba413183930056034c0ff87d8987b06ec61e8c411199311609283c4988322446208c43857a232a620c5c70f1a0c4426c823b187e232a61cc34f12c624c424085971872143261fc2630eb6012429a8508987b06ec61e88cc97ff08ec1b28bfe987b30f44484aed8f1a1e24576859297b71fd42e585cd17b530f61728aee9877126c5684aef8b8e1e343c481f909b22bbc61b810d002e24c42cb8c39806e2e5261bc4d90b8e30d62b2850897cf01245f341bb837620f2619c191144d30c637f867c837706ec45c4c2f90fa30b64018852981b14d453944658b3a131c3d941bb981a119461481ba98570af4608c23b182130a615e8891184f150c3ad4c2584aa1d4a0ddc8cb0376308e2f588ae837706ec4574bfd8992132c3d8459f8aba2f420ddc1bb0b3e) (ReplayFast.packedGroup 6 0x1fb267dc5390eb533e61b68241123d33de2db877899eb097428d4cf3873609e2198c7bb0fda0cc2678c20b046103d6678839501ee03d45294cf181fa03e45294cef8f3a1e32676c1d10d7933ae37f8c6099d304c4673c12b061533962aa8ce38f46267a670c2a9183525160c580751289337e1128b1899bb0c9c1314cdb8d2e335266cc63f0ec218ea66bc7a319ab15ac3b4480d844a2032669c7a30ad6267a668c4c514c9333e5cc8436999b031c061812102ad310e21d8c43087d332e3a782890ece1a02664c6950cfd331e2d78980998b14dc61e4cc38936165a4e5c2d91395186e2a5861a99830b6465fc06704e932f600980110dd532ee34b843e87c70f8c249841c88030ffc20087b499730d441a98016996f0d0c1a28ae5002e12043c44cb595de171c3c6878906860d1424080169967036c2cb4051898a14ec0284cb1897e10f2657c3d9083932b618481eb061d32ae08f863a99532a5c186820f16551fee2e887890f1a07e43fd801708fa18e432183b1194f04940a947fb821204343fd4ca5859a252414a803507060262618c6531861328e166829499430b544df4c9f824e025a101c28104060a0a64ecbb5127d2446323891097471d3c5d14c9b87ee05a21aec11106b9324e37f867e93cb12dc4f24c7b8ac226ba63bc56b18eb1e7c4cc4c73929a224a636c5f71141319e25f8642982312f43214c098f321e225ffc4c70af12fee116873e96f71e643c641dd82c207740df4b558ad62a52594c7a317c92a563d189ae943f0f0c103890583e208c23ffc1510c791fee3ca85d10a1e190c21687688f8f200c42d46f783f20d52350c4d90b7a142228dcc670a3606c43d1856b14e626bc4628c0910a91a7629c87568c2f1fd42eb86168ccf180c30080248ca3174430dc4d70a11185e3fa8b2f0bdb0d3457145b58ba21e3228dc8c90a36232a256c4ad001e1ffa067c57d0aee033c06585a3121913ce4408aaf10f1014602884f28b67154c482451b857a2a4a257c6910edd0f4e16086a086e316d4190877c86df094c63642ef863e1b443bd41b794a6199c53141b5858204f41cb418f8c96063c33241b1803620f20d4c4c709dd05a626b854d0a0d034e26c85c70a1102060b4865080af1b3c38c401b9172324c00d8a950b5e224200dcc930036015a03fc4d709b22f1202bc4eb01a62ffa025c6970edd007626785128037015c649831d0eea08ec00e87a1003617942f58081178a22cc26b854f00fe012c40f876f18322dec42880490546098a03fc5eb0be60aec594807f036d02062f587a109b206a404081b506de1f6454a85ef0d3a0bbc2f985f5063a08ec2cd85b30b6a185c284804906e2098c13381b10e3d0dc618e86f711fe1dec36887b6836b17bc2f585e5036a0dbe15184ae810317bc34e84d901022a5218dc2230da21c6a177c6870edd02062da85f301021f4a0daca1f105106a62f582bb095e2a542f985b306361f4a00dcc9300362d5203fc2e5152a2ca43fd85b30da22fea025c2db01a6207a00dc057003a1e841c78c930aea136402588c918ea0c743bd86d10d8e2a542d9859b165213642ba84eb047601fc00d82eb05d20a8c28d85090092099c0da81a9036205f417786f50cd6199438f86490952186c3e087f90f7231dc20142ef89b2166c284804904ce05f42ba84eb05de1c7c30d87c10f761f1c3ee83d30bd90bbe37b8c7280ff0c743bd86d109b22a542cd85b316520d841b68c1106de0db41b884d9063a08ec03f85090092098c13381b1176e06d438f86f505dd01fe29a807e98eb0a7c3ec836d003502062cd85b30a12012404087b698232a542cd882310aa013c45042ef901e2312025c4d90aea015c00e87a119260c7411d82bb1652250c1318c11152a006c3bd817d0092012c2cd85b306e20dbc56a8c750f7a0bbc3e18651037e1d2c36388a7099e31ea649c057003a324c4664c998aba1dba64bc2db15653256262851299271e5c3c98c6798ce2322648c2d31565319e633887e956715c45594a8f811a15745474c8f84aa094c0054c7f8ab2241218dc2bb063630443db4c6786ca300e1898c029887124c2604c3f8ea62e2c614c4dd00152ffe5ff887e984b2e542cb431998c62b52040c23b063202025f9c79710fd22d656a8c631411101e24c845c836731fc2c84057880e06cc62188c100ae319c44c40579182015c06988b4880f22e415e8c27112206cc54a85a1115e015e59484eb080e015a0d9c8b9036630a44654be38832002a58fc6450cc920062738c248fc7150c44841b38366232a09fc6210c3e046409f84ab0fc506ce466880103650ae624f860c83671f2c00e82bd17c61d6429e868d0d1e06cc58f8bf310ae23441b6879b057222025f9c4d70d1e1a3415e823b11921e6c2f68b97187e0a0258fc4d704fa17b20d9c68f057a18245f98b1f062606ca400c80111992ffe15a8bfe987f01d44ab4801803a232c3e584d90b8e15d4275823b057a2f8c5ff8c3f0eb214d4188868f0a121e3c400806513362322646c2531917196c3a94c898336002a643c3f30015321622c800a990704ac0234c8198c6165a63fc12b0b2d31f60ce868498db065c14a4c63820200dc0354bf390f21e6c4534bef8202143258fc365163d2f7e485878e963f0db44008b1f0f3621e460c8b96963f200450fc85b1832229a18dc23b0636))) (q (q (ReplayFast.packedGroup 6 0x242c35e4e7b868a0d0c17b8017123211442ca4d3d8e4634f2715c2990d0238ac33f4e79820a38ea73bce750a5a135c271806c9ceb00d404b4b3382622cca739c74f0d022e0c738c215033d39be2e785d3002d39b612a800512920b3401a88669cd717142cb4e698d821aec10881d49ccf026c0994e658d761afc32d820f03a9398e2e585cd19722cba6bfcd7f0f112f6e3cb8bda99071d3c3a6812f1905398624c83e108b5397e22880170b86035c2c94e5d81260a7272dc2570015396600380989c77049c71d4e5781b60c3272ac2090e79394e207852a9ca305443204e4f845a0f22726c12d008d37f60068dfc850f0db412082869c9706c44184e4983ce08ba723c5550a5506fe29b8a1482cf059c0df4e458d2e12fc2b587710c720b6c0068cbb087a0f644fb4e43906209044174e4188ea117271fc5370bce187a71ec0110bc538ee01e80e49c730aac1b1869e8c3b187444785a5115938de0e683069c6b124423884c09c670d642cc8591020a11fc2f14e31821a0d7a717c30f02e20682716c43b087a11e41fc4e2b825a24e2714c2150049389e04a852c88d31d14234401b84ba006a6ebc2ab1bad2d8612a8b608e1f040400b470d8e1a008c38740cf898e033a6d3c53f14bd32961288ca496af0f7c5ab497f856e25fa191c2b50645013e26b804e974b128c5d24bbf8e9a2efa5d5c6571755194632d8da683bf152c328408183be02020ddc20d0375357e0b68d5e993f00f464f44938876124c21f49e793ce00926a1c03d1a85389644d8c5f1155388e19d878c94ab0da40c88a549c43095c3a94e1f8bd6168430f4e1d8492023416582989c3700140354e1984922b6c6e880051b55385e03a8c5e9c2b13a43a94e13863a1dea708c173033d383e0b681828fdb0d043c743338fda0cca706c5670a11382e0e986bc9c13019c13c4e07800a05ac56d4e0580120fe2141c23905052ce611c8b389c072f944cf806a9c03001c0354dff8d2a19f26feccbb195e10f20f1c1e303ca0e626fdc2cd12bd37e60c4817a9bef0b4c04c4df58492328a6f9c59d0c4137c626f8ab498bf14dc62f4def82d6060a6f6c21d0f9137ae36b87889bd308e41314de7865616e43be4de585a61dba559c2d91565378e156828497a70a5c5e9829a9bc313943a94ddf855608e46eb4ddd8ad61dba490c4e71241376e18b877a9bb301b413c4dd786d2247a6eac4590b21374e1ee87529ba309dc01a8ada9b9f1e6c4d84dcd87ca10726e5c1e307253726071830c9b8f02ec0394dc58b4a1de26e1c5710aca01ca6e0c60d0a5936fe1ef83f89b7b038c2cb4dbb962a067a01fc041007e1d4a66ec23919b936e606380c5006a027a6dbc0670a1136d621e8caf087d36ce16482749b63092c124884b062e21226d7c3411b5b092c1834dab8532058c14b4da9800e01b26d3c1d30d81368613b8273021a36826d2c24b04e6368e19e833f002d36860fc80169b3f095c6cec2590015366e16c800c9b330ce406d81129b2f003421c4d9585ae1f64508882e9b27135c2a785069b23139c6c7c4e5001513562418111002d134e26984d49b1b092c65f4d898826255c6308b831b0f021c5ce4d85897e1a4c2098553164a361c6c28d8907f20d642408d8d1b1e0094301863b024214c26c7c7050c0212926c6c7071b171a0c103873c9b131a4c20985531b0a361c26b8957155e04bc300802513fe002c01a85089b0f1a4c2098553097e2c946c2847f13ee174c4ab8aaf002e04bc3158601004a08a44fa4d8589c22e0c29587070ccd360e6c085d715c6266c1a1878a9b031e343c48345133535fe48583530f1935f625f855f0c7135ee5578957025e025a6bcc24d1aef093c0054d75897e1e943214c898cfe19f42068c889ae7003c40486d29ae3018403480e6998713646618a088f9b14dc2d8444988921f343ee4d6f80822e1a52ac239054209fa2d6c4ab0b5a29522d8c13b0b6218826b6c751052a0a64096809887c710fc1f1843a9ad704340354d699ad209fc140819100f220926b4c8a3180e21926b3c27700762b6a00ec3cb0039359608881050615358e239845a9ac3040c0724d5f83d207526aec1ef0461356e158875a9ab31b8c3c54d57820e0f126aac10b02a9354e08280e69aa3060c13c4d4f830609ca6a6c4c1086d352e11281b49a9312fc34984388c2f1e7430b4d478ad629ca6a2c095052d31ee3d18c7a99db194c3858cec9a87049c04c4d418f5e1e2a69fc5651a3d34f6392863e9a771e5466a4d179a2e068269cc5af142134de10383c69a2f085468b4d3587860efc39a87a69a6313346984d33896e1ce2698c5f70a2d34be2f586209a5b13342f385169a5716bc52d4d298f2e1daa693c59109461aea692c2cf011a262a4cec08d0aae2672130c68b14b9058e10981a082bf058c0af82609a470914265874a921b00a44864d218b4a1df268fc7931345347626385a509e1303e3cf89a286470c8c60741e1864609840f083928c2b154430a4d1b8b5e283a68cc1d1061d345e10686bc9a2b085c1c541a7864e0da411c82a104c209fc0d38d13864e0e4a688c1d7061931e60bf8c789a1f048404f497f864e25fa686c211061d342e2cd8a0e9a130b743b64d078bde33123b8c7a10ee134162b587729a07067c33f4d01833e1a1203bc37500ee0a0267fc5c719fb136428647ed8f76) (ReplayFast.packedGroup 6 0x41c03846478c8e19927bcc897098a229a7bbc8950c8e224a7bac895143a224a7b9c93f1ee30b241394f6f90ca13144314f6d885e10842954a338752008c0108009000a0fe41ac8013002a10bc072838d071228cc34b85950bfa128c73289af0f2e3d364668f3f96ea3cce3bc8a599e7e2242519c3a9004600841ac800500120fe400980e507120fb434385950b2e18142fe84c31e9a1e3c1d0878887530ea434b8f3319860bdc52c83a90c0a17f424a84a301b60c0c26c8687085e0fdc51980169ed70e9c1d1873e9db70b5465f4a5987523ccc66182f70f1e036c18184d9000a1a1c2c8844b093a124400b842f14b218e43d28edb03023da67b388ca94b3005c7298a338f1e095c2848a33045a29640fd4a338f561cfc0f788cb14663d9e5e487589ec33d844654a3380ce36945a98a329ecb231c37c88c49e670ea434b8f329ec32f243af4f338d0e0d647b284df1ec200241d483590d0e0fe423c8f6509be10bc79987290c723cd27b2c5911ec718147b0c5fd1e6b238c7a44ebb845e1eac39f43a984ae3aec79a84d919860bdc06d8303000a3d84302842f08620fdc28483a9002d3d8612b8ebb1e6a136466182f701b60c0c00285910896126400b8b2d085e10c428483a994b20ea27afc8ab0bde230a7aecf4711413d6e45385ef117d0ea6011802103f608cc1d183a906ee2d3c6dc806a9ea7352c4124f359d76095c004868707f20d6400a84790ca210bc21086951e9617f47a9874d1e6a23343f6878f03120bd40bd8f5983163d5e4638a1d11893cd63ba8f349eab231c32388c49ea717f4328859705ee1e3c4668f359e6a3d4646388c5157e215279ac3770f5a3cd44d0883c9e9f236c50e88d49e9b238c7a6875711c13d3647187571e6f226479b88c09e97194438684a49e8b06940bd4ebb9d7613647a24f498eae232a7a0c6570ea53aee1f68f450986137c75d85fd1e823d0e3c7878906761eba7a0c8cd11c63d044484ebb87da00241fc842f1e8a137c23c8ebb1e8618e431d83ad0f513d0e7a188cc9e8f17bc45c4f459e7a1a627a1c8e311223d0426288a09e8313bc79fc5af11713cf632b8e209e773cec79e881b0a7e223a79ec5370a76208279dc89f1116151440e4f39913e222c79bc5af09dd3aee79b844b1d753cde2ca82f70f1d19d633a817a9e6b2dd4483877910ee16bc43e4f338b2213641fc847908421292798c345002d3cbe1258c62974f005c2288ba69e5b092c35e86d91662395e6d18e569e5704b4093830e9e53084c1c54f27824e00f404f4f2591aa16944584e518f4a39426eac4e51ba930463d28c109e4711e423f86429e430df41e34f1f92320d342e685c10fca0ddc07083c1078a0b3c0aa4d5986a2356278ec4d919862b442cb4f1b87e210e423883ea9dbf005c49f8ede9e3311fc49f49eb897e27aa5f4c74f04ed154675985511b6d185603386148197032c5f44f178426067a78ac359087136263498d889e2704ac128830f166607ac0eb4f118d1e22fa72ec255004a067472e4f0f811a0b3c14d4e538a9a394a786c50b16ca01aa785c62f0c56141a595c17916553c2619383949e0f195c77c86849e0b02541bf829c9e070ddc1844f0192ae024c5c94eff84121cfa49ac4a3026224d277ec37f091d3bee385870900493be6382870700493bde08481529deb1b1c38d4ef3821e01b2778c00d08793bbe56d8eed80da3bae00881829dd319fc0ce89e69dcf158c73785089cbf17fc72f4ee5840e08c2771c4830f2e3b8c1e283c102160b6c00b81ed06160c1c57e811f04b217040734ee3890607cc00b81051aca0c24102825704621b5c0eb4ee18d7e1aec0bc81d49dbf018c13a43918a7a16bc3be8cfb0bde0e44310499d8ada267276ec7590eae1a74541829f0a6a228445c82b10586215443f899d849238740468c1315b227744d242bf8eb21a7454182a7057e228445c8855133a208a76dc0230042005c07384570e6a08cc37281fa8e6b1cd439881fa927f0d2449f4ed98316064470e88549dab3b542c94ed789b2282476ac59101b6114400b40fb86d2192407d492b8e9619244954ed38e9a1b0c40581ba9da3139c0054ecf8f4229fa653c2d300192cb62a78aa8921b0d0c59642c5858a20641568814858b0b14159884a83c3190c653863882bf1e2c3c485d9197103ee19382a1047209fc1408a0f120e0784131815f01f611bc4864ecd83d60762694c6951a513b2e3cb8bdc9d930b3440749c18f1a27043c44ec799ea20da762c00d086d073e0e780249d872d4c3ab4ec18ea206041a882789d7f0c3409480e69d7b1d44034827886730ce419b80169d771e3c75cc3451d6f0d0c00b4eb58886244a6c1c7991b053ace26b88a09d630ddc14a4eaf858621e26e5c1e51b9506361548243031a289a756c0e7002e04a41a18eab838e0c1a754c29f04ee2f1a753c7011d4b1c0c0124ea38e9a16ca706c05b1c193a8634688c4866307941984d53861a0c1c0948d529d3f1a4c38284110d053a7636b86be9d3717242e280169d33019c084810b197e1d442844e978596019c64e4e9599721e2c749c1f704f13a463a6848109061432747c52917353a36429819111753a2e15687589d13138c04b4e878f3e29fa64eccbf04ee3274742c1f502220d6a741c1f903ee09ea740c06305aa2df273fc695087210d42b8800c9cfb)) (q (ReplayFast.packedGroup 6 0x4044307802307120e34809c797135d40462978753052228141c287970b3d403609885c109ca40341c68ab71f093e461168f90a01b04c42e08023042e084c104860f0d0a1a647c8838515fe0a44297500b873e11fc218842f085a166c343900b02624044012900d1ec540462cd900d201f23341048217004604c42cd900f0c1e18ac39f8faea01f082410b859b0d0e17ec2f1810f02161de44658fc916ea0a7c39f80c70f560df45d8500d8d2e3f8a805c39f200b27dc2728359000e3fee47985989fc73ebc46643a58c820e943b64fd1913622ac34e88e09f5f3e943bc48f3820a04a407243a99b4609e21cfcfd11f5e0e7c80288f31fea0ea464348f39fa213641cf88f30752085c1bc820f07023e4c7f18ffb0e9e038c228830d085e368c284805f002e0d0c466900990aa21fc803c1a7107940161cf88f30752400e6ea90019242002a7e8c39f11e60ea41ac8f891b7a3f447f18ffb1fff128c0124ffd8d2e1a543894ffb8d761afc3a683030b2d3f8e10b88fd00153f462c885950e9a0c0c3604e658252002c2738592873f0e7c1d488f31cca3ebc26c80251fa2330a706c4d91fa2164a1cfc3a911e639947d784d90046085c10782091f263fe447e874f0ca61144005842f084210b470685091f02018401a805f1412252c00b860f1ff606140fd839f03c21e547f1439f8f460e7a7fdc4d90a12082410b8ffb070a3e5434c4ffb806a0184109837d05c60a62732c3591f123fe40128d910b222e942518dbf002a39927fcc217178639927fbc9211fc216427fac025093636f62738dbc9fe72b542a780350a5d3fc649f8a8b849e2a2a46dc8db10be2afc46a4b0d8efa16bc44a8b0d112d3efe7f88fbf106d3fc656b8cf510de3dbc4a6886c9f7f20c44178841106a3efc41f4fef8a6614ac2ae8c9e9fdb3f1c4714feb8bfa3cde47187571e6d3fa61d686389fcf3dcc16484731fbe3e042ca4fc1917e22ec45e8fc110a53f9649f82789fc7018402f835703f6005a763cec710c93f6605f828d018d23ce4798fd907523c740718c869fc30f6c0054fdf849209da7eec2c91f093f6e16488669fb323cc7d784d91fb23f3220ac52d15520094049841500153f667c08f1c9faf0a7c7e44fd59e3a3e043504fd390d621fc45c83d310453f467c08fcd885e14227e3c5fd00493f0e768859719e7038c00548f391e633cc1d48fcd1f861a1c7e34fc39f9a09447e884e51f853f4634a865d1b222ad27e6c3591f121a1c7e68fcf9ec600927e6c3591242363c2c84fc183222442479ccf306b20ea41c08d911f821642475c8eb10ba0a8444348eb91d623ca7e0c6871f8e22447e08f8c9f931d644654cf3875233cc7e44fcb849227a27e4c3591f121a1c1c683891f923e040128d910b2217f47b182d11f0a09244334fc986b236c66c8859699e733cc6d88fc913dd0e7e1cf86429f930e843c74f918f361cfa6d8c359075236442cb8cf3003e36c434a80451f1735843c74db1803e0d641d48d910b2e33cc2c8842f0412085c011842d08421a1c6d888911f1617ec3d7852f0f22040c71d4db18e7e1e64307852f1c76040c3c74cf386b20ea46c885970b221a1c7c88db106fa33cc7e3c6951ea133ce34c8213042e108467986849f0300dc7c04cf386fa1a1c3a786551b7e002c00a803703063f1467988669f8b307c4654fc18bf63ee676e88ca9b630d646c885970b22007c218842f0426008c21083851f8a3ee42fd827d119a3eec7da83111b620b344a48e6d04ea02640538fc09f733ee41c24fc5870a0d642cb8431085e164421687a9119a3f14307864301fe054c0728e3b006e030c1658fb49f8b10bc1ac8597084214bc01e829100163f0e1ef87529f7f0904262894c9e6f238c44c88e11152131479b4f91803e10c42178d910412085c011842d08421cfc34986971f220df47ca8f6b075a183c297803d1f7e327a7e0c03d01323efe7c080c69f7b1db41d286429f772dd43bd4fb9803e008c7d58fa78a5e183a7d1c01f00463eac292860e9dbb2a0c45c4a339dba22421adc013002a0d6a1d4c3a914663ebc0128fa31f4e0ea45198faf004a136412b83811e823ede3438f509f6b2dd47d9c77b10fe0c9c41e4fb1830207ea7d3c3a914663ebc7d380249f5f04c40948a089f4f3e8c7d34fad844a21fa7d5c37d051a1eb43b64fa9829e005a7d3c01f14661364002842f0a123e0478e4fa596ea23327d1c65b1f253e7e12b82131f3b07340bd4a3394660ea434383590ca210847cf8131126a3e740124fa1858a1d627cfc6510d0e16540708025042e3e761c08bab1ea130963d48638946700240028a330e9a0fe41ac8013184a16427cdcbc70ebd3e660d88c1f10e53e4e10b820f0d79146e439851b108928ce1d4842f00120fe41ac8f89002628cc00a8005004a039410b85950d76165c26f860f1f2e1a5c0c48ce3070a26843ca837d1f253e5e3438f8c9f2b1e9439f4f9390d6231c466887f11921b1c6ed4f918d0e1a6439f87ab1f1f17ec7c6c8911f1722847a48539119528ce5198f89826204a42ca4a33800a00944d280e5041e165c3a8817a87530ea4519842f004213640028cc31f0214227c3c01b10d53e160d8886a9f07094c7b980690302005a7c0c10101c93dfe0d888749efb1d5c0d88872937b08ec4de4ef589be14aa378c2250de23bd27bdc0c3018a) (q (ReplayFast.packedGroup 6 0x323c7c28e971b6d41168228c8f1f0a26440058b87053605ac13b850500d22e5478e50458c0a181c5b0802506de002a7eec9f707f20d642cb8013002a2e5471d812b000a14bc30780230946068475d8fdd0535410e465904197621d62761c8c11056151444c4d0f9d86343c3d28fff207d343e218842f0d0e38cc8208f630a0a3db47c2901505aa031c4c88d0f0185410671983f7191e3e1449f82c91ec6141413a503f885e10b431c503d9f0640ee030800a9d873b0c7ff90398b223d8c1ac503590aa408457a426584ca21aa761c6871c6610bc3498ec31366232c7d08f85205e36da761ce3307ee108421786871dea323c4658f851d863d8a817c59b20313b0e74b8ec2a017171c4fb4fff8b7a27da4d9c8e110be0ac44d94f638b2238340108ad09a831a7445049b993721bd437988ce9373234437c88d6873f0b5c13a438d871a26e47b184e520160f7c6a0839f08fe1a5c34a8687001213947ff859b205e3f8a819c5fd094940be55a8b1706860e2c7b08fab0ea53ffe00b80db022234447a849b99ffe0e7c23f8d410d2e0e342cd83f909b2171c74d8695039640a43a7865b137216241868311201f1df446649b98d7e085c7fe84a31372002a7ffc39f08fe350434b859b07f2171c7f14fab849640ca7b0c20f041207ea688c38104a234426a0c38d1ec23d8c1f98d409ec70f7c1ed84e50d823e4c47e83030b3204c47ff4d41873e10bc216900f1ec20f7c1ec83db09ca0e34343900b1ec617047d5870d1e6a35041bc80250c0a12926a0c919068617046a04fab8d0e3cd42728fab0a553d8e1c68f61073e11fc218842f085a0f7c1ed8f6309ca40ba807cf6107e63d841ef83db071a0e7c8078919206a40de0e586c0a06b403c1c686931ec20f7c272900b13e613943439035156a0e2a81ac3811ea1403e1c68f6107b60f7c272900f205f40bc2cc5031894a0092817c3010ea5403e7b0842d073e11fc218842f07be04c47b18f9311fa1c040124f6382621a1c7b1900f004940ae6298aaea01704c48054f61873e0e34815859b0b8e3d8426c86991fc640b63298fd99b3e1d4a7b0c39f20563a6c282838d08fe1a1c7b08377066e3f14125902c9ec30e7c23f842d086210848158e9b0b8e14142e485bd09b210bc1c686870f563bfc81790311ec20e2c09680e10262402c80d87531fb240ce12b8184a0371d3c32d901e9fb3072c3a986bd0e56406a7b0c38302ae3f645a98f60a06340c41c5812d026214c2818c38318a63bd2817ce9b0496368c816c3a903d20604679830c8753092c1d4502b93ee0e7a814cf930396409e35e86c108ae1c4a812c12d0049406e17f82f303f5146e247851b20231a7476350058b021aec25187129ff713947fd4d778ea6182c6bb4ffb800e11647fd4ff18b86005a7d5c1310c0a269401282170d093df644c8a5b11513dce087811104f13dae0109010968b219403c8816967709247b948f382f6002a247c86319ea20d21d6c5470a7220721d3c2cb1fbd0e361cf83a7071a04c42c08ff9075a3ffc47e43ad874e0e7c1c685811ff204c41d68e9b168a16f4479847f0c1e0e2400584a30d7e357c7f88f84875b11fc4fb8dbf00122e94012438d91e60e9c1cf8421085e10c4216900509b216f42e485050b8e3a6c1f9848f16763dac1c68021003e04b40948ffd1896002c023824f1f090e361c28e9b09b20e3410b8c4b20360b6c5f283ad1b713dae2de84d90d0e3dac0968123025202fc5a98f7d0016011c12787570a353df63058f849ed70e347c986530d312cee8168f6b0d2a2cec10b8ffd07122d1422b8c8f05a2058c2cc8e3b05312cee59d8c4b004a3e4c7fc800b1f56409a7b5cf6b042e009459f8698968b0724012865b16893dae343902b06fa055c7ec9014891f3a6c2e385bd09b21a1c34b848f1ed61c0c1c681290b321acc8128f989ed70e142de8e9b18962fec7b583ad018e2d4c00589911ef9406e814838c891f123c381870120360dfc012501ba03640b6646902c891f2cec625902d091e406a816c12d0252002c12a8046a0572cec01250299f263fe4005809d204f1d3c2c48046a04b2d8c811c60b0015408618e83171065407e023800a936723544d988e0a03321ac7d1c98110fd23ce1d3839f11e604c42c086051ff20092479c4df1ed90e9e1cf88f30b7a141427f83a7026240647d1860f00460e241c682d1135e0e841f98c8f04ea3e127d1d019074e04c41cf88f30b8e13fc28285bd09b211fc21086050a5e009480f8fa3070a0fcc7c28d7905ae24fc13a501f8d2e40661cf88f30b8e166c80c8fe2a03b1de44665019874e04c41cf88f30b7a10b42e38e9b0a0a11fc343901b1f920a7c1f990191f09406e1c487ab1dff085c77f5019927e264480bc27b1597060400543a7874e0e7c23f88f309b214142de886b0362406449f90171fba2b2a80cd00b0711405e805838ca02b2d4c7a443a791e60fcc1cf88f30b7a10b421084ff1dea3a6c2e3859b0862405434b9017070a0e9c4cf8f84874f0e14104820f07420e9c0fd8f8503022644005501786fa1eb44d08f84a02b085c00f9015070a1a1c7f18bfb1ed6232c1d68db91d854056104821706fa1eac39f8fe2a023008c1c6500d8a6238ec2cc500b804204a4568859891e70e7c23f8359084210b44fb8dbf000e139421788f3201617042cc8131201a) (ReplayFast.packedGroup 6 0x21827ead0211faa20c2835c4df0bf61642834c24918263862833c5fd0c7141962b18db6a0c70a7c13d506189be10b4210842f0bf618ec298814f1c76164a82fc4e7202141764388cf51085416e4378cf51081416601e800a92cf137c4b3505790ea21a42d78862a0ab21b41b28880a0a704bc0938594a0a317fc2ca811f0c7d349e22b8d26a09f089c0fd48f3839e23ca826c103157106ee26f80210376181c2c95049991e1d4a81fd0390bfe06ec2c9503988ae17f42c848f38d7a38a447950359146297c4125015914a297c4135011804a3ec40054fe5911e227c41d898510413f6e1d688a9113214ec41543ad875a222c2a0881a9fab0c9c43047bf82061efa7d8c751032e0a72488c8bd122222ea7d4c751175a36426abc10d1aad3e9e0a580be9f33227c2d7888a9d533aa442649ed9f5a1c6a021c9ed00852eae0128bab00153e5603d84009d530d8c43b4e0d85c2219a6bbc5ff171932ae2d788ba838b03940e784a30b29010e6bb8fff008617fc2c9842f085a32aa021c043038a1a62337c6bb04221b020e2c66f1aee38342fe8fff1d5210bc1fb80250ca61c2c1ab86bd038a412c2844e0d9aee3ffc2c88e0d06b107564fb83f906b2004c00a8597036638ec5ca80050a5e2e4430786bf004607527b1c8ab1136211c4c2882c8377007c38981ba9dc3164422b85091c1a40e475dc01f0e2535de33780430d323e143298d769d53194c59f89f707f20d6400a86c10366073c734466f93da19ba5c6c5950c76047c07249ed89be13647cb466f80860e34217866f171a3ffc7c286870d323a944f6800a9d4b09347a04b8d9ec63c7458e850893db3f5c4c8466f8d321a1c4fb83f906b2004c00a85910b2e411c0d98b951c762ae4002866f0306232c7548fc880d740442474043808601ac80589ed0e9a13646f58359171927b60218693084210bc1c6806b20161a1c6f589f30f1e1ca43cc89ed07ee034c65c9047207204341aa8457189607ac73e874f17a6183c00f812f03420a747cc4ba390c20da442449eda0160fe41ac8013002a16442cb81b31dc22e5401e80231f4d01ae021868700d61d3426c84df13ee0fe41ac80150d761b045c68e690e02073c79a85ff207d0b8e1208c4080d7010c1c6868700d60b8c23f89f70a0a3a6c7ff822d1d2e24fc5d18ea50e520f144f6811f203635da752ce97127e06ec625800b049e011c76d809120292e8e23f893f13ee3a6c1168fff00860e345d18729078a0f0416a8d54974711fc49f89f71d3614146258ba308ae16042c4904d0d7a1d3c7b68fdb1db6027480f4ba397861afc5d18d5f1fc90b8e03580430d0e0b8c0d9845106b210bc752872b0d6e3e3474b8ebb0a113e360a48d749d7701a4030893f002e3ec40054ea580860b8c0d9842f08a20d6434381bb141214242ff90491d2f06c44398c1710610b8e0218ea7008610b4210842f00d60b8c1fb8e0d0a12411c22b835717a6183c3d28d7517f63ea25e9c52f136700d400543578cb6073c35e42e387f20d6400980150b22165c35d86bf172a00f432d81d50a5e008c1158f950c1d01ae021868700d611fc4fb85051d363ffc21682e313660d5c3598bd286af072400580df0b3204bc1ab824f008d072632d81c90d8126ce17187ab0376312c39f800b03ce07bc0f886bd0e9e406c13c808f1f310b8e3d58ea70e7e079c11486bf05bf115c01241bb81ae037c7ea406b808610c4217868703760b8c4d981b306b21acc28482df00d617fc5e9cd7706ad01ae2c98101006e38ec08f80c51aee01aa4d9c2e3008610b421789b307ee2f4c28449b3803e0fe41ac80150b2217fc75d42e380863a9c021869303761084217838d05c60fdc284904708ae413c32d86b91d2e00940d1801704520862171c9b307f20d6400985970d76032455c8e3b0c8a196c2978f8d15ae1d2c81a8f6e8377010c210842f071a1a1c0dd83f70a12323c5af82e317a61ca482885ff1d4941462178687207e3a961ab8db720292f4e34390390bfe41241abc1b11ece21ca171c043085e10843498c8f16be0e340dd8509208e115c1fb842d1c1a183c7529049209e0d5c32d86b905c6061400b873503f6190c0f08229014e02dc5e9504f8d7a073c825904d838a0092825ce43002d412603480611fab3f5400b4b5f8a5e1d4c0498b5ea08f164458e859683770fe41ac8013002a16442cb812b157238ec75386bf03760a7281cc5930e1e00dc7eacc4b00153e361fc8359002a0d6c2cb81831f0209e274bc01307f21424721c05f00150b8e00983f90a120194034805f05c6343a56bcad71c85010e343804309b2137c7c64d0f852a002c0cb802494670b5406240439466402c81c842f193a0fe41ac859700262e543498a6d00861d4a64ecf1d01a62c760958f808cdf1d4c337829c94670e343438d0f193a3ffc217842d163a232c74b90431466307a58ec8cb1ffe17fc7ea8fff0bfe17f456883f9163a165a822c1511ae92c7600a8013172a38ec7c08025000a060c82287a504561cfc7148b1d053541161ad8fdd9f920a7c13d8bc89d2f232c7e48e970ac62ec274bcfc9176236dc5e34c9d9a1e0e34343842f0862108421686931d2e410c7ee83f711963e643ac8db700ce0a7c64e8991049a002a7eed04313ee0fe41ac80130b2e232c5ca8e3b0eb200dc14f80c29d2f3f741fb8fd7208a))))) (q (q (q (ReplayFast.packedGroup 6 0x164422b8f37071a1a64833830713763eac39581faa0cf248449781f50016196c5dd8bad00490afe50d804300e241ac61d859701b606cc8338257071a1a1c15f8307162a061c0e381791942005c30285fd07ee3cd215fcf691876165c06d8337002e0fdc41e88cb057e2242835c04320ce095c0388a1b071a1a1c83481c7060e0cdc7b44feb8c0a3faa834c5910b2611cc06d8016a0cf01c40218ff7209330ec7e14f3780860e3479b8b3f19da412412b81d320a70094070830ea0933cdc021865300e2402e0058f9d84b21d4a79bc69300e2010c79b8f1d01c63e6e79e800a9eeb1bcc38d4f4b893e128c3424f3780e2010c50d83ed0d0e0fe41ac80151b7a06cc2c8818900163cdc33ac2570ce93cde30285fd1e863cda33ac65719420ef60cc802480e3010c26c84e706b2071426c83f914360ef4218842f00260d6434a84e709be1d44021838d0d0e19d458b87890ec61e5403890531e9501c60388157018e02647a5c2971ea119d626c83bd0d2e2334273869500163e9450d83f9002a06242108359085a1d44021838d0cea038458583088ceb2c2c33a4c4b8472253233ac7510e9a0c2458a858d1e9632821dec4df09b2010c3438675077a360c79a4675871a010c1de84d907f2005450d818909be10bc009842106b210b43438ed11e6a36e43a8874d20160d7c3d290671ee90ef634c84d907f200542108359085a010c50d869303120ef43c78f431b72139c3a6800b189617f433a43bd89b20fe400a8a1b03121a4c217842106b210b42738043071a0fb40e284e70ea21d340058f9d1896232c34384d909be3cdc26f84d90ea21a1c2fe90330c7618e433987a9077a054414a8fdb1f353ce679c88aa8ceb41243a8874d0b2a129417e8674a0931d443a68673094605ec17e8594a01736e43a8874d06122c542c68ca10c721ca48194b0983a60c3a50dc043071a092c50d900b08fe141474d8da316120ea2805c42f201540fe12583351db5402e50d8043071a1364284806100d2092c1fb900aa02f0b1c3ac500b9b46005c1838dd9838e002a50dc9f700860e341ac8dbd0fda1a1c1fc842d084200546ec86970d2a286c00586511e993ff652c8fe2943736f41258db9001619447aa870d206600940e68307066a08d44dc88c5143608627cec6570042007c0708711061e05c43424dd980860e341ac8dbd04961a1c6ec800b1e6a137c2c881b30c0a00940e68307066a232c7cbcaab10fd3dd60128ca1175a081c39f4ee18b1a0c3a6ecc35920d63e5a6dcc0e10bfe1652650cf9d0049312e5d58fa9004924461258335194237620e2c6510015017e35d866f0e25010e021805f20161e243ca8f850086017c80587890ec21e3c65c8473038a136482380d2838b017c80580430f1e0d4c65c847315720d443c487950f261d8c1c686870d2a24440e28753208e41cc5f441c58d2a1a1c3a681c51ea130be617886892232ae44c18ca300ea38ec0c58def0b2a165c8348b911da63d5446489b91eea19944888c5f1145017e021869500bd2e3e829809880bf010c34b805e83ab008c5c7405f80be3e146dc81d507ee010c16b893f1322312c28290171d35312e0ea842f09b21424625907e9b73017c7c2805f008623343d689cb1fa5312e0ea83f7085e13642848069002e0184210805f1dc2312c3058bd29897002c5c88c4a80bf010c34a805e9abf33d441e46f1833a0a5202fc0430d2e010c0ea85611ffe10b4378805f0f4631ec32181511719017e3788043085a07542b086a11ffe0e346af806500be041c321863b0ec617f42ff802500160dbc5c64d5f808607542b086a11ffe41fc02186f103aa0fdc21685610d423ffc26c838d207e40e40128d5f20fa21aa6afc56120f641241b7874f136636aa378c04303aa1584350806109b23ffc811907e83ab07543788f84838b1a5434b866f15321aec73486c109ce3ff401081c48de3075402186950d2e10bc21689f70de21e8c3218151152a2e3656b908110d51bc60ea80430d2a1a5c21783f9002a004c1ac842d13ee0e345c686f115ae357c247906b0c8a310476346f18d0e2e343784d5f95321aec73486c109ce35dc0e24b8da0f62ae414b90531c7616542cb85fd09ce343a0eac0430d2a1a5c218842f07f2004c210835913ee0e343438b8d1abe1d342c8859703aa01145ca4d5f802a004c1ac90791fce0b5c55c8d5f210609ca6afc3111abe3e943bd88da9abf0b5c54c866f0d82137c2738d5f1b722b6a7f3c2d706b2260c1248ca320a637bc7f3906904e62e4418886bb210f3eec4665079802a004c1ad87ad134241e4841c18302da1b047a84b8d80861a5434b842f07f200540098359085a27dc1c6908306b62e3483c908582de060a841c42f19c52e364fb835907f20054009835b046a41e40c1816d02d600143608d77171a1c342fe82190049420667a883f102620bc0c882af06da09fa378c8db20fa1bc283fc4d9208e3c7456880211f011bc6436887110c21bc4437507d99ea20fc4198803105d2a663378d27153141ee3b182d303c136e616b89c7076e36e482980c4a0f32ae4838827909ce411a3e3c7c7110941de43f880310a941d612482cd1fbe1d4c839c16f10cd32ae65588929f333e644554cab99562352838c27904e60b640364ab98ea2165c0d98ab8a0df21dc34e8878a0db1df48108831141e) (ReplayFast.packedGroup 6 0x368c125830703d2236439b87290c82054c7a882cb05293f1e038847f0ece36fc1ac83f909ca15fc71985c3002e40dc21784210b360e346f885311fc613942cc8c9f00121a1c0d188cb0e6e1ca44f580a71bb2307a46cc8d90341191e45188a5109e06443234fb9955641ba79bc7510b0e32b259bcda3049641c250dc19110991cde272859901c21cdc50d8b370049286e25b90328e6f1cdc11490308ecf1d9c1f980428ecf01c450d85c70b360e347f18e9b0ece072c4874a1b8d2e286a6ecc3a9049607a479b4d35838640c250dc3f31a6a1a1c50d8f688a37166428d8cad04b23f823b3ce9b03961d9c3a7865b19e632b269ac3f300e23a6c23f838d00860ce46cf8309060e038c6ec47679d361b042c48766972b07ac360457f972a01c42c1858108fe0e343438fb90afe17ec30286071a6a1a546df802500be3f1c57f8fe71f093f1e7a6892d1231163e19c830a8aff3ee45ca80710b0615fc1c686871f8e24642e08fc903aa0f7c34a90050b1e3e143a98fe784923d424f7c79713dd3f1e7dc8b9500e211fc1c68fe703aa34d41fc8dbf0bc6002434a8011172240140eb8d651f8d3ff61e28763077d3f260388583071a3f227f3cfb900e216042cd8fff07be3f3c3378fe29f931d9c0214fb98d2e2e527c7c8c31efb21a44c0887c972b01c45ca85c11a6a1a1c7dc88909d6f0844106868491b3083446c492d868624b274bc59b11c60fb434387571ef92e56038847f1a6a3adc2f18111021e00445ca80090b060e3434381831f1e3a5c8318fc89f1f2a5c18482511f893ade69a86871f1d163e343858f195934d61f98b9580e20e34021847f07f2160c74d87678a363674656451b84ae071c187407180e2001c27283db07be1d9c28d859091e70b4c5c747678f1e165c0d9875305f6358228dc8f31a6a01c41ed83df057e146c1ec84e50012001c1c686871ffa008c00f83f30ece183c21786950a5e3d440468f8513421eb412482d11fce004403688668ecf0f6c2728007085a1a543438597208e1d9c7a890751c051d9e3d18b951d6e03fc3b386429ffb3f3c7f583f31f8f00247e38695034237d47c24fed8c0a181c0124feb89461c427e7c5fd1f6f17fc0124fa784961d4a479c8f300e20f6c69a83df057e3e9a479c8f300e20f6c272859701b606cc69a83df057e3edc7e783df0ea63eac1f88f8a9fbb214c2d7884c9f9f139401284a307be2ad47e3c3df07b2002468086871ffa236a7dbc3f300e13ed6125833505ae2442479c07109ca0f6c0d985fd004a0f7c15f838d0a36165c06d8d3511e63e9e27283df0ea6092c701cfb5119923ce70188f292230c1c10283c091e7002400388f304960cd4488830703d2060a479c009030a421c1f8831111e53e2e19c88f391e6005a701c7a3000e158470185089dcb08ac1e24eb78f7e2e5269ac6970a35163e1288f508a3701c41ed84e50b2201c41ed84e5000e163c28d859703663e2a511c84d1446206a28dc07107b613942cb858f000e2e5407f904703660e343438d350a361ea4217842d07e6190c44888cb1e92150c555887c8a37001c5ca80ff002235841ef83d900121a1c34c8183085e10c41f9851b20c21e9c1e28cf11dca1a1228dc8cb0a363adc164827a9a6b0e34038858f07b613942cb8007172a03fc00881b31ac2411c00486871a6a060c7ee88ca9a6b1a1c7d38d351d2e0b2416a90429f4f1e942fe83c51e8b08ac0124eb79e4e3e9c820458f80e20fc42c74d278f1e0fd475b458f80e20f6c272859701b6163c75b878e8e6b349c39a48d9840e07ea2c7c07107b60f7c15f84e50b2e036c0d9858f07e60fc434383ed1fd600941ef838d002e070c46c824b1e6f368c1834f3391e6349e7d5830691b313940048185156a307c42288e111b2226442e88dd0d8e069c3bc88870b5e0cdc4798fc711812fee19b88f38386413a2c7c07107b613940d985970b1e036c4798bfb07e2368a5fdc6871ed20fc419c48f3871a23cc465824b060e0fc434380170386009430283f31fd923ce0048687030a0fc41f980170e6a070c7e7458f80e20f6c27285970366036c1c6858f04960fc400b8da3060e070c0f3872b0049163e03883db09ca165c0d980db0d0e10b41f880170b1e00240c288f3004a070c11481fa91e7128c5fd8f688e571254251873e8b1f0ce47b442bf89ca06cc693866f004901c615f80710086163c47983110e5641a41a18697210d1cae479858f057e01c4021838d187636f42cb82fb0e561e243b1875300163d040ba82951f6d1cae479858f06221cac8434eab956a3d12479c58f057e01c4021838d0f1e23cc7fb906904ae3aaa479cc3b0b2e036c0d986972092095c18381c7039a005c01285fd1f4a0fdc79988cc8b1f01c40218f370b1e24842c885931daa24bc07081f508ae002c32d88f28b1f0e34021858f1f860e34021858f00e22aec8054f3780860e345818f372001419e18286c09e6f0e340218b0320cd1cae34b82bf857e01c4021838d0e56163c83590731e6d163e328858f161141ce7e18abb8e9e163c55d506b857e010c1c6906b1607095c5814fed9fda1d5a835c72b00860e34833cfc30b1e36741844f37a0ce11cc833858f1612367418781cb03a2005c086800b1e6e3fd2833c59705fb0bf43604b0984ae2c2279bc12f008d1cae15f804300e23b540e5859301c2)) (q (ReplayFast.packedGroup 6 0x1be637c88949cf30a8c42245858b2239e42cc41c99232161436f81c8a1c7127422e47c78f8e2342837c1f50206005a71ed06f211902468248e3d0122009271ece3d00154386429884d105e1ecc40a4e5f8ece397c2c84a45807a29142cc90df88ea164a86ec42d0b25202e22b880aa1b7048c09680c4a1b3004c2418a5685db139c17650d788ea1662511c8631436264c42645839126286c511457f8b0615fa86aca5920314086810877a857f196422c82be958b1d340718ac51b913df63108f7ca1a722ac7cc90d190f2260443250cf810e002a531c13f14c5433608c81409873388c61c50cb8b8e13643c68789068232e42408477208e33f2864c90b0b9a431e48b878ca18b13145ec50c398c63c72860c5490a8e223a85fc1cb1b9142f6097860ea177114475c481181b6204472b50b980923a5285bc4df0492286470e8c130c0a181c4d24e639cc635fa85ace831d353c6630a8f1907e635e278cc61521523c6476d50b383a605ea14dc29b0d3142c6083810904e942be5808d78a15b205c40c8981105942ae2df84b90c712b3e5678788a153159c6db50a78db23932852c18302de05b484147318f1a1cc43c750a384ae0c32622c131188942861078308a13f07dc6d04a578b22295c2ca509d83860c1a84dc63102a23b1284cc33906f20f1284bc00500d942565368f9ca12724642c0858321230d0c0e590370e9e0c32847c25106ee383e19c8e0ea11b1364283508b8cb21164405508990da26044404e4d88a21942519c2591466393401250839cae11443605081821e09ea72bc24b1cae005a14dc29b11953a5e26f80e304b228cc0de830f1777181c0e8802491ff196c12b8bba8e6b1944581845106710bb612c8a3285d70924164829482cf0bb40b382ea85371a1c14d88ff0e6a1b6c5988e97182d1cd63438735182d3b5e74d8ed68e6b23fc39a80430d0e413c7e6cb6f0ead38f632c84591c793a5e74d84d91d2e01a47e6473580861cd2798ce0f121a3cc2835ccb90f1d23fe34388911dba1a1c47f869d0bf62282707c309060e036c7074ed985920924207840b1dfa2d846874433802e053c2194e0f8396005a623c5bf09092b3648c8ed491ff1d5c3ac869d0a6a151c15888a110462b3442a429b8536231a39ac4d90abe1cd2199c7b70666311c47f4d4183d2383a14dc8c520d61a1c6a0875905860ac4163887f10aa208c1248edb209e24fc240829a9a8322443ac82c71046287476c8d40a0fb1e940a889eaa0f70cec3c85079823e03fc0a95073897e154c31c506f99fa159c631506b8d0e305e60b883ca0d329dc42a47e981261fa280bcefd052d2aae55590171031418e0308cfca0c300842ff8ad2a09f159c47b5043810a002a813c6490cc523de26c88f69a2f345c8218197204d412629984290a593a5e26c80691d2d410e0b88d16a0630c7411d82e89fe30af416388129fcf13642de90649fc70ce47814fd1844a3dd27e4c8f10eb13f1e19b81ed060d3c0e1288f029f733a6c5044faf88ba36f2229c30108a616627b4c34312313d261c1838100493cd612b830f043203840124dc984b23722772c4e51dbf11641f586bb0942017a74bce9b0a19108612580e30842248271ec40b07d534d627285930b22036c22680169467038c4908cad0612166474d8767022211d42f144338ece10ca481c90300150ede31c83b70c7510ce31f84330c79236616a8ede8f531d4418747678b7e3fc239bc3791dc91cd62de8506865b0cb43be457f995a3a6a217c453004910b600a8e3c8843166423a8da3071b2a5c186820f03ad03960fa835e80870a6c34a804280e30b5c433406b89ca00940708598808701c403585c70b820e3402183d90b9a13942bf83db0b3238ec00380e512ce238c3438f48871b01c403585c70b8224642bf838d0d0e3cdc210842f0a563cd2035c29b0afe01c439a8043084213941ed8599020a38ec00380e512ce047c1f98687085a38cc21784310d2619044658f490f5201ac5198fda8e6b01c42bf838d0e6a136474d87370b12146a39bc73509b20a6c2bf807108fe0e3474d85051bb21664071873707be2e7239bc687156a3f1239ac07108fe108414d857f0b361a1c1ac8dbf07f210bc34984e50a5638cc7e885c3002e40dc7d7429b85361cd42bf876700e211fc1fc84e50d2e0d642cc85c10b9a001c6df838d0d0e1cdc71d80e50042017c7c289831ea11cde3b3807108fe0fe4272829b06b224646df8687206e2ad47a847358ece0d64038847f07f213942bf829b0b9a1cd42e08421085e403474b47358d321d9c1ac807108fe0fe4272857f053616640708919068610b4210838d0f161ca469a8734853723643b3807108fe1cdc34b83f909ca0024003842f085a36fc1ac857f0b360e343438e330b32170c71d80e50042007c08f805f034219043b187a30536406446d48d98ece01c423f87370d2e0fe42728dbf06b215fc2cd8e330b86005c81b8fe28e6f01c423f876707f213942bf8e330b860d642cc8007085e10b4210873701ca403408f86410d321a1c3d28fb911951cde038847f0ece0fe4272857f1c66170c00b83591b7e166c81b8fe31f8e01c423f876707f213942bf8e33085e10b434387371ca23f6c7a447378ece01c423f8dbf06b20fe4272857f1c66170c00b90370b320384004842f085a10841c686871ed2) (q (ReplayFast.packedGroup 6 0x1a2c50e49d18b36156487d434f8b823a0c526878903f20d3c57090f306a925ae4b5816701222bb43b587890f1a07e427284df18822bc43748931090211f452b8021083a274457082d91b2d274616d8d9692d702444b589d11f0925ae0b389190b96166c62080911efe25ac79d88911eaa26e469584c50e9613c411b90b89eff3104048896b1f7d31060b380910f26408c6208deb0b36170453f8f7f17aa43ea7bfc7931efe15c43b44f7f8f2637ac81185c114fe06c472f4c4182ce27cc811879318821704526878915c2266c08481030c7e12dc5694c4182ce1e4c53f81670f2602446208bd520463dfc2cd90fa9883059c811879314fe3d5456b81b110c631044324fffa04606c27bfc7930f122bb43c6899b0dc2139408183f90b2a2b4c24c84911b2d397e431886910ca3dbc40b88490bde2992587cb0f11152cf64838830929f253c7bf4a3991163cec59e44d189a228e26f2c849102e17bc52f428383220a0a695c8a3114e1a2c3234aa5859a377253bcaa514ed33962b78de4971b3cfc155881293d72534413494f8362415c83646c79e763ce46958fe486c720641b188148d3f28dc41041bb9d52213443b881b0556065644788770d3e206a0b3c8cd129e02444f581950aaa059c3d18c0119ca1dcc1688b8c82cf253c0ca89eb09be21ac464889110fe0c5c13289811bb6166c2dc85b70d8a2dd436386d11baa40e472f87c5037600942c987eb03fa03240b34c018f4615bc6004195929e06543d1809112b2253c0ca87a313d602442b587730fbb0b5c16d8b8c832b253c44888a10ad61314462886b10fe0c5c4f588c9012215d41328ddb13021b3c36885b90f761f143ee87eb005e3ffc42a402f84822bd43a582e9005e02040ca8286a1ff0b343b54a3784820aac51b4fff8ede0b346af4dfd95ae1d2a682c3fb094e10d24f5c94f0f3e39144a7879f012227ac2aa876893d7253c682809121fe37f43cf84bf13d618e405e8cbb087a0f647ff4dfd81221e7c25f86410c72042c0a980211bf943fe2b5894e9a0b253c3cf80911a093cfe15082a5103116ee3ea85ba929f253c79f90f71956233487b88b910d6357c87cc29f059a3f4c5114f3f929e3cfc6af50f785ae3e1279fd0f7119a253c79f48039006217a844c559193e14b27e9c5af13022e5c603884a9adb288c431494f9ada253c7e94d6d9ada22e2655c8d519564222837d10304ea09dc1ad906ea1ef02444af4d6d919a253c0488d6d20ae16bc3b7857121fd35b64a7901895df092427384e51ada43bc56d494f81221e84577894f05b622e44b590f7119a16bc87c494f8122253a881c037020201b2493d01911991d2611b8749124e09d2200c4010a2525fe11d897ea203211c4c0883294473aa45114fd390d606c416c8fd3119943fe44d881b07a621da87ec48308f61d0a87dd0f9111e20ec44f8a11104143e687b81b11ede20c43d98816a1ef06c44314aef8122254210cc77d1135024614d82190122136457785c70ec2142450485070202010c485907e8f8f1f1c43850f3820604245698595092218fa824c0931b550d3e52685c1069e258c498847d20a2295a048d049012243ca87ac1b110d943ce38b8d5ea093024414d869720b9024604888c49d071e542e08a4d0f1232e423b847d20a24362048c29b0432024482786b393de1e5c16b834f069626c448c89cb007307dc741803904e50246048829b04322624878824905360b3426f8aff0d6641242c2816f07d2068a878d02313723d5434386650316252403a88911142317c45c50e79a96208a731c5590a55024614d8219204602447318bdb0ec63684827d07710d536865ed8e6320460924874874d09ce1394879800b0dba242c3c18da104ea05ac0318d6ca0471e4c6ac89191381086610c88c4807300e403642bb85460aec40a4219a1e208646afcd5f10d53fee37a88de9dcb1bd44644ebb80423aea651c4830dd9086610c8ca30d0e3d4487884d91dca010c1fb83f30dda07e40fb8a8b20453b96878829b0aca413c26c850b00c2141c74d8f6d0c16002c32c8b8b1ff61164772826904d616640f9876d15fa0efc3d64ca3853608648788249059a13644c386e500863db42b2904f0a0e142c4d089910b8a1eb47c18dab1946026476c8b2c9947092400f837f0342328a7b6c4d90b7a1584283498789b243a210cc21911991ace16690e68433261c43590f109be0a6c34380910ab241247d28f510a56376c04a8ed910fd068e4d988668123137c14d85590a56102c20790af20923db4874860b0ea6161404881a313661acc35c8071070a086411a90ed83de07c413c4987919a43b4878829b21ea3e944358ddb10fe1e8c34389871ea143d687690f111921bd4435829b0d0e334c43f8a5d10061b1442a90f30e9a43a272fc013002a11442df8e5f14ad43ce1248d171292328c0968f93071143b646690f105363cfe4358f3f027f04fc8764a63a1d20b344e584e709ca38648778d6c827f0e3c09f88c9112222e452c8f5d1142215429b84c50ef21df4368832114be298a09fc2d721d2139c272800b027e38640b58d6c827f0e3c05088c9112222e452c8f5d114214dc62f82ef06e204fa878c69705352fae2b78beaa1df05ac00550ed94b23e8a875c2491dfa343a874c2cd0c16092483a87531b5619644d950e798de3862872c007012d) (ReplayFast.packedGroup 6 0x34dc012402f805e21aa022c0770bfa1a5c022413f8e8a14743308286808b1e7c2b584bf0ee6366c6da402f918a20f4448802f0b821e546bf8f55008a0b8c45040458f2a17043c68cb9126235fc03b85ff059a2fac5778044805f228403b88910aea131409f86450e8e3d5443f88cd062e26046ed83650b6e16e436287d505d21ef40dc87d70f861b04017858b21d2215209fc891098a01dc2fe85ff02c20d54466887f04920b3401283171302376c7dd859b0d8a04fc15f8213042e25241ab81a286ab28bc42a4161912201dc2fe85ff0f3e058434b90fe82c31314517884b004a217c6ed86c513c102b605688ca827f092414b836f034636445c440ad815a05841aa8ff3119a05840568355107a319c435813f1ea9319e05687a11f7e0584056835511221d1403b85e51142215445c85371fca282e52f882286ab2314725886b0d66228c5058c671186237c7fd8e2500ea0d544a44c6791221acc45c813f1f4a273a505c8a111220b8e171885492ff1b144e748a38d2e2542056c0770bca05840568745141622ec44988a310da220441f853712fe23440ea8adf18be144c2d685b100ea0f544c1885700f6063440687b9062a1f02505c86b00ee06c40ea8adf1122228445c8c5f00ea260c83b40ad80ee058405688bb1126228c436883f098a075456f8c5f00ea260c517885692ff408c65540ad90d6058444880ad20ed0d560c5868b0cc902b603b81d515be0d545c881b1059a37d44c181a1000a05d40b88a0b170e018c05689a10ede1eb473e90f0900721bc4254749904616ee52f88548a2f1d2c533874886ab01dc7ff81d515be17941aa85bb130601d428b8e251185145e4c182cd1f52131403a86970ede14d428b45bb8b761fae40188888b773ea42628a2f109613b67ee898086ab20ec42385af2201058646580819f223e1c0b0886b0bfa02042768cf4810302042e0879519ea37ac7aa40818e8e17f42ff86130aea16ec1aa8025110223540fe90551302376c2db85b90faa40c43e287eb01010d562ba86130b7633d42b5879f0d2e1dcc466887f12fe03ec4fd416190d63e1c0b085c10f2a1e243c6835512c611f42b5864307621db21aaccf50f2a17043c6825d0f1207e41aa81090ad6319a0b0cf911f0e17f467a816109db3f9434b84cb8ad612fc133c00d1b69058611d86130aea16ec8628879115626041b283130b6e16e43a584cb099213b43ea82e904ce1f040b087b893c31e7c34b84bf13c116ee11d887711360c4c4c083651bb611bc2dd4ff397b63d526b0c82d19a2217a022c597008a35827f2c2db0ae21dc27e5c7a11f7f1a5c4ac4fb588fa13027d4c7751f32260443c4f9180ee232a029c05309e100be1b6802e9d57095c75540eb800a03aa3fdc7950ff52bbe26f8aee84ab001412a4c9d8b8e3272771c61300353a060988ee28f0f1e1c58b434986923a027bfc6df212139ce32c8e729ef31e646ac8ae313813aae7a08eaa9023204400b4a3381c628ca6bbcdb91aed3ab679d8fe481d73ab407547fb8ac21fea12ac255209118d631a909a9c7b171c71e4f5b859243aa488c37912210e36125838c993b32744b5441589ae1052789c4df20193b8e00f8f128f0f1e1c7714e458f42391274ac0151d293a060088e808b5b14dc2d64d9585a23652654c24b19513c661bc8fb4920736444814dd9802a3762741c50520fd39960988e649ce71d3480d4e6b89ca417a650c25719412676165899c9cbf00247394e3f8b3a38fa62bc19d18ad394e3a890ae9bf70b2c85b4de589ae3c626d3c4dd1fe536863718f909adf3fd44904a518cae29426b1c4d71ca5154628885509a7713647354c41833a2fd25d4c65b17512e361c78b8c92d7171c84648eb84ba23aa30cc74d1f5117c61648fca8b0b0bec82645278a4e35ba26ac3db1ac510060fc84d4827304e430c840082cf17c409c862080ef02440b38c411a7625ac03b84df0ab214b43b785851b3638d41ac843e80ef02440b38c4100ee34ec4b584df1a762f6c2ac852d0ede161471a835918a2329c05882dc92d702447c2896b02ce01dc7c28bdb1e7636846f28da69b43059c03b82cd1b41379669188a11bf620646f2884a9bf7208c51b8854943b3d543a54077812201dc4b58a1c93d727ac4124de5946e01e462f887c869f440c2c9407780ee28741a784df0b26440c83a84df21110d3e50e8077069e0b341248aef0b2616443a9910307d219740b78276869f059c1a787950f2e397c43f8855104628dc4504da790d221947b78de49b2f40d442b4d23911621dc40d8a371099313e45f8f79114e20a47ad8da710b5273623b86e880ef024450e807712d70b644e64077943a0d3c0b3859b0f2a1e5c620809112d637ec4358b9700ee22e4873887e80ef3d5445f88d1112e221441488d710b6151409e82410556313c691862104fe01dc2f9892892d71e142e6859b0f2a1e5c7418e5f1e76365c4b54e83859a0924577875304ea29b40364d979142365c34fc87d0d3e214a6cbc4c50bde1884411813d14be212a4b5cf3b111e222c43b896b10351fa62ac852d0fd214aa695c2d3139928760b3834f13a31e547c2496b8bde29e2437c68b157d0d3e620816701220d3c4b5895921fe2f543b489d10f122bb43c6875109ce137c0fc8ae106aa040c82e8ad30042008c1c48099053a06c40c5886d10de)))) (q (q (ReplayFast.packedGroup 6 0x5bc7764cc58ab2137c04682d319323314215852e846b08d44a44cc59bf6023416982551ef508d64d28982815b08d40568f4c9947327c510c5991c82164a11ac0ad0106137c84a8559015a08d4531497f89be14b40de8c9f012e16642c980211c8108d64bf80ad0e1a020c26f8251156a08d47f68381177e14a40418fed0c0a003426f8ab514422b143b18d371f6a10dc2408dbe977f2efc0ba829c958b10ec1ef8e2c94430e043b783230d0e3d6211ac4df156a094477a83e5001605d40bc840f1e923cd418381f1046925fe05680830b06298a499c2a1144101ce07184df0b06024c1c080470612043403941bd89be14ac29683e1193e1662056c08309be02b4125860b0ea616dc373800b1d2e038c5f481bd0c0e3d240128d1503a237246d1833d08a224cc35f40ad9122020c0568775117216bc4bf86590cb6002c6518ac516962482651c0e3037a181c3be8025062207446e44c6f83ea0622627c1d31a2e194435e832308ae085c3894c4b83ee06224bfc0ad0106137c4bf8e2109be402a5ddc383004925fe3ba88b912fe2a625b4c1f906bd02b604180ad1199160e1288c6f05a6304c3028f48815b137c5c880ad17221d3c5b480e30b0606f41868bbb15892e468648d368b071e1475c84511b7902b605687528273269414c40ad89be095c12c800b08b202b44858781196502b615f9093153d007600e9036810722842c1808305ae1d54056824b066a09d409c8b4f1fca289688188bd9a820c323e6c7a112b1160e09c87cd010622f441a884d054608e47f28582917b22e409c87cd010621542f78cc51fca208a3e6cfcb010504e60418139112222e429b82d70eaa02b4125833504ea0124520808302721acc466413982723d3445c889101061d5405687971c4627bc48c81f31e3e04e429b84c50f2e388c2cd85ef117a0b6c6cb82db0bde14dc2628d950f9a313a45ec5370f2e388c2cd833b079204d42f786208273020c5ed88b9112223343aa80ad117a21542f785af027220f245ec8b905a2385c4c547f188ae36c20d2c8bd1896214a09cc2390fe1020e4508891027206948118083172222e451282d9187b14dc42a8f5d187a208a5c8c139034a408c04182cd1172289629b84c51eaa22e446685af0a2d286e462887f1436231a122c2450f7106960418f4d034a020c53141a5834a04e43aa80ad0682020c386824b059a2dfc13984c3030205b40b589191cae36bc18689490fda11dc7a4858d00ea11f444884a5194628920d2c083034a3d32536c9cf119929a6138830c834b020c3aa80ad0272092c1a08b9114da19741f281a501c2036c8388d41030636bc00a81f70fda1e2c2cd88911946352c1c58023098229a46cd87650ec610f26a5c0830eaa02b409c824b172229b41a081a501b641c4448818303ee1fb42cd874d20ea01245298ca38a6e22e25c8c755015a04e41258b910eaa02b409c83410106092c0d280db20e2060c0fb87ed0b0e3e9a534ca6910cd298e46288c90d163d420d2c24b071a0c3400a80111a822cda041c755015a04e40d280830433092c32d81d314c63cb4380802501c20c348538da2810704e43aa80ad0496392c6a58be903aa06943aa80ad0272092c8118e4b0e9a43a46a580831d4e2fa4071838b004a35bc6568309092a100411786970e79020e5f480e30e9a092c0418b330262320c79d83111576012410c8dbc97d3038c3a68ac51da216625cdc383011e260a5c8c4e70ea508662cd8a530431020e02c8083008d298e38181d11e5906963aa80ad0272092c0d2874d0cb2196c37388b90f5a002c44880e30a6e298c4e588cd102216bc5c88b9b158a2a5c0ea8b3307152e6e071824b1b4609bc2288047173616625c8ca6917d120466a0818303ea3722373c3410dce42fc00546e792321fb436e8810834b1d5405681390496392c0e98edf0f5a2e440bd8a63034a084c10a86e697231d5405681391c963b7c3d681d30302298c8528e570d8a328c23b8937172216540708d1516063da6188877b11993b7e0e9800504960d046d7830d01b6242c83890292149392e3aa80ad1c9604e2768c4511b4524ce3768ca312652a66272845915323b7c33790051c65392e12587530b6e3b426a5c5b700151086125842101c62e6c1c6826f008d28fe6d1801701b60e3250dc68b1fa11f3643790148e8b225c6a5881a8dab283c455401d8b120c2a001c04d0fe2007411e800287ff297c416436b995a075a191c25105290b8e1ff902681f703ec53a423f856a213450d8a3e827320f43a282e30eea224446288a110fe22e47ae8ee51192089434582b50f9a14dc2628513031e0ffc38f871b0b5a1b546e581e306460dac11f81388dab1f143de88070f621b5411f894c9c5f29b44004d378f123da43c54c6788b201aa5c4c4590d851f5e507887e8f8710b465147458eaa02b4335c2e30cc31e4c6c085cb0b9a3ae44cd878a8c9709645998cad1c62011a2dcc2511c5e0a72171c83d05c623322dbc6591bc1162e16983578ae2012a171c87f14b2283a143c01f01c2164c2cc8475169610b42f1830d021e28cc0b0845d0012075a0b0c45903a6002a09fc877141e226a022c0770bfe17f40b085e5008a009446281fd05ae228442a8891098a1e8c2b587730d0e28bc3258ee5032204fc335807d1f29058616b87a3152a092477e82950c62) (ReplayFast.packedGroup 6 0x1de4188859b04e609d46b7863b21de32940538948838b020c2fe82cd049643a42db845709ce2bbc6c881c503a625ec139830d04ea05ac2c38949014e18ea042c0830ad60b343b7898904960a5414b88db1b460cf42df84b91bde374413b8085014e33642fe80251a1e100c1f8844d0dca311a558cf9320520e2c3b385ff1da913de25c844d0909064e04181931562380c3ca85c10f1a1e2427b83431d720bdc23b81890b2e1d347cf8d909563020c5588669160d2c365df8dc91cb52ac60c9808307060e0459b8b0d004a17f470183830702009412885b70992115c558874d09ce364414581c503a6312c0bd4b378106064c1c0838317d60b4c3ca80250bfa380c558c4c90e9a364462786c51f6623320c9c19315622c1e44888a1098a2154466887f118a03ec41e4ab18326020c3ca8b9114c526e62598409085e40ca0c9c0830326007c583800d161a100c4dc8ab11c5e0262558c4031f4a007c01180830ad60944735829d156a062c6e68ac50d0e2ac2201c01f004609440e885b7061e038c2018b1f9916002a586c56b0f2a17043c683451d7212e40f04b0784a22fac67282d30f2a1a1c14a829706de062c042800b1b2216dc55a8fa513722ac658f888114ba23420c9c56b04a2064c27b8255004a17f425982ed013216e414e80db20f2068458a816b02e20d7c31d81751e6e3aaa27bcfcf049d064e1288beb05a61e5414a829704aa068458a808509ee05d406d8b691a2e064a54cc4b30c7509562ff825494db21e44258cd11031286e2ff8320936b09644da497f847224721dcc79f045a1d9c31f83b90ed525ee6d182f7080211dc2ca48db84962a5c18380db01c6350483847f783ee2cda3d4c8550f0f0da443f46fd8d661ea42c946b3924207340e18d35001519be3d18a9506ee0b4431883c70646081c01246698f2a2e4227bc251061e07340b885b91bee0c8a264c2510b6e322c00580e305da166422b8f4888071d44687901105a6350a190c31f01c20bb4584800a863f007c0108c6684ab038400f8251070616e41878cad05da0c2404487671a6a2e3c005816102e241846fa801306bd093e3ca85c1149a34dc71183451d7211f4498863f0c7236e42b7815283273e9450d88c8827300841434083810604e403b86070c0a012c26f81930ab23b3c1278891004a22e47d286e521ee1dbc343804311b6331412a837d001a0dbc005840b086e38d4260847b00262dca127c04b01063b3c2ac813903261e5c35989af0ed21a1c0d8905b21ea2afc4244193810604e403b86070c0a012c26f851117b615647678891117243dc3c3876f0d0e3e14466860b049e16dc3a98867001619140248bd300b20fec0c98545104a2ac44144193912222e42d788c50efa1de44358321063e16bc42a8a2f099213dc23687b70f7a1fdc5fe8193160e19a437e8402849f1d3c127866f00151e1e012837d16c20dbc00585b70cb219be22c8a990f862ae41d9c01300221bb209cc08312fe181c30285590cde1e1c09c804b09be3b3c44888b91f4a4254012837911b61a1c3b4876f07660b6c4bd82571c6d236e4e788da948b0ecc5df497f8106156433781390096137c0de852b0a5a0b6c7f2808b081e102c52280250e1a002c1bc81cd04ae0c1c26f876d0ea60ed40ba8f348df31be444947eb84b2038c0128047177e04346e3466f8106012c3c3894f0fd6137c645800b1fda196422c866f112222e43628a6c929f156426f852b0a5a103c2058c8b09be002c4d98e9706f228ca3f5c6070c0a3a5c1bc80248f0f04e4025808309be1e5c5ed80ad0b3e42541bd83790ab2314c4bf466b8042007c070800b00d6075c23a858e8273012c1bb80ad04a20b440418c13001a0c8c0c58b6109be2ad40ba800b034216dc1f28207041a0c1c187831115fa0f1c3d088b90ab22b143438b0d1e9d02b63cb87871c4501ce04682d30272304a025c07300ee179405680830cd6408c02586971b2e15643b78cab053e35b44a787eb185e43e42a28816929f230c41685450fd71fac4a7886110fa212c40c82af1fa5253e3f58c2d0b5e253c8564c2d985a21a24a7c13d1ef91fae3f58874809702b4335808300e601dc3038605059a08d4292804a8cd701cc4a780ad1502020a039c0ad0d2e020c2ac84df0cc21dbc039866b0496366c16c8753158a103c2058df1037a4254466865d0c0e00940b78e170622296270bc24b20e2036c5df4df189be092c3a98c8b0016038c5f486071d1e0094023826f177d19ae33580ac98a316bc42b4bbfa1420c320d3c877034e20d2039c0830ab202b434b876f0cc2137c1288df1059a329c0398ac5212a103c205800b1e9205e41838bbf169614a42c88e3308ba11c4628407384a2020c26f8c8b0b6e1fa400580731fd937ee3a18739041608ba534ced10d7d160e26f824b0b060b3470c90751a82440c5344d4b834e20ea651c095004925ee005809712f5296652c877c90af215c43f4c8b84ae322a42bca0f107906f626f852b0a5a06f42078ca28f8f217c507882e815b352c42b80ad0f8e413c4364db1887a10ec23c84c090db22ec44090551ea5215e041855d1a9602b47c282d90ede1f1c26f904f1102415442b886d0552089451e839700ea04d4297842b0189365e16c8c989b2b21dc40d82ab1099352e056808309be33147c28249059a386457f825520ea)) (q (ReplayFast.packedGroup 6 0x173412a800b07c21fdc10b82130d090956133800a80ef139c7ce406b805e01dc348866105da095426f8b9313b23cf428d806a84ab01dc33082ed005e1a445c989db04a919ae38289e687633d7c28988aa84ab1984176802f0d2209543d0851b04ae27fc01280e1061225643b582db0762399a28dc66105da00bc348851b0016139437e842d0cd610340c942558cc20bb4017869100d6095c4ff8735004a1bfc0708cad06120c3c0b6817104aa004c0888ad284ab0d7c6fa825505b2026c0ad813284ab0d5c56d406b8cc20bb401786910a36002c27286fd04aa0f8403585990e0e036c33f85e3040e120c23d873c8dfb16442c980e103260f84005451b85da1bf4598800b01b636444b242558cc210b401786910d0219f400587071c5213940eb80e11f4e2d2c1854077805e01dc05682ed0f86095428d892f153e2ac634a8ae8953f00244fb8b15067211ec534c4111cfd24be3e1802f1b22002c7198901882e24023e1cb93005d146e12a802f0a361f0c34a8257125e00ba3e1c51b005e01dc05682ed00161a5430cc40d129d146e12a802f00ee02b43e186fc84ab01dc017892101ca236c12a842f00161a545748b1506222964466425580ee248401782550ea2139428d800b0d2a1cd4388861904220c1c19a83370311286e7ee90e092073d7c6b088aa8a37095403b80e5124200bc190892d1b1d095603b8921005e164c0708255004a146c7cd45899e82002a28dc6b301ca34d419b83071f561b945fd425580ee24846ea8ed5066e2c0c00540e58f2e388a03bc02f00ee137c481825505da1f0c7198b9301ca2cfc710842d00162f8c1f584750bc6359475b81d684ab00bc03b890309be095420d8e6284ab172c12a865315462e4a12ac9190b96137c00e8ab515fe2a8c12b8d9f04aa2f8c28d85889207137c4908593172609563a98ab504ae2f8c7f74077805e01dc3a786550cae002c07182ed124232b448c407781ca008c010802f0d2a10444f3849704aa01dc17689030012284e4fb8e7e92073644719890280ef095401780e500461a5403b8ae884ab0394017802300421a544f384970e122ba40c58411124210bc6cf800b04aa2c541888e7f07f2120447987ed210d26e64488c3d117123ce42a88f310fe0aa4513442f80460084272842f0b2123ce41e823910a909560cd8a5115e60a5424e88f281cb00bc12a82ed17260954176802f01ca1f0c34a86fd129e10346cf800b125f1d4c39a85871a1a1c4237ec32119da009209fc13f1069039612a82ed0f5a00bc49786950ed6253c2068d9f00161d4c39a87110c321bf435980db060e09b4072494f8d0219f410a8710925f0bb401783211baa002c496c8ff0e16009212ac02f04aa19a632a86570ca6236c2e5866891b700bc32b865520010956017825512323cdc55a87531b3e1a542068e5e8b13246479b801d07d6162449687f78e22340217ec8970de6225212ac02f12420bf434a82550ea2139400587350e221acc30c8307068636bc0c447358cfe06640b890528cd32a8c005401d8b963ae448c85cd1216072c00e4635942620dc2c1c7b31039147650988a089ef21dc43c887d1096341c40c44cb9116284c44744c9913e20ec4298ddf104109563a985910b2609546cf42fd89921d4479886dd08a21e3c17e859489931d4c566892f08671b7c3c74403912222847ae8c9484cf242c54f425587c203840c9c6811c5219f2042c4e500123fda040c49d093219f203bc5cb12323ae479b8ab51b75014600a85bf1da900be041802f0bf6155403b824f00a21e8c2cf8a95129e06f2028c083005e17ec03b84df1c8e3a1c028824b0ea60f942c18a6304961d4c3058be900150146041802f0bf601dc12784df0aaa14b4723883d0816380c03a84df1916132400588551d2e021c79f8239008b0d84140402f81061d540288081005e20f4022886a80a3020c04280511fca1a5c26585fd1c89014604180850f4601441258b4f066a0b5c78c8d5d079209d46a0815122060c32028c083010a1e8c2b5805106f60de401285fd09660e92037c56b1802099a028c083032617fc04287a30ad602b42fe802500a21b947d287690eda010c16d901d001a166c12a825704b23eac037800b09ee3e2c0a78d9884ab17f412a8b991b9a378212ac635086e12e419c9099038b08141834193810a020c2b587a321560ce405682ed00a21b947d28a950ed21db421982db203a026c2cd8afb0c7212cc01286b31e65014604280830f4615ac0568a1b032617f401281d1038a1b144da85e519ae2a5441e88910eda0b6c006901d0b3609543a7875104ae002c22c85970d860bec1058ffd08060fec31a83ed10460144450440390aa208c4508079098a147212ace0f0b6e12e42408cce838b26d439a890f0015064e04180850ad61e8c05682ed21560ce47078b030016375454f81618b361b1480e4085810615ac63a8193010a071453180830cd2058412a8da30dda004485f87f684ab16fc2288db91b7a34541c58937041e002c32c86c282c3092c0b0865b0cb2002c0718be90bfa17fc0128d15041e29a45df41619f2640a4558908307161d9c27381611b7107160c9808311b60c441a08da3119a3eec2df88cd135211446de8e4d057e002a042c193010615ac4c48255010a0e047a485fd096607143868fa513722334166824b1f76) (q (ReplayFast.packedGroup 6 0x74348806b0cc236447d382ed0dfe30c410c8ba701b60c841fe81388643099c190802485db00bc00e8d911f4e198402882ed003e17fc07083fd0016105c1f081b3085a2d2c0eb8ce8882f00bc028801d05da007c7408691033e1a02176c69100d6099c176800b004a04fc4da42ed8d2201ac003802507721c1c105879f050e1d02035c49f094619f200ec051005e01ac00e82571e821634229801f02622c2438880778d2a1cd200ec0771b1e00bc176807700d6014420b80e10262002c00e84618d2a118200ec01d131d1186035802f00ee18640054417805e014403b875304aa002c1dc81930f2a17041f08a4d0b0a165a176c06b00a200bc17687510b1a105c229801f02620c3c58481710e223322229c025039a0c3c34a8266882f3644176c02f1e7a00bc34a82ec8773183c5f1819285db0bb40358051005e0ee420b860f0326099c74b8be2882f0ee41768fa700a2038409883fd001611640d98b4b06120944017840d1cbe00ba1fec12f0262192a1dcc2ed00d60144017894f0772007c0ea813f04ce26d45f143b9805e01ac028802501c204c4206836b9b3e0cce1b5830e85db00bc03580510bfe099c7db82ed06431c2c0e886c3136a3212176c02f00d601442ff826703263e9c012813f136a002c1ec83e1041606143728fa500a223343bc8fbb0b360c442cb81fb01b6005c14384848417082c103867e850f18b43198768827f0834108867e817b18a4315876880d700bc02884a3093e37fa028c06b005e014432986570caa1d3405e813f001502f6017800b124227dc143405180d600bc02880bd0d221e7c38284b701021d0439c81f30ece18fc31c85950ade0ee483c40bd805e01ac0d380bc849f20f445088551672208a05ec02f0d2a0bb41278257001200bc035805100460084574819b02e20e2c18785870ad61044259876f1c5a18ec05e800c85db1fdc1274287896629a2127c02f00a236440358287049e0bb4372804312023f62176c02f00a236440118ae9156a067a143c7c708ae1c244058d910ece1642028c06b005e0144110c79f0d22335210cc1cb0db61af2028c06b005e01440d3c7a31a8d014601786950432095c028802f034e088433a801f01c21c4418681710cfd088612b816b02da19fc28d8306834f00bc035821900a215ac3b78005049e069c6d1833f04da366c2df84b90cea35dc568843e834f0c4414f8257000a31bc33a801f0e221cd46448361034d0866017869500a200bc6c8894f027e04e6206800a80a300bc34a802f00d6093c028813903a6095c133838306f603841868311043225ec7268da284330d842b5876f053e069e80488df1836222209cc32112590146017869500d6093c0178d9100a204e413382ed00161164012870b16a104e66c8831f201501ae01781390cc201ac3a686570ca62e4c0718921027e166421680230896114a09fc0e309922482035c02f02721a4420b89ff00d60084335406b827e00bc09c8691082e095c330806b06c20b941338f4906f6038414384c309be069c1108da308c20c4412e815d0431088612b8005061a05b483880131ee62b4a10cca591ebe230c455889b10be222471286c70b62144c154839300f6087411083330f7a0ff43d841a7882e01ac7a481390cc2095c017869104ce0dec14384df0986038409f8219061a05c434083fb0c6a19a426586c718a2069a363c8db1135132e1d88c51099508665a58ad30393004c5a4413f882e095c09c8661005e1a4403582190dfe30c40e98ba90f8e0fec35e80db04ce1b14186837b03920c4426184df0d8e04fc3e1877911b7230c29b88aa8f871de41d846c79f321dec461889b0a6e3d7c289463590fa214c6a588c28a3b147445c4417805e04e43488d910c6a1c14040867d0b32105c679463582721984035802f0d22099c1bd838301c20a1c2cc825900160f8472f44538bc6075c0888dc8827304e4229874d005e195c32a800b01c6166424c8e3514262482229c13900d600bc22986350f860ddc46d8695005e137c261802300422ba40b58b4f0822279c24b8e7f07da325c79d8f391ec6286c75686c70bde28e23e3c4570f8d236e22987f784ae3d0401747c78e1224da31ac45304ae1d4c3e180e50b0e18d23e1c06b08a600bc09c802300420e2c0cd8ab08dfb127424c8a508c6b095c2e589191d7213de0e3830c88a701ac09c8d9100ee1d4c229800a827300bc09c874d0ca61f0c46d80e30993435c5514139805e1a5409c41c984ae00bc7d38287004a19d46258cec827301ac09c8257039200bc133837b01c20a1c264851b0cfe05c41868fa51ed11326017826701c20dec7a4825703a60c342648f8908021b02264c7ad005e1da429a84df098638d42288da306b239fc1fd857109ee132c48184c90b5e18d2334c84b10be3f743e342879f4e0a1a09cc06b005e04e41bd825504cd04e609c82558d2a00ba09cc1c900d600bc1338255129e36440708fa7027216641f08d9e84ab038418f800b09ce0952133c193134a24e433f42559f4e164c2cc8b4b08ea11642f1800b021e09645df8a32839300bc334802f0d2a01ac017825504ae3d040e4851b0cfe26941bd80e104cd146e10b871084cf00bc035825504ae3d240c58171061a0d0447941c984ae39ec0e481d30f1e0c3406d890a84ab01dc6c780770ea62ad418085930b32) (ReplayFast.packedGroup 6 0xc446904ab19982019c3c28cb915470fdc2874a9f9a8209ca22ec865109220c458988168103020422e4a6d8e9e1d441f54a5980b2002a526c40b0812183a522c4830bb9290e20484369473131c262889c946712e421b8a1b93ee18ea258c411096210e2509c61d0ef9280e003809e93cf1e2423e864293a7125c2518640818f01a416c85691d32031a477c22f040a082418348dd86961e5c3c545d58f2a1e2c3c485d5197122fe12582751b4a01a40fb80168d13281c391878e8cd71e646be411b8d12150c47741198236046414042b39196233433588bf056623a446e42b38b8e136447482b31f8a1d5c2a88b6e85670acc5dc466b8cd6274c2e0879d136217ec4edc89111422f1c67d49d38f3a170461c48bf917e23245c088dd91722a0c44848bf8b8e136445f868705662ee430384130a9a40ac0b48a0301a60fcc5e942b390aa0acc5e390a9104522fe42a866b0eb20a7c15385c70eae14d44b580d3193a3c747a184810e1e07dc4df883c8cd719ac47489d28e6b1814209894e8ceb21e429c88768cd719ac33a88dd112e221442d82ad184e33ec45f85fb114d19d65c089d28cd719d44668c9d0cd618bc3d7466b8b8e19aa33ac735119a16f426c8675219619843c6896b19fe3ae42b18931190119d62ff85fd0b7a1364785862f18763c743508dbd07e60fdc75c870f0f1e07dc33a800a93a721544658e8b10fd1cd646687af0e69247e42588190482247a36dc6db16ba1cea4dac2c71031263e3678cf692f71d2c4e9827e92cb10943414939991e103473f492f9ee641c248fc91f10f11a7e34f889e925b03845104903a182206c2a188208f9305c40cf471b83961afa101c7c10f7a1ee43e4807b04051b2632b88668d8f092404486c684471b24111871a8f931f243d8807b18d124065c088c891ef22442a188b88d1322ec34488be91db38d478a44ed89da217a0ddc8630376226a334c78d0cd21e22438c00710e123ae750875891b712d439e487181be009224cc4990b310a6e349829a8fff083418347f788023a4a3f5c8eb11da211224cc49907c228823e3c24b0afd1cd62e390cb0f121e3439a81f90dd11f0e8358cb91d251d9e20683ea8e6b13641fb84771c7a165a37bc4d90b26318c67e46c785960a5a337c5630ffd19ae3c4878d219619a657886f68cc332dc3c640df81be2882162c2c50eb5192e030863584960ea419e81e9061918c61f08b828b0f237c2c388848c5b19543a94629995e36c230cc2510afd16560ab8107021614222c6c56909b236dc03382d9216a15a416c88f700861dba2c3c82910b622fc71c88708b0b15a416e4523996a25aa265c4d90b8e432c3c68cb51ad61432264c7950ed1118604083e10325114e7778866882f21944318f6f1092299440b428794da21da09cc70b0d8501de858815680a33eb41c9401d805e014400e86550cae194c03b80e102620daa03bc02f00ee1a4414387cd02720a1c03b8661005e1a4400e86530cae19543a78051082e18145c980250702397220bc60f03aa002c24a84a301c635bc199842d045e3444200873c87fb06743414287805e01dc348801d0cae1d340288139050e1e844a8876b0ed22e4c1fe86050a4a1faa1fec60f03aa067c74f4287827201dc330802f0d22007432986570caa1d3c3a680511726038c1dc80230e0e07545df83fd082e1a0c4d28286882f14a4291804704de1dba1fec1c916963eba058c74d08261564562852f0ede02c40064139805e088403bc02f003a194c32b86550e9e01dc09c837705a21bc400580e3066504e6017869500ee00bc00e86530cae19543a7805107fa181409c800b0a462fd40718769148a1dba1fec3fd005e007432b80510c1e075424f84a3033e1a0a1fec02f0d2a007402885fd00ee19bc3d185fb005e195c32a874d18021dac3b4896f013a1fac0054077805e1a5403b43b987160cca12cc9311b7901de017805100ee0ee424f8258877300bc00e86530cae19540288139004612540058a131add04e609c89a50a361a0a09cc139004a1a0c0058287841a26d209ccfeb042226d40054077805e014400e8287017a17f432986570caa1d3c2b587690ede1e54005802501c636f45df8c3b08ba10fc6cd81c8803b0144017801d00ee1a4433087a1027217fc30383b90ea225643b58b3305b60c4452c83fc8773014409c802f00ee1a4409880e1003e2ad41dc86ff1612340a1dcc02f00ee04e400f805101c204c455a83b91c420daa1fec90311350dae00f836a87731a44004819f07631034340432193fe009212cc4130c1d01de028813901c204c403b8b091b2200bc34a80510272181c00e813101c201dc58480ad0bfe04bc190800b04b2011c5998e0f00920c4422881b30b361df444d88ab0d8e294a190c07708b2014409c802f003a04c40d980e1003e103434083eb08fe0ce47f18dba80ef014409c8131005e0c8400f80210e22095c03b432188c200ba176c1e703ad04e6017869500a200bc035802504ce04fc09c87511dc104e60178f3d005e01440358267004a04fc4da820b0326007400583b907c21e8c09c83c50c621da209cc01d067216fc2cb82fb0ea50076028802f003a1a44330806b0272002412b89ff004a17fc30380e102622ccc1878b09062205c434083fb05da130c52c86c707610bb67d38b4b0392290a09cc02f00a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92c1a08daf061a04a44d18275117e35c42408a318aca25aa4d1c24b061a04a41668d9b0ec61d9457b838b1e52008c7da89a30e9a135c33f8db49347141c28484810e1d071e09d87ed13721e4c1258341002a004436f81ed117e254416684d90ea62e4c531413b93721e4c3cb879500b2092c1a08a411aa628c457285db0bb207a40e3800d04e609e409d800b059a1d9427d89a30ea600841f28d4c946324bc0b681e913f201b46a849b986821e3451889b91483171c00e4a3186821e2c3c68483049600144fc8b2f002e32a401b8e9493f300440878d5093730d043c5878d0906092c6a981ed15ca005c497810f02da354202cc24b06820b6413a80631b1a007402c8a9f12a1268e12580e7177e0e2c54b495184960d044a8499184960d0413982751322350403489519d7e36ba4a2cbc11b61247e3b18765087d01de6cb855d00ee02342158530917b0d443c548758abe32c2434cadb122e2d22424c19114ed16262f78588903b159459b48118ad6204240bc2a119b9204634b8cb0901301940a680be8fe712e45c247cf8ba214223e3c4bf086d1eee3cd8b42899f133c62647b18f5a1f42396c52b0a5e181c3028c9f004a28145df464d8a1611fc56a41af9186184c455882d0a7e06ba313c5530a53104c29844f38b9e2c12257c4131c5a2b141ee8b830d0216cc10a866688db266c03481de88d714a409781928843092416b8df512d2066c22941bb836e0b340dd43ef9aba0efa1ccc249049a28145f18b9080ef0b641248a8f1826048c03b43239ce21a0211ec74f1b460ea4387830d177e1abc59541e5989231840458ef8827711fc13c8f730a0a177207ccdb500422f0431c86410216054a02ac4a1087901367598508801f1004088865908fe0f6c5ca80168003131c690877909de079407c846d0f7a1eec00787cf0fe62024000805504be0134326874a800300041f7404d89de11b4026823d0f6103c609d80f1073108862b086a0814b1dd40db82d9059a0294110869112a211ac40e84210646228443f88230b122152210c2d9059a197c2f2807f0bd617bc55784f3113a2604432824b1f4e3d043298655001612bc19e84208beb00442ef4323836e0b343ba846b0aca268c6cd82d904421a4453e8aaf0826255c6bd84b50e5a1a0c0978da7134a18343e383228a4b2d2c41144af90222a2a191c0a50d22254480c41b7864628c411081b70d22254405284af1f1e17bc1108a31036e3d7c3488951014a4344257c1b7101e12bc110801d0ab22f120dbc69112a2088405284af036e14d41918ab317f90c8e2ac84ae836f2acc40e869112a202942578535101e0c8c40c81b710ed0c8e11080a5101e1494288832310d22052191c69112a208840528a31095e14d440785f50492188409e881b1302205c3138657033638ac19146278492219c0248a408beb20b44618a7911111496288827d137106be4168889035e217a052c0a5059a203c5598221014a0b345188b13003a092434889b712a217d413485250c0e315c14c45f58d2208842cd80a5059a09245188b13003a25448378aef0b25114e433803508a509a612482cd03aa2b7c6fa89830336068c0038b86835f3d7c2fa40a58b3606ec69f869112a2189c257829f05b221d4134882d1112217c424813d06d222ac29f8079072e02940d7828484d3189c43a84af05b21a444a882210b4222f41348bc510a2227440f887b0b1314fc2fa42698b3606ec31384af09b21424283806104d20fcc2c445f38caa17ca45ec59b0376189c25782d9109121d63488bf490932b540308d7a8c4f15940dd45f59636375a2f9c3d913f106ee0dd846b0ab2347a235c6910376365c1108951103a212458988750d22254443f86911b2e208c3488d9716ee0884589813d08d621345ed85450c4111ae44881e386d204f42a28de70ef21884313839708d6078c2f985f51bda1ef243ac82d1112226c45b813d0a8a34ba424c69112a208840dd8d97003a4354416888910be21d41558a3d128a301240ec2211171105e559881c837706ec5598822837706ec00e884904422c4c3488951178a028420b828710d3028479d8a789093092c3c98d8106821e2c4cd8f73020a22f220bc22101423cec0dd801d14722f1442441bb84421a444a88c0115663cec0dd902314622f1414f8823082e212644f869f94be214a20bc823178a3cec5cb841710ca297c42444179e76247c5e288a114be213409e8a5f1be621420ddc69112a208846008ab303761a7c20b88171032331c416469f8d2225441108ab309db1a7c4344417a1a606ec2f78417050e29942764c019472408c44884c521a52e8e2fb8c9495ef0c3418381291a2928e657b8a3911152e5e5cb8ba2968b264c5a2828495ef28e457b4bfd903a227c53c887897f704f46974bf58ed21e7c45c4beb995a38c41844be98ba21982233cda307ee1852198c7790efa119c078833097b7214c2f58850974f166c8364b91825e14aa5c7cbbf07712d865b0885296e72efc1c54b61905e20544258c5b10912d7641d887d10a624ce1b4893289ef095c27b4b4b80f214fc6964b498f1a1b7c5714b3f8a1610fc3a684d709ba1cb464483e2966f1e844cc4b138c3a22dc461859d11352c1e41e88af08ca22e257dc79515b71e2c3c4834315c5193632686d2847b08f4369864f0e952b4e200815e959b) (ReplayFast.packedGroup 6 0x2df2586cb0d177e05dc6ce49ad893e04bc012407784920b4c6098e1d135a01da58dc005149e32242508710960f1e543c44b058246048414e4adb8ad61eb2562c82910b6229c03c853b1a612a763be87038b4a22ba02cc02100b10e1636b838511991c06125830c870b1b5c59886ab0e061c040128a8b153a04a435686c5158a0e14186824b1f652b161bd8ac510d61b14709883c958b1b143bc8123026204a42cd81131f1234f40348b12953b2334562838306fe1b144308a9d16792b161bf86c520422a76091813102521b143bc859b02263e2469e80690c392a2e3628f6894f71d3453bc6bd093a1b024b8c971049629ec53b86530ea6135c271867303a6440c13a82cd089129ee125802303a22efc1838381042e327c53d827904ea2a5c64587531516060c4a986590a9e00545e1801d08b52a5e3a684e109be2a3e35e86c308ee116a545c0230496322c3a9852f0306254c32c8df1002a116c5e14a7b84962efc01b910309ae2e2c58f4a77849629ec13982751a820c1c186812914ee009253dc97104960b342248d4103a609e427187530cb2002c4d98037061229ec012813118b929ee010838a94ef00dc080910301ce135c2a7860521d239da4b8c24b169e0cd416b8d4104ea0c1c40f830d06ee0de40129103193e135c4b844e389c613840054a6594fe3cea52fc47f0a15292e1c08d1892c30b6c4b0434f859a2bbc013907504d20d3a519c02100460e22512c01d178926e653d881288930c3418381290715059e5ff85770b5a059c30f80d1091211224d1cb0710452646578878a931b1724017496f86123f1c0828016924300bc4498a110b36039479248d386760c1a413c5bd14111c2e12482cd1b56007c09681a11be9055685881548ce7074c85146498c92234a2e9c40d07e610d20ccc65703322eb433f45278caa10642958601096714bc235852a8733048431d42fd80d2174c28440978a6a3f6c49089030732232c27184e10ea225ac34380970a6227743018025175638a410b829d2081025e29a8fdb1242240c1cc88cb0e9a1384271800b12d61a4c4c8800d0d0e137c3a885270966066c0b8816b0ce6025c4a8802102420b84519870b07f2116c21b86c3094e3e9438c88270a8e0bf2413c6f3104d12ce1cc85270a6a3f6c490890311961d3427084e312d61a4c00686870ea21a144c6809712de3d6c16484b3052a10dc1fc89f71fd228ca4b7cefb001a25bc24b8759004a146c14f86f0932320a42a3889692df10dc4fb896f184926367ed8095208125be1fc89f7090228cc3c781211ded1c2e1a5879d13621e2c77987f715c50e664818fdb124214d4297852b025e18044b780251726025c1cc874918fa1a1c349870b0a363f5c378490392063b0a4b7c8cb12de3f6c29a89210a5e024c5d88a9a92df14d4490800712d70034716495383ee060a3a4c06b03250e661cc874892a31d446b3492188263f6a45fcc23117121465368272903f0dec18347f986f600923f6c74f0caa195c52c89e88f8719fc57487108e931d441268be30a5d1d163cb896e8dcf120428640d781ae165a34fc33906f60f12325c4bf0c7d18a62088ba089f7194c64944dd83ce08c2245d0471e5e165a1c6c2cb182508f60b5819e846b11fc08885de838f022c4ab413b8f1a175c59740618e92228202ecae509f63b0201ec2d712c100d62408506804f0d0412589b90f2a1e5c3c9813b000a009c32f81c7006a1374030803d04ea35441668d9b0ec61d9400a850b0c960374314805980460e2a01ac1c713720f8c09d80050f2e1e5402c824b06821a7c02491030076017401a830d177e0e34373801712161fb423a847b0ea61ad411a823d07162ccc62e423d80b226e43ca813b07c6009c34f803b000a440c1c6865f21d108d65e286091e7628e4245823d173608d44a984a4871b092c1a0830d071a00443734027804e092c09d84e30ea60f8c00289b90f2a01641a0803d0d3e0124881805d061a1b9c1c6890b0ca61fb44128893117622c42cd854514951b9e00a81ed0bba1fb234fc3e3027600144dc879504960d046a88015002217743e1403d838e04ec27183e313721e5c3ca824b06820184545854f070e41d46a0838b061a008c01e8dc0804f009c450448b913a227c5e2848a8b630b3413a448b9e76222c202c59d17f9009e4dc879507c604ec3c9805906822fcc0e38361004d0f8e09d8007000a007426c8a41124236f483186e71875071e09d800504960d044c680371bb23542013cbc5004e071c125806104ea0b3445c90e7116620a442d853f1539071e79d88b91472092c17281c7103e22346838851059a0f8a0e3c5130e8a16c42ce8e3f02ce15e42bb848b01a20f443ed87f9080904ee02c824b0682071c09d83e384e6289413a423d978a28e479d869f047a0f8a34fc69f10410f8e446884d161e34c211ec23d10a21674529423d9a0e208a09dc9b9038e007409d87ed0f261e5c02c824b06820b346cd87630eca22fc13c90712206004c0088af1061a2efc11e86ad03a6067c3a9867f001613841ee83e2917f092c1a081f71a82060c6d7830d15ee2544004816f0252004c578838b0d86008c22d41c7838e04ec3f689b90f26092c1a088bf0aca25ac00b86e900d2074c6a8496b93720164240847d12d600344c88763087d22fe4dc81c702761fb43c987970f2a)) (q (ReplayFast.packedGroup 6 0x1b4225875317260d3483a82691cda440c33c88ed0b310d3601c80d3008e00bc2e081990699112e3a7824d1af209242068322883f00e42e08522869f066401c85cb0b822464069801d13de1e5c4b181f321ee09561e483c1024635520ccc0390b8206620ecc75109ca139c565892e8073011c069801d007207643ca856f0eda271c16d866883b300e40ccc0d3005e00745598f8480db011c069802f0d2a137c63f80b10e6900e60698039033201b43ca81d9000e35e412a80d3008e00bc1a6cb43112109560038005003a0b342298983129239944d541d980da1e54291406d8f121e340fc803909ce2bb402380d3005e273437481b3090211f43e8806c833300e427380d3005e27bc3cb878d15da00344b18931090211f40d98a7d00db29a46a3860e8073034c0178695008e034c0178b930072007403689ef15e22ae43a984e500161e5c3c6896308fa2bfc1a689b118de25640cc81d902f6062c12a802520a206c422e4255804201ac86c40818f2a351a036c0d3003a011c03689d10cd101b6023806d00262bc4835406d8072034c017801d157201b400584e50c5901b601c80d3003a2ae4036800d005e3d04760801701021e343c78275090211f448f408181a601b40178039003a2ae47a08ec1002e1a5402380d3005e007455c865715fe02042408b071e760d3c5cb889109da112c12a802100d6295a12ac94f0e220fec20f867f142a1dbc0c5829f04a9112e00f81d514ad0206069802f003a2ae432b8aff010211f43c190ff0ed21dac5cb829f04da0664766817b031609546a380d3003a003444884ed0a6a28a450a4081808e034c017801d1572195c57f800d160e121479d834f172e224427680810ede0a7c13681991d9a05ec0c5844b0042125452b444b929e0fec50a8255909e264c4324081884a12c44a74039808e034c01782550102112c226800b0cae253c1fd8039160e1e3c00e89ef15c235e457f8f3b1e82130c28e425581a6095201cc04701a600bc23b80810dd22bc40fc878d0f2a1d8c01c852381a60f8e00e8f8481030f8c3188b9d0101132e20c8b8287c7127438890e3003e2e4c23040d381a628c47418c3681a7171c072887f118e034c071c0471191034e2b282590f2a171c07283e309b2011c28380d31e3a036c0708c6302ae038c2658a6305a61dbc21880c489970f8c2e384d90a0e3c740698c6301c602ac11288c50d161dbc02186c51ee9038e2e384d90a0e3c740718f3d190d0966520801d0a461e342b48eb904b2132a32fc65f106631941b488488c3b187450748718da22c623fdc87710fa1ecc40c479389c6073c54b470798e6225231bcb8d1e7e20ca2c1c4451d6914662b087fb0ed9011e34b8046875f0a5c14a8b87000a06821d1c8b1098e224a12dc8af098e2242105ca070ba22b3c3e742079142018426688ae835316740d440478f26011c6c089c119b63e12025c021003e1c52023c04b0dae1b8c48c8a8115ca096c4cd810508021e4c0238707075e081c7aa8a390e95081e11b8ad711de0c241d1876a808f012c36b86e313fa24645408ae51472096c393899b021e04142cd879317e2347c0dd8c0d0c6e08bc103820b0d061d343a78655173a0fec0238a6f00ea14642c14637978a28e416d858314160b4441788530fb21ecc4264583906e222c2c1889e82ef04146b2830902ee075a12dc04b0c6e0ebc38386d71eaa1e4c3b4876b0dc62b944cd810b12321b842ac85711472003416e825b21321a7c01284b50e8212843a58439046e36fc6e989f68e0f012c36b83af0f261b8c572891913fa2f544d188908c6f012c36b86e30802266c08287930ed61c1c43883af0ed2043c0858ae5123227f43708559147206245e286090c6e24842068425083e1d044fa8ef90cee19ec0ec8133127205ec047c08f00152486665892117421a0c5c1874d173a0a3c02349218e4a3be473f81331b7e0a3c34046378a6a0a2c49087250c6e0fec73f8dbf0d0124864b2874090e309441848383061a34441458ef902f219fa383c3af0f261dac3b4804b1336042c2008c5505ba0f142ac8361049d18de28988a0875f1e4c3b4804b0dc62b9448c86d70802266c0dd8f550ab228e45168f7313f205bc70a42899242209212dcf551bf905ce63688ae80971c1c3c987890f1604443b58769075e0a7c00b8cb912c63ae40f887430c6e15642b88565084a2cdc025868110e205cc3a98d91149e0b720b9c28902e6096a438c18b10022e5c5a28b608e0f1e4c3c4878b02221d343b483af002e32e44b181f10e861cec5a086370aca370c2128b37009630c477c87071726320c43843af8f261dac00a90fd08f60ebc6fd4bdb8ab21a542098c7f094612ca5e1c1510f4a0f225d6cea10ead0ed639e83b50e7125be241840112dd08c62b6863a838b09441df81c503ce0c1a0e2c251038a08c25cacb9515c52eae2cd8a66973715b48224b95869a393a5c8c22b1e412d3e0a8856d0c8528d62e88a3486470c8c33e41b586ca06d25a4c2af123912b61a5879d0f21122624484ac9687208c34a88b910aa341c450855908262c7e0068944948b1e34522878a93230d4c4c848dd8f2e0d2c3fa88dd165e1b7c58f45d59afe04ec20085d4928b25146d8852b0a6200847444b3d85ae34a259bc78918161e2a599ce810c1d2cae1e183c9041208c258fc10f05ae) (ReplayFast.packedGroup 6 0x19e44d28267028e0e0c817863a89cf1e7c27344398fbe22843ba8163192222e45a388ca87f30fec3ef88a10eea058c41183f90e861f7c45088b90a7e2dd40db883d1dc621ac21c8f47164222bc26c8f3d19e62ccc51044399a7222421fcc00d10462dd436284bf0872179c46589e10ad61e7c4bb80251976049479183f888732dd400688230fbe22843ba816308721d0e37d88ca8bcf1f7c45087750a2b058c37d4439897e15ac3cf89770bcd0a3e3ef88a10eea058c5ba86930d8a0a3c1fd8411081a10e4411800d1a861bec46581b7107a14544f0856b097e1e7c4bb89ad0bcf32ec4fb86388a2b01d445088b9217a14fc771886b0c9622bc2f384cd0a29192e00e84d9144110e6044832120850d765a388b8851f01d43ef88a10eea058c5ba86930d8a293c21c8089024204b4097808f1046003432a8681051e244c1ae88b90a7e34c43ad88af1196203c1f1435d8d2612fc6a487a507e20f0c3258743145a07c419c835c9227208c03a88a116ea1a4c489881110ea232c520ccfb1121244e3ba8b75117214fc698875b115e232c1a683e288732dd43498a4f0d8a3be45d0868317061d3c4a7819d051e0a4c82190590d9200940068333107a285425a8439087a1cf4489887f045e00546df887509fe22e46618a3196d6283a489c7a51f0d1f7e5ba86930826293c3ef809512251f7e3ba8b750d26104c52784e302c6255c29788910aa615643ef88b887570eac39e41b7859a06da2d9c2d7036101be42a806f11222dd445c87a11fca1f444118d07114101be2d988f316ea00343d086c51d0e1a5c25f881100de128439c48f38eaa23cc2c58b7492d73f945ba48f39196231442a896b03220b6c16c88f292d7232c1ab8b7487c700bc0dd83e291b71b145ba872b02921e9446d87430c8608b473748db897e2dd2395c7a51df234cc39545b396ea1e946a3452188261b145ba88db0c4e2dd42d9874d13b2138c19084e10a223acc290808b12d516ce3628b7511b616ca489cef90996024a46dc7a50c02180c395cef9004a08ac39d46cd918e1b3448941639f4a0a7c5188a4114ca29a446582b110aa09240b18ad91df21cac4b486f1052a00940cd90430caa18a2395cfa502c628c453488cb056221545208a6504922b6477c86c51dfa28545208a6911960ac442a8a6502c63bf47d28a3104922b6477c86c507561a4c46d439d811a066c2718c4882c7299453488cb056221541248a4114620a7c7d286c514de039c70e816302d62ab470e80e702c605ac525808d04921cac1ce82728e571cac4584a6f914229bc5348bad119529be14f8a31148223345328a6911960ac442a82490a6a14e44488cbf00ce0c4449f83f70a1e166c3be4a69948228c47f28fa494cb28c45208fa5107a0af47f288ca94af092480b4a4b9dfa039a520ca31053e3e9443f82c306ae232a518c823058221fc518885510460b1c4658fcb1f4928c61578822945b1e9449f83c30782053c1168016942b1a4c25a8738824f28540938004942b41640938006941738ac14a4a078d2a2a4453949fd8ab21f4420987a3163d25de2b08c0e8e6b194c39a43678ac225da09bc367026e0e5a4fcc2cd0492066c14a894913eb04b404c49ef8ac2303c25749d58c1640ea4e8c5691c01271e253862481a71a5426f80d28adf15bc4e349b18826137c2fd852a8a3b14745698d7e93570b341a649618ae225824d1c5690edd25160a882cf078d18ce29c8864895f156400687d114fa1a5420989b708762514257863309ae391a4b2c6030116189a000c0011a3925661f98506929f195432b89b2927304bc77d49318aae2862497c0d90ea51cb626f872c9243323c5af491f89d6299213ec27d180917ce00485f2834735e40d1448b8ea2122a346c68d157d0dae06e836a91db138c5e948d19b223fda293c4e10a4d19ae2e8866a8fd3138c3f448b389b22bba1c6c2511495039e124838c81b3136c614400b81b2002a06ec0dd0015024e049800a80b7016c005403b8076002a01bc03700150106020800a800f001c0734005800a039a04cc0050131027e002809e9163103c2ad85308f2728cc1c482170f2522766e2889c81ff042407f867290f7048c089409b90f6131c43b403f807e026a436cb7710320abc425419591360654431484996c62e2c005481590da23420dac22503690ffe42f83ff1155082610483c89003225c56288b28ec73adc09c47359002323400544ed89da3152388ccf5102508c60a882308e1f154c4ee466986ee0cec711878b09060f0c1e0810b03e6005a31bc74f053205d46d54209878608246ae4631818e005a316c067074d119e1258467197d10ae12882d30ae202341c68f4913ba2b0a061c4d7011a0b4c12888fb018610ac64c45238a3a0d0c48b8ae50f1114763c685db165d13b664b87ac818b0d4c5be40c3852e031406190db00ca055a273c2d30ae21a543b940878d2a312406980871725139634a841313a9099e098826688ef1a5422ec4130162293c27180d2883f136474d85070a123c741fb870e869f019c666434d8aca2b0a15bc90710fd09a63a78abd1725076677c8682833318dc40a882f056e212a06fcf6d0b7a430a036c4d900da16647f08f0c81a72f6c4d3406d89ce001c01080de8073034c01786950332003406980391232107c1a881d9069e1704023802f003a))) (q (q (ReplayFast.packedGroup 6 0xc3c30c8318826f1a5c4db822880ab02845ba80f711961a5c08a887f00aa22442b280f90f3e22e409e8137043a17942f588af037a26dc41e82299a1622d20dec0f711962dd402a889101f21e7c45c80a1022a21fc09e8137043a17ac45785e50aca06f210ec0f7119615945ba86970ede0a7c45c811510fe18842cd87770b422b546c988af043a1ea41ca421d8aca26dc8614137822a21fc07b88cb16ea015444880f90f3e22e409e88a1026e271c07b88cb16ea015444880f90f3e22e408a887f1142162442a86970aca26dc41e83270142003400c86c5087a36d4250873d0436201207cc0f711962dd42b2899880ab02845ba80f711961a5c00c86c501f2156410e879f097e278439c800d00aa1c5210ec0f71196045443f801909d600bc45785a517f622e207cc11510fe03dc465801909d600bc45785a516ea22842fb80f90f3e29e445c40f99142045443f80f711960064275802f01422dd434b80f911721874683883d21fe215207cc697097e15ac00680f88003169400041d98c02358a0e3c6031c4d06de1658cbe8283010c7b6413796ea1e7c7a34115822a20f43ba80f711962dd43d0806f0d2e3f9453f87cd1046228442a816300f20a0a08ac11501ee232c5ba82d70aca1dc208ac11501ee232c09b82d71122006401788af098e16945ba87a11eaa3f9448f8516826f20f407b88cb16ea045445c869701ee232c00c802f115e22445ba87a11eaa131c2d2877d0e96119411c825f0fb2347429a8772822b045407b896b1195045607b88cb00322dd43d086c5001a1a5c25f89e10ad6391439c8bc10e2903de00c8ea10eea058c3ac40b98b562c9a037c8c5003302e400c88cb01ee21fc0378b750032207446540f7817221548038b7500320294465401983b221fc05c8855055a1ea400c832b0efa03dc1ca401983b202e43d481c7117221fc42a82ad16ea1b1447a8e8b0a6a1a1c08a80190df6291c45088910516180455740198032071c0ec887f0172215415681b71b961edc3f08141043a0e5a08acb75051e045477c81d910fe02e43d48855055a06dc6e587b70fc23a2c34381c711721b1425f873d043604dc1cb8bbd0726433408c886b0622378c11b818b1d3e009411488ee851f076443f80b90f52215415681b71b961edc3f087bd1d161a1c47a8535038e22e45ba86c50d9a121c14588a10a7215042fc8891104605041ca8f090eee20f40c68fe7118e134445785830aed0a2e25f852708262c9414586031df2362c012428b897e0a2c3138aaf1df2048450d428b9d4631820e3c1d910fe02e442a88f516ea152429e85430756208c4508891038e3be20ecc1d9051622e414785490a7a150c41188a1038e2242145c7750516058c3ad85350a42236c153c8a10a722242147c77506b9076614580b916ea1b1477c872b03b221ac147802507f22284153883d096a285474f873d077608f44df43f9851e00945ba8ef9051602e420d89d90d06195c0cf428f96ea3be4362828b0e5622e41d5828f115e08ac39e84a71c3d0eae5ba85490a7a150c41188a11b1222420ecc0b910aa09043628b7505161cac77c836d03b222841d5875b147a25ec29a8075098630821d5c77502c50a3e05c86c516ea0a2c395828f10d60764450877510aa0db477c84130d06062c0b1899283b31dd40ec435d82c61d6a147c6c516ea0a2c77c828f06f2009425a83ab14290a3e3628b7505161cac77c80b907f220f415388a109960a3c6cf8309067212ec1da42a790aa0a9c1ae43f98d8a2dd4145872b1df202e4125833512120c1c06d828f07f2008c6dd8e9e87f30094307822b03861acc39e847b002d0a3e77c84cb19e6195c4ec832085171a4c5ba426581c224220dbc6cb118d02e65ba86c50eea1a4c0b187df114202e401080230e0a18a420884b514a22e0c3a6873d036e232c132872b10fe08bc0f78cfb0df62244411805b0c5a2714685883c84cb1dd446581d982c60d720dbcb7501721c1425a84110d8a285434981b703b21e84648883d117221fc0068d1b087a06762b2889081730a3c3ef88a116ea1a4c05c8655081a064c0ce81b703b222e47a381b110d609441c1829705a60b44411887f18a214fc09e88910c4a159425385d283b32044273800c833b1dd43ef88a102c6232c0ce8823168e22e43ba8b750d261f7c4508163097e15b42e98a40833b1dd40ce88ca81732dd4349826501723be41fe8024817302e400688230fbe22845ba869303b220f414583f91196150421c8d4910ea0fb44c2889088731f2c45c43f996ea20447c3428b96ea1a4c527838306d507663ba8b75036e232c05c8823033b1f7c28a88a081732dd43498a4f191e02e452c82cb10cd02e65ba828f03b21a4c5278c8f0fbe228441e828b052e0a7416782d3033a232c01283f9097e15b40a3843d01723f543ba89270b3618ec2ff812b115e407c69080d911210fe643f89e311710a2e77e86791f09076664781d91e920a5a0ecc693149e323c0ec829d033a0dac01241d985160e0c0ec4265991e0a3c3ba816316ea1a4c36283f9087212fc2f382cb059e20f433c8af3053a067433d80250e7a086c11781e703e2099406e830a84cb21fc1328d128cf32dd42b684bf0d261b143a183830cf11d0e77c8e55004919e60a38131174e18ea2f3cb75191e10e42b684bf051e1a4c14b82991dfa) (ReplayFast.packedGroup 6 0x3ac22c3c24906963dc229dc7bf024d07ae0f58ae28a270fcc28544f58ca61064342852b127214ba18ec2491b650aee3298cea84cf0b545e14201802e39bc4ca41dd88b2367a0d6c703112105f624d86be81e701ac133401b99ea03cc43f801b035a25dc2b0831d047631ec7f282bb1286098c02486a1115e077442a8af506da05f481841dd8c9223120becc7b1fca0aec131802b01de05f463c87b90b521f9c3bf86cb03ba080413f41ad835a31ac44841ad89ea06b40d3802e89eb03cc43f41ad915e06b444843958ede2f9c28443658ca60e52079c4f50e2e283c1b289bd01e6241c237823b0faa1f1440386d30d36006227ac36504ba0b94601905c89cf1e745ee44a984561e940a88bc3078e100477f4489802a00442f0442f89c62722216c3f31c02142a215cd9111a230ec2cb4421885a10ba1ffc4a90bd2187a196c56706590cc61248f708557431c3c440d79b22044408680d708b2407a145c5bd01c217fc504425b8012196c2d841e39b2233cc2cb90bb07250216038825b0f5a0214589828b0ab22a144d088cd10fe224445c8855104621b40f1428b84b60214589828b07fe012415588cc8517021412d8b1300e221fc45c88a1119a21541ff858920321df4024882304960c4416c8274810b01c412d87ad005e007434a8ab30fa2139c042858684b701c412d86951566139c257828b10020074341886a8517096c55984af00e21a542738085112205ce0b9882310aa33444504085851621b400e886b172e021418b80508517226c444882d10be22ac03c853b1a6222dc51b828a84b7184c038802f10fe224419888c9079a23346f3898f115e23147d6825b0b4a1a2c438871f091215da1e6c6f511890cc6464802f02e62334462889100e221fc01786f5115e1694345833110aa0aa40c88a270e8e41a2198c87f130221ac017842b153a1de418889711f490c6e70387931be901c666980710d0e1a54017851311222c4c21085bb117e2334464802f071e097445788c504b61bd43be8311073e01240c7898f0af215dc18d84f506620f3406545bb8ab222e43a78751049209341258d791ca62154435840b0a5e233403a812f0c1a28f44e78ba502c5144e1a5879711ba2644522442180e21a5401783ff009200bc58986cd178a28e416b8403073e2df413d874f03ee350436084410aee22ba201c311142623321ffc891114222e429b851280e30b5c4af876f0a6a15c4038802f104628e41ff82490c4a37d4313898287ff2f142dd88a080e30b5c3b7857112be1bec3a2844b00e21c242108f5d0ca60b5c3b7853507fe18e4703868107f6100a210cefd08410ffe5898a390a2601241cf83110efa0ffa289cb13147213c444840718896194c16b876f0ae214d44af87450cfa19fc1fd8e0700e218e40248a39178a2c4c28984f111151bee3a28f4c8d9b3e94589901c8d67225c44a888d1542223a042c02f010a0a1a341c829110a216c51b88a68cf3212c6038880817f108c05f465f95ba14dc1f6861f1a0a3252001cadd0a6e16b400146399b221d4a31bc251167e10fc63184b517d60e345dd46279c0e114a312c2d706fe189c72c86248c4f092416b82991b56381c0b5856514760e844cf46258132068a30ec4db0a12141c032890b1a4d0aae155877c8c33016c28445ab956a09445c580d903a616c453d85aa826f0b3412489f9026d17e609480048bcf092c42481d3122a19ca2d8c6bd0d82127422d45ab83921552189cc7710d6232414f887f12b621fc189883c8b070c1c57b8449042619fa2aacf49060d1526011801f0c2106960d288ba8a7b227c42988ad08f220ea290c2d31345146616d89a28a2f1d3c32b865520761b2228ac3fb0e590ef63a684e30cfa19fc20d83bc89cf26dc56d90fe89a30b5c40742218442132e32a8657207502de2b087950eda17445f485b50a32143c05b8eb888f3133453a434f8ac2338a063c2d90ad2031c1a743fd84a216dc1fe443991ce1d621fec4d9156a32348018cf3071a165c66180251cca2aea1fcc251011a304c6d5863703a63d24458893509361b0a1ddc79510d10eae2aa84e11c8e14bc30190e485570c4415543958dfe1af21c9c393177e164c2cb849b00490e4e070892286bb1d44283432d85aa2d62195cc6317d50c6667a886a8443007426c8752810b21e42f7887d154a17942f7887d010a21844258ddd053e0b6467c8818810b092c00e822109b216f47b688271e82021401b42ad827e392439e42ab849216c2147c5a106590a2e00e886a845320fc421868b04510a167008e1b11d90a0e26b855513ad097e086830a845320cc41f882f0552197a10ec0171cde18e423c8506837b085c81240b7816e279a09bc75310ce254401d8eeb1b5104566378ca081f3155454a40f78ca6094455a8ced01b219440e986fd1e9200947958af280df19540494055920e006607b88cb00320154479882280ab015407b88cb022a21fc0378b75026e21543d482ab037a224407c879f117214fc4508191118e0a144cb807512a906f602a80f711962dd42a2853b11723a1c450413780aa14d45ba80f711961a5c00c86c5026e22442a288b90f3e12fc4f087730e72329c38a84a1102104de08a887f16ea03dc465869700aa14d44db883d014203e43cf88b9036214fc43588a11462094434b89b7083e04dc7f683810386)) (q (ReplayFast.packedGroup 6 0xac4054893f097202bc1db847f153610d2057c4130c02073429780af0e9e1c0a057ca9b096502a604f80450386104c4b282b1015207340578a9b089502be0e1809f0ab6104c29782d5015d07363a68a9b0e9102be13a894f0ea502a620989650ab626c416a80a702a2394c2958ea309c609cc1a48181000a35046f7830d0d0a0fbc6788efb0a35029e0a8855b0e5a35d2022c0a7013e379411380450805029e04f82d5039a029c2058208814f0b540e6827b014e02bc04f855b0a5e02a40f482099af209ca0f4c3f1086e11c442841cd815e00540c180a705aa2dfa053c045044e027c15882d50ea2138c13981cd03d21ba405341e982d61d540f488eb08263c1c3d3820883d3156c0458738839b138c0b5874d0eaa07a40e6813107860efc3d3872f18c223aa0f4c74d028a07363068f4b11d502be04f82d5015e1d44271827303022362057c045013e156c3c981cd047a07a40a2860d015e2f020f4c1cd013e156c297823d039a027c02287931bca156c16a808b0c1a2f0424a80a9086a09ec0f282d504f60114158801103de07a409383bf09ba0c347b5423d839a09ac04f41e59c0a060a05ac1270a5d011604f855b0eaa137c0e68045053608f42954045813e156c11380b503ca24fc0e6835909be215415882d5049a10ec2108025091208dc729852f047a01d41158045077d122616a80b503ca24fc04f855b044e07341ac824d08761084012877309be37941588489047a046c475448986b224fc26f82d504ea23647c090dc8843156c6f286051ca6108446c424d813e079449f82b105aa093438a88ea86b3022c303853083cb02d41138755013e156c15882d5002a07943d3823d16560cd437483588877296486780c086b3004c26f85311e2638ec86f41e5813e137c3aa829b0386046e2ad81e508261fbc6c3852e816b089c3aa809f023602d40e6c09f0826070e15888ea816b0a6c0e184df0ab602d425d843d015f02bc29740b58296137c2ad8de505aa24fc2f18017016a09ec0c0852f015e38ec8678baf087502d626f855b016a10ec1ac9046814f156c7298531014e09d20e1c14509be19040e18fed0911070e125833505aa0de45df8dad038607440e68a3f04ea33cc25d80b514d63c6a320c24b066a102c207802506f22efc6d681cd19e5046e04f823d0236122626f826b8ab614aa11ec09f1fda089c3aa87a710aa0ac416a811b047a0cd41258910847b137c2ad852f10d601d451e411b813e379415884130eb2046c3ad4227813e156c15882d50eaa08f426f822704d6029c62488ea84d727cc26f834b0eea09ec4f48b7f1af2394c6a08953121e0aca113c9f30eea027c2ad82d50eaa12244f48e530566089c2e6826a891327cc04f84df0696156c16a875500c6089c729827309121e3c135859103ee2732244c34b05aa156c729827309be24640c08b0114b1089e4f9834b0eea0b541598fed04d6242c3b989190b02089c7fc83be847b0d2c04f8de509120ac426e86410696027c2ad82d50eaa27a413980b5014e1d0c011840f116208f45e084a30d321fb434247438c820b544f480a7028a027c2ad82b10c1a1ce629886e9882623aa320c6410e850fbe0118f6b07dd190616a83c9013e0d2c2ad878104d619043a78751049635e4729840b0a5e022c3068b9f1ed612041df81f30dd1190616a83c90f0209ac04f834b05621d544f4827303ee23648428def090211f432088eb08261ce43424743813e37941a582b105aa1d543c784dd13d209cc03185dd002a11ec23f84750c821d0c15884388e870d2c16a87ed082637bc6a086850d821ce6678851b8a360efa320c55b0046103c11e8435086e02a445884a303061a640b7868489bb1dc43ac43c986962cac1e488bc8953081426e43b58eaa24043ae426b86960d245ef409f813e0ac413583b489131e6c1a48a44876b1d5447c426b85aa159c03387430e8e27a4188826b127d0cb62b3874684d70fdc28782318b36403a04fc2b10ada0cb424484b904d61e941da82310eee1d0c04f43b584d61e9419684890562173c3bb42718d1e229a135c32d091212e41588b4f0b9e1ddc16a877f065a122425c87390e8a12a45a78475090615b40a88f230c8200543c983b5086a274c4d68611018209ac37f8dcd17320024734426b84d609c4766804b081a19dc33d817b14b11e4e1588a9a8e730b54254832d091212e40a8856d0c822d3c24182b1066a0f0c1bd802509462a6c39c432d8f3a0cb2244c56d127e1d1c3bf815105620b543bb84bf1aea1d14244824b11b11dfe3c9907d0efd1e4e16a85fd0bfe0094254877f9fce0ac43bbca411526229a3b9c3791b5a08141df44a98ada054425f84a91ae91d1e3a18eda865b0d2c16a81510e8d027e0a88de500ce3b6c1968347025e280c773809f00810ac615888548e8f3de43a345139af21d442b385128ee31a1c2258ea08e8f1e2c1e4c3c903e62caa3a2c56d02a21e946ba8e5107861cb47b581310c211d0e6bc87510a27019c289472d897e394425486668e2b195c20989df0d011c0e4a786c88df7311432046d38826154c21e46cd95b21b2e77c8ee8848b1a5464b8a0713f9090e12182448d07213429c884e826f0b343a8874d026e114c6d54449803e00842aa84488cfb0d2c3c546399cc22d42313c33b0f7518962e78c108bd325bc3c545bb84a2) (q (ReplayFast.packedGroup 6 0x2324001c83d00062282058c4eb099202843ba80d3016231643d68d251f09034e3ba83ba816322e4275802f115e20f42328822805700ac07780d0814322e42d781bf1f4621ac0df80d3117202c4050869709d600bc45785eb0eea16bc6908311035a15c432f820905b213fa0d6c4eb016200bc45788b9037e034c05087170bd606b20dfc4eb016200bc06988b901423f940b941ad9e7616bc27582870003188409e800081a7156445c80b1014213ac01788af0eea034c0df8ecf035906fe2d78ac720322c4400c8acd12e1034e050869709d600bc3ba8fe51b2e06b2050c4eb005e22bc2f587750b5e021442a883d0472034c05088c9054623140c88c330ef21df413f86d10d9e0cbc1b98375179e2edc31140d3898e16bc3d9882281631dd405880d30ab23b3c12240d389d622e40698775010a3e1400e8f5d0d2a16bc0b985710cbe2282069c695117213ac2d781bb036221ac00e856f07f6104420680d30d8a006467684fb0dfe067c3298171151d034e0df889c81631a5445c84eb0eea1a642ac80b1082609140698c31115e006458846998d2a22e43ba84eb0b5e1a6404281e88d331dd427585af037608248368537003a22bc5d183fb0adf30c40e6451b89d613263ba808487771564122415b820e056a12cc2590676146a189c8cd0f2a02042b5876d062602842b782db055e27ea189c8cd008e232418985d50992231a189c56b0baa404c4c487950eda0eec18944c9931220f42b59013008e21fc18c856b09921bcc3438afb0d8a29722eac5d50d320d84056886b06da215234cc047119202042b587950eda0a7c2ea803d0c2e231434c885912fe210234cc081118a21bc42a45d581021e542b5876d09921a1c16e85d51ea11906441888510062202122c2450f6118c62d384f101de15e216fcb31039633cc35f838d05bd06860ba87ff034104c624f829902622692305c059151d181e22d86be841b08343e445f582d606822f1c9050785162608181268727261c01741dd89b2171c5ef80db196607741c94581955e104c303874889ef239427b87990aff1d544648b810eb113de2da88e481d7176457285c71d7203ac27b45418e9a142229dc411096a10f2292c78b15e2291228dc2d113160ddc29d8f0289ff092c13a82731a821c042249103020200140038a5889bb1eb45f044bb84a2009c32980f7125e1b7c0cd81d31bf112ce5368d9e893313a4305410f821e0d4c13a446b98c22abc4ab86930e0a11aa236c46d14691226370879087a7235445d882507a62202226c79717c9094e2b0879f134102be12980ae8897323c0498daa887740ec3858e58886b092c0e9892e88570b644d183f7086218c2214cebb071110962b289cb0a262ac21f5cce90c19017602e80d8876300542fa436b849206da199d03b0a110c7e32987090d850b163cb82dc8567008c3a98e1115d10a6e457852510a908c611888328517032c2bc4265869633ba12acf61213908c6417829b106d079e410889f10a601e45ae41af93361e44572822d04a905160328112824b159c28740d799e610aa05dc251024a0092045c8230a822282025c4d9003e038414580d70012012c0a2808b04960ccc098812d070628247dc84990b36171c2e286350a02019c29881cd035d022e0a280d70012038426c808b0eea171c01c81b3141210ac2268e81056610d475c86e30f1d022e0a280d70012038426c808b017610ac283408b8aca022a05dc59b039a2332045c1450096035c070801f09b202ec7f68a090b3212642cd83e9156a007c7f689671552022c29a82c511c2221c5078844828b035c26c831f08b219640d98e9b039640dc0fc8ce88177035c00480e1003e02ec128812587060cca05dc28b0096035c26c88cb0176211c44488ab13c6230a05dc8cb0fd61d6c0e6853500db166c4ac404b81ae0024070801f06f60994118833300960944504859b0b8e02ec0a2806d0a6a159421081cd0eb6238205dc37b04ca03840258a090b8a163c7dc81e70462008426c859915a20cdc06b8009003e0ccc128874f02660efc059806d0a9a00fa059c0b30156142a025c23106f6099406b800901c21364092804b036610ac226850d0a0e10d419c858f0022079c70080bb077d012e06b800904623a04092837b01c2007c199874f04ca0a2c26c85c71d3617242e28581066e163c0f681e70d3e0efc0258e1106d5012e27f876507d61e9c3b38429084a012c39e436b824a0efc00f836b08761e9c34983b088773ff43d087c286d70a7c26c836b05b610b21b5c8eb119508c61bd80d701c2136422c81b31a763a6c0e5858e81af038406b8a090b8e3ee46cf8cad06f60dac0e58449062208c206bc36b1b3e1364098812f0afe035c0d9436b89b2367c010892d02620384187836b02f21d4a06bc0e1061232b42288b0901ae005a21ac009003e136474d81d703661434674844d1d72043419c835e88432f1c73c885c872713641c9440390fe162445c43ef9696204a1dbc837099a20e21accc7701090ac6464804711990abe462887f14aa20f20d6c1ad03d10a6e2c4881284d70abc67c424d8b36073211ec5f70aed089e2518610841320dc36a887883d320f443f8a0f1199073600c87788387194423a825a815f0a644fa829481531b0c24d8a8e813f21cc4328cfb10c5011604f80450ab6070c209896505aa) (ReplayFast.packedGroup 6 0x1eb42d08bed104604f407b8b71114103de001825101e21dd40df87ad17da03dc5c584d70a9e248464589a1081e1fa407d83830c1906fe0788003037e03de00c8775115e26ac07b41bf800608441fb81bf0eea03c4001834d0aca1a5c1698ca70c6e1da2108c003037e1dd410885ab0e9a09440788697069a15942908ca701f60e0c1c08ea7004a12d421e873d1cc21c6c1174211837e03c445786c501ed06fe07887751356000a07bcb110ef620ec193887c81e3000c63d81bf1d9221fc07b80f0837f000c63d80550ac220f443f88c504a626dc77288c90d0e297400186c5003243a43a680d9086a00b453d821081ef000c36280f7003103c6483883c8007000c019c1bf1199000e3ba83131172224401980e30eea0c4c013801d115e16745e280028177008400f80ba81a7034c20240dd966a2912019c775062609640138047003a22bc23b80dd03fe3d5445c85eb05260574448859d118a131c3a588c917fe15dc019883d10fe231c7d682b50d16088c0788a0c852711dc06e85590eea0c4c00e84e30fd22ad4740865d149a18341ef88fb092a3b1206ec55908ee1dd41898027008e00741498465156a322c32c87e901262484207849d003e0e0c06e85b8893b1dd4189860c88cb011c24e84e3005a08467a482110e250a4e36f8917031212f43a684e309c2074c12b8b031e920a4c207853108ca02a225ec9171216094455a8c8b07db1964357800b0619034e2ce84eb1e76296c1f680d284b31e5c12c42619eaa13fc3cb83e504a2009c25284bd01de3ae40b882f5052a1d9416984c9154503be02381ff007209443c786c501de06e4353888311ae098446740ef81de0c1a252c00909b624bc1ef83e98a0e274428643e580721dd41898bc5008e13fc3cb86090e1a07fc12880270b361e142ed80eb01b224bc32e83e507d2146c5df80bb094a129c2b2842d0a4223243438fad0e3d146e45780c90af2133445044ff8072094412c84ff15ca176c0758343125e1e2c32e81ed061a112400344ff808e2fb412880270f121984578856517c2143c264ce1b1c0212f632e892e864b2b941624263864a098a25bc2490532381c6d5402d8cb6382a014c02d005112ae29187811376072c57240578956015a24ec4e303a629ea075c5db01d5122e48587831d7911a65818b090256040c002446589463aec30642c581b2256416241e381b225640f1445d84a215542c4830e875b0eb43ad44438e4a1c9c3d286e11336258c2eb814f078a24d431f437986f21fe21dfd1031e05055655789570c36180c73a41218592092477e83bf02aa048452b441181b225f40f143e382a2158c312893f06590e664728756871b2674022421184a2084410a838d060e162414e425784ae42ca1bac41309c614ca1b9c60902650cce1498e2a865f1b0435e8ebb093a38a2195c6ff0e790b7e0978398858b0364283850907ee412a0f1c0d90665077629185c703ba367c0f142bf901e0b145f0429b89160a6a0eec5c703ba1e0c15f42a397621d6a14dc4590ca6375467e8ba507b21d8c01242878492246a141c2c3136909162a98244838b0544165833506ee0f0c3d281c4848b104c3498a4f0a4e138c049852e846b110c2d18576844f0b2425e84b71dfa28b2104c4bf1aea368457140fb8656142407d850a82fb0094306852d1cea327c284850b046a2efa07dc47f0bbe041449240bd84a2012c26c8c8b1d4e0ff45c5898d05be3a6a02ac05510fd01ce0e98b030392096a02ac8c518ee01540df856100e602f442a82090b7a03ea05ec05519ea21ac0df825d0eea02f43a684d901b216ac0e983b316d2298205ec1bf00aa33d4435807302fa06fc2b08cf510d601541288b8b19162ad405e825104ba1dd41c68d0b0a12016c7218beb070600940a98a9882fb2ad4645825117160c9c2b0825d0eea02f41c68d0b0a12141c1fe8e4317d60fdc1c180170ef6009411381cb0d8a05f205ec0371a161502039ccf510d6158412e84d703b2322c1228251038e1fa45c5802500e624841c68c630c360a0c05e424590aa342c10440fb914222bc26680fa8413205c07d8049098614220dfc001112106b62298a5682e7195c32a8a590d9100a6014828081f31e7c6844001800231dc3ba84eb010a357c00084eb003a03e40d681bf16aa05ca0dfc001035a1e8c2b58bd0835b00043ba84eb18ee021400e88af0b4a215a07cc4eb003a22bc2d281cd0eea13ac00081ad01f21a5420981a70ca611744af89a70d020b7438489651c5103e63ba84eb000206b400e88af0b4a20f40df80f90fad06fe3ba84eb000206b441e8855118a0a8c00082390eea13ac0d6801d115e1694263819103d209fc3d183610b3e1df41888b0309c61d2c3228fd908160eaa0d6ce87010903be2fc830c81a713ac79d861f17fa129c5148c9481630a6c45040a18a6e32542348e3e800302c40508fcb01621c5c05087751172034c0d688af037e0b3407785eb0b5e00020dfc8b901a606b445780b101421a5c2f585af0efa0c9c69589b8835b22e42d784eb003a260443540d3816213ac06983e3115d034e26380d305ca028445c87750b5e1df48368311049206b2069c8b9098e02843ba85af10d609443be831101a620cc0d6c2cd04ea012427880ef8a6a2b0a069c8b90b5e13ac26380b10142162c3fd40b18162146c7ae88b90b5e))))) (q (q (q (ReplayFast.packedGroup 6 0xc045c583031916196c26c85f9002616c405d8ecb01520e141d940a99916135c05d84d900b617e41808379020a03fc45784c30cb62e2c18180c9126e02a42208491028202f65e2857c8177016c1818c8b09b20c045c5865b0252000c04ecd150c15016e05d80bd00b6322c32d81d30ce601b404e825b0ca200b47c98a7b08e611c41bc81c9008e1c4c0ba867b1cfd02ae58888b8813b016c3398917151501b60e984010385016e05e80bb0006036404e805b1716196417f806d0a9e0e1c68a86c307b60f8422a8d9316ca142c596852f050a183431580ab0ed901b602d8b8b05fe0bcc11b8659013a036405e80bb115e0d84001885500da011c05b8523178a016407c80c30b361e047c986bd0d821c4c22083e10aee13341db88790542289c0c586950d01030e00180c317bd03e609185950ad20562061c145049d01b602d8b8b05fe196404e80d9017a02ec45788cd01f21b0436280c300da1de207cc8cd00b62e2c04e80bd017622bc1ed80c306ba166c076c441115e1f5c41b83b70479030e00188cd05ca14d42b085691eba079c2d0823117fa0a3c076405b813a036405e80bb1b3e3f6406186b9061a03e402d831101b23f64322800310aa02dc2918eb90f0a11cc09e850d033214f40248de9046103e66cf80d91fb2030c35c830d00b6148c75c878508e6364a061c0f901b23f646cf809d0006016402d8f7f15ca030c012812d1ce6390c4858bdf05ea1afa061c20f177e245c35f405b813a000c02c80d91fb2194c3228d9f017a02ec466811700b6030c2a7838702f9030e457853d0b421f5c118405b9b3e0364001805b027a407c1d8812d01862dca08bc0eb119903e606c8fd90ca619146cf809d017a02ec00186b51a2a0c341c3812d1ce63aec188805b008e233408b856101f1045e457895d0a79027606c80bd017622bc001885506f606247ec814b0c8a0e841cd81170eda25cc04e85610c1206120c4cecb119a0de405d88af1716196422a82ff0d861b0449a84970d8a2c4445c85610f460e920a5c00310aa02ec765837b06f2036405e83611b3e3f64186864503961abc35c8189203e01d40df8017029620f44118239054a0a020a5c2db0ad22ca44d1814b16f22d9a0dfc0d9034202742b48a5f027906862a7864c831322bc72189b3002e061424a849f031239bc28088ed0c110626242850311da18243d18fbc830b24ec078c83d08f2228205ec24b171602f419a839f0ce600ec4ea40bd817622bc01388cd000602f43a684c301b2135c21a86730622368c19f85e7126a345409180f103861944220847102823d745b685768283158431d40f19352233205ec24b1716000c6458fa713aa407c09680bd1a2a03c40e582f51aa103c638086bf1d22368a05ec6b90e02368c23a84730a1902ee00184d90096322c05e838b0176083c3808da308a234ea05ec4d906f21fc422b85c51d36166419c81cb126a0c343a7880a8177136464581dd119a012c001838b1a2a02f42cb84591fb204f432980bb01d7015441e40bb89b2322c0ee8003017502f626c8c8b03ba23342cd8e9b2116299c58640bb85ba0d32001c251000602ec26c80eb17160ff439a8c8d0b8e16f42e28e9b017a33cc84781cb0f5a21fc45c8cad061a2fb41b083111b46208c5a6883c81d702ec01c88cd01d6000c16682d30aca107c00880f11c36094426c8753049a1502078c0eb059a0b4c00185650176136420f8011085a329c1288753009619746798695195a0e041468025203e330c282849281d702ec01c8251000613643a98565101e1dbc20f8697002a1b940a0834d06ee16ec19c81a0818704441af407396d201ca05dc00304a203c4466802701d624bc06184bb0caa02ec09e818518c606243c7830d061207b4688418981e2233400180eb03120d0c19241898aca000a0c2c00304a224bc0abc5650a8104f606c85690c3102ee07888cd0006176c2cd8313027a2f1406184bb04a203ac497865504b222bc45084cd0af2032405d8157030a0b4c821805b0ad203020c2c0f1119a000c09e88a1062622e457281db0b3622bc172818501d904f607888cd00060944075892f0186195425d80d90626153c09e418581e2233400180c30976208c18988b904a203ac497865501b214d429f88a1027b024c49d852f1d020ae2076c5eb099a15dc2bc8d310c42187c0768bd708c631c2061c0f1119a0c4c075800304a224bc06c8259004e011c2b28185064a004409e865d094a10b406183e4827b0d0c36f81cb03f6095411940eb800603c446680eb1e7a195c25d813d008e1a5458d8ae9070204fc22e8fb082eb03bc6378433031103ae07888cd04b221fc09e80f1119a03ac0df817481df196c12b40eb8006094407580270f1e03bc36f865b0312095a0dfc251068a0bdc093829c82eb04f407888cd004e05d432d867318de095a0bac0f1119a009c023825101de0c441a28175061e0d8441e82b5183623220bac00304a205e413084d70ea503be7aa800304a203ac12c80470f1e2bc4077413d81e2233412c8047062622bc00182510316066c0ba81710ea6130c03f80f701f60cbc36289170ce603242be84410d861bbc4f682b081f73d5c07bc2b10d162312078c0f701e222bc45c85a105a2262c1bb800304a207345c5877d06222c0c82c8f0281ef03c43ba88af000606fc45f887f1172) (ReplayFast.packedGroup 6 0x1d4463f400b8006009c3cb800b1b3e00b448b890b007e01b420686950645002e3cb89170006002c3568af6801700b448b890b007e1e5c01380030076008c02c807300160c2201fc74f07d900ee3c0890b122e00b401f81d1004a035403f8d9f1fb20c2401d887a80ff1e5c013800300e701b42068d0080db0abc42a403f801e007445780030f2e245c0168027151e0fac361844107ce0f8401f830b01923fbc51c80bc807f000c42a803f003e016e68082ae807f21544d28685055d00de29585330aba2812016c00f003a000c004865b03a600b448b890b160619cc08280d501ca0272016c00f003a322c274865b004e22bc0018855162e00b42f5883b10fa08e41b482a109ca3a3413f402d801e007445781d30ca211046458a7b005a13a4261865b008e15f40648b091f2624d40de87130ab214a2007c05b006e130c26c88af01b22c0c5848103019200fc007890b00fe01b4328400f807e016c01b80d91612136458180c9062222bc261800f119a26a43288f5d00db11042be403f80b600dc06c8b0909b22c0c0818005023e01b42348561016e18ec31e87a3007e368c23e84710ca100fe5848b03020601ca01bc03f00b6322c05480b31b3e3f64005803719e6194c35a8307016a02ec05b8e6f066e376408b40bb8b360c4405d85d9201d02ee75c85de816b322c05480b301f23f62059c0a900b62e2c32c830501661b041ed80b51aca2fba05ac0a917160c1432c80b30d820f6c2208c8b01da092c06480b507d222bc007859b178a15ea05ac0a917160c1432c80b30d820f6c12585610a16012405a8e008167016c0548b8b060a02cc6b2890b02c102ce5c5824b01520fcc286850702022742054c03f00b6000c05d8b8b049602a4356830b03f2100448b80b307ea005c2c786ed021a1c8c39085090b0a1daa059c50d0a0e04344e840a980b600fc05d8b8b0166030c09383f50152005a061cc8b00b600fc05d80ed01662e2c12580491c0215a405a80c301e2072c0e886b7002e0fd425985070b3612840f4851917ca1ca4338871281e3196418586c112820f6c28340ed81e2243a061c5230c3a1e1457281cb061502d65c5800310aa02d415480b50626092c001885519ba20f205acb2910fd02ce2b2805b007e04cc05d400f807e016c26b8c8b001e02cc00580ba8167135c2a78132801f03fc26b8c8b007e016c0078017034202cc05a80bb9b3e2a1c7ec40b5801e005c5c583f5089e02ea059c037171619642279066801f03fc26b8c8b0a9e016c0e5800f0a0e2b5407680a98e9e367c1ed9036801f016c26b854f01fe02d41a181cb002a000c0548cad0e9e367c81b890f001e0f842ef852f0a560eac059862b0ed902a602d84d70a9e03fc05a833706860cf40e5801519160bec5c580c3205a02a205ac1cb060e0c2c3a78d9f206e243c1f080b481ff135c645803f0d521aac4978fd907e602ee20584b2807f016c47f80d90176072c07f874f1b3e00fc2a78107006a005c099c3f316c900d62418034820f1aec47e844f16ca005a01fc0bb01fe0c146cf874f00b623fc07881d103960364001814b0d7623f42278455002e00945b285610ad200fc30481330216041c286414b817603fc18282f91b3e1d3c02d88ff01e2074406c800302ea00940ab83d9029602dc255890b0c1214340be8107007e04ca0a5c0ff1b3e055c1ec80bb03a205d4012814b060a1d3c02d88ff01e2036400181590a1a141c2b08569007e056c1b9415981fe367c0ab83d9017607440ba8025060a1d3c02d88ff01e2072c06c80031cde120c0ac80170ad2042c01f837282fb15a430e415781761ac407f81571b3d05d605d86b101fe367c204815787e629b20a5c0bb01fe0be46cf824b0e9e016c47f80f1039603640a585651d9605641fa8b5711fa055c00b87a10a12042c3b487331ff905662838b67090611d435d41579d960fd45ab88fd002e1e846ab87330ed1052e76585611cde0d9c3d18b290a0e14247008b5711fa1ccc6ab40ff80b623fc05d81cb01fe159416240ff80b602ec0e58ae5119a03fc5d5830881ff02ec02d88ff01b22e2c0e5800b006e005c07f847f024f159428540ff80b623fc4978b8b01f300dc0ab40f183a2072c0258ed71d36009424d8cc31f860c142db40bb80b623fc05d80c30e9e2e246cf40c3971633cc18740bb80b623fc05d80c301db2e2c01b830e8187030c05d805b11fe03643a7824b1b3e1b0c1ed85070ad23804631825e818702ec02d859b1aca03c400b80c303f2242c5988307061623342ef874f0496049c63186c30c722ca44b680ec818723fc4dd86bd1b463ae419c874f0cb200dc5f540bb818602ec078c48308ea1afa05dc05b0186359447f80d901763b2c19c85df060e26ec2b08d9f16622d5c28540c380b623fc06c8c348177016c47f80d9002e02ec7ec8e7d04322d5c286850b0ac2177a05dc05b002e37643a78653121a055c054c1170bbd016e001805b06020c0c0948b8b015233cc01b892f001602ec68a81570186242c2ec80590c0d030e00180bb00b202ec001805b06060c045c580a901b233cc01b800b02523454466892f05ee030c35f86c51d22005c0fb82791f65030e22d84d508ea143205dc05b060202a44978645171633cc45780d90016416401b82f7000621547658379073e03c42a78ad5034227742ef40a980b6)) (q (ReplayFast.packedGroup 6 0xb0442a8823049218b40db80671d0a07d4215850e803b0c4c43f800310d6232418b895a80170c4c001886b1faa4174005880f053e0c644ad8832801703ac1894003804e000c42a803b119a000411c802b005a002c00e8031103a00da01dc0310076000c42a8027047200ac016800b007203943cb80ad115e166c5e283611142133459c89eb0e9606945f280a11eed00ee01d802704ba002c01f85610086037c350404380562314457802b0626009c02a803f06ce1a1c016800b0006215402184cd157e2292021c02b004e000c42a82390016287201fc313000200ac013800310aa08e4016800b003900ee0138313000200ac02a800310aa08e4016800b1652007600e8a390e0d009e01d887f004e0c4c000802b0016000c42a8cd3108220fc41a83670d0e2afa013c027008e233400080311146207441a4031807621fa013c03b0056002c0018641001600b40018855006200e401388af106e20ec4b083ee806320f4466804305ae00fc018876e80870004005801d0d6500c6001802b005a23347ae800b0d0e23240ff86471f8200fc42a903f001a006401886e510461c6445780430a7e2be45d9403f919a00040ce403b805a228401d802b118900ee0018855001600ec4668039115e13341c7803f04722534463403f804e011c0158003045100ee01d800b003100ee0058003007600ac7a8403b8002000c42a802b005a002c3bc877b01fa0ca401d801d0df2223444a888b1eee1a942d4844717f2090c3e0403b8ef60c44483838f107a1594343876904963304016802b0016000c42a88a114c6208c3cf8402805b00ac005800310aa3d5401b8047119a0064016854f007621fc7b28f51118a1a1c0c88779120e25d44a3859b107a0b645b68ad504de1454336403b806e1e8453f8037801600ac0018a628063002c4668019015500ae018803b0d8a00dc005800310aa0b9400c88cd062600e458b878f107a22bc2cd88b90bd600fc45084cd005621fa01fc02d001600ec00c803f119900c634a800b0076006446686c5005a3ae42ec800310aa011c1898037162e20f4188804b006223244d1887f053e0da4028404b90aa08e426b854f072900ee001805b0d2200ec016800b00d622bc26c804b1e7a01b4039807b12ea183c03f8cf30c9501fe016800300b601ac457804b0076002c34884d91e7a01b4039807b12ea183c02388cd134600dc2f98ac90ded01ee001802d00b600ec02584d90d2201ec32a85f308c21d9a03dc00300da00dc16e802d0096002c34884d91e7a01cc0128ef919e6192c6c481d480e7008c159874f0caa33cc1dc406d903a00b2035c05b008e23343bc803b00b6011c46680370b4220ec0168907103a21f202dc00b00d600e4457805b007600dc016800310aa0b945e282bf0d2a1464450883d099a21fc015805b000600ec005806b007222bc01b88550b3603944508031099a20f411c874b0c8a1e1c0058037005a000c42a880f0d2a0a7c13f818b15d21a043e1840d003e04fc6cf813d022a160a035c03b006e00b400588cd0aca1a5403584d9083e13b479e8015002207340068c43085a166c06b406b807623340058b6d0399016e01d83bb005a00fe26b80370006021c15f403b8d2a00b4189803706ce3eca01bc02d0016009c12588cd006e158400c803b115e0884350403b8016009c0168037069e25dc00185751566158446689ef0d2a07343bd859b0622078c32b887f00761524079806b0f8600941068ce6807700b401b89771192009c466800b005a00dc1a7897700062154559886d06d207342cd81ff044a1c741cb84a7026a050201bc02d09a2009c466802d014a1372018c003001600e405881e6805b224400088cd008e0c4c00e800b005a1e5c19d8524805b21fc4488001119a000c42a8027003a22bc26382e5005a16742f5802b107900b64488001062622e2007c1bb0109002e00583130002003c448400b801e00cc007801d0062000c42a802d09c6002c58b8027008e00ec01f8fd900b633b401b405b804e000c036403f915e1914329822904721d2c263809b047e0e8a01dc00b162e011c3c5831100062154464887f06d2338201bc19f083213d43b083228063002c58b8047001e0074457800310aa00c42cd878f062200dc1b48ce1119100de43b859d10f900c601d8037001e007451c88af00062154172802b00162c5c43f402b84720a844998a75144e05942bc8577006204741eb87b90fb600ac13180d0807700dc007801d1472002c58b8027008e22bc34d800310aa0b9441a8833106e20ec4218537164634c40d4863100f60f2c0b34037801e2892005c02d004e011c007801d0006245c48586df007e002c155810b020a01fc01b875301ba0c345df84e30d5a000c42a803b06f201cc02d8cc9083900ee1b0805916560b6c12740379216002c1558105122e011c0018751013a1ab41858217015200ec01084a3094200da01dc6ad001e007438983eb007502a6007809d1216002c1558105122e1ab4185821706c208dc08586df004e000c0548c55049d02a600e8a39004e011c001885500da1c4c59582db090e0a7c450883d12560a2204ec90b005a245c01f8027000602740368d9f015a0bfc1bc84550d8502766cf8003005a245c00582ab1216041403f803f004e1a141f086c303a20bfc056807280ff083478b830a8077) (q (ReplayFast.packedGroup 6 0x22ba05bc5c1115d02d62df88ae816716f445740b18c0a22ba056c459115d02a622888ae814b137c457407789b222ba030c07700c1028e2c08c1c81431a4c366409f822205da04ec7990415026e2af82008133131c11a409785220cca04ac81f089102463ce8b948117005431a40878d2614ea042c2510aa9020e1648a5681031c14314407f8abe13ca03ec55f0fe501ee2b1880880f3194c09c40778116006a039c5d9193500b6138802c80e31a0c01b406d8cea00f2021cf11008501ae5b7801a80030004210405f8002240202dc0011c19015e000809e80ab000404b40518002240a025c0011fb501260008b52808f000417040438002230201ec001110d00ee00087ae807300042b9403780022172019c0010f4d00c600087aa805f0004470402d800222a2015c00111c500a60008898804f0004415401d800223a200dc0011195003e7508f668017000426b850b04ea09e41ef816f219e024c17040038bc60f1a000c00b001e0004001886b003a00ca000c0011f9601c2007c00b001e00cc000800310d6020459e81b0801f003c00080330f2e2584448801b11423d5446e87f5107a166c5088822803700bc51c8036801f00040078559000621ac0198961007a17540d8400f8ab20004809803280170004005881d1142006c013834f117200a4015802d001e2322016c249000237940068565133e3bf41d08d63081e12541cf8b8516b640f2007c0010aca00f446686f505ae25d43438df51306062c04a8ed9165a17947ab8393115e063c02b800e8057000440e801b118900a6000881d00362314001886b10aa0db41208001004e37945a48822804f000440e883d00060c6200ec775062606c200dc001034e1f443cb83ba801f1684001886b05de0dc43e0895d09a615e417386490195002e00780010006006c0d3800a8037000440e856500360b4400187dc803700043b687a31171003e28880010c26003c168881d0aca203c809876f0d0e0074457801b11910076000856505a2000c435880f135e06c4124876f0b1a024401581d5075e02bc0b583a11475006e46683cd16221b4436788c505c6063c2f7800310d613342d0828a801f003c000844d119a15a430980031f0a1d1c2c6831112ba22ba007c855000621ac1358822801721ac2d9880e8003002c00d80290002109401840018052003c00e8f55004e002c001886b005e22bc4488001098e28bc42a807701f6062c4a4807518be2282014c00f118a003c00e8f55004e000c435802d115e00a427580010b3a131c466804703fe00e41668249096e03dc229815d1c0e37d4096838903fa17ac3a5824715ce2ffc2bb80cd07a212343da4039803a00b44578029098e003c7aa803780060d54435402d803a003c005800310d6020c01c834d053e0b3442a8b97180d00a601488910aca26dc3438697003a07fc1668575001e3d5400580030cca198c0c583fb129237d4519812d0c1a2cb404c802a8053000c5cb886d000621ac6038854803b003c001886b003a00ec02180291446224a014c043001e00b401d8855000621ac01380290a8a20941b18c068053003c00e802f115e010c016803b006e131c013859d000621ac42a8241172e28bc69780e309e213bc13e8a3d02320ffc01480a3079e24a44124043805a00ec4364037919a00dc0008d948077003c00e802d007600bc24c813721d100ee016801d001e0b341248003096e43a404a831b08a50076016800f0006159401d801d059a26dc021802b0d2e1d34057816b02e2065c7ef8a3b00d2245421489831d76026200ec02d10da00ec0078003172e007201dc02d001e135c021803b008e000c5cb800b10d62154120886d123a0f4a021c00f21d100ee001886b10aa0904016886d001e002c5cb8815186619e2018c0670ad20b644d1800b018e000c2898431197e09dc742850e805b0b64016835700161eb44e5402d801e00b400582d9004e109401788af178a224445085370b3a34c4529862100ea012409a8571018100b6001886b00160b640078027150a157403b802d0f5a21545cb8425048200bc45785eb0062242c448859d098e15dc51784410c8a017c35d86c10946394c0dc8d4114560ba2018c01100c60312007c00f0062011c55984ae801f003c018841710f2009c02388a7000606d44354037919a0004005800310d63aa40ca4031956600dc01884ae806f2334000800f0016222c5f080310f59003e0078047119200dc5598027000621ac01d881b036a21da01dcab3001a00ec4578511006e002c5598f3b004e1a542f785110016034a01fc74f02e500ee5598037037600ec007803f1166010a007c037001d010e1438038807f144401b80270bde000c43588551a463344411403b8016009c2f78511000621ac14f82d9059a3cec42a8b97048228f4587807900fa131464a8819119203d451785ad031a20341ea8315040500de0188037001613640018ab30076194c75287531af200fc2e384dc807f116426c81b3053500ee005803909b900de5598027006e14fc41140379d92009c2f78511040d00c602380a5119900b600580470ab22b0a015c24910ce10ec6d54027801622e200dc0031f09002e18980010016000c4358027003620d2013c00b06261dd41ac400b98ee002a00ec00310d621541208d688017158418987750006002c00e887f0552) (ReplayFast.packedGroup 6 0x1c3ce805501470b540a883c881330264003879d0ba2388c6af85d10aa2028a04cc05f001e001c04c804b008a307a04cc05f000e174460f8759069604d45d84053847617dc5ec84cf00a630ac04c864f019e1edc06584450d461f4c17840a9800e174413240a38ba20552005c0070f3a174471184e700ee042c2da81f9139a258c08186e6800f006c43f82c30016001c47b875a813b029410f409385061d6a01bc0370eb501fe4e08d59018d01e62098a51085d01be43b854310f9019644888b900be2a0a030c8e5001f017c3ab400180021d6a005c01b001601fc0074053898e169c029400b80160184122807f00de2f24032400b803601840058f79000223aa005c06100161b5c37f86530d7a1e646f581eb0275002e00580610126027403c800700fe2b5c7aa893d112102763cc80b7014a02f409c400b80f2024c030800b000e3de456b800110fe1d643438891098e291c3a5864513b2208c20989650325002e3cc8f79016e029405e800b01ba028c08b809d0a55028e5708488813b14cc2ab8c9e8127001c4ed807f9ef2018203dcea11f9101e66c1806080e7029405e852a80df001c448406180c2006a032ccfb1141018602f8f9680bb0b0c43f405b80be1a7202cc0c50049002e05e80b7014a037a003c00700b221ac00581b080b3006c003800b179201640398eb90eb21a1c03080a30cae016c329805c80c3001c007405d8146255c55786550cae1d3c09790cf193e2e3a02dc06f12ad0166005800717ed010605480e1007702b40668ea6801700ec02081df0ba2002c60480651335010601d8041013a158c3cc85d10cd612fc321814d028e266c07a8a350046046a020c03b00171e642e8855f001500ee00d800700be3d9a013c0010afd002e25f81e10c8604245bd4007800e32e42ec813f00b6002c1248007197217641a9835100e60fdc2af809b00761044287874d17163de436e826f0082066c0b8832e8017001c65c801b004e017402c800719720d4c1a8800b00e6026c2618eb30bee0182005ccb90bb20d0403b80a90206002a02cc0071972006c013805900bb01cc0964059800e00ee65c85d906a60d441fb855f013612e4208807703c200243c1848501ca126c010815300fd002e03b85d90a1a04f4240815e800f0164289800b00ce09e46a0856706d6147400d802700f217440648ae50bb6176402e878100760604285800707e60d94750807b219e407c08280e30a62047c05f407b91ca1d7a03cc0590a26019c13c800b0ace0dac28e85510f1e2f7c287854103c61b1436b816b0076017c0a6887f1192044c07c8a5d1e4e2314377807b08461a1202cc0590ba2016e00d802700d61d6a02cc00b17be01a43c786d70dba1b1428e803b0abe077c3e7850f03c601dc245809507ba05b402c887f119203e44624059807a03a403c81430226350c0948af2807b1bf418f400b8036009c005806706d6159c289803d1c120164572805d0302142c1f98bb9219e255c7508f5080b3002c2898e0900ce00f42b3801b004e01642a8854103c623940b586890e6219fc024cea10ebd002e005803d01a60324572805d0092153428583f31af209e402d81810126252c296901f081e04ac07840d38016012428881008093002c01e8048812b1d440694059807a00ec3c6403d8ba2157c0f185090a1e3b041fb8f791491002e0058059007a141404a801b004e23ac265846a812b006c0138133087100f600580690f1a00f43c7400b80d2016403980170a9a135c00d80270ba205a40f183f3030235e404a81c703b200940cb81c102f6002c475409588da006c2e88155003a3e8202cc0590093012400d80270eb5016600d802709ee3de41da4007849624340e5808b012a016400380e90281016e13c818100b5052e5c589d504f1002e2a689570996002a0a0cea71d3900f64cd803a804f009c141803d0bb204fe033812587ee049201ec027006e32e41b58282804f00f401b82c1004e18b4033836b0ace07d465c8ae5154500de01b88f1007902be0cd80ae827b01dc284850d0c5e11cc06f404f98321ff402741398f121e340fc80df15d60372009c009175224dc00980e8826f196c6a741359db61d4483240ad81a202b45d480da815b02b432c86ba80f300940e78078826715340b4861508262abc006843708f61254260412d80921d6a093c6f119460a5a08dc4a3097e046a08ec6030a3e18ea08dc73f03e208ba008c015002203b205dc0b50176005a08cc22b042a1cfa08bc3e1080d034e0238274818f034c063411586ee0c1c2dd891107822c5417640c7818e005a088c535143200aa086c79b20f503de34980f682171e2c3c480c712c5041e3cd867c820b04ac071410381be2c7407041018a9a0132020c0af00820a6207fc2cb007d00de16182a9006d025e349824901fa0a6414a80970caa068a07ec6570336282a07dce1d0426039a04ec56300ee027207cc68b19bd03de4e4811a813f004404f4097851a025a07ac5750c2103c62ba860c81db15d42f040eb8aea1772002c5750009001e2ba800681d315d422d40e58aea117a071c57501d103862cb88ae81bf164445740dd8b2622ba06dccf3115d035e2e288ae81ab172445740d38b9a22ba068c0db115d033607088ae8193171c45740c78b9622ba062c5ff115d030e2fe88ae817b17ec45740bb8b86)))) (q (q (ReplayFast.packedGroup 6 0x1a4c2af85d31af2038439e8ef901d22b24000809f03022c2c70440e98002051c2af8e6f027e18ec00b812b16160512070c00100ce12fc349855f0ba635e48768e6f045e27fc04f408181c200ec00086ff0ca612fc349855f0ba61b6459882fd09f602040748ed281c300042af807705fa2cc401d4089800201cc47580e101120392060c5a51121022600088eb005e092403984bf0d2603fc2b682cb0d9603f400f81470d8e022456f80c10c7629642cd840d0add03860008249097e1a4c2af80e1001a009c43a808701d639bc27c850521da1fdc3a986770e7903ae000855f049212fc349809f0cae066c1908b0505be18ec0798af281c30004124869301d500be00088eb00e6038402287a5005e0392012c6931df21cac54480a9045608b400b8025090212c2070c07311d61e9401780a1048a0eb2039c0e100e64352075c067059603f44334073800223ac070807300020284072c0550eb500e600080a1019e00e43498249059203f400680870359038e000869304920b2407e865318620204365840d011e020a067c0010d26092416480fd01420aec00c80cf08a60dd4058808281c3013447540df800202843498249059203f413483310102060c0f781208143000412480ff01410376780846a81a71c3c4d240a5933a000204fc0010abe078a039c09f0eb500d600080a50aa6071c76c8072802b1e9400084d70a960bf40e380151dfa0df430089e5082a08742e781811675005600082270592135c2a582fd05d628b400a8035043a046433340d18002026431640018002006a067cb111b8a223a05ec0a5017a24c2000c83d057a0002066c5a1111d032e1c18d4480a305243d284bf0c062b02015c75b0056014405280f681931e94017401186ee2a32000c0010035000e0018010818f000c07640bf8006058a05cc0031d0902de0018f4e8157000c1ad40a9800632f2051c003140100ce00180328123000c4444065800620b2027c00311bd010600186ea8063035c36c804080030004475402f8abe1a4c25f802f009e39bc0fc81f30e823be40a486fa80032a4c0018001107a2334464887f120e000c466809100620192048c00300a62332032c6c50032194c37f86930d7a1b6c39d8205045d014e36280190077194c37f803a8003000c0008053119a2324032804d809a2ee2032c0b3005d013628882bb08d615344ab81cd129e166c0264053800620f400088cd00ca0adc00188c9119a02ac00180531199019600188c9119a000436280190d361d6434382bb1772013c25f887f012201942378a0e81230cac43f81db02fe08bc50b8ced10d5019605c8d7280a72b24017403b80761af2027c7a50d2600bc25f81ab1cdd009e34984bf004d00ee25f8693055900be349855f17363e340068ef9010e3d1454440018002006a00ec01d1db9000641e8001057a15fa000c001003500a615d81cc80032f2c4488001184e22e2000c0010035001e0688b31007500060008ea1182d000600d889100022f340028539114100164b2869301ee3be41de4001800a000429a8693082612fc7784001800600040148005005e1a4c2098553097e01cc59284c70b4a2a9a000c891000a0aec003800500920064000853508263714039404980062332003c245000b006c7f883ac8007006c00280071ef2000a003c01b009e019400380050c2e006c0518049000a20f4463889100a6360c4354053800a0db434688c5012215b40294091800a00344118a710d0e12fc59c86d31141014e00381510f3a2e6c25f869304122b8c22181aa80930014003804902a221541678091173501264638823000a360c7f8883d112221ac26385470092361402988a0800b006c002804f800e25e400140058036001c002804f013e356c42a409f808a0142027c01b0006001c4bc88b90fc60004002c00700ca001412482c9009d01fe4728bac809f013c003879b00fe373c083810f090603aa027c00706961e6c76d8bb5035d001600380650f36006c05480b71f0a0cec1bb87e504a2013c69280a312f22bf40c380511fe21cdc1e2822d03ae05e458a8f051942001404f810d0e66276402440b780ca001c3138f84815b14d4028811111f602341678131182902a600380650f3602b47c2833b06ee1f94128804f01520b3c6a18afd053a1cdc1e28171045a075a056c01b000e01944bc8627036220c44328863057a33ea054c00706760452051c0070f36042c371899b018e27c2032c0030035009e2af843e801f3bf40934003801e000c00380270696028c1b580648147000c02f8fcc813303ec2fa8e1c809f001c1bb88d2804f003c0018007004e3e146928060804f000c0358823138620f2007c007001e0114013400f9762017c001806b0ebd002e028875680070264003879d0006002c0078151059e02343878efd128a287c787400f801e0264001800b000e1e7405185ed0bae02a4027837704a217a2054c0070be20b2402a8da9212e112a051c00f00060264003879d0146001c3ce85f10b0e0b241e484ad12a6053c84b40a39c46013e247886b0a8e1c42005c00f000e1e740258151059e0f24334848f0a723b1a001c099001e14d4003879d0ba2002c0518151059e013c3378643092a3bf407a801f0005028e02f80a91fe21d6204cc099003a307c04c801d000e1e7405190408133017c0078099183e) (ReplayFast.packedGroup 6 0x2e00180290016194c0028c3f03a6066c057803d01de0074042400f8ca61bfc10c8e6f0abe027c043801280030004001400b8ca6135c02b8c3e801300145558003000a00248204007800a002c14188ea800300a403b8031000e00d401c8d410001002e002800300122ec44754009803e00446a08052800b0014004804f0d1e0024007804b0eb10026004800500bd00260118009001e005434e800a802b008400780148047003c7e440159d5e1d62004c009002a000a010c0210012008c00140098012008600788f1000a15fa004c009001e00140108025006e010c347802d110a0e4444b403780120e64012c39d006d00860018009000a01440128061007e00dc0cd818280130024472800511ce1d5a004c021000a0022010c0d1004100060a5800080af3a940004055863a0002029c331000101461b58000808b145c0004041a076000201fc62d000100ee02a800080731c0400040379c3a000201acda3000100ce6d28000805f01a4000402b84ea0002014c24b0001009619e8000803f0cd4000401d84da000200bc181000100160248017000a007400f800f004203040298778803f003c00e807b0002019c007801d002e000c1258693003e39bc3fb803b0032038200fc00100ce15b4125813f0a82368c1d48d410b05007600b8003003a00540118ea1001e007c3ab402380020b2c1258e1d1826023406580d2803f0164475400b80161d6200ac0010c5a0dac0fa833f01d100160028015001e00da00ac005000600745d64005802e007c0078003002a01ec00282a6803f000c00a8017001e02f402c88eb003b00740004017801e005c00f88f100460104010875b00522392011c00f003e23c4010807317710086007807a803f0004001801f0042007634980ff003900860208ea10eae0004165800311ca0fe40e6401f80020b2c001824b00ce18b4233886711ca05ac04b8bac802f003c0018015002e23c4015807a802f000400182cb002e1a1c750803f003b1b2c1c186c6802f1d5c00082cb0006092c4728c13005e3d2200ac00100ce01dc2b390a90a16035406b83f3002e0ea40c080db0115003e0008003001e0714022400f8002003c0018033008a000416a833506ee0f042548010801f000400180451a4a02840e2807e8007008c001805c80170b0c43b4009803a2242001c023012a000400580090006003c1c688a0801f016c448400b8006017c004800b0006017c1cc80010006017c022855b1c3a0234525818b1162103c24d84a311f61d5c7698079010202da004c023012a008c14f800100ce01142b3832d0a2637943168349127e0d1c6f7812507ee03a414c80d70a16239403a8d311d65000e001800911e2008a004c001000602240114003804601740018023053e00240078035015e003400080e3004a00841bf8083145a023c1f8840d1a91003e0008249014e005400787050836180452884e300e1002600180230012007c01c8002806b0284001401f8006007c01a8022801302840044035853e028402b401f8006008c050801f0011003e0008249001d007e00180dd019d000e011800311e2000c011829f006a0a0c028801f175a0166161806c803f0004124806706d618b42b18867015607d405c816b1dce005c03b814d097e0a5431d801f15bd01460008249013203ec073808d0aae0e9c13986670712048c86d852d0a62018c05584270146047201ac003004600d4025c2c3012100d6001807f0002008c14180d101f6039c56f809d175a0104435898100dd002616380648007012400080230112008c001800d006a01ac14f804b0002089c2af80091cde173c1a38a2d16760c7477e81810a0a290c81d400980021e946be809f00122e6403e893f1f060c72001c05100d62e6c2cd80230ef200042cd87a5053e054412486c5017e000c23a8a6707860dfc7538a9f0d7d000e00083e30006092449f8a2d018e04dc77e806314ee350413d40518002008c0448023053e01ac028803500b2012e0258bac812b0b1c4114059800202cc03b855f013e141c28483f71f05014600082270f4a05445c880510c7e02d405d893f045a099a028c0c300b100d60008023011201ac011829f006a0004052800d002a154c0288ed90f8e0254001847f127e031c0f29080812b00042a980511db2029400687c70f4a41cc4f286671dfa0dbc51683f1089501ae03f8bad0002008c0358089808a2ec2035c06b010300041248023053e034470e808d1496026445880ad0936128c1398ed3062202fc3bd407389ae03da011c0230091015e02b80af01b1015e00082c90a2e015a038c45300020b24124829912d214cc1bf8c4080af2adc00040418b4a0332011c0230afd00be058809c80470004475804101ca01cc017804111d6008c00286c50eb601b46ed808080470004475804101ca23ac039802f0076010404484bf0d2600142b6807100321d6c5648056803f008c00f80f480e3030480c405791d601b403880570c76051c77c873d04362ef4040c63310c5015e0628ef90e7a086c5de805680830004044802f00e612fc47586930abe174c6bc8081012a02a4076800d008e009c1fb909f008103b600080e903ee07e470440e9800239bc09f8016812b00044758073005e02240408019097e1a4c2af85d31af203840068047004e145c3a984fd16160252070c001097e)) (q (ReplayFast.packedGroup 2 0x5c04d4001800a000400c800900be003400380dd0022157c0438ac901d50046002800f05062ee2007c00900be00140038003003e032406f8bb1009900060038005000200ec049800100170014003803b00220a8a000c00900be001c15d8005001a000c00580011762003c5dc40118006007c00283bf00a9) (q (ReplayFast.packedGroup 1 0x1c00280010076024c00580018012017c002800d000e1a1c0018029001e0004023804508d600442af84bf004e174c1fb8035006600ac01784fd0082) (ReplayFast.packedGroup 0 0x1b0092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  intro h50 h58 h59 h61 h63 h64 h84 h100 h114 h122 h123 h125 h127 h191
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u20 := (R (R (R Z4041 u50 50) u84 84) u114 114)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3432 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3746,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1122 7),Z1763,Z2413⟩,⟨⟨(R Z500 u3 3),Z4096,(R Z500 u3 3),(R Z500 u3 3)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1950 70),(R Z2644 u123 123)⟩,⟨(R u70 Z664 70),Z1466,Z2156,Z2835⟩,⟨Z876,Z1571,Z2304,Z3198⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4024,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u20 Z1174 20),(R u100 Z1828 100),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z527,(R (R Z4125 u50 50) u114 114),Z527,Z527⟩,Z1376,(R u71 Z2003 71),Z2710⟩,⟨(R u71 Z717 71),Z1491,Z2200,Z2886⟩,⟨(R (R Z947 u67 67) u84 84),Z1617,Z2332,Z3308⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4058,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1229 57),Z1852,Z2486⟩,⟨⟨Z576,Z4144,Z576,Z576⟩,(R u20 Z1392 20),(R Z2061 u72 72),(R Z2751 u125 125)⟩,⟨(R Z761 u8 8),Z1514,Z2233,Z2910⟩,⟨Z1031,Z1635,Z2358,Z3375⟩⟩,⟨⟨⟨Z457,Z4077,Z457,Z457⟩,(R (R Z1291 u58 58) u154 154),Z1905,Z2610⟩,⟨⟨Z622,Z4165,Z622,Z622⟩,(R Z1426 u84 84),(R u121 Z2104 121),Z2793⟩,⟨(R u1 Z798 1),Z1534,Z2261,Z3095⟩,⟨(R u6 Z1069 6),(R u65 Z1679 65),Z2380,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3817,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1144 71),(R u100 Z1773 100),(R Z2429 u127 127)⟩,⟨⟨Z506,Z4100,Z506,Z506⟩,Z1350,(R u7 Z1962 7),Z2652⟩,⟨(R u70 Z673 70),(R Z1477 u125 125),(R Z2166 u122 122),Z2844⟩,⟨(R (R (R Z897 u66 66) u84 84) u114 114),(R Z1584 u127 127),Z2311,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4028,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1193,(R u100 Z1833 100),Z2462⟩,⟨⟨Z555,Z4129,Z555,Z555⟩,(R u20 Z1380 20),Z2019,Z2727⟩,⟨(R u71 Z726 71),Z1496,Z2214,Z2890⟩,⟨(R u20 Z953 20),Z1621,Z2337,(R Z3312 u127 127)⟩⟩,⟨⟨⟨Z421,Z4063,Z421,Z421⟩,(R u121 Z1246 121),(R Z1875 u5 5),(R u57 Z2502 57)⟩,⟨⟨Z580,(R (R Z4149 u50 50) u114 114),Z580,Z580⟩,Z1402,(R u57 Z2072 57),Z2757⟩,⟨Z775,Z1519,Z2242,(R u57 Z2928 57)⟩,⟨Z1037,Z1639,Z2362,Z3382⟩⟩,⟨⟨⟨Z466,Z4082,Z466,Z466⟩,Z1298,(R u6 Z1918 6),(R (R Z2618 u59 59) u179 179)⟩,⟨(R Z630 u69 69),(R (R Z1450 u61 61) u157 157),Z2112,(R Z2802 u114 114)⟩,⟨(R u1 Z811 1),(R u63 Z1541 63),Z2265,(R (R Z3099 u122 122) u123 123)⟩,⟨(R u70 Z1089 70),(R u65 Z1685 65),Z2384,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3868,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),(R u100 Z1778 100),(R Z2434 u127 127)⟩,⟨⟨Z513,(R (R Z4116 u50 50) u114 114),Z513,Z513⟩,Z1360,(R u71 Z1988 71),Z2678⟩,⟨(R u70 Z679 70),Z1481,Z2170,(R Z2856 u127 127)⟩,⟨(R u20 Z907 20),Z1599,(R Z2323 u125 125),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4049,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1212 u72 72) u84 84),(R u100 Z1841 100),Z2468⟩,⟨⟨Z561,Z4134,Z561,Z561⟩,(R u20 Z1384 20),(R u100 Z2038 100),Z2736⟩,⟨(R u71 Z732 71),Z1502,(R Z2221 u123 123),Z2896⟩,⟨(R u20 Z962 20),Z1625,Z2342,Z3317⟩⟩,⟨⟨⟨Z437,Z4068,Z437,Z437⟩,(R u121 Z1255 121),Z1886,(R Z2511 u50 50)⟩,⟨⟨(R Z601 u5 5),Z4154,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1408,(R u57 Z2080 57),Z2768⟩,⟨Z784,Z1525,Z2253,(R u121 Z2944 121)⟩,⟨Z1045,(R u1 Z1653 1),Z2367,Z3418⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4086,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1312,(R u70 Z1935 70),Z2626⟩,⟨(R u6 Z641 6),(R (R Z1454 u61 61) u157 157),(R (R Z2140 u58 58) u170 170),Z2807⟩,⟨(R u65 Z830 65),(R u63 Z1550 63),(R u100 Z2269 100),(R Z3103 u123 123)⟩,⟨(R u70 Z1097 70),(R u100 Z1720 100),Z2389,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4019,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1158,Z1786,Z2444⟩,⟨⟨(R Z522 u67 67),Z4120,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1372 u123 123),(R u71 Z1997 71),(R (R Z2695 u84 84) u114 114)⟩,⟨(R u7 Z691 7),Z1486,(R (R Z2194 u59 59) u171 171),(R (R Z2880 u64 64) u184 184)⟩,⟨Z937,(R (R Z1613 u64 64) u160 160),(R Z2328 u125 125),Z3304⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4054,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1220 57),(R u100 Z1848 100),Z2482⟩,⟨⟨Z567,(R (R Z4140 u50 50) u114 114),Z567,Z567⟩,Z1388,(R u100 Z2048 100),Z2745⟩,⟨Z749,Z1510,Z2226,Z2906⟩,⟨Z1004,Z1630,Z2348,Z3321⟩⟩,⟨⟨⟨Z450,Z4072,Z450,Z450⟩,(R u121 Z1261 121),Z1895,(R u121 Z2531 121)⟩,⟨⟨Z612,Z4159,Z612,Z612⟩,Z1417,(R u121 Z2096 121),Z2782⟩,⟨(R Z790 u72 72),Z1530,(R u100 Z2257 100),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨(R Z1054 u69 69),(R u65 Z1670 65),Z2372,Z3443⟩⟩,⟨⟨⟨Z484,Z4092,Z484,Z484⟩,(R Z1320 u122 122),(R u70 Z1944 70),Z2636⟩,⟨(R u6 Z650 6),Z1459,Z2148,(R u63 Z2817 63)⟩,⟨(R u65 Z837 65),Z1562,(R (R Z2299 u61 61) u173 173),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z1103 70),(R (R Z1744 u66 66) u114 114),(R u63 Z2399 63),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3756,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1127 7),(R (R Z1768 u3 3) u36 36),Z2415⟩,⟨⟨Z501,Z4097,Z501,Z501⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1951 70),(R Z2645 u123 123)⟩,⟨(R u70 Z667 70),Z1468,Z2158,Z2836⟩,⟨(R (R (R Z894 u66 66) u84 84) u114 114),Z1572,Z2306,Z3199⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4025 u50 50) u114 114),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u20 Z1176 20),(R u100 Z1829 100),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z528,Z4126,Z528,Z528⟩,(R u20 Z1377 20),(R u71 Z2004 71),Z2719⟩,⟨(R u71 Z720 71),Z1492,Z2201,Z2887⟩,⟨(R (R Z948 u67 67) u84 84),Z1618,Z2334,Z3309⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4059,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1231 57),Z1860,Z2487⟩,⟨⟨Z577,Z4145,Z577,Z577⟩,(R u20 Z1393 20),Z2064,(R Z2752 u125 125)⟩,⟨Z769,Z1516,Z2235,Z2911⟩,⟨Z1032,Z1636,Z2359,Z3376⟩⟩,⟨⟨⟨Z459,Z4079,Z459,Z459⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1909 6),(R (R Z2615 u59 59) u179 179)⟩,⟨Z625,(R Z1427 u84 84),(R u121 Z2106 121),Z2794⟩,⟨(R u1 Z806 1),Z1535,Z2262,Z3096⟩,⟨(R u6 Z1073 6),(R u65 Z1681 65),Z2381,Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3823,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1146 71),(R u100 Z1774 100),(R Z2431 u127 127)⟩,⟨⟨Z507,Z4113,Z507,Z507⟩,Z1353,(R u7 Z1965 7),(R u20 Z2654 20)⟩,⟨(R u70 Z674 70),(R Z1478 u125 125),(R Z2167 u122 122),Z2845⟩,⟨Z898,(R Z1585 u127 127),Z2313,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4029,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1198,(R u100 Z1835 100),Z2464⟩,⟨⟨Z556,Z4130,Z556,Z556⟩,Z1381,Z2025,Z2729⟩,⟨(R u71 Z727 71),Z1497,(R Z2217 u123 123),Z2892⟩,⟨(R u20 Z954 20),Z1622,Z2339,(R Z3313 u127 127)⟩⟩,⟨⟨⟨Z424,Z4064,Z424,Z424⟩,(R u121 Z1249 121),Z1880,(R u57 Z2503 57)⟩,⟨⟨Z590,(R (R Z4150 u50 50) u114 114),Z590,Z590⟩,Z1404,(R u57 Z2074 57),Z2761⟩,⟨Z777,Z1520,Z2250,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z1039,(R u1 Z1644 1),Z2363,Z3384⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z4083 u50 50) u114 114),(R Z468 u66 66),(R Z468 u66 66)⟩,Z1301,(R u6 Z1921 6),(R (R Z2619 u59 59) u179 179)⟩,⟨(R Z631 u69 69),(R (R Z1451 u61 61) u157 157),Z2117,(R Z2804 u114 114)⟩,⟨(R u65 Z821 65),(R u63 Z1543 63),(R u100 Z2266 100),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z1091 70),Z1687,(R u63 Z2385 63),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4016,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),(R u100 Z1780 100),Z2435⟩,⟨⟨Z516,Z4117,Z516,Z516⟩,Z1365,(R u71 Z1991 71),(R u100 Z2679 100)⟩,⟨Z682,Z1482,(R (R Z2191 u59 59) u171 171),(R Z2857 u127 127)⟩,⟨Z913,(R (R Z1609 u64 64) u160 160),(R Z2325 u125 125),Z3301⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4050,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1214 u72 72) u84 84),(R u100 Z1842 100),Z2469⟩,⟨⟨Z563,Z4136,Z563,Z563⟩,Z1385,(R u100 Z2042 100),Z2738⟩,⟨Z735,Z1506,(R Z2222 u123 123),Z2898⟩,⟨(R u20 Z964 20),Z1626,Z2343,Z3318⟩⟩,⟨⟨⟨Z440,Z4069,Z440,Z440⟩,(R u121 Z1257 121),Z1889,(R u121 Z2525 121)⟩,⟨⟨(R Z602 u5 5),Z4155,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1411,(R u57 Z2081 57),(R Z2776 u50 50)⟩,⟨(R Z786 u72 72),Z1526,(R u100 Z2254 100),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z1048,(R u1 Z1655 1),Z2368,Z3424⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4087,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1317 u122 122),(R u70 Z1938 70),Z2627⟩,⟨(R u6 Z642 6),Z1455,(R (R Z2141 u58 58) u170 170),(R u63 Z2808 63)⟩,⟨(R u65 Z832 65),(R u63 Z1552 63),Z2272,(R Z3104 u122 122)⟩,⟨(R u70 Z1099 70),(R u100 Z1721 100),(R u63 Z2390 63),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u7 Z296 7),Z4021,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1163,Z1789,Z2446⟩,⟨⟨(R Z524 u67 67),Z4121,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1373 u123 123),(R u71 Z1999 71),Z2700⟩,⟨(R u7 Z694 7),Z1487,(R (R Z2195 u59 59) u171 171),(R (R Z2881 u64 64) u184 184)⟩,⟨Z939,Z1614,Z2329,Z3305⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4055,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1223 57),(R u100 Z1849 100),Z2483⟩,⟨⟨Z569,Z4141,Z569,Z569⟩,(R u20 Z1389 20),(R u100 Z2049 100),(R Z2747 u125 125)⟩,⟨Z755,Z1511,Z2227,Z2907⟩,⟨Z1013,Z1631,Z2351,Z3327⟩⟩,⟨⟨⟨Z451,Z4073,Z451,Z451⟩,Z1263,(R Z1900 u69 69),(R u121 Z2532 121)⟩,⟨⟨Z616,Z4160,Z616,Z616⟩,Z1420,(R u121 Z2098 121),Z2783⟩,⟨(R Z791 u72 72),Z1531,(R u100 Z2258 100),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩,⟨Z1057,(R u65 Z1673 65),Z2374,Z3445⟩⟩,⟨⟨⟨Z490,Z4093,Z490,Z490⟩,(R Z1321 u122 122),(R u70 Z1946 70),Z2639⟩,⟨(R u6 Z651 6),Z1460,Z2150,(R u63 Z2820 63)⟩,⟨Z840,Z1563,(R (R Z2300 u61 61) u173 173),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1105,Z1746,Z2409,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3773,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1139 71),(R (R Z1769 u3 3) u36 36),Z2419⟩,⟨⟨Z503,Z4098,Z503,Z503⟩,(R (R Z1347 u59 59) u155 155),Z1952,(R Z2646 u123 123)⟩,⟨(R u70 Z668 70),Z1471,Z2161,Z2838⟩,⟨(R (R (R Z895 u66 66) u84 84) u114 114),(R Z1582 u127 127),Z2307,Z3200⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4026,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u20 Z1181 20),(R u100 Z1830 100),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z552 u140 140),Z4127,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1378,Z2005,(R (R Z2721 u61 61) u181 181)⟩,⟨(R u71 Z721 71),Z1493,Z2203,Z2888⟩,⟨(R (R Z949 u67 67) u84 84),Z1619,Z2335,Z3310⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4060,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1232 57),Z1866,Z2488⟩,⟨⟨Z578,(R (R Z4147 u50 50) u114 114),Z578,Z578⟩,Z1394,(R u57 Z2067 57),Z2753⟩,⟨Z771,Z1517,Z2236,(R u57 Z2926 57)⟩,⟨Z1034,Z1637,Z2360,Z3378⟩⟩,⟨⟨⟨Z460,Z4080,Z460,Z460⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1912 6),(R (R Z2616 u59 59) u179 179)⟩,⟨(R Z627 u69 69),Z1428,(R u121 Z2107 121),(R Z2800 u114 114)⟩,⟨(R u1 Z808 1),(R u63 Z1538 63),(R u100 Z2263 100),Z3097⟩,⟨(R u6 Z1077 6),(R u65 Z1682 65),Z2382,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3854,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u71 Z1148 71),(R u100 Z1775 100),(R Z2432 u127 127)⟩,⟨⟨Z510,Z4114,Z510,Z510⟩,Z1354,(R u7 Z1971 7),(R u20 Z2656 20)⟩,⟨(R u70 Z676 70),(R Z1479 u125 125),(R Z2168 u122 122),(R Z2853 u127 127)⟩,⟨(R u20 Z900 20),(R Z1586 u127 127),Z2315,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4030,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1204,(R u100 Z1837 100),Z2466⟩,⟨⟨Z557,Z4132,Z557,Z557⟩,Z1382,(R (R Z2033 u8 8) u36 36),Z2730⟩,⟨(R u71 Z729 71),Z1499,(R Z2219 u123 123),Z2893⟩,⟨(R u20 Z955 20),Z1623,Z2340,(R Z3314 u127 127)⟩⟩,⟨⟨⟨Z431,Z4066,Z431,Z431⟩,(R u121 Z1251 121),Z1883,(R u57 Z2505 57)⟩,⟨⟨Z596,(R (R Z4151 u50 50) u114 114),Z596,Z596⟩,Z1405,(R u57 Z2076 57),Z2762⟩,⟨Z778,Z1522,(R u100 Z2251 100),(R u121 Z2942 121)⟩,⟨Z1041,(R u1 Z1647 1),Z2365,Z3415⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4084,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1306,(R u6 Z1924 6),(R (R Z2620 u59 59) u179 179)⟩,⟨(R u6 Z635 6),(R (R Z1452 u61 61) u157 157),Z2124,(R Z2805 u114 114)⟩,⟨(R u65 Z824 65),(R u63 Z1547 63),(R u100 Z2267 100),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u70 Z1093 70),Z1693,Z2387,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4017,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),Z1783,Z2436⟩,⟨⟨Z519,Z4118,Z519,Z519⟩,(R Z1370 u123 123),(R u71 Z1993 71),(R u100 Z2681 100)⟩,⟨Z686,Z1483,(R Z2192 u171 171),(R Z2858 u127 127)⟩,⟨Z916,(R (R Z1610 u64 64) u160 160),(R Z2326 u125 125),Z3302⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4052,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1215 u72 72) u84 84),(R u100 Z1846 100),Z2470⟩,⟨⟨Z564,Z4137,Z564,Z564⟩,(R u20 Z1386 20),(R u100 Z2043 100),Z2739⟩,⟨Z739,Z1508,Z2223,Z2903⟩,⟨(R u20 Z966 20),Z1628,Z2345,Z3319⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4070 u50 50) u114 114),(R Z442 u2 2),(R Z442 u2 2)⟩,(R u121 Z1258 121),Z1890,(R u121 Z2528 121)⟩,⟨⟨Z609,Z4156,Z609,Z609⟩,Z1413,(R u57 Z2083 57),(R Z2778 u50 50)⟩,⟨(R Z787 u72 72),Z1528,Z2255,Z3052⟩,⟨(R Z1051 u69 69),(R u1 Z1656 1),Z2369,Z3427⟩⟩,⟨⟨⟨Z474,Z4088,Z474,Z474⟩,(R Z1318 u122 122),(R u70 Z1940 70),Z2630⟩,⟨(R u6 Z644 6),Z1456,(R (R Z2142 u58 58) u170 170),(R u63 Z2811 63)⟩,⟨(R u65 Z834 65),(R u63 Z1553 63),Z2276,Z3158⟩,⟨(R u70 Z1100 70),Z1724,(R u63 Z2392 63),Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4022,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u20 Z1168 20),(R Z1798 u67 67),Z2450⟩,⟨⟨(R Z525 u67 67),Z4123,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1374 u123 123),(R u71 Z2000 71),Z2706⟩,⟨(R u7 Z697 7),Z1488,(R (R Z2196 u59 59) u171 171),(R (R Z2883 u64 64) u184 184)⟩,⟨Z942,Z1615,Z2330,Z3306⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4056 u50 50) u114 114),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1225 57),(R u100 Z1850 100),Z2484⟩,⟨⟨Z570,Z4142,Z570,Z570⟩,(R u20 Z1390 20),Z2051,(R Z2748 u125 125)⟩,⟨Z758,Z1512,Z2229,Z2908⟩,⟨Z1022,Z1632,Z2356,Z3372⟩⟩,⟨⟨⟨Z453,Z4074,Z453,Z453⟩,Z1269,(R Z1901 u69 69),(R Z2537 u114 114)⟩,⟨⟨Z618,Z4162,Z618,Z618⟩,(R Z1422 u84 84),(R u121 Z2100 121),Z2787⟩,⟨Z792,Z1532,Z2259,(R (R (R Z3076 u58 58) u59 59) u188 188)⟩,⟨(R u6 Z1063 6),(R u65 Z1675 65),Z2377,Z3446⟩⟩,⟨⟨⟨Z493,Z4094,Z493,Z493⟩,Z1322,(R u70 Z1947 70),(R Z2641 u123 123)⟩,⟨(R u6 Z653 6),Z1462,Z2152,(R u63 Z2823 63)⟩,⟨(R u20 Z847 20),Z1565,(R (R Z2302 u61 61) u173 173),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1110,Z1757,Z2410,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1142 71),(R (R Z1770 u3 3) u36 36),Z2421⟩,⟨⟨Z504,Z4099,Z504,Z504⟩,(R (R Z1348 u59 59) u155 155),Z1958,Z2647⟩,⟨(R u70 Z670 70),(R Z1476 u125 125),(R Z2164 u122 122),Z2839⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1583 u127 127),Z2309,Z3204⟩⟩,⟨⟨⟨Z368,Z4027,Z368,Z368⟩,Z1191,(R u100 Z1832 100),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z554,Z4128,Z554,Z554⟩,Z1379,Z2011,(R (R Z2722 u61 61) u181 181)⟩,⟨(R u71 Z723 71),Z1494,Z2209,Z2889⟩,⟨(R u20 Z952 20),Z1620,Z2336,(R Z3311 u127 127)⟩⟩,⟨⟨⟨Z417,Z4061,Z417,Z417⟩,(R u57 Z1235 57),Z1869,(R u57 Z2499 57)⟩,⟨⟨Z579,(R (R Z4148 u50 50) u114 114),Z579,Z579⟩,(R u20 Z1395 20),(R u57 Z2070 57),Z2755⟩,⟨Z772,Z1518,Z2239,(R u57 Z2927 57)⟩,⟨Z1035,Z1638,Z2361,Z3380⟩⟩,⟨⟨⟨Z463,Z4081,Z463,Z463⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1915 6),(R Z2617 u179 179)⟩,⟨(R Z628 u69 69),Z1434,(R u121 Z2109 121),(R Z2801 u114 114)⟩,⟨(R u1 Z809 1),Z1540,(R u100 Z2264 100),Z3098⟩,⟨(R u70 Z1086 70),(R u65 Z1684 65),Z2383,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3866,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1150 71),(R u100 Z1777 100),(R Z2433 u127 127)⟩,⟨⟨Z512,Z4115,Z512,Z512⟩,Z1356,(R Z1979 u167 167),(R u20 Z2665 20)⟩,⟨(R u70 Z677 70),(R Z1480 u125 125),(R Z2169 u122 122),(R Z2854 u127 127)⟩,⟨(R u20 Z902 20),Z1587,Z2317,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4048,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1210 u72 72) u84 84),(R u100 Z1839 100),Z2467⟩,⟨⟨Z558,(R (R Z4133 u50 50) u114 114),Z558,Z558⟩,(R u20 Z1383 20),(R (R Z2034 u8 8) u36 36),Z2733⟩,⟨(R u71 Z730 71),Z1500,(R Z2220 u123 123),Z2894⟩,⟨(R u20 Z957 20),Z1624,Z2341,(R Z3315 u127 127)⟩⟩,⟨⟨⟨Z433,Z4067,Z433,Z433⟩,(R u121 Z1252 121),Z1884,(R u57 Z2506 57)⟩,⟨⟨Z599,Z4153,Z599,Z599⟩,Z1407,(R u57 Z2078 57),Z2767⟩,⟨Z781,Z1523,Z2252,(R u121 Z2943 121)⟩,⟨Z1043,(R u1 Z1650 1),Z2366,Z3417⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4085,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1307,(R u6 Z1925 6),Z2624⟩,⟨(R u6 Z638 6),(R (R Z1453 u61 61) u157 157),(R (R Z2138 u58 58) u170 170),Z2806⟩,⟨(R u65 Z828 65),(R u63 Z1549 63),Z2268,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u70 Z1095 70),(R (R (R Z1716 u2 2) u36 36) u50 50),(R u63 Z2388 63),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4018,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1156 71),Z1784,Z2437⟩,⟨⟨(R Z521 u67 67),Z4119,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1371 u123 123),(R u71 Z1994 71),(R u100 Z2690 100)⟩,⟨(R u7 Z688 7),Z1485,(R (R Z2193 u59 59) u171 171),Z2859⟩,⟨Z935,(R (R Z1612 u64 64) u160 160),(R Z2327 u125 125),Z3303⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4053,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1216,(R u100 Z1847 100),Z2472⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,Z1387,Z2045,Z2742⟩,⟨Z745,Z1509,Z2224,Z2904⟩,⟨(R u20 Z967 20),Z1629,Z2346,Z3320⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4071,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1260 121),Z1892,(R u121 Z2529 121)⟩,⟨⟨Z610,Z4158,Z610,Z610⟩,Z1414,(R u121 Z2093 121),Z2781⟩,⟨(R Z789 u72 72),Z1529,Z2256,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩,⟨(R Z1053 u69 69),(R u1 Z1659 1),Z2371,Z3441⟩⟩,⟨⟨⟨Z480,Z4091,Z480,Z480⟩,(R Z1319 u122 122),(R u70 Z1941 70),Z2632⟩,⟨(R u6 Z648 6),Z1457,(R (R Z2143 u58 58) u170 170),(R u63 Z2815 63)⟩,⟨(R u65 Z835 65),Z1561,(R (R Z2297 u61 61) u173 173),Z3178⟩,⟨(R u70 Z1102 70),(R u100 Z1730 100),(R u63 Z2394 63),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4023,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u20 Z1170 20),(R u100 Z1827 100),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z526 u67 67),Z4124,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1375,(R u71 Z2002 71),Z2707⟩,⟨(R u71 Z714 71),Z1490,Z2198,(R (R Z2884 u64 64) u184 184)⟩,⟨(R (R Z945 u67 67) u84 84),Z1616,Z2331,Z3307⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4057,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1226 57),(R u100 Z1851 100),Z2485⟩,⟨⟨Z575,Z4143,Z575,Z575⟩,Z1391,(R u100 Z2054 100),(R Z2750 u125 125)⟩,⟨(R Z760 u8 8),Z1513,Z2230,Z2909⟩,⟨(R Z1027 u5 5),Z1634,Z2357,Z3373⟩⟩,⟨⟨⟨Z454,Z4075,Z454,Z454⟩,Z1275,(R Z1904 u69 69),Z2594⟩,⟨⟨Z619,Z4163,Z619,Z619⟩,(R Z1423 u84 84),(R u121 Z2102 121),Z2788⟩,⟨(R u1 Z795 1),Z1533,(R u100 Z2260 100),(R (R (R Z3078 u58 58) u64 64) u188 188)⟩,⟨(R u6 Z1067 6),(R u65 Z1676 65),Z2379,Z3469⟩⟩,⟨⟨⟨(R Z495 u3 3),(R (R Z4095 u50 50) u114 114),(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1949 70),(R Z2642 u123 123)⟩,⟨(R u70 Z661 70),Z1465,Z2154,Z2833⟩,⟨(R u20 Z856 20),Z1566,Z2303,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u7 Z1113 7),Z1760,Z2412,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
