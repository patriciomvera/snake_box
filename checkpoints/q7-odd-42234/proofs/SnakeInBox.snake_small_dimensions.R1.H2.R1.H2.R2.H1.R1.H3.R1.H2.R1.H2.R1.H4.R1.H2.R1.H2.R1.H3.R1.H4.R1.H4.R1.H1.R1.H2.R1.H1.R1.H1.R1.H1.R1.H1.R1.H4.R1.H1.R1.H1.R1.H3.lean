import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2429399 : Store4 := (node (node (node (node (node (lf 286739) (lf 167129056133164) (lf 46734814781461) (lf 3490067)) (node (lf 1677910035) (lf 104466222637226) (lf 121510733455517) (lf 3359063)) (node (lf 4228112411) (lf 46734412161093) (lf 129757943210148) (lf 123156577386536)) (node (lf 1384489) (lf 6241755211) (lf 15638077617) (lf 1384489))) (node (node (lf 147339658756124) (lf 31339638579221) (lf 188022797156374) (lf 3211553)) (node (lf 119309428007061) (lf 12685107373) (lf 6510338079) (lf 3391845)) (node (lf 123705863954589) (lf 125908377215173) (lf 13355938164155175485482) (lf 119859250413626)) (node (lf 102815948431523) (lf 15906611405) (lf 68726792364093) (lf 102815948431523))) (node (node (lf 5570207763) (lf 101167217803412) (lf 122610379350171) (lf 3424565)) (node (lf 120407060603027) (lf 4228341807) (lf 12987084341976316379168) (lf 3375481)) (node (lf 11476983971) (lf 1477224663142154308) (lf 13429720636300764741676) (lf 128657088397396)) (node (lf 7315234853) (lf 16040730831) (lf 8658067553) (lf 7315234853))) (node (node (lf 10182836931263069331474) (lf 1515689) (lf 68725718605901) (lf 3342663)) (node (lf 6241624093) (lf 103366442483872) (lf 6778806307) (lf 3408255)) (node (lf 99517413531813) (lf 12175256455500821782594) (lf 9298226494919463764140) (lf 99517413531813)) (node (lf 4228243499) (lf 14027432137) (lf 3547567) (lf 4228243499)))) (node (node (node (lf 1335443) (lf 1450159) (lf 1531270608053633044) (lf 3227925)) (node (lf 10671546515) (lf 104466155389082) (lf 139103322218709) (lf 3391835)) (node (lf 10805829787) (lf 11953868503918762827842) (lf 15638241481) (lf 138549740404776)) (node (lf 10920724719606218129416) (lf 7315497029) (lf 130857723101360) (lf 10920724719606218129416))) (node (node (lf 13691617436) (lf 33538930286629) (lf 123709622395033) (lf 3309861)) (node (lf 7969822190145161576584) (lf 103916399665309) (lf 6376087631) (lf 3309933)) (node (lf 10805813401) (lf 1026937276696404162) (lf 1071986469458493610) (lf 128655343566906)) (node (lf 129204361715875) (lf 5436465223) (lf 16980476124) (lf 129204361715875))) (node (node (lf 82814444134824463330082835) (lf 1564839) (lf 122060556427418) (lf 3391803)) (node (lf 120409073901723) (lf 12819325103) (lf 123710025113761) (lf 3473785)) (node (lf 55528088969251) (lf 128107668906183) (lf 15906726061) (lf 1785946)) (node (lf 12684992683) (lf 16040714439) (lf 3187075) (lf 12684992683))) (node (node (lf 99516339626131) (lf 12416622745) (lf 68725987057741) (lf 3195211)) (node (lf 14832345243) (lf 6644342851) (lf 1876069) (lf 109961363914776)) (node (lf 810742502202319010) (lf 129206509478091) (lf 1648378493627121710) (lf 810742502202319010)) (node (lf 7449600047) (lf 696403) (lf 3178765) (lf 7449600047)))) (node (node (node (lf 1122313) (lf 1450153) (lf 120960776315076) (lf 3277079)) (node (lf 18143619768329) (lf 68723570860085) (lf 139103053717709) (lf 3342685)) (node (lf 12819095707) (lf 112713432342723) (lf 128108407095464) (lf 119858847760436)) (node (lf 8560081976655523119240) (lf 13758980293) (lf 811059) (lf 8560081976655523119240))) (node (node (lf 1433759) (lf 11363446580124630417428) (lf 1794139) (lf 3408169)) (node (lf 50031738740763) (lf 12685058205) (lf 123710025195727) (lf 3309935)) (node (lf 1008894837821505688) (lf 4899528771) (lf 68726792478821) (lf 125357748158536)) (node (lf 1053937981860438178) (lf 6375989323) (lf 139104060407996) (lf 1053937981860438178))) (node (node (lf 84672462880915) (lf 31339638497305) (lf 1810525) (lf 3277119)) (node (lf 2214830107) (lf 12819325087) (lf 123709622460577) (lf 3219847)) (node (lf 55528894308389) (lf 8560262142083443769540) (lf 139104127639725) (lf 1835104)) (node (lf 12684992677) (lf 53331750412361) (lf 3260675) (lf 12684992677))) (node (node (lf 117108525703317) (lf 34638710399003) (lf 105180088500219139439820828) (lf 3211601)) (node (lf 12684861589) (lf 97322144410151951708749891) (lf 59930162274341) (lf 125354526933016)) (node (lf 1026919682631073957) (lf 129206509461699) (lf 16040960233) (lf 1026919682631073957)) (node (lf 11745452199) (lf 745555) (lf 3293453) (lf 11745452199)))) (node (node (node (lf 11275534473) (lf 3959840803) (lf 990910679573102740) (lf 3195163)) (node (lf 119307280507029) (lf 68723570810909) (lf 1826911) (lf 3490145)) (node (lf 1318945) (lf 125907840311491) (lf 59930565173323) (lf 128654940913716)) (node (lf 1400875) (lf 14832771277) (lf 25233981496) (lf 1400875))) (node (node (lf 1204243) (lf 103916265447573) (lf 12765570287955625000986) (lf 3211569)) (node (lf 10404369013426501156891) (lf 139100905971885) (lf 1843297) (lf 3391859)) (node (lf 6644080675) (lf 13826064583) (lf 68726792478765) (lf 119860995244116)) (node (lf 3020251173) (lf 7449862223) (lf 210015311740990) (lf 3020251173))) (node (node (lf 29139004497941) (lf 1405154423310975000) (lf 53332555816989) (lf 3178821)) (node (lf 4093911069) (lf 104466222612656) (lf 1013431976446263456) (lf 3441021)) (node (lf 99517145063587) (lf 8560262142083443753096) (lf 16980484301) (lf 128658162139236)) (node (lf 1433647) (lf 114912858317001) (lf 3416479) (lf 1433647))) (node (node (lf 954848893111279762) (lf 11584834534455803985946) (lf 139103322218715) (lf 3391829)) (node (lf 2214846487) (lf 1613893) (lf 1603340847750348836) (lf 98967321215016)) (node (lf 11342766243) (lf 1053955576194228418) (lf 16040730801) (lf 11342766243)) (node (lf 16040452263) (lf 6107586579) (lf 3244303) (lf 16040452263))))) (node (node (node (node (lf 548883) (lf 11879702701) (lf 51132995510293) (lf 3522835)) (node (lf 1252017190694215698) (lf 104466222637210) (lf 139103053766861) (lf 3408215)) (node (lf 6375596059) (lf 55530505183301) (lf 127558718357668) (lf 125355600674856)) (node (lf 10920724719606218145828) (lf 5436448837) (lf 130857723298000) (lf 10920724719606218145828))) (node (node (lf 1417373) (lf 33538661834789) (lf 123709622493385) (lf 3277089)) (node (lf 6789122479188201341064) (lf 12685107357) (lf 6510338127) (lf 3457381)) (node (lf 10805829785) (lf 125908377247941) (lf 131407411765419) (lf 123157785346106)) (node (lf 129204227498147) (lf 8707854109071898132676) (lf 1711438235534458972) (lf 129204227498147))) (node (node (lf 1812127763) (lf 103366241058964) (lf 121510733373595) (lf 3522869)) (node (lf 120409073885339) (lf 4228341791) (lf 123710025212113) (lf 3408249)) (node (lf 93469629776035) (lf 1477220814650114056) (lf 15906726117) (lf 138552693194836)) (node (lf 7315365933) (lf 13893198023) (lf 1056865) (lf 7315365933))) (node (node (lf 10182981046451145187346) (lf 1515673) (lf 68725718605853) (lf 3408201)) (node (lf 10805813403) (lf 4765294659) (lf 7181459523) (lf 3441023)) (node (lf 125905692598437) (lf 12175328513094859710530) (lf 1957999) (lf 125905692598437)) (node (lf 7449468971) (lf 15101206733) (lf 3383707) (lf 7449468971)))) (node (node (node (lf 1597587) (lf 11879686313) (lf 1531274456545656852) (lf 3277077)) (node (lf 86871620378770) (lf 1548349) (lf 123709890928797) (lf 3440987)) (node (lf 12819112095) (lf 11953940561512800755778) (lf 15638241449) (lf 102266661453876)) (node (lf 97318121824421) (lf 7315628109) (lf 130857454665904) (lf 97318121824421))) (node (node (lf 385055) (lf 33538661720085) (lf 123159866671256) (lf 3211559)) (node (lf 7969822190145161560200) (lf 139100906021037) (lf 6376087583) (lf 3342701)) (node (lf 123705863938201) (lf 1026937276964839618) (lf 129758144315562) (lf 138550948364346)) (node (lf 129205167055019) (lf 6376005711) (lf 16980476092) (lf 129205167055019))) (node (node (lf 10134659219) (lf 1368215) (lf 999920078253801626) (lf 3440955)) (node (lf 120409073868947) (lf 12819325087) (lf 123709890961617) (lf 3506553)) (node (lf 55528894275619) (lf 128107132035269) (lf 130307900350669) (lf 128657491050586)) (node (lf 15906218155) (lf 16040845519) (lf 3195139) (lf 15906218155))) (node (node (lf 117108525670547) (lf 101716973658265) (lf 68725987057693) (lf 3342667)) (node (lf 10805813397) (lf 5033746499) (lf 59930162520133) (lf 116558433779736)) (node (lf 1026915284316102818) (lf 120410282221763) (lf 16040943823) (lf 1026915284316102818)) (node (lf 11879702699) (lf 6107603027) (lf 3195149) (lf 11879702699)))) (node (node (node (lf 40134926082057) (lf 3959857203) (lf 120960776315028) (lf 3408153)) (node (lf 10330428900450345598996) (lf 68723570860077) (lf 139103053717661) (lf 3318163)) (node (lf 14966579355) (lf 117111478853827) (lf 1925227) (lf 123157382692916)) (node (lf 8560118005452542083208) (lf 14832738507) (lf 679987) (lf 8560118005452542083208))) (node (node (lf 1695903) (lf 11363464594523139899412) (lf 52233044189211) (lf 3457321)) (node (lf 50031738707987) (lf 16980091061) (lf 123710025195679) (lf 3342703)) (node (lf 1335331) (lf 5302198343) (lf 59930565189709) (lf 1638472)) (node (lf 1053944579064430763) (lf 7449731147) (lf 139104060407996) (lf 1053944579064430763))) (node (node (lf 1220629) (lf 3825639465) (lf 53332555817045) (lf 3350935)) (node (lf 1946378261) (lf 12685090977) (lf 1013431976714764496) (lf 3375485)) (node (lf 55528894341157) (lf 8560226109437932765320) (lf 16980484325) (lf 128657893703776)) (node (lf 15906218149) (lf 53331750395977) (lf 3293443) (lf 15906218149))) (node (node (lf 117110136316053) (lf 34638576115739) (lf 105181121531399715726983196) (lf 3293521)) (node (lf 14832345237) (lf 13356277955) (lf 1603340847750594628) (lf 1245208)) (node (lf 1368103) (lf 129207314800843) (lf 16040960209) (lf 1368103)) (node (lf 12819226795) (lf 680003) (lf 3326221) (lf 12819226795)))) (node (node (node (lf 13423018121) (lf 3959840787) (lf 188022797254726) (lf 3244315)) (node (lf 88520954929289) (lf 11658617006051033448476) (lf 6510338139) (lf 3514795)) (node (lf 1297054836638056472) (lf 125908377182403) (lf 59930565173291) (lf 138550545711156)) (node (lf 10994736874783114616866) (lf 15906513101) (lf 25233981496) (lf 10994736874783114616866))) (node (node (lf 1543675923) (lf 103915996881045) (lf 12765561280206010400794) (lf 3244337)) (node (lf 102815008792731) (lf 139100905971869) (lf 12987084341976450695248) (lf 3424627)) (node (lf 6644129827) (lf 13826056386) (lf 68726792429645) (lf 123159530176596)) (node (lf 7315234859) (lf 14027448523) (lf 210015311609918) (lf 7315234859))) (node (node (lf 46731190542357) (lf 1515701) (lf 51133398294605) (lf 3195205)) (node (lf 6241394717) (lf 104466222612640) (lf 1013430876934635680) (lf 3506557)) (node (lf 125905424130211) (lf 1663051) (lf 16980484269) (lf 138553766936676)) (node (lf 3288719399) (lf 14027448521) (lf 3449251) (lf 3288719399))) (node (node (lf 954862087519248530) (lf 11584825526706189451290) (lf 123709890977949) (lf 3424597)) (node (lf 4228128799) (lf 46734143692867) (lf 130307766132933) (lf 102265856147496)) (node (lf 11745435815) (lf 1679437) (lf 15906709713) (lf 11745435815)) (node (lf 16040583343) (lf 1744981) (lf 3260687) (lf 16040583343))))) (node (node (node (node (lf 548899) (lf 11879702701) (lf 1531274456545771588) (lf 3178773)) (node (lf 10268893331) (lf 855787295844155546) (lf 139103053766813) (lf 3424599)) (node (lf 4228112407) (lf 55531042054213) (lf 129757741613220) (lf 1376296)) (node (lf 10920724715757726105608) (lf 7315529805) (lf 130857723297968) (lf 10920724715757726105608))) (node (node (lf 1679517) (lf 33538661834773) (lf 123709622493337) (lf 3293473)) (node (lf 7969822190145161576596) (lf 16980091067) (lf 6510338079) (lf 3391851)) (node (lf 123705863954585) (lf 954875284611965122) (lf 130857723322570) (lf 125356808634426)) (node (lf 129205167038635) (lf 1695823) (lf 1711438235534458940) (lf 129205167038635))) (node (node (lf 5570224147) (lf 846777897163456660) (lf 122610245001371) (lf 3211577)) (node (lf 102815008776339) (lf 1432179320012783646) (lf 123710025212065) (lf 3424633)) (node (lf 1351717) (lf 1477224663142154248) (lf 16980484331) (lf 123159932829786)) (node (lf 11879686315) (lf 14966972619) (lf 8658067553) (lf 11879686315))) (node (node (lf 99516071190675) (lf 12416524441) (lf 53332555767885) (lf 3457353)) (node (lf 10537361557) (lf 5033730115) (lf 7181459491) (lf 3506559)) (node (lf 125906229469349) (lf 113813212455107) (lf 7449960527) (lf 125906229469349)) (node (lf 4228243495) (lf 15101206729) (lf 3178761) (lf 4228243495)))) (node (node (node (lf 1597603) (lf 11879686313) (lf 119311307415701) (lf 3162391)) (node (lf 1253401) (lf 33539064504365) (lf 139103322218701) (lf 3178845)) (node (lf 14966595743) (lf 11953940565910847266882) (lf 128108474212521) (lf 109963242962996)) (node (lf 6789194545579406164104) (lf 100344827939109294114947140) (lf 129757943038128) (lf 6789194545579406164104))) (node (node (lf 647199) (lf 11363464596172608782372) (lf 119311240331416) (lf 3227943)) (node (lf 1269787) (lf 139100906021021) (lf 778319) (lf 3162479)) (node (lf 15100813469) (lf 1026937276964864197) (lf 130857655943338) (lf 116561655005256)) (node (lf 129205167022243) (lf 7449747535) (lf 16980345020) (lf 129205167022243))) (node (node (lf 10403094675) (lf 104465954029718) (lf 120960977551514) (lf 3277117)) (node (lf 837756402579759250) (lf 1564847) (lf 123709890961569) (lf 3539321)) (node (lf 29140078370853) (lf 128107668906181) (lf 130307900350637) (lf 138553095848026)) (node (lf 12685025453) (lf 8781650092566125297862) (lf 3219847) (lf 12685025453))) (node (node (lf 117110136283283) (lf 12416524441) (lf 68725718556749) (lf 3457357)) (node (lf 12684894365) (lf 6644359235) (lf 59930162520101) (lf 119856968712216)) (node (lf 1026919682362613922) (lf 129206375243971) (lf 16040943791) (lf 1026919682362613922)) (node (lf 11879702695) (lf 5704933443) (lf 3244301) (lf 11879702695)))) (node (node (node (lf 145138219417609) (lf 3557187619) (lf 118761551593620) (lf 3490073)) (node (lf 10330428900450345582600) (lf 68723570860061) (lf 8265136760400524181660) (lf 3408225)) (node (lf 14966579351) (lf 125907571876035) (lf 61030211084363) (lf 125356405981236)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 203416228479026) (lf 8560118009301034123400))) (node (node (lf 1695919) (lf 11363464596172608667668) (lf 51133398278171) (lf 3162411)) (node (lf 10404224882845128286226) (lf 16980091053) (lf 123160269275294) (lf 3482023)) (node (lf 2617548835) (lf 1468216364308684866) (lf 59930565189677) (lf 128656283091016)) (node (lf 1053944579064422562) (lf 6375989319) (lf 7449862207) (lf 1053944579064422562))) (node (node (lf 29138736029715) (lf 3825639449) (lf 53332555817037) (lf 3547567)) (node (lf 6241361947) (lf 12685025441) (lf 1013431976714764448) (lf 3391869)) (node (lf 10773348923201055662114) (lf 8560262138234951729288) (lf 15906676941) (lf 138553498501216)) (node (lf 15906349229) (lf 1513254010252525640) (lf 3326211) (lf 15906349229))) (node (node (lf 117110136348821) (lf 11584834534455804051498) (lf 123709890978005) (lf 3342673)) (node (lf 14832607389) (lf 13624713411) (lf 1603340847750594596) (lf 128653061865496)) (node (lf 161631296610338) (lf 129207314768067) (lf 16040927441) (lf 161631296610338)) (node (lf 16040452267) (lf 679955) (lf 3162383) (lf 16040452267)))) (node (node (node (lf 13423149193) (lf 1482805) (lf 188022797254678) (lf 3277083)) (node (lf 119307280507017) (lf 11658900734477227884572) (lf 6510338139) (lf 3228003)) (node (lf 1297089471455674396) (lf 117111747322053) (lf 61030076801099) (lf 109963645616186)) (node (lf 102816082665643) (lf 14832738501) (lf 3080248) (lf 102816082665643))) (node (node (lf 1812111379) (lf 103366442524836) (lf 12765570287405265141786) (lf 3309873)) (node (lf 120407194837147) (lf 9298010295745849426076) (lf 12987084341976450695200) (lf 3506547)) (node (lf 11208532131) (lf 1646665) (lf 68726792429613) (lf 125358553464916)) (node (lf 7315267629) (lf 14027448519) (lf 210014103650366) (lf 7315267629))) (node (node (lf 46732801155093) (lf 12416622761) (lf 68725718605909) (lf 3227973)) (node (lf 4093878293) (lf 104466222547104) (lf 7181475939) (lf 3359103)) (node (lf 99517413499043) (lf 58829979623499) (lf 139104127590605) (lf 1917034)) (node (lf 4228259887) (lf 15101206735) (lf 3482023) (lf 4228259887))) (node (node (lf 1237015) (lf 105016045559963) (lf 121510733455565) (lf 3473749)) (node (lf 6375612447) (lf 55530236715075) (lf 128108474179749) (lf 116559507521576)) (node (lf 11745419427) (lf 5436448843) (lf 15906709681) (lf 11745419427)) (node (lf 8781505959783715651750) (lf 51132995625029) (lf 3293455) (lf 8781505959783715651750))))) (node (node (node (node (lf 141841429446674) (lf 11879702697) (lf 1531274456545771540) (lf 3195157)) (node (lf 10671562903) (lf 103366643761306) (lf 123709890928845) (lf 3359067)) (node (lf 6375858207) (lf 55531042086981) (lf 1062977070777794724) (lf 128654135607336)) (node (lf 10920724719606218145800) (lf 6241755205) (lf 1071986469257216176) (lf 10920724719606218145800))) (node (node (lf 1679533) (lf 29140480991253) (lf 119311307448473) (lf 3227941)) (node (lf 7969822186296669536392) (lf 103916399665325) (lf 778331) (lf 3244397)) (node (lf 15100813471) (lf 1026932878649893058) (lf 130857723322538) (lf 1523770)) (node (lf 102816082649251) (lf 5436465227) (lf 1711438235534327868) (lf 102816082649251))) (node (node (lf 5570256915) (lf 12819161239) (lf 122060556427466) (lf 3309881)) (node (lf 120407194820755) (lf 1564859) (lf 123710025179345) (lf 3449251)) (node (lf 29139809902627) (lf 1477224663142137864) (lf 15906726093) (lf 125358956118106)) (node (lf 11611234469) (lf 16040714443) (lf 3162371) (lf 11611234469))) (node (node (lf 117108257235091) (lf 12416622761) (lf 68725987057749) (lf 3162443)) (node (lf 12684861595) (lf 5570601027) (lf 13060772240729089523746) (lf 98966247473176)) (node (lf 125906229502117) (lf 120410416455883) (lf 7449960495) (lf 125906229502117)) (node (lf 7449468967) (lf 1008921229322191048) (lf 3211529) (lf 7449468967)))) (node (node (node (lf 13020446866) (lf 1450157) (lf 121510330671253) (lf 3211543)) (node (lf 18143619768341) (lf 33539064504349) (lf 139103322218653) (lf 3277149)) (node (lf 10671579287) (lf 11953940565911115702338) (lf 15638012073) (lf 116560312827956)) (node (lf 8560118009301034123428) (lf 14027432139) (lf 811091) (lf 8560118009301034123428))) (node (node (lf 148439304618014) (lf 11363464596172608782356) (lf 123159866572952) (lf 3309863)) (node (lf 50031738724379) (lf 12685058221) (lf 778271) (lf 3285391)) (node (lf 15100813465) (lf 1630279) (lf 1941613) (lf 123158724870216)) (node (lf 837765199746654370) (lf 5302214727) (lf 139104060407996) (lf 837765199746654370))) (node (node (lf 10403111059) (lf 1515577) (lf 122060489179290) (lf 3162431)) (node (lf 1286173) (lf 1564831) (lf 123709890896033) (lf 3187075)) (node (lf 55528357437477) (lf 128107668971721) (lf 139104127639757) (lf 125359358771296)) (node (lf 15906250925) (lf 1712209) (lf 3227907) (lf 15906250925))) (node (node (lf 99516339658901) (lf 1531963) (lf 68725718556701) (lf 3178833)) (node (lf 14832378013) (lf 6644392003) (lf 55531981545509) (lf 123155503644696)) (node (lf 1026919682631049378) (lf 129207314784459) (lf 131407344681134) (lf 1026919682631049378)) (node (lf 12819243183) (lf 5704933395) (lf 3260685) (lf 12819243183)))) (node (node (node (lf 110512261243017) (lf 3557187603) (lf 120960574849172) (lf 3162395)) (node (lf 88520954929301) (lf 68723570810925) (lf 9298167940976408625308) (lf 3440993)) (node (lf 14966841503) (lf 117111747289283) (lf 61030211084331) (lf 1474612)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 3080320) (lf 8560118009301034107016))) (node (node (lf 13825851550) (lf 103916265447589) (lf 12765570287955625001034) (lf 3309867)) (node (lf 10404368998033204142098) (lf 16980091037) (lf 122610177917086) (lf 3359091)) (node (lf 2885984291) (lf 113812943986883) (lf 68726792478797) (lf 138551887888456)) (node (lf 1417261) (lf 7449731143) (lf 210015311741022) (lf 1417261))) (node (node (lf 46732801122323) (lf 3825541145) (lf 68725987057755) (lf 3490115)) (node (lf 2214830101) (lf 855787295642878112) (lf 1013431976714698912) (lf 3416479)) (node (lf 95119098552483) (lf 8560262142083443769480) (lf 15906676909) (lf 1867876)) (node (lf 8707709976289488486564) (lf 1513262256791076940) (lf 3350935) (lf 8707709976289488486564))) (node (node (lf 810733705035423890) (lf 11584834534455804051482) (lf 123709890977997) (lf 3375445)) (node (lf 1302559) (lf 111063963566275) (lf 1603336999258325028) (lf 138548666662936)) (node (lf 96218610196643) (lf 981897982156300482) (lf 16040927409) (lf 96218610196643)) (node (lf 12819226791) (lf 6107586627) (lf 3211535) (lf 12819226791)))) (node (node (node (lf 630813) (lf 33538930286643) (lf 188021991850006) (lf 3178785)) (node (lf 119307817394325) (lf 12685107381) (lf 794719) (lf 3375461)) (node (lf 10805829789) (lf 125907840344261) (lf 13355938164705535475786) (lf 116560715481146)) (node (lf 129204361732267) (lf 15906480325) (lf 2072701) (lf 129204361732267))) (node (node (lf 3422724115) (lf 103366442524820) (lf 122610379350219) (lf 3391797)) (node (lf 102814874558611) (lf 1564735) (lf 12987084341976450596896) (lf 3252619)) (node (lf 11476967587) (lf 44535120453641) (lf 13429788191944845590572) (lf 1736788)) (node (lf 4094009381) (lf 14966989007) (lf 1056893) (lf 4094009381))) (node (node (lf 46732801187861) (lf 12416622745) (lf 51133398294557) (lf 3342661)) (node (lf 6241361941) (lf 104465954111648) (lf 6778806339) (lf 3383707)) (node (lf 125906229436579) (lf 58829979607107) (lf 139104127590573) (lf 2064508)) (node (lf 7449485359) (lf 123709085556937) (lf 3514795) (lf 7449485359))) (node (node (lf 17044108140563) (lf 103916399583387) (lf 139103053766869) (lf 3490133)) (node (lf 2080595991) (lf 55531042021443) (lf 129757943210180) (lf 119858042454056)) (node (lf 95668787273890) (lf 5167996997) (lf 15906513073) (lf 95668787273890)) (node (lf 1450033) (lf 51132995624981) (lf 3326223) (lf 1450033))))))
set_option maxRecDepth 524288 in
private def p2429399 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6e2828687827e1a1a349c1510f2519ce33985a28d1314940e5852c8d0f071c0b446738e46115c390466d8b822062329c2c70f8500863298020800f194c003402f8d2600ba2e9c6930ba519a634986728c4b1a4c31245ef8d5e17ba2eac6af0ba9174635785d089cf1afc27345cf8d7e173a313c6bf0c4d182635f86088caf1b4433446078da2181a327c6cf0c9d18d636786348c1b1b3c30645fd8d8e17f232ac6d70d71192636b86888c071b5c32445fb8dbe17ea300c6df0d0d012632a804885e31a6c17845f38d3617ca1c6c6b50719165635e85948bfb1aec2ca45fb8d6e1652273c69d09cd0e36336838c85e3195c17840498c0601222f9c601009100be2fe802e8bdf17ec01740218be600822f6c5ed004117562f78020800f175400345d38ba6001a2e8c5d1000d173e2e780068cf3095433c437987220de2448c0170151223e1b98446911b0dcc295488b89ae134c097842c911304a4170488787960efc2c548858b0a0f042c64883802e02aa43bc163032d1a963ce88188c831b1c32045f78dae1a922f5c87b0aca00bc2fb86d10bd621dc29c853700412206089828290ff151c2a4802890fb037c2d345f58bea00ba171c345068e0b8c187487b88d621e614c85a690ef16942d18299052e11a40104875894a16ea02cc059053208ba439c0df045d17c601086930be121c622b8738873716141cd858a8b97172c003465d8d7e197232dc6d10cb521be15285aa90db005c051486b82820a02434c4570b45219e0e3828090cb12642db48638212038c09848618422142c2c2485f87e21ce242ec3e50b15216e18f84fe8eef0a2414080e70eed1f762ab87dc90b3111c0ea80e7072600a2424c6d90d2e11ac42485a690af124c248802890ab123424780288d731ae42ca477f82b6140238ec71f0e3a1c841f5877e90a70a942d6485189ba1d722fac6cf0be90de617a83788d5b1b3c356484f842608b2426c5310b4519ee363867a90971b142d1484981b212f2423c26105c1211614587ba9087165c420c7e9080920fe28487d8907b12742e1883b8bc616da41cc5090b1917e62fc802e906f1ee42cb48358ac620ce3ce85b6906300bc2fd86af0c46046a34cc69b0d3120be14585a6905b0a442d3482b8ac616da414c05d046119e602e88010b3917662ec86788b0f158c2c34827851608b2412c3e90809208e1f484069043137440fc7eb09e920763c284f48ecb16543b2859c9037137427a4819893e16da40bc30309e520561f985c6902714c42d2481187da0fbc3b6477b89ba14cc18384f28b971b442e545cd8b9a0bfc3bd47738ee600ba407c059045d18ce02e86328bd317a4010480d8932135a405c2550b3520261f4880780ba101a402c30509e5172636185968b8f17242e34803857e0a2c16e48018d961a8c20346c58db2176e2ed86c50b351ffe01785690bfa1a4c35847fb85ea0e4419547bf8ff61eb42ac87be8ff716b42d587d5892615423e0c3e30fa91eb615b87ac8abb1f04246855d0b511f063e087fa8ffb04b424784d48ff716a42d5848f0f5915861d08029091e15823fbc39d06491fce1ce832a8abf1fcc2ae855f0fed1fe63f9855b0ab21fde3bc80290feb0adc2d647f38b5216ac15a87788fe3094400980948ef312143bc47ef8852136231fc2b3047d18c6318863e8fdb084416c47eb8f0a165a332c6b50cc91ec63d8863e8fd31ea436147e78b461f963d286d28c631b5c31846858d8e1a12340c6df0d01194601782c50bf61abc32847cd82ca142c28042b98ab60ae42d545af8a8a11e42d743ab87561f323dec29f047917fe13387bc8baf00bc2eb85fe8fc70a4413b47e18b2610223efc2c705b51f762aa80288fb70acc2d6467d8cfa1e3a3ecc32109fd1f5e2ac858c8fab15542c647d3858e0a0a2a8c5590aa11b7624f85ba8bc71b742f187d18d82165a309c7cb0c2519fe0fb80368bbf19fc2d385df0db51f3e2e184a3097e1f361d685b68f971b5c31f46a18dae1a8230ac69b0c291f262ed86c48c2f1b3c30b43b98b760ee42dc47c7805e02dc2fb86198da218623e2c41b076e16da2ecc5d90d861672319c3e9081117762ee86328f870a9414147c18abe00a23dfc4910b511ef610882d68f77169c3dcc6c30dab1b5c36a47b78b8612742dd47b584220b7a3cbc79703091ece10882e08f6317643d7c6c30b35190e23a84488bc3178432147ad856a00a23d5c6c30dae18fc11846a38bbe19fa33ec4090d461ad433e47a98dae19e23d3c6c10f4b1b7c36e47a38f0a16723d0c4570b4d1e7e10881948f3b1b742f186c10b3518b635f862c8f37154c2d547978f2e18ca3ccc50906420d623cbc5dd0d9216723c1c7830c7d1e5615985aa8f27084c148822c8f2316fc2cc478f860a13da3c3c2af00510e4e1c987868ccf0b941bf83610616199c36786588f1b140c280839f0aae00a23c5c5bf0b71147e26e85310a3d1e262ac85a88f0f0e542d447858d421e0e36b86c28ed31da40034781819611223bfc30508091df62a285248ef7172c0034779890600a23bbc5270a5a07541ca80288eeb153c2d547738bee1dc601085cd0bd5171e2e380068edf0dd4295476d800e00842e386cf0bd115462ad80288a9f15442a780288ed70a7c1414769805e172c36885f68ecf17dc01747658d6e1b7c360476385ea14923b0c0730829) (ReplayFast.packedGroup 6 0x12444278721045e0e2c0a3805707fe17a42f685cf0bf6185c31a84e3016e066c13d461f897a16dc25d8119075a0b6c16f85f5039a187c15e80cf02351f1e23387778d8a20b2330c4a30eed0e4e23f85a90b5a0e4c33045cd8f8617ec27b82190b991f0e27084df0b95079e24f874a828305040d741df83be079c0c142e985d219523bbc3ab09751da60d185268e970fa420e472184260a3c02f822e800f001c38ec7f90ebd1c4608682dc8dbf004c1a342eb89ba159c175461982a21ec442744f982a213e21c9c2b70f5a0e4c1cf844d0c32105a0f1c1e30f8d19862d685a910b2112232bc3c506f1186602686b48a3b20042cd437f89ca172c28e876681630fac2cd86c30d821ea432487a5080a10e421b85bb0b6e02c41bf83b30cc1147616085670b71139e22d81fe8923094c06bc21301ad119611884018b1e100427b43ed87da0fbc2e3445588ca04d21e9c3f90b9d0d8e16185ba84e7083c2c4418789c60fdc32a413587a612ea06bc28d029a08b2021c189030e04d40ba4007800e1b4438b87490ea2178c2dd82c305820fc439f859708a61b2c33c869901ad001e1fd800709d21b443df874d0eaa1c6c38483f10426094c2cd86c30d821f2c32486550f4a010a07fc7c90925010e12985bb05820b0c2db858f0b361b0436586810d32106c20e82ed076e0d8c2fc81470086139a003c6d104de001c139875b0e2a1d1c1f882130e9e1c0c1fd84930d861b0436587cb0c92195434087a50d32106c20e85bb0b6e0edc1768105058217e41b180ff028e1d64021c5cf0a3a010a139c26f000e0fec36882730e9a1d5438d870907e2124c0a8861885d713d43b385330ee109ce36884550e261c441f884910b2e20f436186c10c92195434087a50432086c20d841d0b760edc08282c104e617e421e82eb0b9d1156368821308aa195c37f815104a6124c36186c101fe1a843e587a50e9613d411685bb0b6e15942998535051e1b5e161866185821dca32bc21307e2153e2fd87d08927094c2cd445589261b4426e845501fe1d2a22ac4dd0a9e115230cc6c30d821b2c3e586490d021e9434c841b083a0d8c2dd454f84a6166c3d381510b1e0fec2dd82530b361b0c36086cb0f961924340869908360d8c20e449384261c043a283f104a6166c07f86c30ea6137432a449189ba03fc38c445981661db222ac0ff0e0d0e9e30485ec86c7041416085b7076e17bc2fa860b0c460e9c21c84bd015e0d8a1d3c21308b211542f4828d0466213c01d825100c50d8e138811b04a2213a021c043087905ce3ff85b681ff0df424984910a9e03463d685aa800f05cc15f86d101a216ec37186e10cf61a143e48363074e18641f8841b083a001c07f86fc800f19242298407086e001c202461981fe1c0a1d7c2130ca90e9e07f86fe86c71c0407fc3630b35034636887230e3e1c94385872108a616ec06883eb0dc61ea432486850e3a20944118439086e0cf417f805f00ae03fa003c30505fe00ec00340ff883610741d380ff0caa02d410a85cf0c35034638f87230e420fac22986830d2a1b8420d841d097612f42dd85b7075203e40f485d70bde19d430e80d108721a2c33d871d080a0cf418383d481a303e402180d10169001e1d386550432001a1d3c4e1000d0df62d485ad056e153a19ac11b0baa188a003c3af066a001c33042ef88a216a20ffc307080905ce36881730e461c7c385872108a60fac2cb883d0d861b0436587a90c921a043d28699104610e421b841d0b7612ec02f8057074d05ce3688173049e098c2cd86c30d821b2c3d486490d021e9434c85bb0b6e0b0c16081ff04260bbc38087030dfa1bfc1f8837c85df16dc3e587a90c321cf439c86eb02a20fc420d82310caa0edc02a84df05dd186630c805d046205443a7874708a6208a30cc6ef0dda035e1f58453097612f41d585ef0c46046c06880d70872101c33d868a82e705cc391871f0e42114c1f58597107a1b0c36086cb0f52192434087a50d32101c21c8437083a16ec25d84bd01ae00f41d3c0ff016a0e9c0f486190ecd05ce0b983630e021c0c37e86f90dfe084c1f885e30b760b0c160859706fb114c36186cb0f52192432a8699080e10e421b84df09c212ec01e83a70ed10d8e129870f0e261c4422983eb0b2e20f436186c10d961ea432486810f4a1a6421c85bb01620b040ff41738b361b0c36086cb0f52192434087a50d3216ec2db82c3058207fc10981730e021c0c37e86ff07e2106c2298437083a19541db8405080e0b9401d82ef89c21da20ffc70f0e261c4422983eb0836101c25e8439083a0edc06b803d011e1d9c303806082e7166c36087a50b760b0416185b70d961a6434086c30c92084c0b9873d0e9e1d1c1f8841b08a6195421b83b709760bbc28e837d0ece195c1b141738b361b0c3e582130d821e942dd82c105861b2c34c86810d9217740a8822d05160a3c14682db05b204640ff818302e6093403e86d70e720fc420e46d78dae1d141f5841c8daf12f43e784650ee51b4624f84a70e891b3e0d687768d8f01d4158823e8d7f095c00981888d7b043409846bb8fba00a419185048d7307d40fc81428d6f06b443f85268d1321fc292452d806a0f142968689035d1ad608980cc8d5f214429884f28d3b137427946738ce61a742d14415882a03cc208469d8b4a0a4438984570e21)) (q (ReplayFast.packedGroup 6 0x17cc3fc87fd0aa21d1c2d983eb0952114436b835d087603fc34542ed84a6124c13882bf0d8619242d6845108f202943a3855305d902961f58438808b001c022873f04a602943df859904a6084c36187cb070208ba052c25305820b0c15f828b051e0a3405281510b321b0c1c182130f9608c41c0c053117a129c3a640a58516094c25c83830eb60c34046801903c61cdc00985990d921b0436585dd0cca1e9430a83b50bde00bc311863d023a080404a822b0d7d011612982bf000e011430c80a50e861cf42a9855d05db16cc42a820f05ba133c41a8588814b0afc003826f05da1efc1c086f7025e098c16f81cd057a122c03884db09aa22f405283dd010e12da1c0c2530426166436186c10f961a043d2822f045a16dc0298147117a05cc3a642ed857e0bb41c1830d8eea1bda176c49304a6084c36186c10f961a043d2822f045a16dc029814702e60c320f1c3e50f3105ce1f8841d08360bb41db861e808b03fc022408185ba15fc26d40458926020437185b70d1609c4146828f04a6084c36187cb008a05cc30f86d70c0e21cc1fc83f700c61f942e5417387660fc421e40458d861a8415f828b010222e437185b7051a0a3c1618045071a05cc0f184730ebd05ce16082c302e501162db82c3076e0a3c12982130d821a0436187cb008a106c307861107ea0fcc303880f0ba1020624986e30b6e1a2c138828d051e1b04340808107e2106c21e8439076e0e0436b44738b661fe42a98746812705d4100818281030a34147828b04a60b0416182130972020430f85ef0c4604740498053061a1d0c3fc8738861b0e3445e85ad0e99024e36586150d821a0436187cb0462024c0a382ec81031b0434086c90cca16dc2b283ad07660edc1c78421083602041f9830d0e861ce42d78740861b1b0c3e586c904a612e4239830d0462014c209838d891211d43a6430d828e05442e785c70d4e17b432c853f061a0e32239c6c30f961144239868d0b8e051c2518230918b01744058783045d06e609b81b90335230e09c8154918318c425486d68c97192c37182750a2e16e245fc6c30daa20b414885a507161f2c12982eb05860b0436b84a90c6a1a42058c2c10586094c37f84930e4218d422e80b08d67118423186d68d470fc412987910d861b0436a86810f4a20b420d85b701be118419986b28b2b1a8c2ca48bd88ea104a45dc28b109d17ce3ac837d86fa123c2f947f180ba1fc245cc6eb0eeb04bc13182da8be70df43ba82b510a902ce1f5821300ae02cc2f94383891216b20c4c3830dad06160c4818503b608022aec2b70ab90ed61d583b5068922de23588b5852a169a359c2c10586175c36b86b3052615a4459c5390b4922c617a88af87220c9a456c3311159183630685c706620112450c65d061104ee09d88a0837b17c431b8291042606f2455c391089906f63c981bd115522b61f9841a915709ec0a3819a91530fa420d489d84a21ec406b877090e321c4223489b8a8613fa44bc5cb0c3d21ce21c83810879078e2b281e290e3044c226438f80260e3a176c0810b960fcc32a82ed08352166072804d00ed203e0a3806304610bae109880e83c705441754103842608bc13b827500ae040c0f1480f851e21ca3f2c14704611ec6109828f101d1c86129859b0f061c8237fc25310b11b6e14985a5037609d230fc2c305821d9a1c7c3ab076e0d12003c0070e2d06662dd82c10586169c2d184bb0cc20a4c1c28772826b0e3c1f34007826a09bc003859f03321ec438086ff08ae1f9441682bf05860b0436986db0f4a1a6438086ff093a093c12a861e8f63094c0cc46a988ce21c20ccc135000e066438088a90dfd066609a80070f6206643a286730522084c416859b08671b0c36086030f4a09dc21985ba833322940cc86738db21f243c841998522213c0a38213045e035c30c874504de19cc416838b08c617c431b86a91136066444b81870a81226e36187908333180c0cc47b1800e1ec43f2889c8f6322a436287b10bb6226a3f2c457093a20b43f285ba9153115c3bb461387a20ccc1a241bd8202224a0ccc03d008209ec32a81e1114104d60cc8431000e04d438082531151036e1098291105a16941c581bd0c62036c06f80590c260252318c4710baa1a3a0dec14d01ae06f4318818891531b141488213105a169434880df114f1ec41174691871611c4348802101ae22962f086cd0f2104d609a849f1147178c2dd43a7874e018a44ec59b04260a4436186c10daa1f2c30187a5105a21ec13b85bb08d212944494135913a1c12041c46902690116210841b008a020a01dc03b07ea107219ac771066a1d9a44ec00704a62272251c05308250cd62518661075611a419a84be9143146c0cd489d8d8a227244fc3210a0d22762ed84310f62226e371864b105a11a443d82c10586084c148884f01ae224c0a387710be209ec3b386370946066c2f585b691330c842084897909e035c44ac1470ed9224e10980d7045e175401e861d016d21663d884908fa303ec25e4199800e1f4442c870104260a44129859b0d861b0436a86030f4a169413a85b90a5e145c0cc85630a4e1d4a42cc467105a1b4c3d286dc90330fbc02b84068fa31f4400347c5895a1f123e8c7d10e02119c41b882c8fa30b04161843104a6166c31ac25304260a4436186c10daa1f2c301882d0b4a) (ReplayFast.packedGroup 6 0x90411e85010a0603c41cf81d5005103d6141828901ea072401440d3874203d401440b587ee0f4a052c649086e02942dd83b3020200f406981e90bde17e43b3861d0b9e1f0c05a82190ca91786429848f10aa15442e8c2ab0b5517361f2842309a50f4629d8816858b0a4414b82c50c9e17a206cc083097612f41e880d90ee5172e108858c8b5f0f9426d45ad80421aac2a0428f851e112203bc0f100ed15fe07a80e9050915ce25385b686ef0e441bb40e781ce03322a6c1c7035d04c607781308293053c0a4876c8a7f052c10a823089d71fa420444cd8ae6135a25bc4ab0b75106e0bf81f908350f5e17e84df09ed0eae1d583d68953129c2dd44a388ce2092250c44701fb0f2c29240fb81f603f42dd449387520f5a244c45d0b4d11ce1f5845d080d012602b8048883707c4293414d829a2252199c4ad0666106a21ec28b08a2169a21cc5650be90d8629d84f9070e168a14ec29d0baa1932081c1030c610b961728360883f082416e440389421f421fcc5d50c9a0a6a1dac5c50b350e4e14f8280871f0b0c43a438d82f60b3412643838356149a1a2c6d5068a168a1c0c40304610dfe26e876486bb151443743458f521954275840486771e8c27a430d82a220742cc42f389be13842e342ed860e0bfc3b6428f878a1132128c1531035078e2a6854b00510736039823e837b030c226417385e60cea07fc28303920a2206dc297016314f42d240ab89c2085432a409384d21ef202ac3f30662107a022c055042e08ba021c6c70f0d00be01780070086011425c84930dfe22fc05880db0125011616082c3092601141a2809389261b0c3e582530daa20b41758213052208bc2d286ff0972024c05584250e5a1a4445f86a28157024c24986c30daa20b414885a507161f2c12982eb042608bc37f84b90dd223041ae40938852108c37540458522124c36186d50b4a14bc36087a50dfe12e407f83e50a12160c2b188bf0b6d010e049800704de00bc2cf804305220afc02282ed051d0116049802f02e60112049c02f037a094c049800704de00bc2cf8043057e094400e80ab0ce6078a055c6eb04c604bc16f80ab039a0c320f1c253114a078a186c0f10579078e416829108a2094c0f14251800e09bc2cf829104260f9418686d90c821e4c117814500a609443758263025e0b7c26d81cd01ea0af2128c50906421064283848b0fb9024e01780ff011a006412886c50522001c41685a508a214bc04943458d861b54416845d0c69010e021802f037b094c14882c10586084c3c886c30dfe1c8436a87cb0c0620b42d2822f08ba11b41ff8655112606f428d827a861b001c1f28291105a1694228852f09b604bc00c809282e70a4410982511189010e017800702e6010a147c30d0de1036e1488213097209441478423068a1a4c06b822f0e62124c00986c3117e1b5435180da82e70a4415f8213097205cc45c8253084a108c24986ff0dd21b0c45f86d50f9620b42d2822f05d60d76351869082e70a4410984b904a2124c37f88bf0d861b0436a87cb0d021e9441685a50f621e4c2db8691028e05ca07fc25105220b0416184930dfe1b0c36486c10daa1f2c33287a5105a16943d8838b0e66004c07f85b7076a0a4424986c30daa20b42d2838b0dfe1b5a07fc38f0ee5010e003802f05220afc021804501fe0c361298618808b00bc1288345008a0c321a2c25111490c36148825103c60a3e30c873c83c7084c0f14043800e00bc15f80431172094c3c886c30daa1f2c416845104260a440f1c4a3045d062624584870051010e02185e10d9a09442cd409387ca14241ab84db0b1a160c1e48081824e082401b4043800e023400c8251005e0a4410984b90f26035c1178145028e014c02a80430102094439680130b361b0c36486c1117e1b5433287a50b6e20b406d838f0d650206209804588a21dda021c2c3057e0f9428481e30a0214bc2a187dd0102010c2d2874108f604b422886d90da61ce426c85fd0c021e9424c84e3086e16dc1d9837e80870afc29785430fba02042d2874108f604b4369873909b21e941fb84990b9616dc2b2861e805f084c003804500860a2c049825309261b0c36087cb0d0208b4117814700a600bc3a188c500ae1bdc214812f04c6007439b80a307d201f43a5841f095a0cc444b402f89261b043d286c90cca177436187cb0dfe094c21286f70f6200ba049c28b0586084c12984930dfe186436186c10f961a04116822f028e024c390805d00ae157437882b50f5a10a4097885506f60f8c39884d70bd2126430640938516094c10984930d861f2c11681470d821e94340861904de157439e842507261bc43a3809302e616da021c28f0ebd00be16082c308461cdc0098189066617e4017862d0c7a08040214189868a0d0c1d58188851f0afc2d684cd05ba083c42a4093894e1d1a022c007008a0afc109826f04a6024c14588c5051e1bdc176c12f04c60b7c0e682bd01ea03c426d80ab07ca0072147c21304a60a2c46286190aba1bc415a87ad025e2154146c3e309b509c62a985a88127094c15f821301261864462830d0f3603fe3ba86f08127024c3af408181021f72049c2c1051a024c07f4081825a0202049c253042605442cc86c30d921b0435087cb0bba08c402b84010b9a1954315863909c2024a07fc271051a0a3c17684990f36))) (q (q (ReplayFast.packedGroup 6 0x1c9439587fd0a622082147c1b30ff619fc3f9800b051e0eec22781170ef211e401b88f1879609ca23cc11708f200d425a48ab8ce61cf21ddc2bf0776045c16688ee877706cc156c7f30ff60aae005844f051f03a408880cc84fb0fdc12141b383660eec2d882ab055a09f4455802883670a3c0d98323101e0eee47883bb120223d415f88ee923f07142c448f59202223a0d9c3bb120206cc47a8117120f14b401b48f587760a3c0d9862d0a1217ca447c88f006d17ce48c890706490a3e16681b3077623d44788915006e0a3c1e588ff11ee17cc2924915888e112445888ff11ed23d63fd88f511e600dc2968446920f009c42248f383f61492467c7811216111a1ddc5a9122a0afc16688ef0775010e12d804304790eee0d9890711e60c8c22388cf06f20f1c1dd890b0182244a48ec5970d861f2436a87170eba1d7c39382130522192c3bb491b8b7e1d7a479c915120e0afc16688ef11e5244648888ea92330e4417a832491e7111c1c882f511e5245e3c38242922b00cc1bc88f4920f06cc15f88f1120e233c065827d0b62242c22382c911dd244e139802891df2444477490b85ea003a483c5a9120d1ff63fe870a920f242c47882cd120e24462588036920f241c48585cd1221242e48382bf121623be24c88ee922322c4223490f919e23fc45e44c7898e1622486c34b072e0f9a485c8cf022223fc223839105ea23dc19349098f4a16ea483c2cd0b521fec47a82bf006e111c24c84b111dd241607385b091ff0134124467f86960e5c19641f3872e16220d9c1f3036623c446341f782ba075a0f9c1b311e200dc0fb84fd0cfe00dc0f9814291e3045c088844883ef240401881f7001223c41a684130492233a478c031001a00241938025019a233a0fbc1b3001a23c447f84fd03ee00dc064811708960de41b788f283ef07dc481c1a7028523fe47881b30ff623fc08b88c691ff112c06488c691e323c428488fe920307ec0f9852691ff06cc478834b0ff623d40f7c03703de07ec2c448f1801a0c94012839111e223d608b8111089523c600488f483670b1c47881b3069a00cc004828f0492104a47ec8fb00ea0574014424981ca03320d9c033058e00d400488fd09fa09241e283cb0a4a06ca124c88f006600d400481b3851e033401181b3049123f601982c7001a00241938025019a0a3a47bc34d08251f8e10987e291e3003447888f706ce23ca275c4eb0b2d23ee3c388f984b608f247bc033058e23c400680090a120c9401288f5819a1132479c5090649237e46f873c91e30b1c0198009001a0cac01280cd0ff61132477c8eb114523b642884f70d5e1c640a8870691d716fc2e18754839b09a40e648e98a620c32473c8e70ebd0926124814291cf1d4439f88810e2d239624f875491c7127c3a8485190a21d5a470c49f0e9d237e233874e91bb00a41b7868891b7009401382bc91b309542ce48d7859a0b7a467c28f06f21132453c41700a6229a3f7c0290f0e233a22cc3e50fdd09160b08244815f02bc22c48d584c60932469c6270bd9124e1ba884486870d0c24983468d1f12cc34744398ace10e2468c5c30f89233e037823e8877117421d478785621e1a466c449088e030c1b780289197056c28148c982b208f20d4c1a9006d231e1648036918b0a8c1508028918315ac45fc56d006d22e6292852b03ea15ac01b48af83860fe2452c48108fa00a244ac25f1129183e26e860e82df07440b748978f3a12a244ac0430399224e0378269047d22062e185970d961a6436087a50d861b5424f83e908ce19b443d84bd0cf219842dd80fb03d220c243ec5c10d6521d608b888090e711f422648458a5614940fa81ae86e300341b881b08d1f0dbc014847b095702f4224404f821e013a1a0c305068111c626e88130a6221342b384f507a203840df85d50ee21a3c3b384a5095611c241ac20d03292076287858c9037083c17048178b0a160c10783e310aa203e3d685b2826b0eec09a4601899204b443f85888b7b195437085bc87671e9430085bb0b6e10dc0f483b30ffd1ff639281510df51fa60118496809f013c06646a98d521cec22e87448fcb1fec227844701d20e7424b47e1802e065a3e8c1f9006d0cd62e08334805f087401747c784aa23123e2c21d000d1abe28986ae84a314d412847c381ca00a2162c299058900be0c0802e8a970d942a5430d84a60c323d3c5c50f8d14b61e5852c871b09841c6413b837604ea0a0c1f10281153609f854c877b0d541de83588f471b0c3e5884e8f3303ec06c4793893a115c25d47858d0e0a02135c26b04811dde14885a48eeb099c11e4747827e05aa39bc1ad0a4d1c8641b85a48dff0a942d940b1852602c2362c8450b2d1ace23385a289830e2c1c284c08d4f14c426e881309ea0a2c0a2823c8d47065c0ca813d02dd1a462dd868d820a1072345c563057e1e2a339c3e91085196623785a6860311b418084048c9f0d1418546418d021e943e2463580f2090a316c375088d18ae3d385b88c470c14308461984aa231402e87e08c23165c3c284f6850f032c143460f8a6213d211ac7cb0daa0a6443e82348a2b10dc28a85b68c1b032c226460780e6104a0b9c35702e60d622a5c54b063214941e482f68bfb0b1c2fc80e50ed517e612d823e8beb08442c245f38ec622ba2f7c23d07ef0a9c154802887a7) (ReplayFast.packedGroup 6 0x81c0a1416f85f2128c04e8317041a00a204ec3bf07961622045c10f05ea1134438828f0186126400684b1006e022c188850f005205b40ce8205013723140eb408b821e0bd422680c3001a002c0218511040e07cc140816f040e05ec0fe85630aea20cc127824d031a022c04d809d09b507ce0ce81f503e600a2147c0c305f213f418d83190052128c01b819d040a0a840eb41a790562372087c1a7021e01ac021828f064a1114141432590e222e2147c1a7021e01ac021828f07220a3c2228289034a0a8c014428f889a09fc29541a7821e01ac46681a50086103a087c5a91236069c087419f90a2165c36186c10d961a843d286990eae16dc27986af03d214f42d08735033e1d4a087c10f051e0e5c20684990422050a0bec75702e314c43ae41438b12158c41d410f82fa043c035840d0cae113406188710652010c17c851102860a04435868703420c9401484b1063a06ba0a1c657089a030c43882f9054205c4014831d028510360358329008610320bec5a909fa0ca40358043081a195c22688710942030c17c86bb00520e5c0a1817d11d5050e0a184a3896206ba206c40d09430684207c2a105011036223844907220e4e0618028865301ac46786570c1a003a0f7c9210e11069e37f806a82ef06b4144410f80d6010c0878177073a103c45283f710ce09f20bbc06b021e05dc1a6840d034e22c430681ee84730a7c0e641ef8a2207bc0ac800e83df097428841a789fa0c8c13e417780d6043c0218607082601d40368177034e0ca41c8887310c60c74288829f0bfd069e27e83230d760fdc0f74177821e01ac0218413072601b430384a11162144400d892310e212c40078159006e069c0bb8207050208e40c644a1882601b403a831d06510e4e036807506460ca61fb802903df0a040f6c1a1001d043e0f7810e82fb12c40f6410f82fa01ac1948043021e143c306832b004e00941c984a083db00dc19286b903da16221c9c16b027e0e4a192c903006d05f627e806b0086043c3068509064a00942504143806e069c0be814289430a7c0498634821f0e443fd83f709fa0a04141827d01961f0c0d0890a8117043c04543278e7e06ce495875e80d70c9c03581b308fe14b20d9c06b064e12840d988ea894301ac1ce832709fa142428587f708ea22320cfc40301b101ae3fc832700d6067c48d850b09fa0c8c47d8379924a2472169c4250c0d067e17c819f11d606be2cb86c30f521d7c39f84a30ea1067e1938509064a0e5c48c819f09fa010c0d788db11161264258891b006e08242c482d90ac6093c41941af835e23fc22584b104b600dc10485890fa21ae4025824c835f0ab421682d2833f01ac0cf41a98dbe1bca0cfc03306f221c2087c115021e112a035c3270352128419184fd008617cc03588bf0a4e24a40cf84b5089101ae25088bf0a4e24a40cf844900d609cc0e4820f09920b72035c1af00d608242638412833f24c435d819f006d17ce19381a90646142c27e85f311d6223647d888c8be712cc22480bd021215d426b41a9864e142448c85f30a4a14ac2b58871035112861b984a0926b080c0eb40fd86e603f2499c3730962111a0cdc27b04ee07840cd49318182003a497c2d905ba09b4431492d89d6037c421404b8096003a495c4670ea1241e29281f50a551fce3a1871b0c661bda2edc15702850eee0b0823c85a7090412182d309b50c9e3fc8043064e0e743f988a5120e0a3c10788f30f0e096c16c4327864e176c438836f0ff622c4147834d077615dc291892b11e607dc209492b824e16ba0fbc07500da1e1c01481f7001d0eee19385db10e222c41a6836f051e1fec05e8449082612cc479807500da0eea48fc8eb000d176e19385db051e143c01280270722248c22686b500122112487c29104f5176e19388c1064e14441a5834d121e0c7429384130bb60dcc494891f00d524a60d48526921f1fec29240bd817a031c1ddc3bb005101ae014806b001d176e223811308990eee3b4800e864f1fe41934113822623fa193c04307762404193834d0696246c48384b3121e241c25984b106f20cac22680250932013c01b82090b12158c3e885b7049a1b8c12785da864f0eec4808907064e0094258837909661444226804f124f0e3401b490191d60be42cb86c30d421d5c3af86af0eb90eee491850f0776241c49343bb92461f9418e83bb0f0e096c480840f047d249e1a6834b09a524963828727005e1c5a491c8b1064e0e74223492182a21c6a48ac2090b11241e23a87f29203111c48a803306f1157e0d2852a851f142c287832680870b1c02141ef8a5a1fca0d9c4750a59010e1478043036613f41ce855f022e142c47d88f30962130c0f748f588f600a2155c3e90e85010e02182f5055606ca339c5bf08f21d0a2ecc6730e85097612e8240808706cc2ec828f09fa142c23a847f11e60e7402148f391d6223600387268bb30a3c0d9852d8a121fda23cc5d910490ab612f8240851f0a3c0d982ad087e23cc08b8479114a11d408b888d0a5a12d223cc7f3001a241a156c28f036611e41a588f5055922360d1888d006d23d645282730ada15ac3fec2cf006d0a3e0d9828f08ea22943fe8117096a0efc47848218f0e08fa3fec28f0ffa06cc23f8475081e143c1dd839d0f0e17e23fec1b308f30e7445882ab064d0eee47580070e52)) (q (ReplayFast.packedGroup 6 0x196c237846b0cde1cfc187875107560b4c0d441cb85160a4c14a823d047e059c0e585bb093212bc471877301ee0dec3e1844883970a5414982bf058616d436b808303961d420f6c4e90f1616dc33682bf05820b0c47184ad0bae197c33a81cb0b4e1694228838b0a721dcc1d5846f05c61cfc00982d30de5072e1458293052a08f416d877302ce04b41bd8028839313ec00541c58086142c48d8378836b0a840e582808087010c2aa87dd018606be46287d2834f229422440438ff2010a0d0c8e31211050e3f385b8822b229420b40cb88a20d6c223406b81ee135c1a784d48087010c03581190a16002c065850502ce057c0bf8143022e045443a82370499050e24c8119122223bc15f85970d821e940d380c305520a0a07ac2690fdd032e08c80a10d3614ac2228037022e0a22021c06b0016010c282816701960324466844f06de0b4407a40cb8232028401b4043923601ac08c80a10a16002c2cb85050d0e149c29585630c560afc1b78687006e03240218449019615fc24b41198ada0e0a07bc47711e902861b9856b0a49010e06480430d1d027e42c8288812b0b1c46a406b80d61424005809f12361264050875f0e66165c36186c10d961b543d2869903421d4404a810c8143087424c826f023212c4259873f0b2e00dc1f486c103b219043d286810b761d2c0828650813f01ac284891b001612640a1875f0b2e1b0c36086cb0e661d7438b86d50f4a1a642db85bb03d20afc0d087510bd6025407b8411082e12d421780a1077e0f1404f83a3118a0b6a0d0c4990b2e1b043d285b70ac611d425884b3082200dc10484c6833f11d420841439236165c36186c10f521b543d286810b6e16ec3ae875f0e661cfc38b81e90aca0fa43a58301020a050c237877302db0a5c45941439046169c02f82970ee504662cb86c30d961f2436a86990ebe1ccc39f8751109206cc359845501c722bc2d340958b7616dc0f48451114a169c25e81b70f3101ae04a806b0a12142c00580e3021a22940b38504821b104420b8073085d038e475875f0b2e1b0c36086cb0daa1e9434086990e0a1d7438b88e30ea2094c48485b7057e159c2f581050806107422885930822105c453842f01420a2c04f82da8197112414281d111490256035800b08ea190c2088417084a216448d85090a16014c2cb86cb0c2a1c1439986f304ae004c04a8119053e0b1c071406b80d6239c14f82c704b617f43b582810f7a08fc16d80cb02ce057c03c8097036207c4126408b804e1fa2035c5090a16002c045888b07c623140358393089102763208772811711dc23d80290a16002c462806b8a0a0b1c0b38784808707441424033806e0324227400b821a01ac3fd808b073a0cac04e8043089e002c242816d019a00c4019877902861dbc0e485aa828719fc0a1416d8116010c2e887788087022c1ce810d00d60cac04e87e508f61fec227800b065a0d3433f8043019a042426c404381160e74086806b0ff602743f2847b0052157c196845100860be428788c5041e0b64127825b0ce617643f588ed115501ae3fc816d00d60bd404e844f0016022c07480cd021204341ce8029001a13f4021819f0ec61dbc2bb81c905b9067e22780e9019a0424018839d0052114417c81b5041e0b7c0eb824f0f0e098c2ce86c30f521b543f985bf105d05be26782dc82db043428489190116027422780e900860e74014845105f2083c46282d9049e11e439f41438ade09ca086c08b08fe050c23a88eb114a0274228804305f205b417a8313089e14440b7875f0b2e1b0c36086d50f4a168c3ab85310ea6127c08686dc82df083c3b781c9125d05b604588a5073a010c03588c505060a0406581ec8287022c452839d008613f418d806b0286026e107809a82870c6c452839d034203d407ec0cb001d039e4628284813b1fe407e809d11d60be40d7409d81160e7423d8029098a130c0a184b301fa114402182f9040a16242b1816d065a143c0b7819f013a0b7c3c3828b049e039a0cfc4b3093217642db86e10daa169c145809c82db022c1ce84c50086142c0b7891b02d905be045839d08f600a4220804301fd03f607e808b08fe05bc23a831b12010436475875f033e1eec2cb40fd82de0034045843f073a1d8c3b789070ac6050c07e810d108a008c0e485ab092d043624c81a50ef223ac41d40fd82de022c21f890701fa00dc3b788a5038a0724086804305b905be045804300d60e7422080f4828712c42598036821f043c34e8718821f1a7427c87068117043c17a808b088d039e2df859d0e561c6c3ad81ef0f45038e16e858109ad022e08782f50016022c071844d10e22412071c1430116043c17a800b0086113443886b501ce038c04e88ea82db12cc24c809d0f0e165c36087a5124a16ea0a1c043021e022c17a8871089a002c07386b501c6050c04e82db02da143c12d88f2813b12c404e416d8a22084413082d682870c6c00582f5089a1ad4071887101ce0be4251809d883e00da045c08b054a16c4045c91b021e0bd42268871051e030c021808b02860c4401483f7050206740e2809d006d050e24c80430a2205bc01b820703e60a041fb83970285022e08782f5089a21c414780c301160d2c188850f00522314006816d11e200dc0ce89348117022c08782f5089a21c414780c3093214440b78037121a) (q (ReplayFast.packedGroup 6 0x984108850f017a0b7c16c812d024e04bc01482e5003607441ee818d02f600da03bc5130066010c035850f00ee1ccc3ab873f0ebe1c5c2cb86c30d921b0435087a90daa19943d280db052a16dc2dd81e9019617a43568569076e0eb41a040cb87a2163c18040c7844e102203bc75f00ee00cc021806b0a1e032c399873f0e4e165c36186c10d961b543d28699016216dc2dd82bf03d20b0c06381b30ea203642d340cb843a143c398873d0b2e1b0c36086cb0f921b543d286990b760afc063874f08aa038a063c0bd0422099c3c382d8817b0f8c171407780d601dc01985970d821e942db85bb0ac60afc160802511b9022e205840500be204203bc549033d00ce02187570ebe01dc019806b0b2e143c361875d0daa1a841fd849901961594238873280ef010c3ab803300862144035850f0b2e1d7c39f86c30d4205c44028732809f179c3388015068500ce019887f0a9215ec2978499008601ac287804f114a069c22380e51162105a027c499009e165c36186d50ebe03342d1404f81ee02f2019c04f0016126403b80330ebd01de45281a7088e0dbc3e184168067165c019804f0d861b540458077018e03363a880c188ce1cfa03bc0cd001612640e480f70052030424c800f095601da045c04f00d6022c4714077814201dc01b40cd801a124a045c00b0932072407b80290182126407b862d00160724014850f001e022c2ba80bd89a6135c095842c811702840ac850f1252048426a842d00de09aa03bc56d1251013e3af84990066013c005806b0116112405e8077009a105a03bc4490c5a0834011800b019a003c088810902ae0b7c1368077082d02f6223862d041a009c05e852303ee105a045c03300d6114404585970d861b54063c727105a1c5a045c161004e1e1c3ba404f806612640eb806b011618b401181a3001e112402780c7071a223a0d1c1a303dd075e0ef803300d6008c24c81d7089224cc02780c7124d075e24c862d001e1da405085750ada08ac26b415782ae068c0eb41df80d61d7c41b81de8457049c01b41df841a06a410684510b4e0a2c42341a9824e133c08cc8c10b11040e136809b825e0b82019c499006615242cb86c30daa1d7c29785a308a22332019c043020601ac24c800b0b2e238436186d50eb607240d48033034a026c2288449126603241244103893200cc0358119020606943af85970d861b540ef84510892111c06483730491077e013809b8b4e0a2c0ef809a83df05e42ed411980d6143c0f785970d861a843d486d50e661cfc3af81b3060a169c202840b0516014c20081450456090c38b403386ea028408c803283df002c24c806b03521d7c0e481a5041a1dbc0f78781001e055c04d41ef834a1dbc22881ee8493046401b41ef8d8a075c0efc28702ae003a0e4c3e30551067e153820d033d06a607b88cc833f06940b081d682072294466406b80d61efc021851103de01ac0cf85490af621fc45281a90206001c39380c305461f4a081c8a5020601d447b41a98846136c07588bc833f077c021851103de01ac0e4819f0e0a06a400387170e4e094c2cc86c10f4a09220d4c75f0ea2002c2e481a90daa1bcc12b859910661b0436587c90ac61e9434c88490b760afc16087270332096c3c3845105b61b1c35e80bc849316ec15f81c903cb23140f2419f8016010c0cf85108393151c1b783e1063a11f41d140bd889218b40e48417017a0922035c1ef008614440ef87570ff21d7c39f833d00d6165c3a881b30d861b0436587c90daa1e9434c884910fa16dc2dd86610a7614f40f4827880d7165c36186c100d60ca436a87a50a5e15f42b885bb0b4a1804401432987ca1b0403587a5096612c418bc5b7006e158c48a430f88de22d2172c87f12250b061fb81e585060a0406182c083bf1fe402181ef0a221d7c2cb82e511c507760ef878b03ba07940c142e5893201ae36087a50d861b541f282e300d6158c2bb856b0ada1e2c01b82bf024e0b7421e84d685c7151c00582a885a70e2c279406b87ca01ac2a4827280d700a4096806a8583069401442a98a8e0dbc23b83a285370e242d1429585321962147c4690a76168a13cc0210ee219d43b383d501f612fa0cfc423033d08de0e3874681c721f423388490332038a0f7c1ef0eb907f6183853b09e507be0f780430e0a1d5c0fe85c90e3a087435086d50c1e1abc4268813029e0e1c07085e3040b175432685b70b76159436b829a83fb1d5c21885970d861c7435086d50bee183c357884d102606fc1c380e1004217a433581fd0a3e12bc21c41fd87620b920f9c6a10daa1a9a0f8c12f08b107be3fc875f00861d7442887050e2e23a43ab40cb8bee1b5442680cb0a3d010e3fc8042839301b420b41a9884e1d8206bc085001d010e0e480d70352150c28281670086057c422836f00520dd412d81ed8f0e04560078069047d040e03a81148183030422440d78086142c48d84310e4e247c25c85970d861b0436a87cb0c061e943af87050e2e0a444168777005e094c06b838b0c5616ec1dc82eb0205072e148821304e9071612982570dcd06a648d875f038a010c2cb850b0e0a142439386cb0d321b0434087a50d92199436186030daa13a4399875d04b607b42b285670396169c2d2838b0a72145c0d485bb04f212bc06a8772835311442b282c30b6a187c36b8439115a) (ReplayFast.packedGroup 6 0x1a921d4c585110a15ba1d3c17d0ebd0e7e21485ae873712bc3484397859a1ff20bfc39b072e095c0bf439b8e12095c37b43978dea14c437843938f0e0b6c16c812d0723083c0144347860a163c308880502a2054c0a583ed0bca17a41c5838508160d1c02e80148713165c3dc8294870f04bc123438189de0e02036c14b00da02aa1c1c12f04c60b7a088c21107ca143c052858d0a8a154c2ad85510ac2067c09683cb02220b740fd803685eb11bc02d851c8537166c36186d508da0a6c17a4379894a03ec25e403f8f5200fc2394091842e015c118406d8b1e164c048400f80da003a05fc0bf001d0316062800e80cf019c007406580ca003a01cc039001d0dde37586ed09121bda193c07109160c8420c40f781ee0c9a08ac1c902290dc61f4864085eb0fa4420859a855b163c2d183fd09e5073e1d082db05b203bc0e7802880df01bc106408f8d82023c3d2824a80e701cc156413188d2168a016c02b005a15a2085c2e105b2042c09842b58df6084c37c405180a2003a044c089001d06d628482f482ff1c1c298870281e30e8406981b480f70ad442a400981e201ec004817e856b0ad440d43558412235a1a8c12f04d20acc1708287041e154442a832e844b0894375432f856616ca034c069001d07de026823e83d7160c2c283dd03ee07ac29443278d1e21c20dac283036a03a4014431186420cba0c9c2670d8e1e1c0c9429d918a0b2c16e429989ae13541f2842c84ff1b043d286c30c92145206ec14b000214fc11680dd074d092e2db81e90b75091e13687b4844b0c1437441c3846208b406e81c3053905ee330883109790296108850f10b9026605285b6807f1b543d483eb0912168c20281c301ba0e242f485d50042182c32f86ab048e00fc0308225013205ec32a403f800600fc32742478f520fac20283890c920c1417d85410132018401f803d0caa146413f40998f5210141c488190132171a122c3e90e75082e1f4885e83270eec014416782ce00a20c5c6a90e9a1d54229874282f70bcc2718540813302ac10a854109ca1952025c04b0131025e167824c80970acc0258097084e10a413682110a1e1fe42a881210b960e6424a40998a1e0264029817a8133025c213842911d61cfc1f485970d861ea419384068097012c136806f025221b204bc04b02ae025c0918926812f012c00b826d014e0194287826d002e08441ed819503de0d5c09e8337001d021609488828097143c043809904da005c0258193066a00dc19b80850315012e04c826d002e01940378097048a012c1058355066e081c01b4245801a062a105c04b06221e1c014820b0489026604c850f02f509160ca824705ad064e136801711060d5c1aa8129072e1e1c12280288317003c0ac8179032505ee13680170f3e05ec00b826d0496028a0bdc26d0482062c0d38017024605ec01b83d905320d4c1e4839a85330e7c2c642238d42183c0a582510daa137442688130366088c14c86550bda02d4318434f87820f2c26c434d82ce14021a5c5370a7217b215ec0b7026e09ea0e3c1c70361075618284ea81f31e340b18028811f119c36186c10d961f243d486810d32212441188a90e9612ec25e83a9011d03b616c82df118a1e1c0ea80ed0579023e07c808f10610d063a785c50eb50cd61328017040d0cbe28688ca82af09b444840e382ae038a196c15f0a0907ae0f5854c81c7038c224432b841621da144c3cf0b0d03fe07f8288865306942a485268407080c05e41e3834a078c295432580ba08ca103c20702f60652180c595100d0bd62aa885a85cb008c0b3878c85c70fdc2f7823f02ce01bc01440ff81fe06c2169c5bb0b6e0afc2b186ce859308242a1856d0b090b061f087d68553017c20341998b820662052c3eb014909262b38248854f12e446842878562224a13fc3eb0875012610b804884f30ae442a87da84d715743cd42498b8217aa121c5c10f2501261f780488457156c13942278426243a106c25b0c7d081601a837083ef0bd41bb40d383aa034a0f7c26d0fc102862a180a083cb00f40cd41df8b1a22141f341d787ea20520e4c15f07a50396483854d0a5501e619783cf06a1013602680e500f106f6182823f047a014c0a2867c83670e1c16941a784ce20820d1c2530d25067e09684d682e30dd4192416182c21dd20abc427082104ae2c9840681d703ac076823e824316cc17081290aa1045e014816111f5044608b8710821308242b6860081c7216420b40cd8ab60ad42d940bd918a0b2416e400b8ff2002a048c6a10f96119432a4077801201e2005c91b001501ae11384ea80171fe400540438e46084c389403384c21fb2005c04300d6143c019800b0ebe1d5c42887330eba14c42cb881f0d861b0435086d50f4a1a041e88077109a204c45680e1040a17a40a582230b8e0fd42fd40778a7a207c0df85a48017010c3ab85e30016042401985b70b7607a403b85970d861b2436086cb0daa199434086990ebe1c9c3a8838f116e02c40418773066a0edc30987cf0122108203bc0330b7616dc2b1806b057e0332005c5e3001601dc019806b0b760afc2db8563042207942a3836f10e614a413f892e801701dc019804300d6178c2878475001602f42db85bb0ac60afc07184108017002c45881bd10fd0426035850f0e65038e10888c505ba134409682e4819b))))) (q (q (q (ReplayFast.packedGroup 6 0x57412f8065047d046629c85370bd1024e0af809280f31a6403c41118b821a5c125884902f5023e2e1808e820304bc1cf40f782ca1dd4285816505621e3205dc1ad034a031405d836d005103c6109830081db143c2fa40df88da07fa06ac6c30d821b543d285a510061e2a05bc487051902d600087ae815f0ee408885590f5902b6152885301e216aa050c0bf00510226297811902f9016628587c0808f0a7c3ef40458626104201ec59708a60fac400402f84a61e42015c2690135004621185ae8003011401e81450c061f2c36a8291042616fc3bb85a70a5e07041c5800108d6118c06a82eb005e09dc113824f0e0a0afc09b821107061d14005819703de004439780590b2e1d3c0aa86c90a0e18a433282f90cd20d0a000c6d50b7e1ddc14885a7071600f40e086030426175430e80890f8a06041748655016a00ac000813704ea09ec16180b6805700f436a877703820a442d3838b0be218dc2f686270baa1874301821302aa204c0cd8047016e00ac08081b8811300f436a85bf0eee0a442d3838b038217a40228603042612e4097802f05d219543828247057e072c3f18137086a0fb431840598382180c36a881309da066c32a863707ea0fcc2e940458b3e022447587c5030202b405a86d50522167c47585a703160fec3e281810eee0e2c01e81c10c061f2c10986ed0e8a095402c8045101617542f680a10d821874313881301d902b6044859f11d61f1436a82910b4e1ddc297803d028a1ea4218800b015a13a428382f901be02bc44f801b07b502be2cf88eb0f8a060436a87770522169c1c5803d0382180c3e582130e761bac057887b04aa0114405834b0baa1b04313861d01db1e940aa838f057902b621886d50522167c04488eb0b4e1ddc01e87a902fa144c05688df09e202bc06fc4670c321bba057c7cb05221bac12a8045014102b61fd86d50b3e022447587770a5e0a442d3845102fa05c428987c5001610c4108838b007a07040a2821304c2063c0bc803901421bbc378887b029613b42f685cf07e61952050c6d50eee0a442d3838b007a070430187cb0426095402c85d50be218c42d6861d0c6e202c0a5819b0d8202dc3d2838e8113037c05784b90f961b54148859f04de16fc2d3802f01120bac0504089843a093c04487048143084c01e86d50522169c3bb838b05d219540e084b90f9608bc1ff80b50c6100be01e86d50b7e1ddc0e082910b4e0e2c30187cb0426068c01782530fc608bc17585ad01420ffc05640df897200f43e586d50522084c2df87770b4e0e2c0e080df034600bc12982eb0f2216b43e4864a81bf16fc06f80b500161bb205ac03d0daa1ddc0e082910b4e0e2c05a83be81bf00f436a85bf0eee070414885a707161f2c10982550f8e016431880b50bd902be25c80df074a00f436a82910b7e1ddc2d3838b0382002c07b83fb01da1bb405784630b5a17b40a880b481db00f436a85bf0eee070414885a707161f2c109825500b21e44076863081ef00f436a85bf0eee070414885a707161f2c2cf821306ee09543e380590f221ce4076c6d70865037e1ee803d028a1b5414885bf0eee169c2978451110a160c107856b079605f40cf80df0a0e00a418f888a81bf0f7406f88850a0e083c1918189033e00a201ec5bf0079037e2ab87dd0312067a056c4350c610226108839705be03b409383b9006e006c103404187ba22142c5888701a6133201ec7cb04260a44119884f0c061b543bb85a70716037c09d84e9008202242ea85ad0c3a182c12a86550a3609d413d8101007a079405b40a18daa1ddc30182130caa00bc28d81ca81131f2c10982910daa169c30187770db60224192846707f614e40db813b109e167c12987050a1602b437786f506ee028416480f7006d02b615f8387125502263e58213052208cc30186d50eee06ec13d803d015a1b6c08082bf0a7204ec2d380df0a5e014c427859f04a6095438280630c0a185c05b84310f420224375838703150226285826f0a0213fc0ad831b00a2035c04486ef0dea23040f540418f96084c14882330daa169c06f8777109e180c1ff804107aa06ec36d827b020210d405b861b0c120f821eac04107fe037c1c585d50c160f8209dc7cb04260a4411986d50b4e037c427813b07fe01041ea83e184aa018a1eac6d50522169c3bb838b0c06084c302860b0c2e17540dd86db04f60b0c21a80b682771f2c148884f04aa084c36a877702fa144c3e58291046604ec3ab41e58912018a09dc6d50522169c06f87770716180c10980db015617542f8861d0c1618dc0f2819b08ba1b5414a82910b4e1ddc301821307fe015c32a80b70202072c3f183d5027502d636a82910b4e118c3bb838b0c06084c05a83e0837306e40e543e185d21952057c6d505221ddc2d3846306960e2c3018291042602bc05a8654815f139429c80ae81db0b6446d80ec87b7142c1088261032d02be30181870a3602ba05ac435016a04dc11340af815e09ea174c1c111a60ba21eac02b016d0ba627688c285cf0b9c17443d3817a00da1e8c6d50529086627082190bf501e641282f9097601e445443cf824e0a721e2c28105a30b4446343c184ae004c3cb41e580c600040f243bf88c617b201fc45d007d0eee1e4856e814f019c05343b984220f9440e43b188c621e21d6c1270af20f8c14e43ab8b7e) (ReplayFast.packedGroup 6 0x1efc130821102b60fc43ab87510e7e238c2e1845303de026439981e50a1e0b0403e87ad071a1fb41d482bf01e21edc215807881db15140768563035a044a076c37d0a8a08442c480ed026a1df2053c261054a029a0d6c37d0359077e2a981df073209c20d6c83d0ea1013e1f588510caa17ec33186c30d3e19dc2ce833b009e1bc446c8714809f060438b82fb04a206b412a87710dd20894027433b86761c62167c127059e0b7a0adc1130ab615440ad87f483c70b4416e40e781ce08ac0f1433b84aa1bd20e2c1c50e090cd629784f1104e16ca198c3f106fd074602f81d10461053e26e8535029e13d215cc7db0572056a063c21705da031c27b40cf8a5e154427980cf05d90cbe0a883eb09ba16741bf86c3042a085c35087a904a213dc0d682ec8553167423c86c308a21f2c45d85b2835b0fac22f82a880b7016c0d640c98192097413d432b80be08c2193c6a10f521954063878e864b097401b42fb87d6139a178c2fb06be0cc417841cb842a072a189c14b0c210c06106828701fb03f406488c085c31e742b941b184ca003a083c1070d1900d645186c10aca07a432887a50d020e6a006c00d006a152c0d8403d807a1d52092c02901ea08fc2168124831f08cc15e8787041e15240d482e0831b06340c7850f00350bfe464800e84cf083429540fd8186069435b80fc834b089c29240e7834a157c168826701cd0be611582d085d708ac0f182ea856f12640ff42898a4a0ca4106802883a716dc14484ba81e308440788550832f005c28786a303a6065a0ddc6a10daa06ea094c7dd02520a8c16d40f1856e03c2175c2bd05d308ac172c24903fd0b261298704857b08cc123802882e70d5c1e481728577006c1958028853b0f741e3819f122507d610481f50b1105be1198247072222142c682d102dd0a6e1ee824909ad0a461f2883883f3142c10881270f820a720c8c0ef0a160844430801b075207e40c84273836a0b943f741fb8a160ea42c281fb03ea0a0212fc31b09fd056e139815a840b127409c416790b2105c2098321085d056e12f8028822716ac2d4825f0f5903fe0ff8113050d00c607f803104f5040e03b816681e703cc10287dd107d03ce08180f30aae056a04cc4a70131037610a80dc811f127c047428f8b220e02050c7370141078e01181e2851b10c424a4287889a1d2213dc4490e9103f607e874884ef11f43a4427589021d22139c4850e91099e22187488187030c3a440c981921d22132c36b0e91097e241874884bb12cc3a4424989621d22123c47b0e9108ce23b8748845f11d43a4422b86e61d22114c3670e91089e1ba8748841b0dbc3a4409987e2026206ac5bf01a9082e2df829a81f3142c07c41cf81a6073a102c427064d080e013820283ff111c3a441a788961d220b5c44f0e9101a60148069122e069c0b541ef860a210a0f5c3dd09a6067c09041e787be0d4a050c527014214920e3c405080e016c176413f827e071a0f2c75103ce1cfa098c4c1026107462c784ef09d501862f682ed0c1201820e5c2170b9d00b6252802d0b6d070636186c10daa1e9412485b682bf092c1cd86410ca1055e12580cc808b01140af40598422016205dc3e50a12160a050c1ab034a02ec01b8369040a0282091c21104ce0b62026c04d0fa502de0978425016e2252053c2c70fd901c621380710246109c28780a68247048c0ab41bb89ea08a42d24199857e0e1a04dc21101350186204892d00c105c62df859b0d82190414d877281c7126436888a501c503363658699019a198432841118f92033408841398d2e1b6437188490976168c2d38199070a22ba001c00302e1048643f88c10b0609cc1a4802906d20f32023c12f04be011a081c5090642108c1f280f306b2058c00c40f38846062444c40a7814e0cd401b40f184da2222066c6cb0d321b043d2837880df096c1f183dd072e0e4a005c00b019a01bc2d540cd80de158c15987ad054a1c5c1cc848d0e4e16243a88211054d002e06680f30e0a03c43d680290b6614bc2a9875710a2002c3a885c3061a0a1c38b40f18ab216cc15982a50e2e1c9c1538751025e03c414640f3842209b409087890f5903c62b1800b10aa132c115400b8f7e158c078837b0ab20f8c2d98817065e162414582a500161c5c108872704161c1410982530b3a1b0c3e583af109e08bc24881390e7e1d74271805e81e31eb4407852f0aa61d5c42883510e2e03bc382825302a20cea077c211020501be077806f0de503be2a884850faa154c39f820b01e6214422880ef0e4e0834078871681df03a4329406f8aa2123c3a885c301d203bc069806f0ca61c9a037c06f04c61ecc00341b981b617a2092c0f309b502a60928087015105c60b8830a81331a0c34287a90dc6209420382ff013101e637180790dc903160628282807700ec17941b785e613da0d6c0210ce9017e02b805f0ed902162a4834c80e301c404241a384a605443d58598810b09b40424157810e055a053c01704ca068c01483bd062620d40bc80d7014d068e18e83d906b1066e2c483dd07c60f3c01b418b8b820a3a03cc67b0d0a01e2018c035006212d20bdc0f3057608fa0b8c0210cbd059e0ac825c82bf003c209410b8aa216cc42b820f02150556191815482bb059c47d415b8a12227a0aac5550a0d05160708630827705f42d1413783a2)) (q (ReplayFast.packedGroup 6 0x6fc27a400580220014108805d00261c5c2df859b0d86000401c8727045e032400a88c104f60a1c3008249041a0f4a01cc05d002200142df85130b321b0402d80170e65004602e85bf00ba004c1fd87170eba166c36184b90445001602e85bf00ba1c5c04880130b321b0c36087a50d92177436a80db00021a841fd87050e4e05441b081dd000a08bc064801111821ccc1eb823500761dc42f6852f0c7218240e58737034a08040d180390d7e018a002c06d0009004611780c90b9a00441248109006d024602e84b900260fec38b85bf02fa21442cc830d0d86088c383403b8b361b0c36a85a50b46038406d86c10d021e943e586a1028a17a42f6849f115a072c04884f5007608c2048c3ab0dba07a40a581d707360b12045c6cb0d321b043d286c30daa21a422b852f03a501fe34087a507e2129c2b986410736092c3ff407b818a00da03cc6c107e2129c13f83b280bf1a043d283f100be041c25440059096118c2cc86c30d42118436a80db0bda19742f8863d0c5e1b043d286c90bba1f2c002406d8a7a166436186d5076214ec2f8863d0bda197431786c10f4a1b242ee87cb0d4200160a881dd0402060c0ba800501ba138435f830909ed01ae096803480bf1e9400b84390ae5015e131812f084a0d5414d80a9006d00be07084f5036606fc31840178d021e941f884a90ae60e6c19981e90ffd004e39f801300ae00bc00b8716805f1cfc009802f00af1c54001874f11021d6a017c003002623ac02e802f0026015c16482550ea201ac23382110a1e1bcc471805f07d20d1434a86e103a501ae2338221043e177c095405780061c4c47580790b2d00be39f8003002601ec02b875b0682237c3a787a7076a1c9436186cb0daa0f4434c85a70276168c14582970a2614bc2d68385048600ba02bc01300f6000c475859b0d861ea436a87cb00ba036c02b807f0b361b0c036806a80af166c36185910b26015a03fc58f09c2137c06f81d080f7000c38d8713076a01e6001808f0e35017e108826d032d015e35087a90daa01b432a80db052a031a009c0130e7d00be07e87d2803f0fcc1fa80210bd2197c2e3830906250056061887f01f9004e3ab87170972004c02e87330b7e0c142cb80150d86163c27084df0d421ea436a81d50196036c02f40158b2e188c36186c902a2052c0a986a10f520c9c3328593068e0fb400f85e50cde022c1a180e10f8e005200bc05d0e660fa42df83050b2e0e240f781d50d8611b402b86d5064e0bcc0dc40138e2e004c03c805d005e10a41f287050a1e005c0b980a480f3093c164809b0202034c1dc40138e2e01742df801304aa1bca009c5970d861b5406d87a9071201b4035858f0b22037c1a280130de501ae2cb86c30daa036c350838903fa17a41f6854f042e0bb4035861080bb000c3af405b87720844052852f10fe158c460811f01a9010e0218596805f16fc0a8802f0d861a8436a87cb00da036c14a8361012217a417681b6809f166c36086810f4a0e6c0b84043807e1b0a009c0130bd100d615181e28027166c36187cb0f52017429f83ed08120a3c3b282f5042a085c1764003806a09ac01a82790f7e00d41be8002801706a416e400382b6002c3828757006a178401a8003025e002c00987410e321ca4164815104c601ec0808735060a167415486c30a5e1a8408740138006002c00982c90e2d004e01a84dd025e167436186a10f96004c0a8832f09ee13d438f8263042601ec19a40138b3a1b0c3d486a10d961374097870f0e16098c1f5877b00f60dfc080821b0e1a0c143c7840505e2117c0a44003806a002c0e280030e061c1c37e84dd07d61d942f082b48007002c0e280350bc2000c3ac87410e321ca437a8151042616743c188288007002c0e28079006a178400581c50972004c38a873d0e4a084c02e83eb0cf2167422f845b0d861b2c3d487cb030e18542048491046222740a686210166000c03f811d0fe1004e00581c5006a12e4009833d09ba167436186c10d421ea40a780430e1e1c2c1f5837f0432086c06782ef038d010e2ce86c30d42053c3e584dd02a20cbc27b84f50e3e14cc10987b1030e22842f64013801607142ce86c30d921a843d48665029e010c387870d07d61dec18280130686016c20440438b3a1b0c350814f0d9217743e584dd02a20cbc02184f70e5a1ec4181804e80f31bac373832f0de1010e2ce86c30d42053c36485dd0f9613742cf832f02a213dc39684f507821afc18182fd03b608040e181cb0c7500d601a825b00860ae43ed879502f60e84146404385660734363810a806b00d42a9886f00161d4402180350ea2154c437800b054e1c9a027c5f1002618f40c240438e16170c0034035806a0b1c056403582b6013c00580350e9e1c043a987130086094c19840358016170c24d80070e161ca4164859d07e200d4170404f8f7e15140ad835d0016013c391871300f2001a027c00b0b86001c385871f0592013a03cc21300160b242e1874f0e02091439d81510b3a0aa436182e7060e1f2c05584910655002e005826b0016154c28585cb0422077c16080d0809f129c2e184530b36225c3ce8156801709843df80a701da214403c84b9015e056c1f8873f0eae1c9c39984a701e21c5c04c82130016013a078c2b30379026639f83f10972214438b8213009e06642de407981da) (ReplayFast.packedGroup 6 0x117439f4019800201bc12d80f70a1200e400c8057004a0ac408a8393062a0e5c19b835280af000407b80390032142403787dd02ba02ec148831f04120d4c44d83ba80ab0014028c00104b601bc36387dd02ba0c8c243832d082e0e8c00783650a0a0e5c11d82db01020b62027c5bf0083166c3e480170ea100ee00087910d821e942df8005008201bc02280490fba057401d823311161264124825d062d0126000825b004a04b4123839305360e5a01dc00101ee00e400c803b0a1201bc3ee815d052202ec119831f0412079c1d183c30add0116000806f04b61b1c11787dd02ba0c8c19683a30362105a020c005006a1e4439f808f0ea100ee000825b0a120724042889b036a00a418a81ec8073000412d850904e500d6000825b0d8e1f740ae832304ee20fc08640178026005a002c05d0b7e0012018c00108460112002c7570002096c39380050e7e166c105808f07d21b0c36087510daa1e9432080b1061e1b5c02788970b7616e40ec856709321d74037818f09a6135c445819f024e048401b4005800a000412d85990d861b0400ec1f300fd0016000825b0b321b0c0f9875d0042000412d85990d8607cc3ae86c10f4a001436a80b10d021b1c3a888e30cda22dc01d86dd049617a43b982bf00b60edc0eb842110fe04cc03e801d049a064c20d4021800208bc174839704b61b1c43f8393003b000413b820d01fe0394120401b800201bc12d82cf0111005e22b820480270874000400b857e050a004c2c3096d0016257836280031c5c000800504aa0b243798211070e03bc097839700820f742858013084a0d3c26d80d30b11000638b800504aa1bcc00080050592002439f875111020172004c051013a017405785968003001416482550026000403886f2800302742cb86c300ba00043ab817d10a206ea000c5130b2e1b0436180010e4e1ccc00b8062800f00c42cb40058e2e02440048007004201742df801d0b361b0c024805d0b7e00142cd86c30daa0ec436087a500aa0b2c0fc81270a86006c005803910190076004805d0b7e00d400e404980f61cfa01ac009004201740488007000a012400285bf0b361b0c36086d50f4a0ec401a80558e661d7402f816d010500d62a188c1003600d41948525093206241b4829c809301640368211118a0154245812d017a012202ac0590fba00a40b18190809308442858059006e03e41ee8887033d00e61f183ad014206ba01ac8c1006e0b44104806b0fba00e2010c05d000e001400485bf01e6007639f808b0b35002638b809104de015c00384b9000a13a4033803500ba1d74382873f0b7e0fa4105859b0d861b2436086cb0d9a1ea436a85f70bba1e9434083710c2a0a540b6839b0ee217a401081710c42185c21c865f023a02e43c581e1012a007439987f103ba1bcc0a3800900fa015402485c6812b0cf404f86f30c66199c18584e30a410026163812f04c602541aa80a300120b6a04fc1f1025e0404124825d057a080c01b40678a860bac16880671182032411980e7057900d602c850b006a231412387dd02dd024638b805d0b7e02ca02bc05d0b7e001c002809100ae02cc38b405781e6007405a822f019200dc104806b00ae0b1c3ee80bf07c60c8c0fa809f082d02fe4628029033a0f1205ac22f07ba09240cf81ff0fba08a414e4091800e024400240358422016446281fb0fba04b414d8034812308442858059045e03cc1308091025e04b415d409185360e5c16f408b80f61b0a041c1190bd211842d14007800e1d4203dc7a908ba202401f4007800e1cfc04e859b011e0172033c01502ee149c2928289034a06ac11582a300f500b638f808f0121006e2a185b7016a16ea003c05d013a006c00380670ea200142cd87270d821e9401681a10e2e166c36186d510f61b2c34c86c10d021e9436485dd11c61ccc3ae87050496020c0b681c10bd21dc402d80fb020a075c31c84bf0842051c19f8184805b150c05f808b005a039c13a802880cf001404e801b000e166c39387510a12019c018c6c10f4a00c205fc49d0a861edc2db80b585a60afc2b18329014205a435d82a3050500c63db849d08ae055a00dc71700ba0844002850b013a02d406282c700da014400d83210622166c281816301c600c2033c7d9036a1f7406181ae8037014403682c704c20844285801b085e065410383db027a04fc03383230636231407c80bf0509019e28584150fba13fa028c2c704c2142c094877f04be035c033805109fe02fc19180f880db142c2a1889b0efe097c19180f9017e06ba018c6c10f4a16ec1258751019a01b422881670061031604e80b38b3202be36180010e4d00f616382808017062410782a10015000e001803c815b000c1d340ab800605fa054c0030555029e00188e4813b000c475409b80061d0a04cc003092d0246001872a8117005404582f9050d00160028756811700b400a88c5050501b624e808a80c7005401681ae807714ec234884a805b09dc2a38300803f12640b540058006017400288eb00260fec00287170ea2238c2cd86c30d821f2436a87a51092062c06d824b00b6164c2cd86c30f961f2442486d501b6062c2f481d7029608b41f8858f0be21ac436087a504961b2c34c86a1003e00ec307802d0b42036202dc6810f4a0e6c04e40398b12066c1f181ab118a0a02008c53d0b4a))) (q (q (ReplayFast.packedGroup 5 0x1441fd824f005612e401080ab10a204ec01785a480230014005824f001e00ac00c8031003e0044014c70304ae1bc200fc00100560124104820f003e0af40148299008a0b5401b822903ee069a008c0130b7e00c42cb86c30d421b0436a87a9000a093c00d82cf0b46169422880e105161cfc16c82ad08da0b341cb801f03d6214401d87050022195410c825704360182018c001045e108c018841108260c7447e402b800201bc0978355003e135c11982bd0f0e083c015401f84920c92005c00f001600042df80f70422006c2cb86c30d821b543d285a50516048c15f84a88017003c0008005049e03dc108801b00de16fc025800b0b2e1b0c36a85a30b4a1144145888b00aa048a005c0a50772158c00f84510016073a00fc001014a158c1dc801f072a015c09182e5072d015e14585a50da61e9415b85b6805b16fc36186c10daa1e942d2828b0059007e024801e80ab09241cb404b800216fc07b8211003612e41fd81930b2e0dec36186d50b4616940a282930e4d00b62c5868b05b1007e08b8000801f003c04e87510b2e1f2400b400f801e0274002801f006a165c025804f004a00b2025c09d003e00d42cb808d0ea200b604e849f0d821e940608110803f003c002801f0de6009612b8704803f1d44007809d0b2e1b0c01687c9000a093c02a801f004a009c2a3820d0d12099c4608141010e025a00fc0010f0e007c113823d026e03d200fc0010f0e007a016c0010daa02740e6807305161e1c11b85a50a5e099c056400f8ea2000407b8211013a0014127802d001e165c02a804b004a009c2a3820d02062112025c0010f0e012c113822b072e08fc16b816101d601dc03440558d861b540be887d0e7d012e00087870f92007e00f80ff047d007e0098451013203a400f8138801f00040c98277001e10bc0868413116203fa007c001032609dc108831d082e015411d818d02f2012c00740558002064c13b831d082e0bfc025c26501fd00b60098181000a023412c86450c8e165c31286c30d821b2c36a87a50d32012c016838f116e046c098877101621d5a025c00100960734039819305160abc0ac82770b4a0434297817d11622112027c70104ae1bba022c12704ba0a6201dc0010e5207cc392402380220fe2002c00500b900260228034800b1c9c002803b009e0154000804f04b601bc00c800900020094011812d05620492004c0010f221b043d286c30f52013c00c806f04b616fc3ee815d00120e7444584990b6e158c2c184fd0482014c239873e801300040ae87dd0f2216fc36087a50012013c00c806f00ae114403c884a80af1b0c32483f111160e8c24c835b086e) (ReplayFast.packedGroup 3 0xc6413282f7007a003419c400f8002001411c826f001e011c05480a7013a165c45186c10f4a1a040af400f8002004c0028239053e02341378047013a165c36187c90d421b5400587d3002a02b409d8851001e1c82005c09d0015003e46f81b301c2008a005c03f002e1cea002c05d0022002c002800f004a0062007c0010036002c00285bf0b2e1b043618011001e093c028801d0051006e000800f0022023405b80198b7e010c39f40118002002c0078005049e01bc02485bf0022165c36186c10d421b543d28019003e006c3ee815d0b1208cc2b188651115006e000806f0a22006c0164019800a093c01580510052)) (q (ReplayFast.packedGroup 2 0x5e002800d058e00ca000c7cd000100562fc8000802723e4000401184fa0002007c0750001003614f80008017059400040038002002c0028239013609a414f823f00a60034023809d0005002e0008005047202340068047013a165c36187c9001500360078005007200040498269053e08fc171802700ca) (q (ReplayFast.packedGroup 1 0x1c01a40018016142c00081550fba003c008400980120fec006c005001a000c02680148013004c39f800900a20102009c005002e003401e82370025) (ReplayFast.packedGroup 0 0x1740008013013a01440064001801a00240098003000a09bc0008051009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2429399 : (runProg 6 (evenMask 217) (s2429399,get4 s2429399 0) p2429399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  intro h32 h44 h51 h52 h58 h59 h61 h91 h96 h120 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u43 := (R (R (R Z4126 u51 51) u107 107) u115 115)
  have u60 := (R (R (R Z4155 u51 51) u115 115) u124 124)
  have u63 := (R (R (R Z4157 u51 51) u115 115) u127 127)
  have good : Claims4 f s2429399 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z1187 u8 8) u32 32) u56 56),Z2126,Z3408⟩,⟨(R u43 Z478 43),(R (R Z1476 u89 89) u125 125),Z2362,Z3716⟩,⟨(R u7 Z700 7),Z1704,(R (R Z2589 u113 113) u122 122),Z4040⟩,⟨Z951,(R u6 Z1914 6),(R u120 Z2904 120),Z951⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1272,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3470⟩,⟨Z569,(R u96 Z1509 96),(R u43 Z2389 43),Z3776⟩,⟨Z769,Z1733,(R Z2726 u61 61),Z4081⟩,⟨Z1035,(R u70 Z1951 70),Z3178,Z1035⟩⟩,⟨⟨(R u1 Z377 1),(R (R Z1319 u89 89) u122 122),Z2306,Z3566⟩,⟨Z613,(R u63 Z1549 63),(R Z2461 u44 44),Z3858⟩,⟨(R u65 Z830 65),(R (R Z1820 u44 44) u52 52),(R Z2776 u56 56),Z4118⟩,⟨(R u6 Z1076 6),(R u71 Z1994 71),(R u63 Z3267 63),(R u6 Z1076 6)⟩⟩,⟨⟨(R Z442 u2 2),(R u96 (R u91 Z1406 91) 96),Z2337,Z3651⟩,⟨(R u6 Z653 6),(R (R u96 Z1639 96) u128 128),(R u57 Z2497 57),Z3882⟩,⟨Z882,(R Z1874 u5 5),Z2804,Z882⟩,⟨(R u7 Z1124 7),(R u120 Z2049 120),Z3339,(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 (R u96 Z1198 96) 120),(R (R Z2141 u44 44) u58 58),Z3415⟩,⟨(R u91 Z512 91),(R (R Z1480 u89 89) u125 125),Z2367,Z3735⟩,⟨(R u71 Z714 71),(R Z1715 u2 2),(R u120 Z2685 120),Z4046⟩,⟨(R Z977 u52 52),(R u6 Z1924 6),(R (R u120 Z2909 120) u128 128),(R Z977 u52 52)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1280,Z2267,Z3495⟩,⟨Z578,Z1513,(R u63 Z2396 63),Z3816⟩,⟨(R u96 Z777 96),(R Z1743 u66 66),(R Z2750 u125 125),Z4085⟩,⟨Z1043,(R u7 Z1965 7),(R (R (R Z3205 u122 122) u125 125) u128 128),Z1043⟩⟩,⟨⟨Z391,(R u123 (R u91 Z1366 91) 123),(R (R Z2325 u105 105) u125 125),Z3591⟩,⟨Z622,(R u96 Z1562 96),Z2470,Z3862⟩,⟨Z849,Z1833,(R u120 Z2783 120),(R (R Z4134 u51 51) u115 115)⟩,⟨(R u70 Z1091 70),(R u71 Z2003 71),Z3318,(R u70 Z1091 70)⟩⟩,⟨⟨Z453,(R u96 Z1413 96),Z2343,Z3663⟩,⟨(R u70 Z668 70),(R u1 Z1650 1),Z2541,Z4020⟩,⟨(R Z892 u66 66),Z1881,(R (R Z2829 u51 51) u56 56),(R Z892 u66 66)⟩,⟨(R u7 Z1130 7),(R u57 (R u43 Z2067 43) 57),Z3372,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨Z141,(R u120 (R u96 Z1207 96) 120),(R (R Z2164 u105 105) u122 122),Z3427⟩,⟨Z532,Z1488,Z2372,Z3749⟩,⟨(R u71 Z726 71),Z1720,(R (R Z2697 u115 115) u124 124),Z4054⟩,⟨Z1000,(R u70 Z1938 70),(R u57 Z2927 57),Z1000⟩⟩,⟨⟨(R u71 Z311 71),(R Z1293 u58 58),Z2276,Z3509⟩,⟨Z596,(R u96 Z1519 96),Z2410,Z3824⟩,⟨(R Z787 u72 72),(R u43 Z1748 43),Z2758,Z4106⟩,⟨(R Z1053 u69 69),(R u7 Z1973 7),(R (R Z3209 u122 122) u125 125),(R Z1053 u69 69)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1389,Z2329,Z3610⟩,⟨(R u6 Z635 6),(R u91 Z1572 91),Z2479,Z3868⟩,⟨Z860,Z1846,Z2788,(R (R Z4141 u51 51) u115 115)⟩,⟨(R u70 Z1100 70),Z2016,Z3323,(R u70 Z1100 70)⟩⟩,⟨⟨Z460,Z1431,Z2351,Z3690⟩,⟨(R u70 Z676 70),Z1661,Z2560,Z4025⟩,⟨(R Z897 u66 66),Z1890,(R u120 Z2886 120),(R Z897 u66 66)⟩,⟨(R u71 Z1148 71),(R u57 (R u43 Z2076 43) 57),Z3378,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z1234 57),(R Z2169 u122 122),Z3443⟩,⟨Z557,Z1500,Z2382,Z3762⟩,⟨Z739,Z1725,Z2706,Z4058⟩,⟨Z1004,(R u70 Z1946 70),(R u60 (R (R (R Z3074 u52 52) u58 58) u59 59) 60),Z1004⟩⟩,⟨⟨Z368,Z1307,(R Z2299 u61 61),Z3546⟩,⟨(R Z604 u5 5),Z1525,Z2435,Z3835⟩,⟨(R u1 Z802 1),(R (R (R Z1797 u67 67) u107 107) u115 115),Z2762,Z4114⟩,⟨(R u6 Z1063 6),(R u7 Z1978 7),(R u63 (R (R Z3233 u59 59) u61 61) 63),(R u6 Z1063 6)⟩⟩,⟨⟨Z433,(R (R Z1396 u27 27) u32 32),Z2333,Z3632⟩,⟨(R u6 Z647 6),(R (R u96 Z1635 96) u128 128),(R Z2486 u128 128),Z3876⟩,⟨Z873,Z1851,(R u120 Z2793 120),Z4148⟩,⟨Z1110,Z2038,Z3331,Z1110⟩⟩,⟨⟨(R Z469 u66 66),(R Z1452 u61 61),Z2358,Z3708⟩,⟨(R u7 Z691 7),Z1693,(R (R Z2567 u52 52) u58 58),Z4032⟩,⟨(R u91 Z926 91),(R Z1901 u69 69),(R u120 Z2895 120),(R u91 Z926 91)⟩,⟨(R u71 Z1155 71),(R u57 Z2083 57),Z3385,(R u71 Z1155 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u96 Z1191 96),Z2135,Z3410⟩,⟨(R (R Z495 u3 3) u27 27),(R (R Z1477 u89 89) u125 125),Z2363,Z3718⟩,⟨(R u7 Z701 7),Z1705,(R (R Z2591 u113 113) u122 122),Z4041⟩,⟨(R Z973 u52 52),(R u6 Z1918 6),(R (R u120 Z2906 120) u128 128),(R Z973 u52 52)⟩⟩,⟨⟨(R u70 Z277 70),Z1274,Z2260,Z3472⟩,⟨Z574,(R u96 Z1510 96),(R u63 Z2390 63),Z3780⟩,⟨(R u96 Z771 96),Z1736,Z2742,Z4082⟩,⟨Z1037,Z1952,(R (R Z3179 u58 58) u61 61),Z1037⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1320 u89 89) u122 122),Z2311,Z3570⟩,⟨Z616,(R u63 Z1550 63),Z2463,Z3859⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1823 u44 44) u52 52),(R u120 Z2780 120),Z4121⟩,⟨(R u6 Z1077 6),(R u71 Z1997 71),(R u63 (R u60 Z3270 60) 63),(R u6 Z1077 6)⟩⟩,⟨⟨(R Z443 u2 2),(R u96 (R u91 Z1407 91) 96),Z2339,Z3653⟩,⟨(R u70 Z661 70),(R u1 Z1644 1),(R u57 Z2505 57),Z3883⟩,⟨Z884,(R Z1875 u5 5),Z2806,Z884⟩,⟨(R u7 Z1126 7),(R u120 Z2051 120),Z3341,(R u7 Z1126 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1200 96),(R (R Z2143 u44 44) u58 58),Z3417⟩,⟨(R (R Z522 u67 67) u107 107),Z1481,Z2368,Z3737⟩,⟨(R u71 Z720 71),(R Z1716 u2 2),(R u120 Z2686 120),Z4049⟩,⟨Z978,(R u6 Z1925 6),(R (R u120 Z2910 120) u128 128),Z978⟩⟩,⟨⟨(R u7 Z295 7),Z1286,(R (R Z2272 u107 107) u124 124),Z3500⟩,⟨Z579,Z1516,(R u63 Z2398 63),Z3817⟩,⟨Z778,(R Z1744 u66 66),(R (R Z2751 u113 113) u125 125),Z4088⟩,⟨Z1045,(R u7 Z1967 7),(R (R (R Z3206 u122 122) u125 125) u128 128),Z1045⟩⟩,⟨⟨(R u65 Z396 65),(R u123 (R u91 Z1368 91) 123),(R Z2326 u125 125),Z3593⟩,⟨Z625,(R u96 Z1563 96),Z2472,Z3863⟩,⟨Z854,Z1837,Z2785,Z4135⟩,⟨(R u70 Z1093 70),(R u71 Z2004 71),Z3319,(R u70 Z1093 70)⟩⟩,⟨⟨Z454,Z1415,Z2345,Z3670⟩,⟨(R u70 Z670 70),(R u1 Z1653 1),Z2547,Z4021⟩,⟨(R Z894 u66 66),Z1883,(R u120 Z2835 120),(R Z894 u66 66)⟩,⟨(R u71 Z1139 71),(R u57 Z2070 57),Z3373,(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨Z161,(R u57 Z1223 57),(R (R Z2166 u105 105) u122 122),Z3433⟩,⟨(R Z550 u44 44),Z1490,Z2374,Z3756⟩,⟨(R u71 Z727 71),Z1721,Z2700,Z4055⟩,⟨Z1001,(R u70 Z1940 70),(R u57 Z2928 57),Z1001⟩⟩,⟨⟨(R u71 Z312 71),(R Z1294 u58 58),Z2280,Z3512⟩,⟨Z599,(R u96 Z1520 96),Z2412,Z3825⟩,⟨Z792,(R u43 Z1751 43),Z2759,(R (R Z4107 u51 51) u115 115)⟩,⟨(R Z1054 u69 69),(R u7 Z1974 7),(R (R Z3210 u122 122) u128 128),(R Z1054 u69 69)⟩⟩,⟨⟨Z421,(R u60 Z1390 60),Z2330,Z3613⟩,⟨(R u6 Z638 6),(R u96 Z1625 96),(R Z2482 u128 128),Z3873⟩,⟨Z863,Z1848,(R u120 Z2790 120),Z4142⟩,⟨(R u70 Z1102 70),Z2022,Z3325,(R u70 Z1102 70)⟩⟩,⟨⟨Z463,Z1440,Z2352,Z3694⟩,⟨(R u70 Z677 70),(R u65 Z1670 65),(R (R Z2562 u52 52) u58 58),(R (R Z4026 u51 51) u115 115)⟩,⟨Z898,Z1892,(R u120 Z2888 120),Z898⟩,⟨(R u71 Z1150 71),(R u57 (R u43 Z2078 43) 57),Z3380,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u57 Z1235 57),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3445⟩,⟨Z558,(R Z1502 u32 32),(R u43 Z2383 43),Z3763⟩,⟨(R (R Z760 u8 8) u32 32),Z1727,Z2707,Z4061⟩,⟨(R Z1027 u5 5),(R u70 Z1947 70),(R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60),(R Z1027 u5 5)⟩⟩,⟨⟨(R u1 Z370 1),Z1312,(R Z2301 u61 61),Z3547⟩,⟨Z609,Z1526,(R Z2456 u44 44),Z3837⟩,⟨(R u1 Z811 1),(R (R (R Z1798 u67 67) u107 107) u115 115),Z2770,Z4115⟩,⟨(R u6 Z1067 6),(R u71 Z1988 71),(R u63 (R (R Z3234 u59 59) u61 61) 63),(R u6 Z1067 6)⟩⟩,⟨⟨Z434,(R u96 (R u91 Z1402 91) 96),Z2334,Z3633⟩,⟨(R u6 Z648 6),(R (R u96 Z1636 96) u128 128),(R Z2487 u128 128),Z3878⟩,⟨Z875,Z1852,(R u120 Z2794 120),Z4151⟩,⟨(R u7 Z1116 7),(R u120 Z2043 120),Z3333,(R u7 Z1116 7)⟩⟩,⟨⟨(R Z472 u66 66),(R Z1453 u61 61),Z2359,Z3710⟩,⟨(R u7 Z694 7),Z1695,Z2579,Z4034⟩,⟨(R u91 Z929 91),Z1905,(R u120 Z2897 120),(R u91 Z929 91)⟩,⟨(R u71 Z1156 71),Z2117,Z3386,(R u71 Z1156 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z1193 120),(R (R Z2138 u44 44) u58 58),Z3412⟩,⟨(R u91 Z503 91),(R Z1478 u125 125),Z2365,Z3719⟩,⟨(R u7 Z703 7),Z1707,(R (R Z2592 u113 113) u122 122),(R (R Z4042 u51 51) u115 115)⟩,⟨(R Z975 u52 52),(R u6 Z1921 6),(R (R u120 Z2907 120) u128 128),(R Z975 u52 52)⟩⟩,⟨⟨(R u70 Z278 70),Z1275,Z2262,Z3473⟩,⟨Z576,(R u96 Z1511 96),(R u63 Z2392 63),Z3803⟩,⟨Z772,(R Z1741 u66 66),(R (R Z2747 u113 113) u125 125),Z4083⟩,⟨Z1039,Z1958,(R (R Z3180 u58 58) u61 61),Z1039⟩⟩,⟨⟨(R u1 Z383 1),(R Z1321 u122 122),Z2317,Z3582⟩,⟨Z618,(R (R Z1555 u27 27) u32 32),Z2465,Z3860⟩,⟨Z845,(R (R Z1824 u44 44) u52 52),(R u120 Z2781 120),Z4132⟩,⟨(R u70 Z1086 70),(R u71 Z1999 71),(R u60 Z3276 60),(R u70 Z1086 70)⟩⟩,⟨⟨Z450,(R u91 Z1409 91),Z2340,Z3656⟩,⟨(R u70 Z664 70),(R u1 Z1647 1),(R u57 Z2506 57),Z3885⟩,⟨Z886,Z1879,(R u63 Z2820 63),Z886⟩,⟨(R u7 Z1127 7),(R u120 Z2054 120),Z3351,(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z1202 120),Z2158,Z3422⟩,⟨Z527,Z1486,Z2369,Z3742⟩,⟨(R u71 Z721 71),(R Z1717 u2 2),Z2689,Z4051⟩,⟨Z998,Z1926,(R (R u120 Z2911 120) u128 128),Z998⟩⟩,⟨⟨(R u7 Z296 7),(R Z1291 u58 58),(R (R Z2273 u107 107) u124 124),Z3501⟩,⟨Z580,Z1517,(R u63 (R u43 Z2399 43) 63),Z3818⟩,⟨(R u96 Z781 96),(R Z1745 u66 66),(R (R Z2752 u113 113) u125 125),Z4102⟩,⟨Z1048,(R u7 Z1968 7),(R (R (R Z3207 u122 122) u125 125) u128 128),Z1048⟩⟩,⟨⟨(R u65 Z399 65),(R u91 (R Z1369 u89 89) 91),(R (R Z2327 u105 105) u125 125),Z3602⟩,⟨(R Z627 u69 69),(R u96 (R u91 Z1565 91) 96),Z2474,Z3864⟩,⟨Z856,Z1839,Z2786,Z4138⟩,⟨(R u70 Z1097 70),Z2005,Z3320,(R u70 Z1097 70)⟩⟩,⟨⟨Z457,(R u96 Z1418 96),Z2346,Z3675⟩,⟨(R u70 Z673 70),(R u1 Z1656 1),Z2548,Z4023⟩,⟨(R Z895 u66 66),Z1884,(R u120 Z2836 120),(R Z895 u66 66)⟩,⟨(R u71 Z1142 71),(R u57 Z2072 57),Z3375,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u57 Z1225 57),(R (R Z2167 u105 105) u122 122),Z3437⟩,⟨(R Z553 u44 44),Z1491,Z2377,Z3759⟩,⟨(R u71 Z730 71),Z1722,Z2703,Z4056⟩,⟨Z1002,(R u70 Z1941 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z1002⟩⟩,⟨⟨(R u71 Z313 71),(R Z1295 u58 58),Z2283,Z3517⟩,⟨(R Z601 u5 5),(R u96 Z1522 96),(R (R Z2433 u107 107) u127 127),Z3830⟩,⟨(R u1 Z795 1),(R (R Z1769 u3 3) u51 51),Z2760,Z4108⟩,⟨(R Z1056 u69 69),(R u7 Z1976 7),(R u63 Z3231 63),(R Z1056 u69 69)⟩⟩,⟨⟨Z424,(R u60 Z1391 60),Z2331,Z3620⟩,⟨(R u6 Z642 6),(R u96 Z1627 96),(R Z2484 u128 128),Z3874⟩,⟨(R Z868 u2 2),Z1849,(R u120 Z2791 120),Z4145⟩,⟨(R u70 Z1103 70),(R (R Z2034 u8 8) u56 56),Z3327,(R u70 Z1103 70)⟩⟩,⟨⟨Z466,(R Z1450 u61 61),Z2356,Z3696⟩,⟨(R u70 Z679 70),(R u65 Z1673 65),(R (R Z2563 u52 52) u58 58),Z4027⟩,⟨(R (R (R Z924 u3 3) u27 27) u51 51),Z1895,(R u120 Z2891 120),(R (R (R Z924 u3 3) u27 27) u51 51)⟩,⟨(R u71 Z1152 71),(R u57 (R u43 Z2080 43) 57),Z3382,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1269,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3446⟩,⟨Z562,(R Z1505 u32 32),(R u63 Z2385 63),Z3769⟩,⟨(R (R Z763 u8 8) u32 32),Z1730,Z2712,Z4078⟩,⟨Z1032,(R u70 Z1949 70),(R u60 (R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59) 60),Z1032⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1317 u89 89) u122 122),(R Z2302 u61 61),Z3550⟩,⟨Z610,Z1532,(R Z2458 u44 44),Z3840⟩,⟨(R u65 Z821 65),Z1799,Z2771,Z4116⟩,⟨(R u6 Z1073 6),(R u71 Z1991 71),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u6 Z1073 6)⟩⟩,⟨⟨Z437,(R u91 Z1403 91),Z2335,Z3635⟩,⟨(R u6 Z650 6),(R (R u96 Z1637 96) u128 128),(R u57 Z2493 57),Z3880⟩,⟨Z876,Z1860,Z2796,(R (R Z4153 u51 51) u115 115)⟩,⟨(R u7 Z1118 7),(R u120 Z2045 120),Z3335,(R u7 Z1118 7)⟩⟩,⟨⟨Z474,Z1457,Z2360,Z3712⟩,⟨(R u7 Z695 7),Z1696,Z2583,Z4037⟩,⟨(R u91 Z935 91),(R u6 Z1909 6),(R u120 Z2898 120),(R u91 Z935 91)⟩,⟨Z1158,Z2122,Z3388,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u120 Z1196 120),(R (R Z2140 u44 44) u58 58),Z3413⟩,⟨(R u91 Z506 91),(R (R Z1479 u89 89) u125 125),Z2366,Z3733⟩,⟨(R u7 Z706 7),Z1710,(R Z2593 u122 122),Z4043⟩,⟨(R Z976 u52 52),(R u6 Z1923 6),(R u120 Z2908 120),(R Z976 u52 52)⟩⟩,⟨⟨(R u70 Z279 70),Z1277,Z2264,Z3491⟩,⟨Z577,Z1512,(R u63 (R u43 Z2394 43) 63),Z3813⟩,⟨(R u96 Z775 96),(R Z1742 u66 66),(R (R Z2748 u113 113) u125 125),(R (R Z4084 u51 51) u115 115)⟩,⟨Z1041,(R u7 Z1962 7),(R (R Z3181 u58 58) u61 61),Z1041⟩⟩,⟨⟨(R u1 Z386 1),(R u91 Z1365 91),(R (R Z2323 u105 105) u125 125),Z3586⟩,⟨Z619,(R u96 (R u91 Z1561 91) 96),Z2466,Z3861⟩,⟨Z847,(R (R Z1825 u44 44) u52 52),(R u120 Z2782 120),Z4133⟩,⟨(R u70 Z1089 70),(R u71 Z2000 71),Z3317,(R u70 Z1089 70)⟩⟩,⟨⟨Z451,(R u96 Z1412 96),Z2341,Z3661⟩,⟨(R u70 Z667 70),(R u1 Z1649 1),(R Z2511 u51 51),Z4016⟩,⟨Z889,Z1880,(R u63 Z2821 63),Z889⟩,⟨(R u7 Z1129 7),(R Z2059 u72 72),Z3352,(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u120 (R u96 Z1204 96) 120),Z2161,Z3424⟩,⟨Z528,Z1487,Z2371,Z3746⟩,⟨(R u71 Z723 71),(R Z1718 u2 2),(R u120 Z2692 120),Z4052⟩,⟨Z999,(R u70 Z1935 70),(R u57 Z2926 57),Z999⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1292 u58 58),(R (R Z2274 u107 107) u124 124),Z3505⟩,⟨Z590,(R u96 Z1518 96),(R u63 (R u43 Z2401 43) 63),Z3823⟩,⟨(R u96 Z784 96),Z1746,Z2753,Z4105⟩,⟨(R Z1051 u69 69),(R u7 Z1971 7),(R (R Z3208 u125 125) u128 128),(R Z1051 u69 69)⟩⟩,⟨⟨(R u65 Z405 65),Z1375,(R (R Z2328 u105 105) u125 125),Z3606⟩,⟨Z633,(R u96 (R u91 Z1566 91) 96),Z2476,Z3866⟩,⟨Z858,Z1842,Z2787,Z4140⟩,⟨(R u70 Z1099 70),Z2011,Z3321,(R u70 Z1099 70)⟩⟩,⟨⟨Z459,Z1428,Z2348,Z3689⟩,⟨(R u70 Z674 70),(R u1 Z1659 1),Z2551,Z4024⟩,⟨(R Z896 u66 66),Z1886,(R (R Z2858 u115 115) u127 127),(R Z896 u66 66)⟩,⟨(R u71 Z1144 71),(R u57 Z2074 57),Z3376,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨Z187,(R u57 Z1226 57),(R (R Z2168 u105 105) u122 122),Z3441⟩,⟨Z554,Z1499,Z2381,Z3760⟩,⟨(R u71 Z732 71),Z1724,Z2704,(R (R Z4057 u51 51) u115 115)⟩,⟨Z1003,(R u70 Z1944 70),(R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60),Z1003⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1306,(R Z2297 u61 61),Z3524⟩,⟨(R Z602 u5 5),(R u96 Z1523 96),(R (R Z2434 u107 107) u127 127),Z3833⟩,⟨(R u1 Z798 1),Z1773,Z2761,Z4111⟩,⟨Z1057,(R u7 Z1977 7),(R u63 (R (R Z3232 u59 59) u61 61) 63),Z1057⟩⟩,⟨⟨Z431,(R u60 Z1395 60),Z2332,Z3629⟩,⟨(R u6 Z644 6),(R u96 Z1634 96),(R Z2485 u128 128),Z3875⟩,⟨Z872,Z1850,(R u120 Z2792 120),(R (R Z4147 u51 51) u115 115)⟩,⟨Z1105,(R (R Z2035 u8 8) u56 56),Z3328,Z1105⟩⟩,⟨⟨(R Z468 u66 66),(R Z1451 u61 61),Z2357,Z3707⟩,⟨Z686,(R (R Z1687 u105 105) u113 113),(R (R Z2565 u52 52) u58 58),Z4030⟩,⟨Z925,(R Z1900 u69 69),(R u120 Z2892 120),Z925⟩,⟨(R u71 Z1153 71),(R u57 Z2081 57),Z3384,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1270,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3469⟩,⟨Z566,(R u96 Z1508 96),(R u63 (R u43 Z2388 43) 63),Z3775⟩,⟨(R u96 Z768 96),Z1731,(R Z2721 u61 61),Z4079⟩,⟨Z1034,(R u70 Z1950 70),Z3158,Z1034⟩⟩,⟨⟨(R u1 Z376 1),(R (R Z1318 u89 89) u122 122),Z2304,Z3564⟩,⟨Z612,Z1534,(R Z2460 u44 44),Z3854⟩,⟨(R u65 Z824 65),Z1806,(R Z2775 u56 56),(R (R Z4117 u51 51) u115 115)⟩,⟨(R u6 Z1074 6),(R u71 Z1993 71),(R u63 (R u60 Z3265 60) 63),(R u6 Z1074 6)⟩⟩,⟨⟨Z440,(R u91 Z1404 91),Z2336,Z3641⟩,⟨(R u6 Z651 6),(R (R u96 Z1638 96) u128 128),(R u57 Z2496 57),Z3881⟩,⟨Z880,Z1869,Z2797,(R (R Z4156 u51 51) u115 115)⟩,⟨(R u7 Z1120 7),Z2048,Z3337,(R u7 Z1120 7)⟩⟩,⟨⟨Z475,Z1462,Z2361,Z3713⟩,⟨(R u7 Z697 7),Z1701,(R (R Z2588 u113 113) u122 122),Z4039⟩,⟨(R (R Z947 u67 67) u115 115),(R u6 Z1912 6),(R u120 Z2901 120),(R (R Z947 u67 67) u115 115)⟩,⟨Z1163,Z2124,Z3390,Z1163⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2429399 ok2429399)
