import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458323 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 60480388087850) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 10201636888) (lf 2886000675) (lf 2886000675)) (lf 95509714816837451367415836) (lf 14967054547)) (node (node (lf 385031) (lf 2023651) (lf 385031) (lf 385031)) (node (lf 468396903785332744) (lf 14227767313) (lf 468396903785332744) (lf 468396903785332744)) (lf 141300197744825) (lf 9224371956933029675162)) (node (node (lf 7822122132367603810436) (lf 140203773386943) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 138551351017536) (lf 7449600047) (lf 7449600047)) (lf 14564253893) (lf 14967070927)) (node (node (lf 4093911069) (lf 3244315) (lf 4093911069) (lf 4093911069)) (lf 4228276263) (lf 6375989319) (lf 1062977070778040484))) (node (node (node (lf 1597603) (lf 16980484301) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 15301910628) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 1108004269683425430)) (node (node (lf 139273) (lf 2039929) (lf 139273) (lf 139273)) (node (lf 8560118009301034123400) (lf 92369177608216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602263833815416992) (lf 53332555767837)) (node (node (lf 396334361072549908) (lf 141304358772929) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 11215841098488869093392) (lf 126458870415456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 972891882010476680) (lf 141302345490653)) (node (node (lf 8117414157133615939732) (lf 3309873) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184553) (lf 1513254010252525584) (lf 128108608643271))) (node (node (node (lf 1122439) (lf 16040911023) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 12080021511) (lf 125906229502117) (lf 125906229502117)) (lf 4228341791) (lf 2040025)) (node (node (lf 3025491222364862709779) (lf 68726792364093) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1417261) (lf 119858042454056) (lf 1417261) (lf 1417261)) (lf 15235375299) (lf 123709890928845)) (node (node (lf 6789122479188201341064) (lf 3227907) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187603) (lf 119860459299010) (lf 6778806307)) (node (node (lf 12819095707) (lf 3195211) (lf 12819095707) (lf 12819095707)) (lf 279256166205636634) (lf 12470404363979179180050) (lf 66527500754985))) (node (node (node (lf 630829) (lf 17248919761) (lf 630829) (lf 630829)) (node (lf 96218610196643) (lf 16643981319) (lf 96218610196643) (lf 96218610196643)) (lf 1144019871287689374) (lf 51133398278171)) (node (node (lf 46732801155093) (lf 1153060609606779068) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 139650057355316) (lf 11879686309) (lf 11879686309)) (lf 15369674949) (lf 53332690034719)) (node (node (lf 102814874558611) (lf 3211535) (lf 102814874558611) (lf 102814874558611)) (lf 270245118056103956) (lf 15906480331) (lf 59930162274341)) (node (node (lf 106113677910169) (lf 3178857) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026781) (lf 414379549934633028) (lf 16712016101)))) (node (node (node (node (lf 286739) (lf 1941613) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 12080685108) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 14967054487)) (node (node (lf 9961593105864873607174) (lf 2056403) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335525) (lf 15033171985) (lf 101716168335525) (lf 101716168335525)) (lf 106115557171377) (lf 1810525)) (node (node (lf 1677910035) (lf 9445881521099197104318) (lf 1677910035) (lf 1677910035)) (node (lf 12819243183) (lf 125358553464916) (lf 12819243183) (lf 12819243183)) (lf 15638077639) (lf 140202699612319)) (node (node (lf 6241624093) (lf 3277089) (lf 6241624093) (lf 6241624093)) (lf 4161159206) (lf 14027448519) (lf 1062977070777794724))) (node (node (node (lf 172037) (lf 1135037413527748780) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 16644087928) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808193998979228) (lf 66526963769429)) (node (node (lf 1187977) (lf 1153058410315055288) (lf 1187977) (lf 1187977)) (node (lf 3154468899) (lf 116558433779736) (lf 3154468899) (lf 3154468899)) (lf 5570601027) (lf 68725718556701)) (node (node (lf 88520954929301) (lf 17249050849) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 126459138850916) (lf 106114751783081) (lf 106114751783081)) (lf 1044953874766004360) (lf 123709890961569)) (node (node (lf 6375612447) (lf 3277117) (lf 6375612447) (lf 6375612447)) (lf 1116998273120764072) (lf 1712335) (lf 135805726941351))) (node (node (node (lf 1122313) (lf 140203773452463) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 12885426183) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341871) (lf 136904298930389)) (node (node (lf 14161191059) (lf 68726725247036) (lf 14161191059) (lf 14161191059)) (node (lf 3288703013) (lf 136350717116456) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 139103322218653)) (node (node (lf 7969822190145161576584) (lf 3326211) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840803) (lf 5167996997) (lf 811075)) (node (node (lf 14966841503) (lf 3211601) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 14295916691) (lf 136904835916005))) (node (node (node (lf 1679505) (lf 15638077617) (lf 1679505) (lf 1679505)) (node (lf 783718705347707014) (lf 17046683655) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356260897) (lf 423388948615282762)) (node (node (lf 83418980840616371454885892) (lf 69826438225983) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218149) (lf 123157785346106) (lf 15906218149) (lf 15906218149)) (lf 56630151012419) (lf 69825364451359)) (node (node (lf 120409073901723) (lf 3326223) (lf 120409073901723) (lf 120409073901723)) (lf 270245118056103956) (lf 14832738501) (lf 486444291670442020)) (node (node (lf 123705863938201) (lf 3252619) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860085) (lf 414379549934518292) (lf 16712016041)))) (node (node (node (node (lf 1204357) (lf 8389501005) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 12885991488) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 14967005335)) (node (node (lf 1302663) (lf 1728691) (lf 1302663) (lf 1302663)) (node (lf 97318121808009) (lf 15435874321) (lf 97318121808009) (lf 97318121808009)) (lf 141300197728417) (lf 53332555816989)) (node (node (lf 10268893331) (lf 17249067261) (lf 10268893331) (lf 10268893331)) (node (lf 16040452267) (lf 139652204838996) (lf 16040452267) (lf 16040452267)) (lf 15637995657) (lf 1843297)) (node (node (lf 12684861595) (lf 3162411) (lf 12684861595) (lf 12684861595)) (lf 34088216215574) (lf 14966972619) (lf 61029808365607))) (node (node (node (lf 1220741) (lf 7449927727) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 17046741118) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244511) (lf 1549304248956297300)) (node (node (lf 1204243) (lf 17114833147) (lf 1204243) (lf 1204243)) (node (lf 96218878664867) (lf 126454038577176) (lf 96218878664867) (lf 96218878664867)) (lf 5570650179) (lf 123709890977997)) (node (node (lf 101715631349911) (lf 17249018049) (lf 101715631349911) (lf 101715631349911)) (node (lf 11879686313) (lf 136354877866086) (lf 11879686313) (lf 11879686313)) (lf 6107553867) (lf 9445746397716005191840)) (node (node (lf 4228112407) (lf 3195205) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 15101206733) (lf 9076870068535266394278))) (node (node (node (lf 6198790635083801870468) (lf 16040960209) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56627600613411) (lf 14630469639) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405471) (lf 136903762026649)) (node (node (lf 7748434236364146507923) (lf 141304224768221) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315234853) (lf 105565196386356) (lf 7315234853) (lf 7315234853)) (lf 13758931139) (lf 8265136760400524181660)) (node (node (lf 50031738740763) (lf 3227913) (lf 50031738740763) (lf 50031738740763)) (lf 12148170899) (lf 6241787981) (lf 15369789603)) (node (node (lf 53330676293663) (lf 3277139) (lf 53330676293663) (lf 53330676293663)) (lf 9224227824150620029098) (lf 14698569923) (lf 1908967))) (node (node (node (lf 1417373) (lf 1153052362329948336) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 11274616849) (lf 1384489) (lf 1384489)) (lf 35738289045536) (lf 423388398255423514)) (node (node (lf 99516339626131) (lf 69826371108926) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 138550948364346) (lf 3288719399) (lf 3288719399)) (lf 15503777987) (lf 123710025195727)) (node (node (lf 981886983818403986) (lf 3277077) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916265447573) (lf 1695823) (lf 128108474425509)) (node (node (lf 8264866511433774596240) (lf 1105925) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738221977629) (lf 121510599237781) (lf 7449976907)))) (node (node (node (node (lf 1335431) (lf 13429788191944442740780) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 14630821978) (lf 15235113123) (lf 15235113123)) (lf 139101174472885) (lf 16577519767)) (node (node (lf 1695903) (lf 2040055) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 16912449553) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545776) (lf 68725718605901)) (node (node (lf 1253401) (lf 141304358969569) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 136354072559706) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15638143173) (lf 436900847076180000)) (node (node (lf 14832378013) (lf 3178801) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 16040845519) (lf 4058752127208773959718))) (node (node (node (lf 73735) (lf 69826438291503) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 10200743943) (lf 125906229436579) (lf 125906229436579)) (lf 8523358271) (lf 14564368537)) (node (node (lf 5570207763) (lf 17114816699) (lf 5570207763) (lf 5570207763)) (node (lf 95669055742114) (lf 98967321215016) (lf 95669055742114) (lf 95669055742114)) (lf 15235326147) (lf 139103053766869)) (node (node (lf 88520954912905) (lf 3162371) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466419) (lf 139654620758136) (lf 1466419) (lf 1466419)) (lf 120410282221763) (lf 1859683)) (node (node (lf 10805829783) (lf 3211591) (lf 10805829783) (lf 10805829783)) (lf 33539064422427) (lf 5704933443) (lf 9076870067985174806694))) (node (node (node (lf 237573) (lf 17248936113) (lf 237573) (lf 237573)) (node (lf 3154436131) (lf 15301640199) (lf 3154436131) (lf 3154436131)) (lf 140200551866543) (lf 1794139)) (node (node (lf 46731190509587) (lf 141304224522429) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686315) (lf 125356405981236) (lf 11879686315) (lf 11879686315)) (lf 125907840311491) (lf 9298167940976408625308)) (node (node (lf 10404369013426501156891) (lf 3260685) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1482805) (lf 7315628109) (lf 1876069)) (node (node (lf 53330676293657) (lf 3162463) (lf 53330676293657) (lf 53330676293657)) (lf 9224227823600260169882) (lf 51132995624981) (lf 15638257833))) (node (node (node (lf 253969) (lf 811059) (lf 253969) (lf 253969)) (node (lf 57727649128487) (lf 12482723857) (lf 57727649128487) (lf 57727649128487)) (lf 106115691421857) (lf 122610379350171)) (node (node (lf 117108525703317) (lf 141304358887647) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 123158187999296) (lf 4228243499) (lf 4228243499)) (lf 127007486173379) (lf 17114603743)) (node (node (lf 1946378261) (lf 3227927) (lf 1946378261) (lf 1946378261)) (lf 846777897163571348) (lf 7449747535) (lf 130307766132901)) (node (node (lf 2617548835) (lf 1187845) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 990910679573217428) (lf 7315480619))))) (node (node (node (node (node (lf 286725) (lf 60480387891242) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 11274616837) (lf 3422871587) (lf 3422871587)) (lf 106115557187765) (lf 14564352199)) (node (node (lf 385055) (lf 2023635) (lf 385055) (lf 385055)) (node (lf 468400752277372936) (lf 14228267092) (lf 468400752277372936) (lf 468400752277372936)) (lf 106115691323553) (lf 9224371956933029609626)) (node (node (lf 7822230220957683957892) (lf 9445881521099734106334) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4058562945784431853606) (lf 139650862661696) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 15637995717) (lf 17114587355)) (node (node (lf 6241394717) (lf 3277083) (lf 6241394717) (lf 6241394717)) (lf 4228276247) (lf 7449731143) (lf 8707908163813707907236))) (node (node (node (lf 873787397950718084) (lf 16980484269) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 15435874309) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 1108007568620961942)) (node (node (lf 270353) (lf 141303956185273) (lf 270353) (lf 270353)) (node (lf 8560118009301034107016) (lf 98966247473176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1597507) (lf 68725987057741)) (node (node (lf 396330512580509704) (lf 17249050873) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 11215908654132681342992) (lf 136354475212896) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1044949476048404616) (lf 141302345490649)) (node (node (lf 1302559) (lf 3178813) (lf 1302559) (lf 1302559)) (lf 136902151184537) (lf 14027448525) (lf 131407277777063))) (node (node (node (lf 1237127) (lf 17114718415) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 12080701492) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8523341883) (lf 1777817)) (node (node (lf 10134659219) (lf 8389492828) (lf 10134659219) (lf 10134659219)) (node (lf 3288703019) (lf 123156577386536) (lf 3288703019) (lf 3288703019)) (lf 8338874188302428700867) (lf 139103322218709)) (node (node (lf 7969714099905612644488) (lf 3252619) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 483379) (lf 119860593516738) (lf 843875)) (node (node (lf 14966579355) (lf 3293515) (lf 14966579355) (lf 14966579355)) (lf 279256166205571098) (lf 1745107) (lf 66527500738601))) (node (node (node (lf 9887797121271134814212) (lf 15906513073) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127004935774371) (lf 16644104312) (lf 127004935774371) (lf 127004935774371)) (lf 1144019871287591070) (lf 51133398212635)) (node (node (lf 46732801187861) (lf 1139548160517701820) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 105565599039546) (lf 12685025453) (lf 12685025453)) (lf 125908377247941) (lf 69825498701903)) (node (node (lf 120409073885339) (lf 3244303) (lf 120409073885339) (lf 120409073885339)) (lf 32988906012708) (lf 14027432133) (lf 486445941139456068)) (node (node (lf 123705863954585) (lf 3342701) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311931) (lf 414379549934632980) (lf 136904835899561)))) (node (node (node (node (lf 548883) (lf 8389501029) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 12482723845) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 16577667271)) (node (node (lf 1302673) (lf 2056371) (lf 1302673) (lf 1302673)) (node (lf 92919941079177) (lf 15033573472) (lf 92919941079177) (lf 92919941079177)) (lf 141300197728441) (lf 53332555817045)) (node (node (lf 2080579607) (lf 9445881518900173848766) (lf 2080579607) (lf 2080579607)) (node (lf 16040468655) (lf 126458065109076) (lf 16040468655) (lf 16040468655)) (lf 14027382921) (lf 17114587343)) (node (node (lf 3394471143134332141588) (lf 3178789) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 4161159190) (lf 14966989007) (lf 1892455))) (node (node (node (lf 303109) (lf 1957999) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 16912449541) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 53332287332377)) (node (node (lf 1319057) (lf 1121531562716496056) (lf 1319057) (lf 1319057)) (node (lf 3959808043) (lf 119856968712216) (lf 3959808043) (lf 3959808043)) (lf 6644342851) (lf 105180088500219139439820828)) (node (node (lf 84122774184073) (lf 17249050817) (lf 84122774184073) (lf 84122774184073)) (node (lf 11879702697) (lf 136354743648356) (lf 11879702697) (lf 11879702697)) (lf 1663051) (lf 123709890896033)) (node (node (lf 2080595991) (lf 3162431) (lf 2080595991) (lf 2080595991)) (lf 1116998273120764056) (lf 15101206735) (lf 131407143297191))) (node (node (node (lf 9739988966106397196292) (lf 1144045712428351662) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113757855876) (lf 12886007872) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8523341855) (lf 123709622493337)) (node (node (lf 10403111059) (lf 68726725247036) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 138549740404776) (lf 4094042157) (lf 4094042157)) (lf 55531042086981) (lf 139103053717709)) (node (node (lf 7969822190145161560200) (lf 3350935) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840787) (lf 6241755211) (lf 811043)) (node (node (lf 8191210140627843104918) (lf 3244369) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276699) (lf 1794259) (lf 15638257893))) (node (node (node (lf 1286277) (lf 1153052362330144976) (lf 1286277) (lf 1286277)) (node (lf 1035920284480454790) (lf 17046757502) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 35738221944865) (lf 423388948615282714)) (node (node (lf 86321931657363) (lf 8523726942) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 125356808634426) (lf 15906349229) (lf 15906349229)) (lf 1468216364241534982) (lf 12913153249393756454942)) (node (node (lf 120409073868947) (lf 3178773) (lf 120409073868947) (lf 120409073868947)) (lf 32988905898004) (lf 15906480325) (lf 486445941139210276)) (node (node (lf 123708011454621) (lf 3187075) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860077) (lf 121510330785941) (lf 1908905)))) (node (node (node (node (lf 1335429) (lf 8389500973) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 14227767301) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 14161600663)) (node (node (lf 1433735) (lf 1126035161941164210) (lf 1433735) (lf 1433735)) (node (lf 101716168319113) (lf 15436226662) (lf 101716168319113) (lf 101716168319113)) (lf 106115288670369) (lf 51133398294605)) (node (node (lf 10671562903) (lf 141304359002337) (lf 10671562903) (lf 10671562903)) (node (lf 12819226791) (lf 123159932829786) (lf 12819226791) (lf 12819226791)) (lf 14564335813) (lf 53332690051161)) (node (node (lf 14832345243) (lf 3195179) (lf 14832345243) (lf 14832345243)) (lf 106115288703145) (lf 16040714443) (lf 56631493189671))) (node (node (node (lf 1351813) (lf 8523735119) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 1187847) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956091) (lf 15101272277)) (node (node (lf 1543675923) (lf 16980599003) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 136349643374616) (lf 102816082665643) (lf 102816082665643)) (lf 3615931174303144902723) (lf 139103322218715)) (node (node (lf 119307817394327) (lf 141303956119745) (lf 119307817394327) (lf 119307817394327)) (node (lf 12953460909) (lf 138553901154406) (lf 12953460909) (lf 12953460909)) (lf 6107521091) (lf 9445746397716005126304)) (node (node (lf 6375596055) (lf 3227973) (lf 6375596055) (lf 6375596055)) (lf 34638710399027) (lf 1843409) (lf 8781695141208057757862))) (node (node (node (lf 237585) (lf 16040960177) (lf 237585) (lf 237585)) (node (lf 3154452519) (lf 14630838362) (lf 3154452519) (lf 3154452519)) (lf 140200686117051) (lf 16711950553)) (node (node (lf 1220629) (lf 139105067180253) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 116560312827956) (lf 7315365933) (lf 7315365933)) (lf 14295802051) (lf 9298167940976811344028)) (node (node (lf 50031738707987) (lf 3178765) (lf 50031738707987) (lf 50031738707987)) (lf 12550824099) (lf 7315529805) (lf 15504007363)) (node (node (lf 35736342732825) (lf 3178841) (lf 35736342732825) (lf 35736342732825)) (lf 9224227824150620029082) (lf 14698569875) (lf 15638257833))) (node (node (node (lf 1679517) (lf 1153052362061512880) (lf 1679517) (lf 1679517)) (node (lf 26940786663461) (lf 11275477032) (lf 26940786663461) (lf 26940786663461)) (lf 35738154827808) (lf 122610379350227)) (node (node (lf 117108525670547) (lf 69826371108926) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (lf 1695943) (lf 140202833862875)) (node (node (lf 981886983952621714) (lf 3326229) (lf 981886983952621714) (lf 981886983952621714)) (lf 101716973625493) (lf 5436465227) (lf 130307497681093)) (node (node (lf 8265006124671624773776) (lf 1089543) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311925) (lf 121510330671253) (lf 7449976875)))) (node (node (node (node (lf 1597575) (lf 16980484325) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 15033171973) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472877) (lf 1108007568621060294)) (node (node (lf 1695919) (lf 17114783975) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 16912621692) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545760) (lf 68725718605853)) (node (node (lf 18143619768341) (lf 141304358969537) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 138553095848026) (lf 1450033) (lf 1450033)) (lf 14564237449) (lf 436900847076114464)) (node (node (lf 12684861589) (lf 3211569) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 8781650092566125297862) (lf 468430992672604198))) (node (node (node (lf 188423) (lf 13503584176538181550126) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 10201653272) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956079) (lf 1843417)) (node (node (lf 1812127763) (lf 16846119099) (lf 1812127763) (lf 1812127763)) (node (lf 102266259734699) (lf 102265856147496) (lf 102266259734699) (lf 102266259734699)) (lf 13624729795) (lf 121510733455517)) (node (node (lf 119307817394325) (lf 3187075) (lf 119307817394325) (lf 119307817394325)) (node (lf 434227) (lf 139654889193596) (lf 434227) (lf 434227)) (lf 120410416439491) (lf 6913040483)) (node (node (lf 12819112095) (lf 3227975) (lf 12819112095) (lf 12819112095)) (lf 34638576115739) (lf 5704933395) (lf 1908841))) (node (node (node (lf 368645) (lf 16040730801) (lf 368645) (lf 368645)) (node (lf 6912532515) (lf 15301927012) (lf 6912532515) (lf 6912532515)) (lf 140200551866527) (lf 52233044189259)) (node (node (lf 46732801122323) (lf 139104127525053) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 126455917625396) (lf 11611234469) (lf 11611234469)) (lf 125908377182403) (lf 1826911)) (node (node (lf 87421711769747) (lf 3293453) (lf 87421711769747) (lf 87421711769747)) (lf 33538661834789) (lf 14027432139) (lf 59930162520133)) (node (node (lf 87045020344130017658339344) (lf 3277151) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1548349) (lf 46734814781461) (lf 16712016101))) (node (node (node (lf 385041) (lf 679987) (lf 385041) (lf 385041)) (node (lf 26940786647049) (lf 12483436602) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744829) (lf 121510733439131)) (node (node (lf 117110136316053) (lf 141304358756543) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 125357211287616) (lf 7449468971) (lf 7449468971)) (lf 15503777987) (lf 15101321375)) (node (node (lf 4093878299) (lf 3277079) (lf 4093878299) (lf 4093878299)) (lf 828761849185206420) (lf 5302214727) (lf 128108474179749)) (node (node (lf 2885984291) (lf 1089553) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 972894631594852500) (lf 7449894987))))) (node (node (node (node (node (lf 548869) (lf 59380205174826) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 11275378728) (lf 6644097059) (lf 6644097059)) (lf 106115557187757) (lf 14564352151)) (node (node (lf 647199) (lf 2023603) (lf 647199) (lf 647199)) (node (lf 468400752277356552) (lf 14630469649) (lf 468400752277356552) (lf 468400752277356552)) (lf 141300197744817) (lf 9224362949183415074970)) (node (node (lf 7822230220957885309060) (lf 9445881521099734106302) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 119860995244116) (lf 11879702699) (lf 11879702699)) (lf 13356277897) (lf 14967070879)) (node (node (lf 4093878293) (lf 3178785) (lf 4093878293) (lf 4093878293)) (lf 3422871575) (lf 7449862223) (lf 1044961022799544484))) (node (node (node (lf 1089541) (lf 139104127590605) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 15436128358) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401632412) (lf 1108007568218308758)) (node (node (lf 401425) (lf 1153058410315186392) (lf 401425) (lf 401425)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 68725987057693)) (node (node (lf 396334361072549896) (lf 141304224751841) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 106114751783085) (lf 138553498501216) (lf 106114751783085) (lf 106114751783085)) (lf 1044953874094915720) (lf 123710025113761)) (node (node (lf 2214846487) (lf 3195197) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 14027448525) (lf 131407143526599))) (node (node (node (lf 1368199) (lf 17114718383) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 12482723847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705583) (lf 16711884953)) (node (node (lf 10403094675) (lf 8389492796) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 125355600674856) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 123709890928797)) (node (node (lf 7969822190145161576596) (lf 3260675) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 417827) (lf 1679437) (lf 6913024067)) (node (node (lf 12819095703) (lf 3342667) (lf 12819095703) (lf 12819095703)) (lf 270248416591036442) (lf 14698586323) (lf 1621353597059760168))) (node (node (node (lf 1286289) (lf 17248886993) (lf 1286289) (lf 1286289)) (node (lf 127005338443943) (lf 16912449543) (lf 127005338443943) (lf 127005338443943)) (lf 1144019321196232862) (lf 52232909905947)) (node (node (lf 83417800140907063963435012) (lf 1153060608667254972) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906250925) (lf 116560715481146) (lf 15906250925) (lf 15906250925)) (lf 8412670172895966150788) (lf 69825498701855)) (node (node (lf 102815008776339) (lf 3260687) (lf 102815008776339) (lf 102815008776339)) (lf 32988906012692) (lf 14832771277) (lf 486445941139456036)) (node (node (lf 123708011454623) (lf 3244399) (lf 123708011454623) (lf 123708011454623)) (lf 33539064504365) (lf 396363501956268052) (lf 15638241449)))) (node (node (node (node (lf 548899) (lf 7315693645) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 12483338298) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 16577667223)) (node (node (lf 1433745) (lf 1859795) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 15301640209) (lf 101716705222823) (lf 101716705222823)) (lf 106115557105825) (lf 53332555817037)) (node (node (lf 10256524826167014998022) (lf 9408965512754617893054) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (lf 15638143175) (lf 17114587295)) (node (node (lf 10805813403) (lf 3227941) (lf 10805813403) (lf 10805813403)) (lf 3355754518) (lf 16040730831) (lf 57731273482279))) (node (node (node (lf 565253) (lf 8523735143) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 16912523388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4362592315) (lf 66526426865689)) (node (node (lf 1450129) (lf 9445854497302006923448) (lf 1450129) (lf 1450129)) (node (lf 3959775267) (lf 123155503644696) (lf 3959775267) (lf 3959775267)) (lf 5033746499) (lf 105181121531399715324264476)) (node (node (lf 101715094462613) (lf 141304224555201) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953460911) (lf 138553766936676) (lf 12953460911) (lf 12953460911)) (lf 50032947060803) (lf 9445746397716005191888)) (node (node (lf 4228112411) (lf 3350935) (lf 4228112411) (lf 4228112411)) (lf 1116994424494424216) (lf 15101206733) (lf 135805189808295))) (node (node (node (lf 9740061023700435124228) (lf 16040960233) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1368103) (lf 14227767303) (lf 1368103) (lf 1368103)) (lf 96114251527134608856825886) (lf 16711885013)) (node (node (lf 12013723795) (lf 68726725247036) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 139649252048936) (lf 7315267629) (lf 7315267629)) (lf 11953868503918561476612) (lf 139103053717661)) (node (node (lf 1269787) (lf 3178761) (lf 1269787) (lf 1269787)) (lf 12550840499) (lf 7315497035) (lf 15504023779)) (node (node (lf 1318945) (lf 3342673) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 1728707) (lf 128108608659625))) (node (node (node (lf 1417349) (lf 1153052362330144944) (lf 1417349) (lf 1417349)) (node (lf 1035923583082487942) (lf 10200743953) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 35738289143856) (lf 423388948615217178)) (node (node (lf 99516071190675) (lf 8523726910) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 126456320278586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1468229558850871302) (lf 12913288357382577569822)) (node (node (lf 837756402579759250) (lf 3195157) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916265447603) (lf 15906611405) (lf 130307766132963)) (node (node (lf 123708011454617) (lf 3219847) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860061) (lf 117112149942421) (lf 16712016041)))) (node (node (node (node (lf 1597573) (lf 68726792429645) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 14228168788) (lf 15235080355) (lf 15235080355)) (lf 106115557138605) (lf 16577716423)) (node (node (lf 1695879) (lf 17114800375) (lf 1695879) (lf 1695879)) (node (lf 128105521160357) (lf 16643981329) (lf 128105521160357) (lf 128105521160357)) (lf 141300197630113) (lf 68725718605909)) (node (node (lf 10671546515) (lf 141304359002305) (lf 10671546515) (lf 10671546515)) (node (lf 16040452263) (lf 125358956118106) (lf 16040452263) (lf 16040452263)) (lf 15638077637) (lf 53332690051105)) (node (node (lf 10805813397) (lf 3260715) (lf 10805813397) (lf 10805813397)) (lf 106115288703129) (lf 14966972615) (lf 495453140528414790))) (node (node (node (lf 1613957) (lf 8523735087) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 1105937) (lf 99517413499043) (lf 99517413499043)) (lf 4362592303) (lf 1777877)) (node (node (lf 1812111379) (lf 16980598971) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 138548666662936) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 123709890977949)) (node (node (lf 101715094462601) (lf 17248821441) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953460905) (lf 139653412798566) (lf 12953460905) (lf 12953460905)) (lf 12175256455500821782594) (lf 9445746397715736690848)) (node (node (lf 6375858207) (lf 3342661) (lf 6375858207) (lf 6375858207)) (lf 34638710399019) (lf 1728595) (lf 9076843046387410583718))) (node (node (node (lf 368657) (lf 17248936169) (lf 368657) (lf 368657)) (node (lf 56628003282983) (lf 15033171975) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117039) (lf 15101272217)) (node (node (lf 29138736029715) (lf 141304224653533) (lf 29138736029715) (lf 29138736029715)) (node (lf 3984766962290204688420) (lf 119858847760436) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 15369543875) (lf 9298167940976811278492)) (node (node (lf 10404224882845128286226) (lf 3195149) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550824083) (lf 6241755205) (lf 15504007331)) (node (node (lf 53328528777241) (lf 3277149) (lf 53328528777241) (lf 53328528777241)) (lf 9224227824150619963546) (lf 1744981) (lf 16712016103))) (node (node (node (lf 1679533) (lf 1153051262549885104) (lf 1679533) (lf 1679533)) (node (lf 22542605918217) (lf 12080021521) (lf 22542605918217) (lf 22542605918217)) (lf 106115691421881) (lf 122610379350219)) (node (node (lf 117110136283283) (lf 141304358985967) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 116561118134336) (lf 7449485359) (lf 7449485359)) (lf 15503843527) (lf 123710025195679)) (node (node (lf 1286173) (lf 3162391) (lf 1286173) (lf 1286173)) (lf 103915996881045) (lf 5436465223) (lf 125909316706469)) (node (node (lf 8265006124671624741008) (lf 1106053) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311917) (lf 990910679573217476) (lf 7315677259)))) (node (node (node (node (lf 1335443) (lf 15906676941) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 15033475168) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 999917878626533526)) (node (node (lf 927837191354318982) (lf 2089207) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 17046683665) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595480224) (lf 53332555767885)) (node (node (lf 48930482233367) (lf 17249067233) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737416622121) (lf 139652607492186) (lf 35737416622121) (lf 35737416622121)) (lf 15637979273) (lf 436900846807679008)) (node (node (lf 14832345237) (lf 3244337) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 1712209) (lf 495453140528185382))) (node (node (node (lf 319495) (lf 17114718439) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 11274616839) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956063) (lf 16711950553)) (node (node (lf 5570224147) (lf 1144052860663316666) (lf 5570224147) (lf 5570224147)) (node (lf 102266125508770) (lf 105564391079976) (lf 102266125508770) (lf 102266125508770)) (lf 15235342531) (lf 139103053766861)) (node (node (lf 119309428007061) (lf 3195139) (lf 119309428007061) (lf 119309428007061)) (lf 3959857203) (lf 113263389532354) (lf 827491)) (node (node (lf 14966595743) (lf 3342663) (lf 14966595743) (lf 14966595743)) (lf 34638576050203) (lf 6107586627) (lf 66527500755045))) (node (node (node (lf 368669) (lf 17248919785) (lf 368669) (lf 368669)) (node (lf 6912598055) (lf 15435874311) (lf 6912598055) (lf 6912598055)) (lf 864796144299262110) (lf 52233044189211)) (node (node (lf 29139004497941) (lf 1153060609606910172) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 136351522422836) (lf 12684992683) (lf 12684992683)) (lf 14295867589) (lf 53332690034767)) (node (node (lf 102815008792731) (lf 3326221) (lf 102815008792731) (lf 102815008792731)) (lf 33538661834773) (lf 13758980293) (lf 59930162520101)) (node (node (lf 87046201075363972919820304) (lf 3318163) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738222026805) (lf 48933972254741) (lf 1908965))) (node (node (node (lf 647185) (lf 6577340466) (lf 647185) (lf 647185)) (node (lf 216195324652584968) (lf 12885426193) (lf 216195324652584968) (lf 216195324652584968)) (lf 106115691389105) (lf 9224371956933029675210)) (node (node (lf 117110136348821) (lf 140204578824415) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 126456722931776) (lf 4228243495) (lf 4228243495)) (lf 15503843527) (lf 140202833862863)) (node (node (lf 6241361947) (lf 3162395) (lf 6241361947) (lf 6241361947)) (lf 846776247694688404) (lf 6375989323) (lf 130307497435301)) (node (node (lf 3422855203) (lf 1187973) (lf 3422855203) (lf 3422855203)) (lf 95507501207548606221221916) (lf 990909030104334484) (lf 7449894955))))) (node (node (node (node (node (lf 286727) (lf 60479716802602) (lf 286727) (lf 286727)) (node (lf 3615787041520735256611) (lf 12080021509) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557187741) (lf 14967054535)) (node (node (lf 647215) (lf 2056419) (lf 647215) (lf 647215)) (node (lf 97318121824421) (lf 14630920282) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744801) (lf 9224371956382669815962)) (node (node (lf 1237015) (lf 9445881521099733975230) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 123159530176596) (lf 11879702695) (lf 11879702695)) (lf 14564335815) (lf 140202699612367)) (node (node (lf 6241361941) (lf 3211553) (lf 6241361941) (lf 6241361941)) (lf 4228177943) (lf 14027448523) (lf 1062975421309026468))) (node (node (node (lf 73733) (lf 139104127590573) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 16643981317) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 1777753)) (node (node (lf 663569) (lf 1153058410315186360) (lf 663569) (lf 663569)) (node (lf 3959791659) (lf 105563317338136) (lf 3959791659) (lf 3959791659)) (lf 5033730115) (lf 68725718556749)) (node (node (lf 396334361072533512) (lf 141304224751809) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 11879702701) (lf 139653010145376) (lf 11879702701) (lf 11879702701)) (lf 1044953874766020744) (lf 141302345474265)) (node (node (lf 4228128799) (lf 3244349) (lf 4228128799) (lf 4228128799)) (lf 864792845361676440) (lf 15101206735) (lf 131407143526567))) (node (node (node (lf 1630343) (lf 140203773452495) (lf 1630343) (lf 1630343)) (node (lf 8412526037914533249156) (lf 12483354682) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216705567) (lf 15101272277)) (node (node (lf 12013707411) (lf 8389361724) (lf 12013707411) (lf 12013707411)) (node (lf 7315234859) (lf 126455112319016) (lf 7315234859) (lf 7315234859)) (lf 46734412128323) (lf 139103322218701)) (node (node (lf 7969822186296669536392) (lf 3285391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 417811) (lf 5436448843) (lf 6913024035)) (node (node (lf 14966579351) (lf 3178833) (lf 14966579351) (lf 14966579351)) (lf 279255615845777434) (lf 14295916739) (lf 15638257893))) (node (node (node (lf 1417361) (lf 17248886961) (lf 1417361) (lf 1417361)) (node (lf 127005338427555) (lf 16912539772) (lf 127005338427555) (lf 127005338427555)) (lf 1581121) (lf 50033349713947)) (node (node (lf 83418980732527781374738436) (lf 2089087) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 119859250413626) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 69825364451407)) (node (node (lf 120407194820755) (lf 3293455) (lf 120407194820755) (lf 120407194820755)) (lf 29140413874196) (lf 15906513101) (lf 468429893160960036)) (node (node (lf 106113677893785) (lf 3285391) (lf 106113677893785) (lf 106113677893785)) (lf 33539064504349) (lf 414377900465750036) (lf 2040041)))) (node (node (node (node (lf 9518817198302440767492) (lf 7315693613) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235063971) (lf 12885426181) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 14967005383)) (node (node (lf 1695889) (lf 1859763) (lf 1695889) (lf 1695889)) (node (lf 101716168335497) (lf 15302008932) (lf 101716168335497) (lf 101716168335497)) (lf 141300197728433) (lf 68725987057755)) (node (node (lf 87421443301523) (lf 141304359002361) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226795) (lf 138552693194836) (lf 12819226795) (lf 12819226795)) (lf 14564253833) (lf 9371954918371161129118)) (node (node (lf 10537361557) (lf 3227943) (lf 10537361557) (lf 10537361557)) (lf 4161060886) (lf 13893198023) (lf 61029942616103))) (node (node (node (lf 1122437) (lf 7449927759) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 17046683653) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244527) (lf 66526963769369)) (node (node (lf 1712273) (lf 1153058409375531192) (lf 1712273) (lf 1712273)) (node (lf 10994520702001000833058) (lf 125354526933016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570617411) (lf 123709890978005)) (node (node (lf 88520954929289) (lf 17249018081) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751766697) (lf 139653278580836) (lf 106114751766697) (lf 106114751766697)) (lf 6107537483) (lf 8302034753247350751392)) (node (node (lf 6375596059) (lf 3178821) (lf 6375596059) (lf 6375596059)) (lf 1116998273120665752) (lf 1712333) (lf 9076870068535266394310))) (node (node (node (lf 11342651529) (lf 17248936173) (lf 11342651529) (lf 11342651529)) (node (lf 2751782947) (lf 14228185172) (lf 2751782947) (lf 2751782947)) (lf 106115691405487) (lf 14564368537)) (node (node (lf 12013756563) (lf 141304224768237) (lf 12013756563) (lf 12013756563)) (node (lf 4094009381) (lf 102266661453876) (lf 4094009381) (lf 4094009381)) (lf 11953940561512599404548) (lf 9298167940976811344076)) (node (node (lf 50031738724379) (lf 3211529) (lf 50031738724379) (lf 50031738724379)) (lf 12148170915) (lf 5436448837) (lf 15369789635)) (node (node (lf 35736342749209) (lf 3162451) (lf 35736342749209) (lf 35736342749209)) (lf 7010609527555859234970) (lf 1728659) (lf 16712016103))) (node (node (node (lf 1679493) (lf 1071986469257216176) (lf 1679493) (lf 1679493)) (node (lf 1035923583015338118) (lf 10201735192) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 35738289143840) (lf 414381199000682522)) (node (node (lf 117108257235091) (lf 8523595838) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 136351925076026) (lf 1433647) (lf 1433647)) (lf 1630403) (lf 15101321435)) (node (node (lf 981871590655615122) (lf 3227925) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916265447589) (lf 8707854109071898132676) (lf 128108474425541)) (node (node (lf 7084274890716363292816) (lf 57349) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738221977645) (lf 121510599237829) (lf 7449976931)))) (node (node (node (node (lf 1204359) (lf 68726792429613) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 14630469637) (lf 12013887651) (lf 12013887651)) (lf 106115557138589) (lf 14966907031)) (node (node (lf 1433759) (lf 16712130791) (lf 1433759) (lf 1433759)) (node (lf 101716705222793) (lf 16644186232) (lf 101716705222793) (lf 101716705222793)) (lf 7121298999747529801888) (lf 51133398294557)) (node (node (lf 711652314142883974) (lf 17249067257) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16040583343) (lf 126458467762266) (lf 16040583343) (lf 16040583343)) (lf 14027366537) (lf 436900847076180048)) (node (node (lf 12684894365) (lf 3309867) (lf 12684894365) (lf 12684894365)) (lf 136902151184565) (lf 16040714439) (lf 495453140528414758))) (node (node (node (lf 1105927) (lf 69826438291535) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 1187975) (lf 125905692565667) (lf 125905692565667)) (lf 4362592287) (lf 16711885013)) (node (node (lf 3422724115) (lf 17114816731) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 139648178307096) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 121510733455565)) (node (node (lf 119309428007063) (lf 9482770506747171569856) (lf 119309428007063) (lf 119309428007063)) (node (lf 7084346957107568115856) (lf 138555109113976) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416455883) (lf 9445746396616225063072)) (node (node (lf 10805829787) (lf 3162439) (lf 10805829787) (lf 10805829787)) (lf 34638710399003) (lf 6107603027) (lf 9076870068535266164902))) (node (node (node (lf 630801) (lf 17248936145) (lf 630801) (lf 630801)) (node (lf 6912548903) (lf 15033491552) (lf 6912548903) (lf 6912548903)) (lf 140200686117023) (lf 16711884953)) (node (node (lf 46730922074131) (lf 141304224653501) (lf 46730922074131) (lf 46730922074131)) (node (lf 97318390292645) (lf 123157382692916) (lf 97318390292645) (lf 97318390292645)) (lf 117111747289283) (lf 9298154428528259072156)) (node (node (lf 10404368998033204142098) (lf 3244301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 837768498751226002) (lf 7315497029) (lf 1035953273856082082)) (node (node (lf 53330676293661) (lf 3342685) (lf 53330676293661) (lf 53330676293661)) (lf 9224218816401005428890) (lf 51132995625029) (lf 136904835915945))) (node (node (node (lf 918828892453732484) (lf 811091) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663433) (lf 12080783412) (lf 26940786663433) (lf 26940786663433)) (lf 106115691421873) (lf 138003676373211)) (node (node (lf 99516339658901) (lf 141304358953151) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 119859653066816) (lf 3154468903) (lf 3154468903)) (lf 1892551) (lf 15101321423)) (node (node (lf 2214830107) (lf 3211543) (lf 2214830107) (lf 2214830107)) (lf 846777897163571364) (lf 6376005711) (lf 130307766132933)) (node (node (lf 1335331) (lf 139269) (lf 1335331) (lf 1335331)) (lf 68723839311901) (lf 8117540287063797563540) (lf 7315677227)))) (node (node (node (node (lf 1597587) (lf 15906676909) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 15301640197) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 1108007568621060246)) (node (node (lf 1187857) (lf 2023655) (lf 1187857) (lf 1187857)) (node (lf 8560118005452542083208) (lf 17046839422) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933327044768) (lf 68725987057749)) (node (node (lf 144128933447761928) (lf 17249067201) (lf 144128933447761928) (lf 144128933447761928)) (node (lf 35737416605737) (lf 125359358771296) (lf 35737416605737) (lf 35737416605737)) (lf 1044953874766020804) (lf 436899747296051232)) (node (node (lf 14832607389) (lf 3260721) (lf 14832607389) (lf 14832607389)) (lf 106115288604825) (lf 53331750412365) (lf 495452590436827174))) (node (node (node (lf 581639) (lf 16040911055) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 11275395112) (lf 125906229469349) (lf 125906229469349)) (lf 4228341807) (lf 15101272217)) (node (node (lf 3422773267) (lf 2072701) (lf 3422773267) (lf 3422773267)) (node (lf 102266259726498) (lf 116559507521576) (lf 102266259726498) (lf 102266259726498)) (lf 14161633475) (lf 139103053766813)) (node (node (lf 101715631349897) (lf 3219847) (lf 101715631349897) (lf 101715631349897)) (lf 3557187619) (lf 119860593524939) (lf 6778806339)) (node (node (lf 10671579287) (lf 3162443) (lf 10671579287) (lf 10671579287)) (lf 279256166205636650) (lf 6107586579) (lf 57731273498665))) (node (node (node (lf 630813) (lf 15906709681) (lf 630813) (lf 630813)) (node (lf 88859811084653856798556166) (lf 15436144742) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019871287689390) (lf 51133398278219)) (node (node (lf 46731190542357) (lf 1153060609606910140) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218155) (lf 138550545711156) (lf 15906218155) (lf 15906218155)) (lf 15369609413) (lf 69825498701915)) (node (node (lf 120407194837147) (lf 3162383) (lf 120407194837147) (lf 120407194837147)) (lf 29140480991253) (lf 14832738507) (lf 55531981545509)) (node (node (lf 123705863954589) (lf 3342687) (lf 123705863954589) (lf 123705863954589)) (lf 35738222026797) (lf 51132995510293) (lf 15638241449))) (node (node (node (lf 253959) (lf 2056439) (lf 253959) (lf 253959)) (node (lf 468400752277372964) (lf 12886089792) (lf 468400752277372964) (lf 468400752277372964)) (lf 106115691389089) (lf 8191345281055680184474)) (node (node (lf 6641530511650192507012) (lf 140204310257855) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 136352327729216) (lf 7449468967) (lf 7449468967)) (lf 14027382981) (lf 140202833862815)) (node (node (lf 2214830101) (lf 3195163) (lf 2214830101) (lf 2214830101)) (lf 846777897163456660) (lf 7449731147) (lf 1062977070778040516)) (node (node (lf 6644080675) (lf 10200743941) (lf 6644080675) (lf 6644080675)) (lf 95509714830349899919622172) (lf 990910679573102740) (lf 60480388087882))))))
set_option maxRecDepth 524288 in
private def p2458323 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x5344fc89f100b227dc00089ef143607744c2893b12be25f40aa8443087e28bc04486f9124215c40e5849f065202725a6c1cd005600a40ec846914360dac503814d00b227dc00089ef087210b421a8a2f1416055444e834d17d625fc2b88b4c97b32fec513800517b1307644c863d12321be439a86230a1222925e4c02d00522f225eccc1d1406226460487bb0c822294497893117b130b62e18620985722643dd8917185319044524c278c82250a612c02b00522ec260ecc1d143607645078c23874230863f68994983f22cc3404c1d913218f41c4833b140e306e3f6894298331fb44524bfb800a04740d5810717f5305e36f88ee982b170c0ec8a1b11de18cc609c6db0c3d304631d8c0f8b661cd2606c5c30c661be430f4bff8c76187a5fdcbff14062fec44f8a2318171f046044bfb97fe280c60487bb0f821f0c5118a1f0e9a13dc3d7882b107a2fea604c02b004e0a02603c7050c492ffe02c800117fe227c44e8a23145e0e241a1815512fe24fc4b0836193ee27bc47788ed0b0a0d825ffc02d00520e2419c887910f60cec1a18a0714162fc45118bff141e0e4c2018c0713e200941bb8379046203d401184fb178d2fc65ff8a0f0726100c5f88a1f047e0dda5f8c7bd17e12ffe0ec8a1b17f300b401485e51426170c319861f0db61be45fc4bed866a12825dfc7ed114d0d8641c8088800b00145df8a03020e0e141c38bed06c2289a4c7c33505410d8644c87bb06c2283c1d0898e97db280c5ff889f17da288a603c5e514252ffe3dd8a03049a2fb451184f70f6a1edc446882b107a189451786db11e52fb63dd824d005600a43c787bd143e2ffc507833517d930161b38a069807106c03b4c0193f227c4012863b0b6624d443987350e6e21d437b86fb103a207c04e8077062e067c24e4bff839a076450d863b0b662ff439a86f917f52ff648e8bfb91da28ba5fcc8ef145d00165df811d0356041c1c2838700092f161d089959132263e32088aa92870e6c455436183b2286c31e889917710016002889f113a288c5e58a2e800b280c1b0898f049a2f14511825d178a288c5fa8a1f03b2286c501814d00b227dc0158029000227bc1b38a07047e00144ca808912c224fc4bf894302a926560e68571132a282c1a68beb145e20dc4764beb93f227c437c88b9171a0f640e5890d062202724cacbf5143e250e1df83db07c628ac494881b0f020ee644388de800b076450d8bc5144618ec4fb800513de0ee40448963128626ec275874310fa1e542da882d17f2187a1dcc99507722f14511805b13ee2fac49d8999064211b25fcc6f9145d0d86501824d005600a45078361113e288c5fa8a1f066a1f7c5f6c367140e2f761c9823f05350d865078a03049a00ac01483611416263c5e28a2317ea287c1b38a070726100c5f64361941e280c126802b00520d845ee8bc514460efc1b383db140e0e4c5fa8bf797da287a5fac73b17e12fb64f88025047e0ddc4478351069e1e1426a802297bb280c4c7c24d17d90d865078a03049a27dc00189ef05ee0ee41b08a0707262f7404489631286263c12f874317e2287c11f87e517e70cd414d4bf1805a00ac3b34bdf8e0618925eecbdd17be285c2e58743105e1e5427385810c4a23cc3818a2e97df1a3c4634bed978a288c016802b0fca287c39d876697d70164000897d02ae2f7e41787430f2a139c5e38ba914252f564f4898e977f2f7c1268bd5144e041c12b8bbe97ab1f045ea8a2297d3245446e4be7867a2f96015802906cd2f8e27b8bc697bb09345ee4be18f9222925efc107023a093412b8bdd94462f1644f802d005600a427b8bc71426179443b876717892f6e32688a497b3283c0ec8a1a97af0e5c49888a697ab1eec44f87c3143e1d345e9c4f70f692f464b18bcf93d226ea5e6c74310f92f2e41688ec979316dc2f24bc78b8618d43104bc5943e1d343e587b4978720f44394bc1924218ec37c873486c300ac0148360977f2ed45114bbd8b6e284a5ddc63d0f9e2ee649788a4976f106446f4bb5913e13dc3ea86410f6a2234310499580b60164001800102aa0abc4c189e713292ece19e83e906c52ec619d8366975f15a403b4bad8e761d925d5c41500ed2ea62db887c9723157c5c84ba78b8618dc30f4ba58f0a1e042b5881f00ed2e6e2cb8b9a974721242cb809c974320fc04e4b9f912e224a5cec73d10161ffa5cdc31701392e6644a891712052e5e3aa8022972b058c0b58169172a008c15a82b700ee14dc04e4b9582c605a429c853b00ee0acc04e4b938e7a201a5c8c56111b92e3e15983d4971b116c22c809c97171d444494b89908624444814b8784b609745a7cb4f001d2e1606985e2970708743c34b81913a116c386890c96ff034c1b34b7d833e0f4a5bdc3d303921a025bcc16b0d012dde22883d296eb095c1c44b738c4e186a5b8c3d316df22144824b6d927a003a5aec00f04562d725b5c6bd00ed2da61a9835500452d9e321862096cb25845b1c063127e25525b0c939001d2d7e0078b5d80c624e44f5895296b7257c4f589c696b30d3420183d296af110c4764b5587e623125a9c4f70c352d4629d84c2969f022449e89ed12c12d3649f8b4b92c202225a4c5cd0b9e008a5a3c2630f692d1607a85fa968703ec2fd4b4189c208fc3c24b3f89c217d259ec031018a063c0b6808b00ed) (ReplayFast.packedGroup 6 0x1e5a64bc961106a022264ac70b1927211c4814c918e9a317627b87ae97ef1eec3de8bf692ff0c4c04e46318f9e229202dc6e7106623ca002c0050356041c014802700b6283c3188387070631746488a2712fe049a63ec6e30e3a30162bc88ea92ff10ac0a689f900b227dc012800113de189c316862f18c6284c50d8a2f0b8611242218a0b02aa25fc49f89610112301443f888507a6101c2028c7c980b15c42e1862713f227c40158029178e187c27786fb013a30144f8802516d2100c1e782b7004603d40684c918052009c0938c8f8c4e2264452802b004e1eec3f68c40991b0e5c4544c5d8052009c4988a2718aa049a318c005020e00a4013863118ba31840934c8b8bca2f242da8a1718eb1bbc30f4c6198c228bc6318c75144d31863138c61144e18b43178a131436274c44f8a2304ae280c4768c69905616cc3f5833510e53186313824d113231845da88ad14460e846344c5d800a317431881070c4e321c5138c778c5a284c63b8c63145d31de3138c769913208c03b4c778b8631dc44f8bcb1445321e0158027113222a445283a10f763102318c0050052009c318812699032264636c6371835317e44c8ba68c63041c3188a2f1236318c51346318c62284c2e1862718be31da318c62d0c5618c262fc899144e31563178c4b926a286a318ca1b1266289a02dc0050356053408389f913e201644fb8025000227bc62f863100b610ac21c8435085a28bc5058155113a22e44bf893f12c202242b88c4b120a241c37c870d14360274315831114260f645e384ef16d1312e6318c5480b7312c643862700b6284c3168a2712fb2264629405b8c4e016c02c89f70056009c0008c6d144e31940aa8c2512fa281c49d89991901321e5178c63144e2274633c62718a71f9c4524c4b8c4e016c02c89f70056009c0008c4b18ce28bc632815512fa24ec4cc8c530c5a284c6128a071903274c440889f144631bc4768471050220e41904c6f8f761ef43e08a1f1682280a629cc67144e3204513889918de28ba625c14d1896289c6298c811425314e6298a2f1896289c636c89918d9321627b8a22990720b43cf4c539896289c4918c529897189c23389f9004a22843168c63189624dc5098a2f0b86309450389d310fe22146328a0b07a6102c2068c7d80ee31ee3608c7389ba17d2632c3430711274e2e18c768c63317c31380050356041c1c38c650c62274c513889918e531d644c862718e72294630c24d176a31d24e9c62708ce18b46318c7d142631cc515463198f6289c633814d18c228ac233805913ee00044f7846f08e20f6c1f983e305e2281c5058155069a25f44bf893b127e274c4b080890c6232063158c7f925e286a318c571144e22645098ba70392118c18783d711761c3c388863098f7319c6308a2b0c4e18b45098c7398e6227c511825704ba016c02c89f7000211bc23883e3064205544cc8c7993d625f2639c5c318ee28ba633c627113a23ec631861f144e170c48c8a130c56286a630cc61145e312c513889918e5312e3178c4a98cb189c0a68c6518f628bc63f8a2b18ce289c44c8c7898cf18b46338a1298ff189c2338c7d144e226445287cf18e931f6313811913f20094316862f1426286c2e186c30bea17e426e8c7d10fe238446e819b05d601da63ec5c3178e187c27f86fb0e6e06540f74c7b98c6289c629889d0c4e27e44f888b1120a241c45285990e1a02744248c7594461fb4634c25714053196313814d18ca28bc6348a27113231d45158c79829a11bc1ed83f307c6281c505834d07a6222463bcc6b0c3d31d644c8c65145e31ce4928c71943618ac637ca1318db2e9c635c6db11dd31a6316862f1426286c4948a2b18cf053402d805913ee0004237847107b60fcc1f182f1140e282c0aa834d12fa0f4c49d887f13322f1c19084f704ae288a632cc6118a728ac629846e98c72274316862f1426303450d4c619226243c50d862f144d317e0028c5d8052009c0934c5b8392118a62cc4f70c41315e385809c98ab245c5134c5387b60fcc1f18a0714160d3445c83d298a320cc4764c4f8112055c4b08c4d93da25fa625c9291435312641688ea988f09f45014c45881e0f4a621c3750f0d31061408a02987f17d444488dc987b138c03b4c3787c6231a615c7e11149135e26b85f497d727e401288b1122a238446f86cb0d9a2f664138076969b2274606400597b22d345f5800485af13bc3104005800a0e0c16b4c1d8d3e17a216bca0f085607340a6802b005230745178443141630141cb834d0806125c1e7837705ae0c1410582b8983b246c6048a030056009c6158280981322641d08bbe97d7073408381d9143610e460e8a2e969b2f640028c3714462d3444f8a27085607340d5814d020e27e44f8838317d6280c60487bb0f86287c3a684f70f5e20ac420883f107a027451781cb18771b6c4754beb913e2faa61cc83d12092d360d58107169930de0028a271816280c08381ab169a283c215814d005600a41c18beb10fe2274517844314162d646024beb805600a45f58c0498671b2c46e4beb941e10ac0e6839317d630cc51784431416100c61ac335092d30ce215814d1866285c61883b7141622e45ac4c338b961c0c45b86810d0e189425d855f0b1e14f2618c393039a2fec617c335093d2fee48a8bef14552fae507842b039a)) (q (ReplayFast.packedGroup 6 0x2bc0568d251a3e34ae4048d298fd621d2693c0dd06c934963de8d1c9a3f087439e8763098a347a691c3dd08dd348653b839314fd347e05780ad01521fac439829d0a461e66415824d09ce1e6268ec641152d346e4158d1984ae1e5a68bc33d07ba0d8a68ac82b18152f0e05780ad12222f0a689c68b0bc134464a980629a1f1f444394d098db61b7c6844d0d87b6231a685c4530939342633e8a8696c324ec5b04d0788560f6c24e4d059016230a681c0e10bc534061f988c699ff03841b24cfd910e21fc3e88cb50f5d26fe4f589be99f712dc2ae84e499f317143404c33925633dc6018821186533de47088df0d9a327a650c5b1194103360668116980710746014cf58ace158c3bf4cf384ce1ed2678c84104ce1ec2675cceb19df1b1c41288dc99d72f646754ced83d61b243984ceb91ba237c3648c0299d3240c48384571735321627e8c8499cf15b403b86c91051339644f8ce3804213ec3d787b5108209a2670c56909c9337e420887299bb019c03480af105221d266bccd3104a209c66b4cdb8e9a1e1266cccd31046208466bcb6b00ee335620e88e099a7237446f841b16d5334645888b316721b7c58c4ccf8c3e141c3124ccd8372071424e4b6b8d7e2daa665c5930b0e21ca664c843198f16a44394cc5873e07b40a44cc38caa1cd2660c41906f132fe27a87ae997b22342fd4cbb907a1eba616c639185932e637b872c996f08e40114cb590822e82659c7d10f6132260cc856d191132c619a8498995f13543c24cad88722f2a655c3150541323e43a830b10d5322e130829e990f08241bb4c85907e1eba63bc04f029131d612687b898c313842ff4c4b9016287a623c2e700ed30c62828620982b013c0a34c0b887223b2602c739049a1ec2600c39d11512fee1ce88a697f31f844554bf7887223ba5f8c657115d2fae44a8bc98cae22a24fbc6571155274e63b8a22934b22044b4c23f128f1f7c3c0438393da26921b0c42b17950016612800480b315dc6024005820e0e0c6008a27140e042c5fd8947141e27e40148027004a001443f8885113e22745118a2f1816280c0938393039a0164515841911be238425083790ada0cbc0ce807680b307346008a271816280c507810b00b227dc5fb88ef06c2257c49d89d9130a0f6c0ee8715118d001608383831802289c503810b17f6251c507800513a628bc5e48a2b083222c4470868912d200b40148c4b18c125a620c802d005225a45fa8a1f17d631825e4cbc917f2286a5f6c393185d2f260138029128e283c09381cd183a284c6258c0b1792280c215839309360f6c6188a170e0622dc4834bc9839a302c5f88a0313b20f6c20183c11415274e5038bfb13a527661c98bec93a7009c0148383020e042c4a38a0f024e073402c89f717ee23b4477858518ea286c0ee8985127627643758bc9142618cc4e94bf78056009c21583870886282c201849d09360c6c1c98c4692d3302c501839317ed251e4b4889f113a288c51784390052009c1b08965128e276c47688ef024e20dc36d81cd03b21bac50d8bc9142618cc6074c0d89ee18925fec9eb13b125a60148027024e076450d8969145e2fe631d8c0c92d3009c014812703b2286c21c8bf9182a21ec5098bc912d12fee5fe8a0f17f624ac5154c4b97c6288a5fdca0f1802289c5038383020e27e44f88029004e049c0e68c4b145e22744908a1b183a284c2e18635178e13cc30f84f711f61c0c3868a23142e02746058bfb14060f6c1c98329092d30760168029183931fe1a6840306ed2fc66058a03067221e443d834317e2282a605c2571815312e6008a27141e281c6258885113e288c5e583870886302c5058a0308060e4c1bb8bf7047e31de5fa8a1e9897283c6258027005230045138383024e0734083802b18ea23bc475842b070e110c4158a0b080630d45018c0b050231dc51187bb0f861ebc3a68a1e986b0e4c61a4c779816321263ac02d00521b6c38a86df0bd2285c5098c678b96318e31a861e97fb0e0c0838029004e049c0ec8a1b0c762ff24b4c9f713de10e447688ef0712161437582ff13be252e044894b12d12ff60138029024e076450d8c0d145e10e45fe8c63113e31064168a22981b22746068c411425318e0ec8a1b188230545094c618bd2284a62ac5cb18e93006320897d180224c45074c018706300463f4c41805a00a46454c018052009c0ec8126968305ac1ec43838c4e041c6338a270c5a18bc6318a13143628bc63b8a0f18aa31046308881113e288c1c38383005600a40138c0106ce2fd41408a07143e280c3ee8b40980316cc4fc80250f761f043de8a03143e0cd42708c010f0a21d40f5823d18df207403b4c6193f227c408385c30c3e2f1c2ca86fb013a13dc51186db09ce283c2d9832d070e23ac41588730f761f743cd873b143d310662a810718c628bc3178a1b0c5a284c31389d31102227c5118c61188131a620c88e0988330945038c6f0056009c4768c69188131860838c6098ef319c513810718c628bc21c810718ed319e6338a0f1262321c1c38c8e990f189c083893118c2321a654c83711d531c63f688aa98cf31c444c8c6698e3041c6388439195131c66388ca9922e28ba653cc25140d31c644c892f18e13296270877e9947208443a4ca1903a21d264fc8211911327639d879499371cec3cd4c998e86) (ReplayFast.packedGroup 6 0x1a2405780ab015236ec53f8dc51b8e29bc0a4814b0c2e17cc2904dc78c5e361a6bdc6751af537166dd806500d21be438186d510362a3c6e08a970e7a366405780a91b8a36d45e1882b15261ef43ca84e70a4d371640485c30f761d8c26285fb0fd6370e1d480fb075d370603280690df21c0c36a89111b32227431b8c529b7f13142fd4dbd84522eb26ddc0690e06019437c86d5122222c444e8dbb1b6a2414215845314f636f43e88a929b7b0d0c3f58b7514e536ee381806500d21be436a8911015e02b40558901093a0f6c46d8409083221d453d8a77067a1fac3ee8a8f14e636e611483629b3301a40328d990df21c0c3684d999b3236de36d8a9f11d620ac4168a930fa236d605780ad10e623544374db3815e02b449187cf10e536c64918daf8fce36b644c8c289b5720243b14da989ee1f5432085269b4f18ac6c34da581c20d9a6d1c73b1a3136864be8a968c6322643184d9f8c5a340a6cec66910fa1fec4754d9b815a02ac046808b08ca12726ccc06900ca1b6437786d69b2f0f741e04d9580ce27f410682429b270cec43e4d91803a007c3ab4d8f897a12e42914b97946e27f43a98b969b1b21cc43a883d10362a4c3de8a8e9b1708a41b54d8988720e3a6c3c1d90e31361615c83d89b0722a423a808d0116103c22e4d81905621ba6bfc82b0f29357e35c867c8be317c46af4d7d8736229a6bdc73d0eb21d946a4c7bb0f7a35226b7c89d1125347631a8a828be317c468e4d3d91661acc47045f18be219d439e87650ed21f0c3de84c51a7a29ca4a9c53d0cf917c66b781190c4e023c034806513fa20244058a9b1ae22a7c4a9892b125229fc54581d91aee238c34485f10da21c6408085cb0db6007c0628d798a7a1a1a6bbc8b5116629ec5438d4d8866305a4a9cd6f1012202c54d8d71015e02b4047808d1a9a254c4384d719162244446f4d6f8232034c39e8627015e02b403289fd07b6190454b8d6f1012202c54d8d7106ea0dc420784191ada29ec53f8d77153e24446ba88710d1217c4415883d1506040454985e30192030c3ca85b709ce2a1c5efc89d17bd35de05780ad086623b4237882b03b221c44948a8a9aeb22c448888dc9ae30f6c06986751ae135ce45888dc9adf190454b83db01a619d46b78d7186d629da6b7c73d06ea0dc43b28d6d815a02a43dd87c3054629ca6b5c82d0f2935a645c89049ac70d0c1c54d618856110c24e840914f5354e41687969aa320ac3cb4d4f871209cc2364d398a6619c269bc42d0715254e3e8884a92770f6c6a346758c8618d454186751536202c31d893995161e6634f88c28ceb1e645398229044e08843208d510c6a2a0c5378a970f8629dc313808f00d201944fe867501a60dc4080801f01620324062853d1a6e355c51989f9013e353c264800f127224ec4a980630d4207542f185b7150e22cc69c86869a9f1cf43b18d4f10121a2434588e311662a1a33ac641152e1e6453987c3043a08a411382211aa218d45418d5714de29dc3ac862700d227f431d8a8b1ac619d426284e51a9e128c3448d451aa635826b1c7c31aae08a453b8221044e087444885cb06fa2a1c6a9868b1a8a13246a746758c821e64539821d0452354431a8a770cea358c6b0c37d1116238449583ae8ceb189c3cc8a73045229dc3208a970f8635443888a831aae29bc1108227043a1cf4047808b146e01a403286890da235846a786750a7a12ec2648d451aa60df444280cd0c49359e3448d65898a17f26b0ca731ac20df46b1c419075d358651b89fd111e0d3c1a880230986139c27d8a931aab095c3cd4d518f3229cc1148a77043a355454d880b0c6a190c5418d5107b6232c31d869f151535566aa8d5f8c8629ba6aec5b90b762d7a6aac79914e6190454b822914ee08746aa8633151635741ed8419081e29fc53d81d9085a11ba6aec08d146e0ddc1bf88851116223c1a785f111c209a4471884f10ba244449587b1153e29fc6adccad1525354e1ed84191aa629fa6aac1190f8608a453b8221044e08743138a831aa20f6c20c8a7f1aae355451b89fd01a635141bd84a31ab30d3c1a880229aaf1cf440684cb0ec5355669b8d5383b211cc13d81269aa301944fe837706fe0d440804d4f8e7a1d8c2f485e1101a16e46a24d4d815e02b46a5c80910e935266988a929a8f202c4624d45946627e404f80d701be2d7a6a1c34310f934fe0ec8a7e9a43139c29147998f322a4c10e80ad0152023403387d3053a093413182b905461d643e98d31153e02bc056808d011601a40338d211a7e29fc2318439071223b419c8343105629ec43788731052235c6a0c8b507a134fe08387d30e7a1d6403489fd072629dc19d887d0b6a227c31a84f716da189427286db097223ac41587ae9a430e3c1c684390676348269ecb6d152524f64f6893c96db02bc05487d909ee148a49fc93f09922db269dc1d716cb2d940444d398db61c6269bc63b151534c605780ad00d2019c41e8bc3105221ba692c2cf059211ca68fc33b07151e6610e873d1a4a347c3cc8a771a622a7c41680ad01521e5c1268d358fd60a72699c8071002153429a4d319222247c54d8a7f1a5b202c5aa47999a5a1cf43ac80af015a02a40348067072629fc6568a9f12222a6c414880b0ec613143f58523053a1e644374d2f83a210dc2384d2d815a02a43f582a29a3f))) (q (q (ReplayFast.packedGroup 6 0x2412723c32b108a21ca722c031006a17ea721c7db0f11390617184229c7f170c31b85f8971b02745c6870d120d38f6531809c9c77071431244bf8d021a0c25f853c9c7327ac4af4e35896e14f2719c0310336327a707c031006a17f26e0c33d06c535664fe8a371ab136863268e0e826f04dc54b8641026e2a5c6e08923026e36826e0cdc1026e2a5c03280690c6e18f436c4dc18d1204dc54b8a9b1b82383c70acd05151d32364988c8c9b8335ec09b8a97015e02ac03280690db224bc39a42198fce22aa09bc137043136d631a8e148433086454f8a9b0d1236d405780ad0156230c463880907b621c441588ed085610e46e04db5953623dc2e58d7b00ca01a46da889f1c661b643938b529c67086454f88f70d12230c71a8a7b117638ca71ac809015e02b45ab882b10de1f1c71a4e339012227c47b85cb1c6638d271bc42b1bcd38ce4fe8a370e9a1f1c449877f09b62da26dac219153e2a6c03280690d122a4c6da843914fe24d436c8e0d118620247198e3590162a3a719ca93153e0234047884b015e02b443787df14e636de3a1882d1a3136d654982191b6d358607a8378826f086454f8137113e2a4c7198a9f1256358471a413791ee22cc10c8a9f0b9635ec6da861b0c4a041c09b8e37011e01a4476838f071620ac12683430f7229ec6f28b969c6f086454f88f70b9635ec6da861b0c4a22cc09b8e35952636de5e58a9e9b6b08646db8a9f011a023c4258a9309ce36d43dd8e35103620b464e8a8e9c6b2a4c05780ad10e224ac719ccad14fd36de47b88b30b9635ec4fe8a37011e01a427d8db711262da47188d789b6f1e843d28db4843323dc2e58d7b011e01a445b889d043224446b78dff1bee2a4c4158db70f2a139c30d86251bc6022c51b8643022d38a60838624843308646bd80af0156247470fc63b0e69086644e88f7116e172c6bd808b00ca28dc04780690db238a410c882b107a36dc549879509ce37f431286391c3d08666bd88f7116e2a6c3448df7123e29fc61b821914f538a67068e29152538363de8a8f0c6a3832714c8f7116e22746bd808d011620f44868df7123e086422e4137885602b40558443087229ec53f8409092e04dc7144e3181160194717c0cf02d938b607085e89c5727f451b8d59112538a60458a371c4f045c0668e2581960f4a70fc1171bc7007c0658d7891ef35ec05780ab00ca01a46f188f70da2380c36b48f79bc635ec70a88f69bff244441e889b1c1123de6ff86c315162a1c71288f7113a387c54f4e259bfe1b0c5458a87122224ac54f8a7f1c471b7c5fb48f7952637fc3618a8b150e35ec7108a9f1c1220ac47b4d8386ae224a47bcd83152e23dc547873b0f7a378c6bd879509ce37f2710c6df1891387e36f88ef17ee358453f4e1b8fd60ea26c1cdff11ee2a3c6f18d7b1c36387c54f88b1112a241c4528e090fd2213453988df07b6360c53b82291b7d387e6ff86c315162a1c36f88eb105636cc70ec82d1525358605680ab1ac1386e4918dfe9c331f544554e1784c61ec26ffc8f7151e2a6c65bc6891a0923de6f18dff00ca01a436a86d7153635ec05780ab0e6a1a2447b8a771a0224d453f48f78d1235ec54d85c3015e02a44fe8a3711ee2204461880909c214842fd878709de03d465b48f78b86187c2e184e111ee17ea70ac5c3113e2d4a709c4391a3d384641588ec9c1f1f847034e0d8f76381a6ffcdff0fba36d2705c8b11bed37162738dc49c1322c44814e0789c202bc05485289c0b227430d4e0392521cd2700c81b015e02b449187db10e937fe40d80af015a01940348dff0e9a1f1c3bf8875125213843684dff903602bc056808d011e212c4888df49bfb170c30d4de38c76378a6fdc74d047e1f343c24df9886623b26fbc89d120537d63ee88749be71cf43b2490b92c60222484c90910fe242a6f8c7c70efd378e03280690c6a1b426c6c81b1ae135be05780ad0f76363247bc08b146e03ec07a8116843301a40328219123a1b5210cc91d1536378c2298a7f11ee22e4344806900ca1b642e282191ade224a10cca9b111e019403486d90b8a22e43448a3713fa230c463880b07b62a3c10c87510e9e0f5c0b580229bdf134c2fd4de39bc601a40328911123e247454d86d50db2171453f88b90d1208641e88d6f869a340453b4219811a019c15c8219042e35ba6f6c37906fa08fc1d74deb85720f526f4c4f10985379e083838a9bcb007c0b58d789bc7236454d8de187b6375a6efc89d0c3d377615c83d09bb716d44494dd98c4e30aa6ebc689118d37561f488c69b9b223c1e94db7907a1d0c5494d7b9b9a35ec6db8a9b153e1b6c34480af015a23ac461882b101221c26aac73b1aa925f631b897c9b9b35ec36d8dcd152e24c454f8dd397ee29fa6e8c34d07a537366bd808f01161c8438786770cf236dc54f86db114224dc6e684810916023403388ef088629ec1e983d506a60ae26e7c0af01521eec3e1852909c22a3a6e6cd7b1b6e2a6c54f86db0d1202b405588ef118e372e21583db092d372640488c29b8b1d0c3ca4dc1893a29fa6dfc33b06c535fe2738d7e9b77034c6df4d7b80ca01a437c87030daa02bc05689111af621d4438882b107a2a4c3a187bb0fd634645394d998fd629ca5e1ca930fa22f0a6bdcd9900ca01a437c87030daa202440d8a8f1b822a5c6bd8a8b0db6) (ReplayFast.packedGroup 6 0x247c5888935160e18bc75388eb11da2c1437286e30892172c0448b7f12be0e1c4f5894d009a048c06a8b870e8a1e54257887c96ff0e343ce810709ce2dfa5e8c38d0f3a041c27386228f071f945278a1509ee1d345a487b5049a09943c149bb93762f426e6cb0b192320b45884bd19056247c588882d19222c2a4b1c963092a0e4c569833b1502293444f889d16162c4439d8dcd0f2e097449a8b0711d61b94371808917a23b026e6c96313772274588889f1d01258e3f5849507262b4c245833b073e293c5408a4d123e24ac49a8b11161e2c1c75f88ed11d63a9c224844b0db61b8c58280891176172c4b189e913763b0458584f70c4a041c712838d022e09340b48dcd0f693b0639d879510fa12bc2754ebf9502284c415882d161613dc3d7873910fa202c46288c30ec60fec1fc86a309523af603184cd12ae26ce4f489b29d770bcc17883889d730f6c75bc0d306c93ad64e489b193da26c2759c40911bd2fc63f68bf09d63082c1244eab809e0502754c2db05713a6e109821107a13a6634788c29d1f2da427887ae971b0b6c1e8493b9056243224aca4f1506285424a8b0b09ee1f6444f8b4912761d3474a87b50f5e2b4c126826510560cec3c18b8d1622315e1c6810716ff30ec3124783949e2a0c1c681070c4a1e0c61d8b10927728545278495161613dc3ec8b49113e2a0c49d8b7f0c421894321863b066a126424f8407037a07c25bfc93b1506293c24a8b0b142a0cd427b87d91692227c24c849f16fe100c20384050372045c0f8801d0c76092430d829b0dee099404e493b866a24ea3c1c8f90f052d2644f888d168e2d2249dcb09092a2c2c3ec84f7149e2a0c50a891f16222dfc62b8e8f161e24d449d8cfd913e1f6427b84971d323a844448cfd037a189274cc89f111e22443da8c850c4a09940de809c9d1f227c54188b5081224b4750888f11221ebc312882b1875315e50a8a83149e12545858b7f09ee315c5878e8f1276125a747c1b919fa3a6262bc8b508123a6424b4b7f913e1f6427b8643009e0a8c1508527041209945a486210c36044c2c5809c892b2dfc74787e51d2a2b4c19d849518ae32c2655c25b0e8e1e5a62bca83142a0f6c2048407080a0d8c5878077043a137c46288090f112e3645c889d120a241c755870b009e2e341948caa892b0cd424a4783913a22e462b44958fca3a54569833b132a2c3424a8aa9149e2a045268a83142a247c5888935160e18bc7568ea907b6101c24884051d360d8c6378e7900ee093410e882b09be1e5c39c87829d27222443f861e9b8b2854527863b1d260f4c75888831b8a1872758cc550c3e173c0b744958c86013c0a3814901a612541b3821d05453a3e5418a151d1e0cd43f584991a970f6c2048407080a2c3c03b85af1a962312757ce8507a53aae45c889d120a241c2cc870d0df22e341948499093e101c0f84e8f9d1e2c245bf8c21161a247c5888335126a2c1c7558ead917638845824eab955224d4583862f12562c3c5278a81149a2a0c50a893b1d533a8424b8891110a2da40e684ef18fa189436d88eb11de1c7438c8839089615445adc5a116b6022262bcb8118ae2432753c6df11d53a4e4428e929d4b220c30e4ea187a63a1424b4e9391220b5c5b44e8f96122dfc50a804f1d1e3a82456c89911593a3e321804f029212547478b0d0fd60a84151824d043a1cec72e84e71d253a3e44c8c7096ff041c74787e51d2a2b4c19d8b7f071a093419a849905360f6c751c21d06c52dfe3f28995161a3a54569833b020e2dfc554838d049a3a6c19a89350542125c5838049039a18bc0924b7f9d2a2b4c3f28643009e0cec1c6824d05420a7c24a821d16fe052a74fc89911553a7626a877e9d370f6c2478e9a9d2b08fc63f4e8f949e2a0c584873b1d1e2c4474f8e951d462c3c19a87eb1d3a12640dc83db080e23140f888090b6621d2751c8b50812126c71281b9022d3a8619a87eb09320a8c1508403080a08241244e9f961230845868e8f16221cec0838a4f1506285474a8aa9066a1fac49a8b070c5e3a740e681b9092207c40928117019a01c40ca8049003a0de412482a29d3b1fac19a8e79092e20ac1ed84030f2e23b4569824d07023a6e1b1821d05353a660dc84911c4d38961aa8e249d2f16d436d861a9d2b2c2439d8a4f142a190c0278111066a1fac15182a1043a082401184ef1d27149426287669d2313bc30d4e8f913a22e45278a83123e3a3648289070e1621145c64e8b8e062432744c5cb11253a1e2d981eb1ced3a160db818d03e13a0e2ce8520915b1fb44564e81905a2c2a73fc90d1cfb20ac64c4e7b926a16cc4394e799506285424f849712560f6c2038405161e231403b88090b5e21ba73bcc6f10e939d60b083d29ce7137c3bf4c6f903e31ba738c8e310ba23824dbc9eb136d39be1a18443078139b62e286b911c233e45d3c67d05d606445c8807688c307140e48ba688bf118404b845e9cd71a9446381810e3139a61e78e6786220ae2732c6cd0d9601da731c6c70d9201da14ac68b0dbe371a149c295052614a2730c07300ea108a72fc895122e229272ec7bd0f35396e1bd83770336040272cc8b711762bca72bcb1d11722b9a72ac0350f09394e446877f0f0200d41198b489ca3245c6d74e4f8686393621683889c9708cc3c0497f808a25fa724c84508b2)) (q (ReplayFast.packedGroup 6 0x2c1262ecbcb16152d2624a8b0b13c3114c1b08b108f8b10ac4764783907a35a224ac3350f061f1424a87bb1a95257e27b89e08f070cd424a87bb12be1f143c1849d149e2a0c50a8cb5199a06f444f84f7169218924f0c63b0a3d1f164af8783092a1eec5418a150f8a0f6c2048407080a2c3c03b8d4716121d3426f884f0efd1f164af878b13c2125448f892b126a2c445878b070f8a2a0c527895f0f0632d419a849703c206e467e4c098c76149a5b8c44911d926ee027814a92bf12543dd8a83142a2c2c5b8895f080e101403b8c09161a1ef419a85af1cee2c224afcb7116161e0c24a87bb149e2a0c50a8c5d161a1ef419a8b09093a3a1c583895f11723ab4588495f89320e7c4dd888f09320e7c24e8e8513760f541a983111d9a257a62ec3a119612dc65858783092a1eec5418a1516e22c343de884f161231741ed8403080e101456980770676137c751878898bb2c2c24a8b71161a1ef45848783109e1eec5278a83142a3174443888b0efe1e0426a84df047a08cc011807702c239a262ecb0b092a2dc458687bd16121e0c42787bb149e2a0c50a8c5d1102257a62ec49516e22c3448f8b0b0f7a2c243c1884f0f76293c5418a151ca6257c44787510e9e0f4401183111c4a212c2cc85970c49257e3bf878112be137c11e807696d3227c6424783866a1e0c44384950f762f4445c8b110f762c2c73d8ead160d1e0e19a8b69080a2a0c50a840700ee1e0c24a87bb17292f4644f8c5c96d30cd43c189e1092a1eec5278a83142a12641d0839f161a2da47478eda96d312743dd8b0b0f7a21b458487431dc51e0e19a878292bf1dfc3c084d504662da473a80228f0712543dd87830916124473c4783923e2c4424a87bb0f0624ac49a8b0f1dbe2c1c3c589e1092a1eec5278a83142a257c3e2c8ed11d6112437187c492c3227c4494955847a1e023c1c91f16222dc458689e11502284c526892b126a2c3c583878307262b4c19d8ec711da23ac75784490dc602244b089ed12aa3b0c76488c707f22f423c1cb0716163ab424a8b0b0f7a2c2424b89e10f76293c5418a150e863b8c43785af1dc21e0c11e888f00ee079c7504ee3950628544048c6f031a0f5415288008f07125c4378ee1047a01dc0f387830a2e1dfa770c2a30a2e1e225b8c3a1092a1eec4ca49e1866a12544f0882b0f762dc42038a83142a10145ca80769dbb226c6b44e81912e2efa5b8c9e109320e7c41584950f762dc45888e811dba3b7e443887f18b93b7650a8a4f092a1eec41589e109320e7c5b88b111d023a3c5418edb9cf626ea747c88f110a3a3a5b8c49d0f762a0c45c8b711cf63a124f0c4950f760cd44f0848b092220ac73c4ed59d8e20cc044896113da2554761881317a3204403149e1923e2c4441584950f762784443887f105a317458549e1926a2c1c4958b0f123e2c4419a882b092a1eec5278a83142a20b441a883316161f144afc95f10de278474d82651d9a0f44447888517a12786150804f1d42223c44287b092bf0cd42d48ed48f8b09c45408a13149a0e4c5698eaf011225844af89ed13d625544f08ec310161f1276ac4971daa223c1e98ea1036e013c04e826505413b5676a82650f66142c1504ed597a202744428ed49db30acc18c4bd18f621ebc74d84f509e22f4276bc4df0f113b560db83d29da7070c1e94c8991be32244704ed1830e231a767c4fd0b3538e671c80889d9b0b7c15c4ecb913a1be44834ec98d46230403182d106c53b1e3528ec587f6231a761c8c511860fec1fc86a300c53afe18082ff07113abe2258e8d8dca23ba713c0dd07f60d926e2c18706c92f4604e8b6917a20f4a4adc06313ba256a62bc8770ec52f460b2802297431a3c5824b9590da159c4394b7f837a127a4b1c10707191e0e750849705420d4c742826f061a0f5224ac495073e0e4c569878312c62c4419d8a4f142a3a345bf8b0b09ee1f645a4833509ee293c5418d4b093a2e845838b951d4e22ec5824ba18b6639ec0f28cdf17412e5644f8a831376223c3da824d18ad2dfe7468495073e1e0c4b18b1116fe221443f83350fd62a0c6a5849d1376293c0f281eb11d61b6c7138dc496ff3a34138849507422c341cf839315a61e0c19a87eb15520cec4b18b111d5e32ac5408a13149a352c24e81cd17a222244768b7f070e1d0c5e68b95095e1e525e8caa912c62c4419d8eaf1a963afc31d8bd09d7f32ac4b18b1106762a0c4dd88911d7e2dfa6a5ca83142a352a75fcaa9149e2a045098a4d1506285424e89bb039a2da42518b95070e23b2757c6270c5e2c1c5e8c5b317a221d274bc1eb09392f464048bd11d2e0f6c20488c5161d3a5e5418a15093a3a5c0f5879518de1cec5844e9789ce1e4c43e8e9711d52f4661d8bd09d1b12541cf878312c62c44541882b105a2c2c27b87d9113e1edc3d7828d110e223c3a688731cf621b42b389bb081210144144b95824a048402680d5129e24f649e800e93773abc24e49639172293c541889d1d191e0e4b18b090fca12542458a4f150628544dd87831102220c442887f113a0f4c1e88b111d7e23ac49a86db160e3a9c5828163172a31bc33e877f09be1b6275fca4f150628544968b071d4e2c145ca88eb0db619f446a8b6b05b61e023c1c49507422c341cf8aa907262b4c4b18b090fca26ec19d82711502284c52687831616) (ReplayFast.packedGroup 6 0x1dfa7bcc1cd09393dde21988ee9eeb08743c44f739b6a2f8c5e88599038e1c3a7b8c7850efe0ba41214f6f903621aa3bbc7770bf13db61f28f6b844a0d8a7b4c637113230aa7b3c5bf0b7a05445a747778bea034c3bb836507b623927b2c59d0e2d3d8e2218c649ec32b6c7afc25718c93d762218b749eb7110c1c547c98e9a1f2444b87ae9eb3206c7abc7c70e9a32927aac765169620345b14f53888e11145b24f5181ce25144b84f4f8f9e229a16ac22707be0c7c15382d49e9b23ac41687cf15b53d2e0a98b5e9e9325bc4ab4f47885a2c0a7a2c0a701461c72543ca870036005c00c89ce9e87285c5288a8515823d061148f2e9e7f1d0c594400f899e003c4da4f3d867a21f279dc3a311513c96792815485ab203c16a4f398f7e203c52f4f3792f2242a79ac1db12922622799c33d1e4d3cc600789bc9e5f0cf443e83671b821cfc3a080e301b60f945b08d111e5b1a74795c4cb0bc13ca639d887c9e4f1cf443e4f25989a2d2a791c71918fa1a745b24f2187ba2fd2668ccd116453c7e2c585950a4d3c7677f84bd0c413c6e21683e308d93c66289851910dd3c5e6a389e69e2b03f420b83789e2712dc3424f11838605ba787cb270d1e2c72786cb2f0f862b32785c1bd03e13c2627187869e0f0c4418a821a9e0b099c3dc4f038fa21eba780c06f00d61b547074eff808e010c3104efd8b22150a77dc1d90e35354e3a18d529dd73b947754ef59dea3be64058b2e9def070c0b64ef59dce2cba779c5f1151d3bc639e8eef90161d8a776c3e31a8d3bae5fb8ae29dd3279c773c73d0ec539560198e549dcb110c4774ee395da0d0c22183be9aab2cbc5668d5516693b861a788929dbf13742904edb8ea61eba764c34f1126083c1bb4ec386f20dfc1a782449d630d0c127838c9d5b17142fc85f501fa33ec0b686849d4728a454b80769d43004400983569d2b2c7c3178aae9d1f2c7c3478b149cf317ec0ce85f49ca7273c3478a3699c700741a88ce29bcb01cc0b64db9806600c41bf4ceb808e01143dc4a678416299a672c2291765338e07a8cd986f60de41738244988b193470c4bf5867a36e2535c64d17f1299e16d824294c70d0c2168b7494bf089c5d64a5b9256394a52bc75319c9294e4968cea949f1d4c6714a4b91763792523c8b319b128fe3de8bf4804728540114a3b942228fa516ca2d147528de50e8a36946b28a451a49f1946227c24f6ca0913d927ae50089ea93d328944f449e79442279a4eeca0513b9274650689d0939f28644e74a43916a311204ec9fd0139270e4fe89c2938327ec4e04041805e010201bc9f3006d26b601289ac93eb00cc73c4051805e0142025c0a100950136050804c809700e4025404d8072013204ec9f50139006e00d809c8033006404e4017802e0272011ca4f004528fe52580229477299c0114a3794ae008a51aca63004527c6535802293db290c01149eb9476008a4f4ca5f0045279e52d802293bb28fc01149d1948e008a4e7ca530045270e51b8022938328d401140938126008a048c0910045011e0238022808b011401140418082008a01bc037004526b64f88022812b025401140438086008a031c9ad00c5003e4d6800e92e726b44b9408993ba02224d5c9dd138525664f389589293279c4a4494593ce25124cfc9e7133d25064f48940931b27a44c6497993d225e24b7c9e912dd25464f48950932727b44e0499193da264a4b6c9ed12d925764f5895c92eb27ac4d5496793d626424b2c9eb12e917064e885c092bb273c2e0408992ce02224acc9650111018e4ae806292af255c031494992b2018a007c949001d25164a2800e928325040074ce580363392671c01b19c52e1e01e8b86991302ac6444de38ba6378a6f2c5d31bc933a60238ce899b324ac66c4e5d8e7639726cdc4191b3533760568cdc99071d0c6414e87916a23825f8c3a517e11e0e44d8782988b0d346224dbd8f7e36f26b7c9111add33c63aa8cf099e71d546794ced925a33b25d1c0471745043601d810c864702941914321814a0c820edc0a303b5077605181dc81cf00a407340e9805203a2116c02b045908be015822e84bf00f412f44eb807e13aa276c03f09d9133e01684ce899b00b42664b8991622e22025c0270095168605385a0809b009c02640e580520392742c7e1132939e616d8eb088c322642304e77924e33f273ac39718fd395e1c98e9499c300d467040cd808603325f1c89f17c52e0645c8b8081ff00c407f410180620402081c03102050cde056833683df02ac0f741f5815607d2028c04100a107c605581f09737011c5cd41178086045a136c04504d909a60228268820b00c4082424b8066092a0f9c0ab03e509ae022826a84df011413744e5806a1392124c033049109160198244848f00cc12342438066090a71ac0ab1d0933ee2ae8e34998f396472b4cb5806a33ea642c1d908dd2d260cf86d913c301d42144495892a278444f8b0a892b12545278a83089e114404e8c8516920cd465a87d3198d27864f084949ca722d42048c89094138960f384a09ad316642c588729a9721b42c6887499fb22d47594c85892a24d45838b490fa62a0c5278451196a11ec242844f013a32fc24a87d31506293c2288cb5142a221c44787550ea6008c24a84531622293c541844f08a2027421585a910de3b341eb816b182e)))) (q (q (q (ReplayFast.packedGroup 6 0x38e47d98fdd80b21c5a7edc33d0cb229c451e8abd08660f7447688ef0dca1b8c7e2836507820efc06d8c4e99a722cc6694fd580ca019c09b842311c13f1e7ea85cb1f8e2e9a7ecc8df07b633fa7ebc979021a0e2a5e4c3a311322f227eac81b14413f4e32085289fa31afc5088c9e9f9f163c25d853c9f9b19043184fcb87ba3f260e8846e9f8f1afc64f4fc5867a3f0e1f38fc181c60d927ddca0514e6291a59ec3b91b5e2cf47dd8b3a9f7f06f424e4fbd8036005c0224fbb9dca3cee36d8b57161e20b479d4f419f6e1d247a04fb7900215344034fb589c217f27d6c74d1f031f1c3c04f3b9b6a2cca59ec3b111662cf45188a9f159a2c442e286b911c223745d383db05d62fd45978cd71e76108a59ecb3d1f022c327aac73d106a3d527c0cabf149a2a0450a8a8311663e0436d86e50dc6172c5d38b6b1cda2bd420d8cd711be2c244048f9984521f0c6f94e6d867a10cc1ee8f98967b22cc35c88e111ba0bac2e28e0f07623eb436d8e6d19f219f4034808f167a33ec2fe4fad9f5a22cc35c88e107b623741d888ef08663ed45fa881b0b8a1ae47078a8f148d3a8e40484c50ad61dac3e18ea29f6b22cc35c88e111ba0bac2e28e0f14fe108c79d8ba6972308a43b543e5883a300c5c8856b0d0a0f942fe4fad8d7217147078a73174e1b6c4778433148e2af2627c2fb189d3e661b283c108da321423780b502ee0c74073896f12152e9e45988e111ba2e9c3404f81942a2a0c4598f811612335c7bb8af49f0328545418f21148e2bd279dc19103361a142fe8dd98b2233ea1f2c0c51ded0ee61dc83e515c22b4c56b8ad50d1616dc36f866b0ff719a447788eb07761fec43e43e587720f945928dd916462c1c5618b131e662c7c2db8a8914362954593833d1e763e6437386e91f6e0d9c10e8fad1f023ed27dcc7cb19b53ede5898b070b6e2a2450d8a55067a036c43e86e90dce3e147a04fad95861eec3e08fad16413d063a5893d1e813ed659087c719b613142f34f999dca2c9a79dcac31eda2a2450d8a55164e1a4c34b8b631e761b9c3748f419f4a2d2a79dca8914aa2c9c47788eb088e11144198b4a9e6716dc7994dd987720f945838b1315862c9c44c8ee51e762c7c6158aad01c237642db8f410bc53d0e40d87809e830cf41b283e70dd21b9c349865d1512286c52a833d06ce08945b18b4b088a0aac1e34f3b958608a444c833d06ce3c840708af91e762ab21f2c33d07720f945178a69153a2b3459d8b11163a16dc3458f43167218a443e895d0bc617847b6873901c6036c2558f990dc23d045978fb51a2e1d2c4a28b61131234440ed854f0e3d3ed6262821d1f4f206c3c34f99895619a42a48d110e962d827a1cb110d1616dc5668f431f3a2cba7a1c89912ba2adc32288a907463c8458143e5867a0ee47cc8fa71dca1b7c37286e3160a285c5288a8516363d0c3148b151f4a2d2c4858e39130a26641f2887d1eda3ecc4ae85e10bc612ac07180db16c625042a781ff0e3e345c0ed4fb38d421a745b14f6d867a3db21f2c951160a18a45428a51142e0cf443b85b90b76250410f8d1706ce370407180e10bb20f940ed8b630e3e16742a3804b06461f7413e8f6f040220ac4034f438c520cf411487c31e863ec61b38faf90ee176c3b34fad913e1d3427b8bd110363eae42087b50f023ea610482689f4f3b9436f8daf163130ae44c864518553e962228fa3906a23b27d0c21f044a35727cfc6410c622c5a7cec8990c8230aa7c3c5b90b762d8279dc6451e753d363b385db06cd34e63a68d038f8e2f424aec62b1a050ee62e183b912ba2b0c58f8ad704520cf469c8b230f861cf47c44d399f261eec31b833d158608a42e1873d1b7525761dc8f8712ba2b6456a86df15723d3456e87c30e7a29d45208a070baa23bc4758447088a20cc48589b31a72003411087650ece20342664d399f3a21ec1a583bb1a7225027cecf8510fa3e6e2df89409e9b1b7c7a68f9292bb3e1c4ae8f999f2e2b024aecf870772257458d8f978dbe3b924aec33d0b86257477286df162a2c6439e82290c6e3e4c3dd8dba9f2b36d458b4f938c6e3e3644c88a49b9f2a4452e8b6492bb0cf42ea8dcf0dbe2c5450b8a850e7a08a43e1887d0eca1d9c1b183670172203440784a907ce25746884dcf8c6a3e343dd87c30f82373c5948db517c63dcc0e387530eaa1c3c4f38f1f022201427c6c635067a170c47788eb086620b47c68f918e7a3e3e1148dba9f1b170c31a8e45151e2bec5948c330fa2221c7b94f8787723e1c58e4f898c6a36ea7c3cae11f0e25f459c4dbb8ece36ec1b34f87867a2cbc5668229153a28bc2ea8f0d06c60f9c1f2873d1f0a1d943b3880d1d790ee67b483b90db63e245938a5514362a245618b1316462b5c37386e91b6a3e1c5904f8987721b6c7c486df1b6a2c5c7c5c82d16ad3e261dc86db1ed22ce45178a69153a2b3458e8ae10dba1b846da8b351f0f1f047c04f858e923e0e2de887c9f030cf43a1887d0b7e16f43bb87971062242c4a082ad043e081a3bbc25504a22d3a1dcc5c31dca28c454f8b3b15c20cf43bb84e10c6a0ee42fd8b0301a60f741b24777867a2a7c51885c309c218d42fd877701a639941b28367104e0f6c10e88df110e1e1a7bfc6390be93df66248b209ef7312459943b98b86138431a85f50d96399460188270772) (ReplayFast.packedGroup 6 0x1c5c49f83eb209b154c5b243c3877e0f0c1a58156a08b41145698ee515721b6c1a184431b6a2dd456d504b87c63212822c443208a23ba824ca77002e006c00c89eca08b2b5c34f88c707da0fac461844311da2b5c37186e514ea290450388352089411e4058ad8a08b2d2c4088b629fe70ee47f9900d1e1e37525d0c69f1741410e2218b1307d20cf46ea904187821974477503f8d2a375281ec4e119b53d1e7a38780a027285c5429012a077170c2fd50398332052a81bc68f1ba940460d580bb02ad3fce8088ff307722c4456690338b8a40ca81ac73b0f7e1d9a819cdd50d120fa45888bf5165e0cf480c50318fee21f27f9d0110cb20ee47f98ac308862a2450d833d07d2375446285591eda40bc0be83c0a05f1aac4a489d493af0fa45448a1b067a37544628dc50ab21aac4eb881300c53fce80883b9088630947f9502d803227727f9cff311dd40ae4ab898d1a8e08ba7f9c6e30dca3b1c51e8a0314e237061f48dd5118a1a8c19e8dc1077e23b41688ff2a053006451a501b9baa1a2419e83e91d6e38fa612c6591baa1a2480d8c252025409e2d0871ca04b3b1c4778a4d1502284c37186e51baa1a8c7b68b631f462d2a7a4cf4901cd404e19e83e91baa3b1c1e088ef0d461b948095023866621d2810c8331c7100160148027000a048a80fc4e10f11407627085faa0370cf41f48a8117ea1714546901986ca034c7da50179b823db480ac21f16bd404e19e8f6d06ca252405a898302ad1706004800d0b8140461dc900d201f400c593500d8772402e2219006a01331e46885007867a0fa4802c8c5077e1fcc47650038d3e3752800c33d07d237544628f6d1b823f141b28559043e036c7f0c5d912ae3f764a08b3d8e9221f249fc6e31fb90f9671c8fe116950ee61d883b9167a2b845048a7715be24fc56985c50d722e9c36d83e51fff3ddc56843e591661ae446e88e10b8a0f945d3493f927e36bc56e4fd581be049a66bc8b311c2237c4138b6a927f2b7c53a8a41140e2b5c55c86290886335c3e188ed11de161436d86e50b963f54568893f0442089c06c831d107211c456d889f1ff2076455140d98c5238e45a58fb31fde178c2f084cb0992344406c893c927f29d45208a071fea38e45a5894d1ffe2a8c0ec846f07c20f7c7f280d71f5e24fa7ffc1191ff2012c44f828104ae2b6a7eacfd515bd3ff63e88bd09ff3190c30f81071ac53f1e059838a99af22cc53b8a0915b223b4477882b0db63f1c46f8cd711b93fb63148e3916963ecc7f68fef0bc53fb606f80d71fc33444263893c9fab29dc5048a46927f30ac43e8767069224fa615c7410e7e24f259ec3b9167a30ac5924f478e9a20b459049df9296277c3754c2b964e2b0c6158af9086623bc36d88ed10560f745fa8b1f11662a2c50e83b10b963f545d388df19af2dac1718fe098572a2c50e8a46967b0ee459e8cd715962cec6158ab51e8e3fb459b4ff19f6625747f7c5b90b7624f27f6cfed04523e745964fed81c20cf41b34feb9c722d2c48589411a223ecc2634f4781c228ac54c8a65067a19647e28f6d06ce087c7f84c2b959619647a38b371fd62c047908c2b16593fae32c8acb1e8e2f2459b4fdf820e304a7a3ca9914ca3d1c58084331fb7325c68b4f4794562a642338a6502323d04221827c9e833db47e2821f192e3f6c223844511d23f7a66bcb3d19ae0ee2797c04b0501335e7a08f4719ae2adc7978b031f770f746424cd7959a335c59c8bc9160630ac7908b2e9e8f3d1c797ca9f1462291a66bca9f153a29a45178a3111660cf432c86291e5e3f147b68b2f19ae2c0c1ee8d1706ca087c06d8feb1f763f2c0ab83c09fd726044c1894112921a742634fbb953e28c44598a9d14d228bc7978b2f19ae3d1a62cc64318b13ec64168b309e8336bc19e86591f62119c7dd8fed1ff22f947e28f6d1b820d9c06d80e11ffa3fbc7f5827d088e11141da8fdf0dc623a471c8f411a213f7e3148fdf03b63c8a13ec33d06ce038406d8f6d1f8a2f9447688ef0dca1b8c7ff8fd11c722d2c4a68999189a055c1e3820100960c8c13e4fff85ea0bec17f827d078e055c4c0895100953ff619e8be50f863fec7978039007a0a027fdc0a1014a0a127fcca971452291a7fbc14d0d013fd617a82ff04fd3fce17d8b649fdb19640158229043e08947f68fc51fde3fac7f8cfdb192e111c22288331fa318a47e84feb916627cc5198cd714b1325e31488ef0dc61b944768fc5043e00ac19e8feb044a00ac7d98c969fdf22cc4fd809f19ae2a327f5cfe71fd616e42f084ab10f93fae4a289411306242c0ab8fea9fdb22cc5148a9719ae2caa7f5c2fb078d3fa62f185e91f0e132c6884fe59c722d2c6888fb3099617a27edc6291f8a23ac47686e50dc611147e8ce3912162d2c6888fb3098e3f9c4a04fb19b5e22cc32c8fdb1fa21b6c37286e31fca2bfc53f8a7d1492283c3148b5711d23cbc7e38fe89e5f18a419e82290f863ec47974fe99f8a0cf446f88dd07b61a241e083bf189e3f9e2dd80db0bc5131e2dc84c70bc13f564598fd51f8d3f961ee8dc11fb610cc19e83dd1a9d3f8e19e836501b6298454a8f3787163afc79b810c9fc31f744364fd98c86187a7e8c8b3067a23bc223844508662bfc53f8a7d1492283c3148fc51eda3c8c7ef81db01c23f641b28fd107b623827efc985130e)) (q (ReplayFast.packedGroup 6 0xd8a87ac1bd03dd43ce2a484cc9d67222c75950f19516006400b8a3696bb088c5ae50ef87f2205c46250ed8e820cfc43e50e9807e43a2875c4a509d543a65b190dc99d333a430d50e790fa0e2c1c487450212042c5c350e587d20d92871c39518fd438644e870b108e243286fc1bf022d43762c090db836a2d2a86cc38b05fa0e3286bc0d506820d9261ec5f90bf6067c61e4bab9e2a2eaa86ac04f0a49434e26e9074a1a31a2436d872ca19f006400d8042a19b1b9c65450cb806200d42ff4cb98b5632e2864c32d0b2e212a863c4c50be943163e8886aa1871b9c47550c18b621cda85fc5b310d542f62db866aa177030c07f50b98b32212a85bc33310e142d6191827ea1672224858c92911c142be0ff822ea15b038409150ab835e0bec5a550a98b8a1abc2fc4be1912e2f82853c6c911c13d367a6887ca14b00e401e8a5904520a025ecc82517b135ee7fd8229151933b66bd8ceca14700c401a8a150d8617fa6bdc0ab015e35ec39b50a18d86427e2e185f899db02ac0578734943333b40088a190d66172c84e8c1f03ca05b284ec6b30dde1cc284dc06313994266338866902a6053c3498b5ea12f22242fc509583ca1272849c6930bc13ffe2e18b3e96a718ec5a94f618772353c5708ad71ec23ffc36d86df15aa22642e5893115a210cc32088ed0c3613dc8414fff92623ffa70cc8971c314246352908f87da231a7fcc9b312ad3d867fc8d4f15c22b5c2218ee50db61b943718add14ea29045038ad7157223b41a18c651d7e3d841638257049e2a8c56d8fed1b6a2b4a681c74d1c22340a846c2d11189422e1f588c4a1130a0c14082c906453fe66a783b915be248c7fc508583b211c282ac62906860e2c79b85bb016602ec82a85e29ff3353c56b8ab915c2421455184431ec323bc36d86df15aa172c7fc889f1ec142166a78add15ae2b7c8428ad315c229d45208a0715720ee48448ad108660a540ec903311de314423883e107be1b9418e8fed169600241a48c4d02ae0ab41e3508992562b7a843c74704a21e5a842c3b91256353c5708ad108663ddc36d8db511da420e4168adaa06710cc6424d4f84fa40cc6a750018b8a4002819d033159942060e6871a997b19343f084e1197a1e12819cdd5164e400c58890331e1d41fe4a88956a0fb0764073507b8b6e17826a7c27d159a2cec19e83b912562c0c1ee8d17085a353a83cc0d30bf941de27090758b8618d42fa507381660432838c6390bf141be2e286b90bf13d1e2208b4a84fb0ee413e901b1586248c592893115f210cc47683e9118a20247908bb3163e08743ed8f46a0db034c80e506b87d2410e19e8cfea04b195c5fc501ba0d6406c8219003157d406e835901b0886400c812501ba0d6406c13e506b84fa0ee4821892314ca2a645878931160210cc1ee8f770dbe1b8c7e28c4f16ad41a63208b52a0c3349c7b68b62a08709f42219042988b225c6225043867a23bc36d8de718bd404e77b8684a003193459f4c25a0c219f24ebc96f01cd09f613e8c2514aa286c5448ac32086275c8008b0693af175432c89d69b8320b45634c2584fa309451e8a0314e2110c4778c510dca3b1c6e04c2584fa400c61284432049309613e8ee50dbe30942219012984b17542218c24a0cf16dc5e64f438f8e1d347a150658e7a2caa64bc4331f751c4e0838be284fb09f43898b251586325c36d84431b6a3d7c5904c97992e0ee2389c7131dc9418e4168b32a0c3070c342498983b625644c4505f99f61a122a8c71d0aa21c6282dc5710a793cee0c780c501fd1c4e13e87130baa3cea389c6df0db609f41d8871320b62b02389c6e30dca1b7c13e85d50772417c5288a850e25417e36d83b120b718d482d505d9f162cca82dc5c511661ae42fa85f919f219f482bc18f018a05b4736c4b70aba39b27f1c0bd017621f43fe83c69cdb026429e4dc5867a3712389ce6d1fc509f613e87131649325e4778433192d1c4e38983b8989f0cf41b283c1077e036c0d78c4e8e271c4c64bc92b15f11c4e2218ac3067a0f746a78d1684fb0ee43898ee50dbe29445428ac116362c1458c8c9704fa10cc7f1c92b15ed1c4e1dc8fe30e263b926e2c3e71b891c4e344833d0db61c4c5658abf1166172c340814d147a280c53886e30dca110c4769055878e0f0416282fb1fb73ecc5a547138dc61b947ed871320a93d062ac8b628e271c4c38a80e11e8202840934f418cb23d027edc6e30dca415432c833d1fb629b422185cb0716319408382571522316644f8c589fb71b8c3728fda9fc70ee4772833d0dca1b8c7f18a71140628f45648abf0c52110c5ab8fe71e6e319475f80e112ba2d2c1b381f91fdd3f8e37186e51fc6415432c862b20a63d0664b8b370886415a64bc6e30dca3d042228c969fc71b8c3728fe320ab2c3c5408a4d1cda24ac57a4fe39fc6029c0518a950c521c7a7f1c6e30dca19647edcfdb166e110c5ab8fe307ba41527edc33d088609f401d803d072109f65f38fdb04f9416610f83669a4f0cf41f38d26a0af3eec82ac92b15fd325e07086e30dca0cf47a08081192e0d9a829c0a701461c7a7a0c0e10c560cf47b68be706ce087c7f6803b0072048a13ecf4104f90b1e1f588c5058e0efa828c447088a2d2a822c81714bd3fce0838f5b86863d6a1dccff307724114570504f91de111422388c71186) (ReplayFast.packedGroup 6 0x28742ed87bb0f7a28947fe84f710a2148a2edc015002600444518a35127e0ce48a18a210e7a21f42dc85bb13f627cc017802500663ba43b28d570bb63b048a48a0507260e7c19a829d13da27ac126911704463abc7f8838908922d2a8a4c9fb13e60054009802500224584110822714123fa449e8395139227ac798c5a103aa1c7a760c0150022004c4f980250fa21fac4f489dd105a3b048438f30a287223c01a80150026004401987871012206c4618a2ca247224488fc6351c89403689188de9b73069c5b24b7f802a004c0088891111e00d4018803316fe008c2fe86891b7228b446188090f0e202c5104db9802600540088db913da2dfc011900d1462447c51d8035006222442fe86891c8a189c8ab86c3143a23bc38c842b039a127c24d833508120ee4506511f802a004c0088035006222442fe86891a0228b48ab8bf6a01b36e44458885201a45248ae888b110a210c3858902a01b222c442914c96ff36e44458885223e4034518914322b6241448388451086214c5bf809ca2b7114c7505143a2b6223c01a80330f0e288488f8013002200546dc89ed06720d8c1149142a2b74034518911f0026004400a8db913da222c44283db11be28b41f489d108a6392448289070936210c0de809ca28728143f59158a01b40343f58013002200546dc89ed0672223c01a803313ba450c1ed8363045228843c38809103623145165143a23e004c00880151b7227b48ad900d13ba450c24c842b06720e2412b87d11449450e19c888f13e600d401280330636217c3c38a2104520d9c14280e101b63ebc43e8c2b129e012a806c013002200546dc89ed223e456c19c888f006200bc72a8a2122b22774114836306ce0f6c0708a0122c60c6c196827f201a07b431f814aa01b093400a80130022277447385d513da222c4428891111e01b4035806f143a40344e88257144a450c3d8882b0b2e214c75382b9013a14f446f89cf22be1b6433e5163802a004c008915913ba239c6dc89ed110a0ce44478499094210ac0f681e1201a2744227809d04d20e2412b8a25107e1ec28acc02f006645628adc015002600444518a35111e00bc01987bb1caa28843e1915aa2ab16cc294511f8baa005400980111b7227b4508911f07b60fcc1ee8a2d13a245545188439111e23b4656882b1ffa28928b0c7c304521d928afc1c922bd455644588e1110a01b40098e490572455404e845b120e457e0e183d4a2ab01ac0378b8922aa1c1c368515d813a392475051558dfa2e228a7c031005e078c0e28140a293116c750511f8026004400a8db913da0ce488f8cff13d5447e0098011002a36e44f68a11229e28c4445888500d600c401791490c7e45540a0911d223e07ca8aac88b110a1824089915112054526508806b006200bc0a58147037207cc4458ecb085645228a7c33919fe280419c8031005e10e41c5846f020e07340a05149806200bc8ae4db9802a004c00888a3146a01b40358031005e0d346dc8a0d07b6453c8a48a3122aa28442128eeb22ae28540bb86270c5a28048aec14b05f707342374177867227ec4f980251cde0efc4768c5118ca0e2c237846d035e0bec10080bb02ee0b0c5a58b6307ca31343499010a2af224401a8031002a004c00885fd0d721b0c4e786df143945568a48a3122aa005400980111b720f6c1a68a0d0832455c516515b940a456619a82a2a2af00540098011111622444638e6f0d1205347078681142a1a544e75155869a28348a9c6db1dc945268a78db907b6222c442806b006200bc8a9870b0df21c3450e809d108a241422a8a11223a321450081410c1245228a9c015002600444518a3511162214448888f120e240c415883d108a210c4f4809d038a1d0c30f862509ce143472a8a210f7a1e528a8c845108602728a7c34d141a222c442842b088628c48a6c905120e211489ec8430e1a0272451d13d14120d344518db91b5e01b40358923126210928a5cf871317262c11648a38c82228a8a1c885111e44b63d791218f6a210413448a3a242228c6d75121910a22944979121142a2214452913d14120e5c50880150026004450e8923145a1a7c896513d802a004c008913d145a248c8a1514980d600c40179136a28f1cfc3a08b60a28b08a41b35143910a1f9c614513d8fce44f2674c88b110a224437c8ce8a283241489fc70d0e16115404e513d911e39545109121142a221419c80150026004432088ab227a038450083a507462774508822907e60d8a89ec0150026004489e89dd176308a45d8513d86720e8450883f306c944ee3f391398ca6229289bc14b028e06e40f9513584ae2772899c4531236241a898c30116c944be26584c916bd449661b9124a25b00540098011186e27441a68d0113d944ae89188e0a253222c44881f3036e447434051278b221a12892ca09069a2742891c013002210642048356a243224431b8e44a23f06ec483511d837a07ca88dc81707ea233288cc633213d445e1158df2a22b03ec1bc511380e601c441451118fce14a2887c41f084201da5d7c8df11ba107c2108bae988f237c46e8781033e311a886c5b70d162572885c0d30bf144262d98526a20f064c1eb5105960610b4579510387a60b741ec510185ee08041574ecd9ba20f5c1878ecca1ff08fc3c050fd8e72223487dd0c70ec543e63b290f790f2))) (q (q (ReplayFast.packedGroup 6 0x452450a515781c243928a4c177006200cc8018a09227b34341be48f5a2a2079447a4da39b461b5c3258e4491eb22dc45888fd11ea01ac037913d0dae450e31d8730a27b2224895c6331c8944a644e870d08ae247c483512387b62312855c177006200cc7f6c41906f93f9620183d09f9722744834fa78fca1e12774c4311f95111e2238e8c9d43005400980110d121acc72ac9cf0b6e178a6dcc91511bd368e32a87308bb71bcc483435787d223120bbc0150026004419c806b006200bc1ab85db1462368c5168929125628745088ea1224628540bb84390716041c6dc8ee91caa16ec05981090bc6280434589cf0c8644a40a14ee98bb628c41ab8011002600546d18a2d1256284421c833907120934442888f005e00cc127825b140a28943e9829d10b21ec26dccdb91442448c50a83390b721cfc43e4e558bb628c41ab8011002600546d18a2d1256284421c8929143a0ce44fd89f3004a24f475788ed18a23afc5a54db98022004c00a8da3145a223c01a80331f4d228e11583ef06c505de2ed8a3106ae004400980151b4628b44958a1102ee274421c8929143a3a848918a150d120d344f68fe7111e00d401988d50f0e288419c89fb13e6009449f8eaf11da3cdc75f8cff01c20fc41f78fe482ef223c01a80330022004c00a8da3145a0d5c46a878714421a244948a1d1d42176c518893f06ae004400980151b4628b44958a11114628d44948a1d1d42176c5188df91056395421988ef0dca448c50a833913f627cc0128c6502ee415475f83df07c23fb47f2874103f23ebc43e4da386ae224401a8031002a004c0088da3143a36e40118e450e4e17f26dccdb906ae368c50e89351422176c51880150026004419c89fb13e6009477489d1069a27b41f98d0116aa10e41c5838906c611bc0c186a711da31440d282ff05a22d92774c9fb13e6009421983e31bf230dc1638c5107820efc23781830d4e2d8c8554db986ae368c50e89351422176c5fb8a309b473a846d185db14620ce44fd89f3004a231c461914305a6288440a893f1b721b948958a0d21222d8c7a98ee9169544ae2ed8a311b463a8446188c705a6450c51088151b721b9449f80150026004419c89fb13e600941a689ed1d8e44965b190e796963fa62248ee99d7e23b26dcc93f11d623bc4fd89f3004a23a41808e6b1b721c62750c015002600444518a35112200d401886270c5217ec01145db86ae247450e8011002600544888a2d0bb6368e4488b7f802a004c00886890d3e383c01145db86ae247c5088011002600544888a2d1a0244921b6c83d1ff90d5e6d18a31002a004c008836d145a176c442888b120a240c0e483571422005400980110df21c0c3858e53013a30dc72489d086db2dfc2ed88851116368c51889051206072436d8357142200540098011114628d4448806b00de1be4381870b143a02747248ea106da238434486d11b8e391431c8a009c371ae42fe4da38bb60d5c50880150026004444789fb006a00940198e551b4628843c287870fbe1f1c404881b13ba27a45168d530e8620b43ff88c511860fd447582551ad623b41fb854b21d1368e5bf8357142200540098011067222444fd89f3006a00c46d184390716386c1a68a0d1dd62d5c62881b31d7e2d2c77480230bfa455c3448c3714593ba61c489f3002a004c01280111dd227741278fef1e4d3ba64fd89f3002a004c01280110fa60e644f489eb04b63fbc8734e1b86ae2dfc4518e1a9b4700540088013110a176c44783571422368c3d88cad13d104760e68107006200bc313811d028628026d1c3391b45395600a80130022228c51a88850672223c3dd8e5514421ef451287b11b470934690c4390711176e1ab8a110bb6345451845db905600540098011114628d444588851122223c01a8033107a211442189e9013a1d0c2ed878714421ef43ca84e70e1a38ec48345db802a0044009883d13d220ac42688510e8600540098011114628d44478e5514421ef401a802f1a421e521abc5db1462005400980111116221419c888f006a00cc1ab89dd1b4628843c287870f8e21344f4890508562dd26d1c015002600441ab89dd114628d42ed8a31111622143e18da32282240a6d1c01500260044415883d1b4627a21abc5db14622dfc4458885002600441c9915b06ae24144838e492279176e8a48b7f002a004c00883391122223c4fd89f3006a009401985db1c1e28548958a2d22ca1e1c5108ee9140a0e4c1cf89ed13d643bc0708e2706ce458c11186a71fd13ba65108015002600444518a3506721f0c774475b8eb6230a774ca21002a004c008880b0e7a230c77491678bae21f28b2c0150026004419c888f13f627cc01a80250066459451087850f761f7c3e389dd13d2354c3a1882d0f2a0954128887d11da23ac7f790dca2cb01b403787591051458e4fd89f3002a004c012801107260e7c4f689eb21de0384688836704463e1c43e915d8ebe17928a6c5df06cd44ae2ed888b2255176e2ed9149802a004c00888a3146a224401a8031005e189c2fd8a150c5a18a45008a1d0b6614840f68143201b185c39a45db8d1200540098011228628842ed8d0514591d6e43e875b0bc13b061b387610bd1176e5bf9123142a222c8068689002a004c00888a3146a450c5108339111e00d401788090e7a21f42db89cf0d66) (ReplayFast.packedGroup 6 0x1bc34488a9142a33fc345869d0d420fbc4e78b630e06172c82d8b4a9153170c7074303802a004c00882f7146a0b1c50881d90e220cec1f98e2706c632146928435086e23d40ec862f13f627cc0128dc7119a1c7c2bb904c85ef0cec1638a11002a004c00882f7145a1db418180228edb0fcc67f430385ee0c0c72242f78c82248c44c82c702320bda23acf11013a0c441ec43038c7a226408c892f058e0bde1ac88a9114a1fb41d342c7802a004c0088033058e0c0c5148e7513da0cec23a8a2d0812249c3b682f71a7a273c2db8be08edb0b1c0088013002a11d45168409116a0c0c514892711c239dc0198e7513da00d40188641179227ac81d833b02ee01ac00a801300de004450a86d101c222642e588a9114a224c1d0876d13ba451451044758026004400a8303145211d401188bf12663916326806b006a00c403785fb2196171436a4933806a00c432489330bf6220c6294d359102229223ac033060628a423a8a21006a00bc44c87e10c821e242948861114911d61818a2908ea28045d8c3a30cae2dfe4988b7e88eb004c008801500660b1c1818a291cea11d44f64a058ca622ba23ac475140a0e843f4915888eb03845d84303858e05dc018803306062824201837c86070b1c23a8a31002a004c008830313ba34d47228a20a0b7416c33e4e45806a00cc7228fb9144939166db803500661eec3e0916a9a6b0ec400a80130022313c51688b5081234d44d182290f860cec233836706c606141ff82d3222d34d60088013002a28b4114833b13f627cc012836721563914500912922c221dc3a0873f16c202d406d80b3004634d486c900d143a38e44e786df11d615fc33851298022004c00a8a2d1012410649588de9c8b0cec11487c306ce0d8c0c290ab18f227ec4f980150026009400880e101aa008c0aa900d2082273c2da88770b7a383c72291610ece2d8434486c30c4e0b4c2ab824f040e287449f8b6307120be45a5512589521332855c44b0716428e0d988ee972320545c88f998aaa230a627cc4f1a093de605a8154989f08a419d836311823e62181c3031ef2313a820c33b13e6009443e90ed0e7e2d8408480d501814016225810b071523d600a80130022287447a8e529ef31a2401a8031002a004c00887eb1ef22874729869f0b96008c31a85f69ef300d401785b30c7614a2627c30308ea28c401a802f002600cc19a8c4f143a1fac2d9829d1cf6148c18a87ab04dd313e627862f14021fac8024c4f867627ec4f98025118e230c7638eaf127e0fe44048c4f144220548924c4f806a00cc3ef878886070cec16383b108ea28c423380150026004451688b50812313c4f5892b066a3de450a862d01c2410447086890d66287467f85e306ce3abc49f82cf0606268c4e383ff00be060482ac5a10e3d410650a80e10c5a2854035806f11c23a843684f79802a004c008900d11c2273c34486c3143a18bc36f88ef0e3210ac7bc501b8b8617f2806c03500621ae470dc5c50bf90c0e4fd89f3004a3e1c71c81f903f6112475d8ebf0605368e1ff8cb1929226a2627c39f058e1024017801300660cd48ac83b905321f4c227826e877324ac65842c788ea283416383b9189e280451880150026004451a8a2d1b46386c50e81ed125a00c4017863f028600d401785b3201a1482802c39f22b1386e22189fb13e6009422388ed18a241526d1c0130022005485589ed1462110c1a18031005e008c69a8a1d20360e7c1c581070c72051a69ac011002a004c011864b2145313e00a8013002228b469a8023189e287431990a29a6b28c40088013002a28b485589ed08860d0c01a803301c20e2469a8a2110363eb43c489e90fbe44d269ac367049a00bc0198229140a0cd469a4c4f946200d401880150026004477286df0b86368a50cc5c31c890ee63208013002200541638a2d2156249c23a8a19141a226445483a107712866506834314322f8631e887d124e1cf43a18a2117c2289250cc2f7124e005400980110b6e273c31e86ef14310bde00a80130022008c32490a2858f283417b8475058e28245188343088605dc018803306fa0f6c80242c78e2228c41f48443068627ec4f98025118a375416388ed1dca31448208dc50ab2313c8174b7f8fce22ba17bca0d002a004c0088a1d05ee44a247ac0150026004434f8b7f0b8a008a17bc47514622834221834302ee27ec4f98031004a00cc1be83db118e424416383bf1d5e31441c486a31a220bdc71c447588ea44fc47a4e0b894e14d247ac91f11ea382c44e89049c1711d47058889117222dc50686f90022004c00a91491459382e47a8475122a22c444e91409b47386c4e7447591ea00540098011123e11d47058a2c88eb22748b78a1d117e247c8b8890908a628340098011002a11d44f6806b00de240c45b912b140207b46d1512b867644ac8ab8a14a2e3220c4448902a2df247c4848453141a004c008801508ea44a64f68711143a005400980112006375401186891ca61714707447582ee00c4019837b06fa44a423a8908a2db25244d483fca25305dc018803306f6122c1be48f5a2a223d4894516b99b628928b1c01500260044440889b22c627a28b4c64f0285459639c887ca2c700d401987bb0f7a1e14510515b8dfe241a47ac0150026004444488b1117222dc5168a0d11ea452650e8f011ca6)) (q (ReplayFast.packedGroup 6 0x1ae0d381a911dd00c62c9853c805f243442a8906804b07b424b401385fa004a00ac20303f20d8a009c2f108d9004601782c7142200c42378025058e284400a80130022190c31d89eb03b22872019c3470b7621f2018c06d141205dc0188033140100d638f85770b4100be0368a0902ee00c40198a010022004c00a806d14120b1c508842d13a22774516802f110200540098011006a00cc78b878710122312017c015002600441638a1100da282421689d113ba28b421c8a311172231c47a891d08e900960368a0902ee00c4019837d07b600440098015005e0d0c4e889dd145a231c0368a0902ee00c4019837d07b60044009801500da2824017834313a2277451686892196285435386a9058e28440358a31087227ec4f98025118a23b462888ef08de11b417a81a9059a2d92035c011002600540368a09005e0d0c4e889dd145a21e4163806b1172197434490cb142a1a7c34a8a1d139e1bcc50683db143228d44fe842b070224743c18475121227a48b18d50943322e444a89191802241c398845b03dd27f637989fc941b01b45048177006200cc1be49fd858e284423781cd123a1cc24eec177006200cc331c40f06f919760368a0902ee00c4019913c8c3b13242f0402f80da28241638a1102ee00c400a8013002200cc017842d13a218741be83db081e28b447a88c68c3b0b1c508802f087228c448e80150026004401782c7142210b44e88439146222e42158eca8a131a54463411d924618c2017c38900da28241638a1102ee00c400a8013002200cc0178a2913ba0dec1be8a1d073a0f6c64289ea805f22841c58389049a041c0368a09058e28440bb89fb13e600c4017801500260094008803306f60df41ed846f08da07340d2811d06363aec0a189eb075e046c0ec8271053a287450c8a15144228b42078ea1141a14242da85cb0bc617944e7887d07820efc10284ab0cba198c16190988a13286450a8177002a004c0088509139e16dc4fe887d14621ce444e88b111251426377861d0a121cba510ca1d002200540098a25139e315444e8a21146128962db86950bc527760368a0902ee00c400a8013002200cc1bd839b13ba095c5128d85925e18c2500c3db06f91806129838885930fbc7b5409d87de0d8c037c2c908d901b60378a010c860b1c0378a01013a18040898097142201ac018802f002a004c0088143039a44740dd81b71d262f844e8817700da004c6c24e558c7240ea300c06f1402005400980110c023c4401148a98fa61ec2300c2c7142218045188439013a2874037833b13f627cc0128e5511523abc47788ed18a21c5475f846f16960fbc7d94e55858e28443008a310872027403581f31ca922a619d89fb13e6189c7f38eaf11da18466288f368c0301bc500864300de2804163809d00d607cc4548601006a00c42fd8a150022005400988a90e06273c04e8a1d0d16004400a8013058e28446808e7514591806018802f0c0218440a14e75858e0274458889d00d607cc4889151120a10ac73a4f118c7228625e4c98d045d22a65e488a9113a0b1c04e806b03e639d42158f019222241a73bc5810f2939d619d838b00de2804018802f020e190c0a14bc9913a0b1c04e806b03e601bc500835900da10a45e486431cab01bc500833b006200bc6f3814291530b1c04e8a1d142200540098011111222c445b8f01145a285417dc69f1a010276036806b06b20b1c04e8429115228c444e86f905f62f261638a1102ee01b400a8013002210ac21689d111722f241e842fb86760b1c50880110026005404e8a2d00de28046f383f30c7e00c401782fa91530b1c50880110026005404e8a2d07e601bc500863f067600c401784390716041c17dc2fb0285027649482c71422027451884390676379c0378a010c7e00c40178147058e01bc500863f06b236bc45483a893fb27ec4f9887d11da31441c490ab0f22242c1028bd504bd04c618b8462813b01bc500863f113a1be448988b11c12241c18b8e5513fa04c4089809d0e6927f631f89fd006200bc0a1862303c62e6a72ac06f1402453c8a84475858e28440bb806b002a004c008842b085a241c48289d10dfa1bfc37984749c8b0fcc2364e0f844a4052691c3f11f81307e45a88e297c310b46914bc99cce2432493c73f128122a601a802f0fd6455217bc7d7115501be0378a1d05ee1a24008801500260b1c508833b124e28b43b688a8924f004400a8013058e28440378a1d05ee1a2449383dd13a222d41ed90b0944327ec4f9893391de31444ef492786760054009801119fe22a6011864721950bde00a801300220bdc51a88a9142a03843168e5500de28740088013002a0b1c508833b05ee28d44548a150eda28b4359862d01c204640358cff0bc60f742da89d10dde307c0b481ef0c7624a484e48a980de28743198a188607041c5a6409d8b1a0272037c0150026004417b8a3506b20b1c08c83ab0676284401780330c5e07641818a2d00de0e24238824d06360a644ee827704ae049c51280e10046403445489cf0d12371c36d86df1bfe28c2037c0110026005403780230b86447a037c2c7142210d44fd89f3086e0054009801105ee28d40378dc70c5e076438f857712b2276c21c895d0b6e1bb2037c011002600541818a2d058e284421689d1116a10e45188437086a0cec4fd89f3004a) (ReplayFast.packedGroup 6 0x464647c8a9f0db6312454950fd953e1b6c475874d1c391dce47c80af015a023404790fd151e1d343ee8773232143f68cb8a8b117e019c0348759101620a48cd90fd0f322a0a8cbc8f9153e1b6c45f888d011a022c033808f00d21bbc5439197167e2a3c414880b21fa466e5cb8a97015e02b405487bb0f7a21bc29387a51525465e54185b70d2a230c8c9c6690fe223aa47cc8bf00ce01a447c88290ee702bc05487dd0ee6148c30385289de7019c034874d105134c63a68d3091f3464c47c888d0fba466c8cb8ef2a33723e43ee8e149de72a0c2fa8ef30bf9426e84d85a0a33327242d05197811a022c047869f0d2a2a2c3798a86a32b0234045808f0e061be4543868f1515464e26288f90f761dbc7788a8ea31f247467648f9815e02b443788f910e9462e34a88c2972f19045cb518587b60daa5cbc88d026e462c54185f5230a02bc056808d011e245c5cb8a8f0e9a1dbc3b99190972f46144918a9b1262223409b918b150617e48c98b971016463a8c9c0690eb21f9c8c28917124602bc056808d00ce023c4149191909621ba8c7ca9b14fe0234045808f01ea2d54824518b815e02a403485d5231644448c6c4b909c934264468881015e02ac04780690db61cbc545861b1a1212f429e4d09911a221c684518b8e9a461405780ad0152023404789170fb6212c4378773222146260b58684a30f09bc14e51859102314a685c0ad0156342a8c1c63d19d9460624f8453084d416619f90588f6f22043db517f80d6409a8bec0fb0bf145ee3b3887906cd45e619a886ca2ef103c8bac34d07a145ce6db8af2a2b30dec1bb819b22b145be1a6837722d7102c2068076a2c70d3c3a8837b06ee1e043c2819b0ad645661758076a2af1f5c4a1515590fe22141e983d9033e0b7403b515187360e74028514f80a2148a8a0c5c3228145263a88786a28318dc2fa513f8ada067c03b4f9b8b7a3e6a89ec89f09ee2f8c7fe87b71db604443aa8044a26b19f433f88bb036e06340b6512b8dbe18a475385e1099642f4477893f0e2e06b41808b5aa253449c45a86c91cc6327c792c41111bd05f63388669035a05f47925127916a238446e8413193d447e2d986470e59443e3e982650f61436e22b8906a19f2454458884921971154482509d9b6a2f8c0e38116a13324ac82dc33510e94136463903b8e2a11ba80ac8ed18a201ac17a8b4a9c9b2c047268af0a01b16cc49a87368ed700b4015876a9ff313c40234ff180660d144a04fc18eba43da63ac44316ae0e244158c749f7b17148938cf893d729bc00c801b002e27aa7b5c33b07113c760eb86a10e3103261bd80c91cb52ebe26285f18bfa17c42fa401180222eba5d5c01117553c5e008910e9e2300448674bd980222f62623c011188d30f60088c3c974f00445d34cd78022335a669c01119a53c060088fbc81270044049409180220242021c011008502560088094808b00440224eff80223bfa023c011008d33ae0088cea9d7b004478e4c8980223222732c0111cc931be0088c6e9cc700447314e5b8022396a67bc01119ed339e0088ce6993f004464f4c33802230ca529c01114a5300e0088c02948f00445234b6b80222daa5d2c011174901de00880769d4303840ec8a0111ea049c7f8894f009939d641587fe9ae7067c0c983d49aa321f44618ec709521a8c34f8ebc98ab193c07f4c01802222140218047178d2dbe0c8816c96bb1b0c51ac92911b928c644686249453106423f8199032a2384504c88b06f105ce00884190122024c4e1892b148e28a40b989cf072e0e5451a89eb146201c441188e511a61a2424e81f10d86008c2db862d14121782518c01114520e4c0b9892b0832024404989c3146223944708c9f1036222c45888b5048a11941be8a5b832a1272518c01114520e541c989c3148e273c0b9892b083202440498e631cca008c2db885f093a234c64f881b033a279c122873d06fa0ce443e48d39ae2237c45a846490bf06640f84173802228a41c989c3148e24ac20c809108fa0ccc2498173116a290c63487fb832605ba0b9c011139e02440238041138627440b98a31193e206c410885f10c6214c12287fb034203f427285228ff7234c3fd819d13e22dbc1be4a318022270c6b888e513e2398c7cb8a36945300444e18a47139e24ac20c8091012628a419a83331462239446f88b51cca221c44589d100460ddc1bc85b7048a067403b83430ad21dfc3e38bcd13d128c60088c9f103609147618377033a222c4704a29802224ac20c8a5b093212845148c89193e222c0ca8378945335c4232484d8aee436a3fdc011008a011c3fd888f0672221451486cd0d7e008c4e785b7179a27a43dc884d0f6928a600889c3193d1fee00889c3193e234c46d86890d9a1b2435f8193004628dc4e78ecd0b6e1b7c4e887fb217928861bc837d0736091250ec34d08c9286644f87b884bf0f1c100825e942b244c6b94a11899613245ae4a098022011c02084c50b6618ec29047778e7628345048a110eed28265d68a5f14111dde3bb8b4b04fe0b345b14a1184aa3fd43cb4a0d844e28261108b5e9403088c19f836693fb1be46da49fb922224124f9c81713bb0fd446248f587de08ac1b54783905a37e232ec6e911dd037626680dd1ff111d624d8867092d0b1e2d5886a840707640904177887a2d92036c8b11e01))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ec23291cf1a8e1f0c1ed8c3514e528768e58a830116023404788cf15361e9454591cd0d1e2a1c2e291c3152e23dc53f88e70eb212f405780ad015602a403380691052351c1ed91cf0f761f0c3de8a7315260e4c1508c3510de1ea450e8892a39f233c54d880b0e7a472c541808b011a023c3d28a8b239a1a3c54385c50d121d943b18675218d47364678d051535472e3d28a8b119e2a6c8e3c69f1a09366e495849c943b02340458a1c919f23dc53f8419026e239c8e38ed1116a233c6cd51c7826e23dc8e38a7ea39304dc40491c7925623928e2c01f01fd470e47b8a7f238324c46d751bf859a0b4c23951bd8ab2154c38f51bb8db636d28dcc2cb064146de6e98248a36b1cec3cb51b38b8a2a1a8d8c68b0e3146be405873d235b351c3b283db043a0dda8c7c7a515160234045808f11762a1c718c68f1a0923de47b8c0a9c3b1cec6d9c7bf1a3123de39e882d152638c44158db3152e23dc5398e31026e02bc056808d0116023c70e904922c220243e8886e9c3b1e945458d770116023404787a51516388c5438bf70db6227c70e4e319c6210e4233918f11d945d645d9174a31f239c3d280af015a20ac416886f10e22a4c3e789369c631d640338069105138762e58e3091ef1d6405780ad00ce01a4605882b11ee2a5c3f4887310de248c4144dd3815a02a4151820905412e5e15182a10412092247bcc0b1056228470e846711ce1e9425e80af015a227c3e987b10f5e21cc437824d04c613ec49b88cf1a42270c19c85cf11251e965cb8a830c8e23dc05580af0e5e463c54f86db0f4a24d46e94b8390122e0a8d5c18308dd46a6069836501f629da8d3c3f306760d928cec16b19f1463e5cb8a830c66463a676c01d02d923de5cb8a830d5e23da5cbcb970caa467453f893519d946765cb8655233946961fb91a38d52231a8ced19d153e02bc05581370e5e468636d8bf6a33f02ac0548065029605240618102a33b24745cb865519d9466e3ad84cea32f0fd440988c4a307174c0b588bb0d0144c611c837c9e4710ec41c88ec972f2e5c54b892f23053bce34a907a972f29bc3168137172e2a6c51980af0156027c046808b13f2023c31d872f0db61be43778a9f150e1a542db85e301be178428488c3217a19a447588ef0a923bca718c4bd0d02224c1a68e309de70b4c0d6857f22613bbe1f188c49c2b22442e7810106f934261fa846c972f24a43d2c63b19d917c60708a6e897b12f454980690f4a17c48c680af015213dc3e88522897b12f454d81371a122a7c8c887a5151e2e5c54b87bd1c2a3bca684c7a5151e2e5c54b87bd1de612f454d8137110e342453f892b1ddd34263d28a8f172e2a5c3de8ef31c2a3bcc25e8a9b026e17c454186271a12465c5458f1d0c8629bc0ec88871466027c4fc880911c60f6c2378473087610f41668f22a32f18ec77950fd86f6030c72d4ef3972e2a5c2f887a5151e1ef4034918d0e7202bc0548d998a521484273879b04ae3662684c7a5151e3bcc87e867510561b6c25e8a9b026e22046848a9f1222382287ec6db0f4a2a3c5cb8a970f7a223444087390f2a139c33a861a9de71e945478b97152e1ef436d888d11021ce43b290fd0f361e5c2738ef30c3543f63d28739172e2a5c54787bd0eca20242f88a830ece132436d888d110228cc04f90fd0f2a139c2c084eb0c362f3c31d8a8b232e09744855197910e12f454d813711c60f6c46e81b503521b9454f891508de29fa8c8c8091ae943f625e8a9b026e20247798d091aea2a7a779c887097a2a6c09b880911c60f6c46e86430c7629bc5458d7512562a7c53f88e919093bbe46e88091c293b464958c689d5b0b342364e158cea2eb22f8c5f10c6a02bc054852709ee2a4c27387a5151e2e5c54b87bd097a2a6c39c80af015a35ac3ca8a9f1056244443945f1911a04dc31a85f90be222043dd8503178e186c06187eb14e618d42f884c50f4a2a3c25e8a9b026e221c39c808b011e1d8c3b38809045223744718d7514ee24a4387840f1d5917c63d28137151e22342f84d1d8d7223da5b6c0af0152138429147a58e9a12f454d87dd015e02b4046808f103621bc43a8911109512f609b84bc8ee705ac1eb44bd8f4a2e5c54b88bf097a2a0c3b98a8f16da1ef45498ef323352db644687a5097a2a0c2fa8773151e131439c8eee8ee7223459f44bd897a1e943b9888d11022db43a787511386030c30f4b6d8ee602ac05787a50e5e2a2c34f8e14897b22043b987a5111a186c25e861f1da229bc05580af0e5e2a2c2fc8a830d3e2e5c54b8629110e0234045808f1a3a270c0658681150e2db470a4ed18ee602ac05787a50e5e2a2c44685f915061a7c44080a90286044430d84bd138634763a88e148f4b022c046808f110e22343b980690f4a1d3c29e867d150e189c3218a6f16da3472698c7e505452db62db8695172e2a5c3a68a93111e1ce405780ad0bc6034c0708a770bc21424461855707b60b4c404837d0ee208fc4378a7310561f048438795094a3512082c13d020923e61fd8ed106d51e9645f87a5151e1ce433a87a790161d923d2ca8f172e2a5c05780ad0152019c03487bb0f7a1f0c5498a730eaa34c47798cdd10de1e9c3d282a1053a148c124918d0726191c49b4773972e2a5c39c806911f21dcc87e8a8f232219d440587650f8629cc31a918d16d9) (ReplayFast.packedGroup 6 0x1e6c3ce88c5118621e465886a30d4a0e341c48b63036232cc44e8a9e99bb1e9454582571466027c4fc889d153e230c75788c50d461a946588b63196623ac476844921b932ce519809f107220dc5a54cb1859e0b2c13f4c718b8601a45498a7304ae12f463888c311260ce41c4842b0e86354c3cb8a9f105646544864c718f4a2a2c04f808d011627e404788c511861a8c352868f150e22dc45d8a9f14f6354c1f58743105a09543ca88eb21d223b24a9ca7b11762a1a034c8c300d22a7c41e808d196601a454f889b097a0354547808b011e1e94545868f150e22dc4498953149f1f2c3d84953842609a2034c8c30116023404787a515161a3c5438cb30d1212f4034882b1ff901a606a8a8f0f8e023c03488eb16ae1b6c53d889f149e22ec4a94c57874a31c206acd4f01a919d610582448953103c47140d581aa2a7c25489110ce929de65884008ceb2a6c40588c501aa2a7c254891f14fe19d47778a7b11720fcc53b834d1b3119d654b80d5153e1d646a444a9952e035454f84a90f7635bc66e44a9895229bc05680ab0cea2a6c4058c571b360e5489184a09b37366c53f4e0d8f4a2a2c3138629026e2a0c07d909e9b37202c7778a7b069a035454f88b91b333664549889b1a0a12f465988929b331e9454584a914de2eb410e88c511860f6c34f8a831ac703ec1be4bdf8b962f7a62bca9b10160234045808f2092315c5aa8a7e9a8b002c2664c5781aa2a7c047808d0116412454d84a914de35141cf8c5714e5351605680ab00ce01948c084a098af202c06a8a9f19ca315c4624d3f885a358a5e1c3990c9e03ec4dd467581aa2a7c5e180d5153e1cf44588137015e02a446e88090ec61d9426286751b3132ce3d28a8b011a022c047869f0d1e46cc5414baf88de11cc1798320895304dc6a28a9b101632cc2548a930e762ebc69f8cdc975f351454d880b09522a4c39d80d5153e245c54b87bd0ec62ebc4614d45996612a406a8a9f122222c409b88dd10122a4c6a286750c9a2a5c6b6c7bd175935166a280d5153e2444458813711ba2024549873b015e02a472f8529152e131470687629a8b04dc06a8a9f122222c446e880915261cec69fc7bb0ec6131483a4cb3826e1e945458a830c56035454f8cb309522a4c39d8d4f152e1ef46ab80af015235b45d687630cea131426485290a421fac2738a730f3636f452f822104ea29dc6a28127185634fa6b6c0d523222a7a6a7c0d51ca22a7a685c7e71cbd32ce6598a9a99bb1d6466e4cb395061e948e38a8a975f1e94545808d0116023c344869f0d1e2a0c54385c5175d315e53d83db1a152f5600e8bd4985722c448a8c6889531f442544bd58412396a50ec5cf0b9a270a47bcc570bc112a606a8a9f107a12a2467c02109c91c4e215838e895312f45e8425f86760e320edc74103f21d9206ec89b107a32ca06ac759015a02ac054808d0116019c04788f714fe470c54b88cf209203543dd87c30f7a28745398a9314de0cec06e83631b4a0f6c541871307160e342158443049a127453d829d125609244fa8a9b06a6463c1e840dd81aa470c54b87bd15261eec05780a909ee19d429340d5811e023404588cf2092470c54b809f13f2076c537825f14e608a406a887710f645843b3836306ce369416985570952037206ac08f011a022c467904904be29cc8e18a9717aa2a6c06a8879124f202c8b040d593f2027c047808d0116233c82487a51516076c5378bd5153643bc763825f14e62e444ab90ed045228cc1b3887d01aa249a5eac1372386023c046808b119e41243d288e704be353c53d8a730452076c53788f714fe019c0328409116a2f541b38da501a62a0c4718ea320352f5647b8a7f23862a5c047808d0116233c82487a511ce097c6a78a7b081229cc43c91c922c1097e6158f8b0f4a2a2c6158d6d03b629bc047808d0116233c8248d27088e0cf41388a33013e110c7728b570716319436f8ebf1696242c6268bd52022097a6b6c7a515161b8c7724c2b8f4a2a2c25e8a7b18561b8c65488eb152620ac3e98bd09857023c046808b119e41243d28a8b03b629bc6158a9b21de3b1c04f89f91b3620545b18d6c9b9720e447682fd236935b6519809f1ad9366e3d28a8b1d8e28cc04f89f911861a8c5b18d6d867640148734c2b919e076c53788f714fe1d6405680ab081222d46158d9b026e23dc53f848111c130ae047808d01164124204833b116a02b405580a900ce019424b842b0712093414c821d049227d41b38da5003a0d4c1eb80d3150605bc31a906e83b723dc53f808f011a022c46790491b9635b419d8a8302321e945458a33013e27e47578e37073e29cc114836701c6036c7d7887d185625dc4c3810d03b6436463e8b4a9c6f023c046808b119e412447b8a7f067602b405580a91c6e08741148a73053209341c4838d0856041c24b8eb9028135b63278d6c9c6f0cec05680ab015236fc1b383db01a6125c71b81409adb023c046808b119e412447b8a7f026e35b26e5c08f011a022c467904923862a5c47b8a7f0f4a2a2c3138629026e2a0c6b6c5c3067635b41cf8a730452442c1b34d6d815a02ac05481490296041c8d48dcb0715287646791c3152e23dc53f875900ce1eec3e18a73073e46dc6b648cf8116023404788cf15361e9454591cd0d1e2a1c8e18a9711ee29fc47380ab143a)) (q (ReplayFast.packedGroup 6 0xa5c028439188860d0c1c84e01821e024205fc0bf02a9374e131829e9b9f0b9c1e84da19a22259c1574d99905a38726cacbf715c12dfe03287e70b66194c5bf872d07460e8402891110a4e12d46704d6b86862b3a6adcaeb04522aea6acc1c508b93476343867d032605b2689c0710db132fe065816c950701944838a83120532565688aa3159e31d6216904a982b019400b8f1097432e8458386951625142e282850b0add2e8e2af853c953f32d4343867d032615a436c4a9b8226187a101c0e1040507d60f981f5032a305254bc19b08512a4e03280190036005c5164a8f8a4a149c2b184e495170c241504a83838a2e6a53fc04f054529ee02782a094e70c54033c06500cd29be1a18c7484fb0d6413e4a5f8b86385249cc80f222d1ede44089388f6701940c780768da71edc3d946cf8d9e01cc3694a1d90f23fc2506c02b141928460158a1093f300ac7d0427d91ce09f24c4c0a31311270e5118dce92ff1efc52f49638e8635aa49cc88d1d7921363df90448f4b227464a46199082443a301c0a7109917c601f90dc897b1d5478241379172392206ac8b522ed031e31990a0815f129c87940ad8196437a055c5250b1214a2054c0650032005c00d89e8813f019400c8017003628ea047ccbf011502360328847174601a43da408b80ca005c00d801919d501a6032897e80cf0064780406581aa2a3c3ee806500d22a0c321806680d3023c046808b0c06412419d80691536035454784bd09c234743c2821d0b8641e41b3406780ce119c3018137075629bc047808d0116412403286270676035454784bd015a02a40708da5043a1e1415184c5013e29ca032c0af0152149c27b813701aa2a3c70380af015214a426285f100ce01a454d808f011a022c3019049143a1354293833b08ce02b4055806513f20eac063814301a6040c1b3801d043a461a063c4bd0222184c30c89c3018e224a2f8c067011e0234045860320922a5c3d28a8b150618a42338a730752027c8cf85f0826f01a454d80d51c022a3a034c067011e023404586032092035454784bd00d20fcc4048781043a36fa033c08f011a022c301904901aa2a3c0338a971b422a0c3f08a7f097a04dc1d18a6f067624e454d806910121e0410e8da48c171024743413780ce2a5c06a8e85151d019e03381371505019e53f806714e6258c54d80d5151e1f9430549638f4a2a2c31480d5151e1f94047808d0116180c82480ad015602a4034869f10120cec53d8a6f073e0a8c150821d049a0d9c06989631d5529ee047808d0116180c82480d5151e03846d285e9043a28ce262878893f3035454787e5015a02a404682a11ba609ba033ceb912722a6c3d28a8b00d220244fc8a830d3e18a4047808d0116180c824827101aa2a3c25e80af015602a403380650f021dfc10e8d950486131400e8103176629ec04f85e101c216d42db8a6f150e190c45d85270286186444949f981aa2a3c25e8ca492733ae453f860b815e02b46cc892b10e9027e047808d0116180c82487a5151628cc04f89f90bca17a443d869d0d423e841b3460381aa2a3c3058a7f1272035454787dd152e035454784bd1ab6180c26a8d591a26224c44e889f153e2a4c6cc90ff14e635de3e08db69a27356c30184c5026e2a0c70687a515160234045808f0b6a172c6894603897a02bc0548602826f04dc06a9077151d356e06a8a8f097a36643bf90e701aa2a3c25e8d990f0208e487f8a7310fe0234045808f1ab609a46bb8a9304ae354c54f88b711722a1c53d8e898b6e38ae1a18bcc9aef12f45e94d5b9b3221fc06a8a8f097a023487f878114e608e43e0826917a62a4a4a9c7430f35182e06a8a8f0fba254c54d8a1d097a02bc0548d5b0c0714a4291860b0c0613bc7154d5b92a62a6c50e80d5151e131427084d5150635646bb889d113e356c54f4d779c1a1e9454584bd011a022c04788931d1216d4689cd13150d28763d28a8b116235dc54f49538f4a2a2c70680d5151e12f403488091d7243fc3bf878114e6131427084d504722a0c6ac8a1d0d3e254c44985e1113a227c43d8a9f1526095c69050e789c22a0a80dc82d11e1383606a8a8f0f4a2a2c7068a971b422a0c3158a6f073a3a12706c7a5151618bc7068a6e9f5f20f469c49538f4a2a2c34f808d0116023c2f08c370b6e254a75cc0d50fba2a3a744c8b31d11396e00e82391cb53a8e06985e89d3f0d4c4494d3b83a234ea71bc89d0b86224a6cdc6df0d1e1c5a07fc01d01fd366606a8a8f1012206c0348a9a9a9f007c0b64be991622fa249cc3971d0901a60348a830f4a24e26a4c39d18e3191474f40c781aa2a3c05680a90466084c14e40698f4a2a2c046808b00ca023c6a7904900d2337474c8a871b3603fc79d80c7118a0d5c5aa83db14f629fc45d8c7107a61b6c215845311de2a7a698c6e3195101a66a4806901aa2a3c6988233138617240778d989a63023c046808b1a9e412403480d5151e02b40548d9b1a620e7c53f83f3067646a26cdc5c31b3303545478cdd1f6935be07d839906f5353e06a8a8f09c203545478069047e12f47d34d4981aa2a3c26d813720e9337634488c298e322ec8ce4b6d913622e4449406981aa2a3c53980690f7631c454984f716d932ce21c8f6a98e3035454787c11b422a5a034ca730f4a2a2c04f89f900d22a4c12b8c7119ba) (ReplayFast.packedGroup 6 0x4ade19782eca56b32d42e588bb0e0219f2959c69f163d4ac639e8766a55f22ec65a92ad8b9619f2955c8bb0d060f2447152a986762dd2953cb5511862bd4952c69f15f1324e44d8c92a54719f42e284e50ac6140c2cd52a1913e1882854c6af223e191c2d9893521523de4397529f902a0b4c5b2529d8626118a65dc87f110e1f3c65d529b926a3af294cc7bd23694a5e3ee8ca4a14f18a43778b2696f3174c5bc4f47887e3d1a529c92d214e294a94ac2550f2f20c43cb50b584a242d2949c6fb0dee491600c9244a18324d48605291866a1f4c150528f883e208c46f4663869a198a82fc5c51f7a417a810d02106f93ade75b85fca51b1344291855b09854a2e03b8f412441374e1188dd2a51315a47a04cc38b66330a943c7df23994a161a5887ca507224c1a78351008d4a06447837aa49f1d34131924ea4ff1d343d787b90f9a09a293ec351069e3fe293dc5c324f318e48be52778c7249cc07d85f90ad2399478b927584760dfa939c0fb1ca949c60888624a4df1d343e687b09e97053c7a5526d89ee48b2935c31304d149863869260a4d336d45f1870d0e16305289ec7d12279499e27b86d2a4c722c493152658fa21b4a931c911242949863858066a4bf1be46ff525d8e9a1f2c86f4be997d2238420e8bd893f722c442289faa4b7134c2fa4f058c6a3c1292cc9a1175d495e39187210be949561948298915320f4454525383b22c9a928ca730f69493e3e687b4a49b13547b8524b8eaa1ee441f88410031492627d87b8a48f0c2443850b191ba482c8585245802e006c4f84fd583a63f52921d1c7164d490641f8841182948fe439886b05ca0cda91ec59d10e548ee4c68956a47320f448f8908a46f13ec27e8017008d28c68ee808b0f4228c2745c8b71d153fde61b83c10d123fda91ac19d020148ce0288526a46301dc27185f4a45f1d543a98042a45b1f64369522b8c9643cc2fc522984720dea913c847109230528acc24122b21e1a912c4f30c45488e195886ea0430d441a789f09d4b20d481048db91b63a92910c0f706f1487e20784a91d4b0de407b8c9e8c473a94311521d8d2a19ba90dc86710ba0bb27a0c417082a01da722c0f900ed0b361f98e4508de2d5468082cd202a060c7a05219913218dc6fe52179162244c76550f58e6e43d4396521599ee482c90a4d0b8c9a342a90ac8df11ba1b2c78b521385ba0aea908c2330f09483e1188376a41b238446e920b90423c5a904c2390f0d48161f18433186e3bbc237846d0d321a6c7568b632029456e48f88891106481442288430032115c8ad5207885a0efa902c889110645c448281c90dfa115400c5203912208d420f837ca3fb21244824f09a3fa107c2108f08a3fb2244444837d23fa17ac5ec88e2a403219439851ff87ae07040b751fd912203f41be51fb880e101403b51f987b636fa8fbc413082201da8fac8e111ba104c5ec4f09911a01dc5ec8f08a3e724448f8d1ed19ee47be2088e64a3db24448934dc386ee370c1be5129925244a2756c2d31d5901be167806e9a430d141278d20a3d705bc03b81c108220ad41e851e9911a22045a951e7a3ce2b143e08b28a3cf1ef43e18ac6a27f2cb43e18aca80cb019489f515180ca45428aac06522a945660329158a2df01948b7514f80ca453a894c0652251449e0329126a2c701948b1401180ca004278bc0651e2d2f660328bd899d301946744c4780ca311a61ec06518792e9e0328ba699af019466b4cd380ca334a00cc0650031005e03280168037019400d4e6580ca3992637c06518dd398e0328e629c6701947194cf780ca33da673c06519cd327e0328c9e986701946194a5380ca294a601c0651805291e0328a4696d701945b54ba580ca2e92028c06500a12e6e0328b9a80ef019403b51e585a645b23fdc3d707a207043fd51e38b7216ec5c351e18f7a08ac5d682d306c5477e3e8883f09ea1b4a8eec06500ce005c00d8019008e1b4a06ec83d113603743d784f500d1476e39d87bd0ec5476603286bb0d6e01da8ebc8910b8e17241bd823100852eae07d8baaa3ab22c44598b1c8f4f1cf43d351d3923a3b2a8e8c0651e2e237c8e7c2e906f940a6032801b205138f603287070e1238f28e6c065047e43fc3c2856b22b1472e12b8b20a3931d443a6826aa387220444190dea36f019437c88b91d9637dc22d8b9b1c0a188c8d9c5cf022d46a64978daea2d701948b54bab80ca44541bd8bab084b0b9c0cf8424a33f0bac174837ea33b03dc1ca8ec2a32b186c3128643022d40b6032801b205946462c9918f8b961a1c5ef867d230f064c65f5181a2ee187c2e185cf020145de0618116a25722e422c83d106222432769c1c91da5445e3df873b221f08a43b3510b910a223c3da8edb062a09a2879c0650d821b1403b50e780ca006400b801b13a1437e03284e1167e1dfc3c28e790ada0ba403b42f7912e0bda456c3a1126222b286ec021057142863ec8bd293db0d541a989eca0f3212448650458d1616dc8954cbf837e32fa7f8c73110c21cba7d0c1291ef306540f74f118f7a2b6a782c4f30c3529ee3f58a7a83eb07d40a44f0186862ea275ec1ed0e691fd63fa8a1d10f93ae63378669035e3de2743c8431205392619388709c2b115c22a90489c1b0ccc2504e0780ca21b443583330b62398c60188e4822b0454048429780ca))) (q (q (ReplayFast.packedGroup 6 0x23fc9575247862e491a970c24b08be140c2e286bb0bde23fc965862319f6071497052cb8c36188c43f8cbf0d0d23fe38188fea31b1ce43dc8f3ea02702640e08cfb0d0d23fe125845f0bde119628192d088bf092c2b484c5196a140c670918d003e174497a92f711661a1c47f81c908be1192478c3332595117e5b587bb0db60c5c1898a1906120c3c215845f18060bb410e88f1202523fe45985d10042007c47d88ff11be3c5c6c152f78496338465a84c525f64bdc1258cb50a06338428c801f25ea1744343887f0c354bee00f92f50ba222dc3818686a5eb064c0e0816ca5e345ac1be46838b8a1a0c34052e989be01da96ec8bb16f2334c33e51899176174c8c452db9c7e226431b80c30c41401e5e5900715d94b665998db71595092e3ee824aa2e72bb48b98abaa55732fc33f500f9e820df24ffc00513fd365e19e8d9697cf2f9c50542bb97962bf2136c09b08b9092e125842b04da171480782bb1176417c0b58cd30cfa4aac22784530db61c0496c52ab84da0aec45d824b20be05ac669900f25b64aac23152db8b8a22ec381867ca5b323bc9224cd399f612dc04a42bb84da403c15d88b320be249c28c906e8577403c15d8465255e334a6adcd5b159d4abe36d92fca557134c049500f81324b6a669c26d0b8a026c04b8cfb0cfe1a0e49392d88a3b0e641bc42bb84da22dc82f81c1124e171496c426d84da32d428e92ab19a623ec15d86831256118a6f2cb2f0e7a443a669c8bb11b91476125826d0576147421584c50f764bd4957451d917632d434185031bca30545ef42bb84da22ec65a824b062e113c22c830905761a1433e83c911c614543f392e884db092c136851d196a1a0c2328cb51bca334c9784de58e0e19f42e885d301291476136851d116e07042324cd38036005c6f284e48a3b22dc1368cb50cfe0724232426d84da14748078cd308f6238a965c92b10e1403e1368cb504960aec33e851d08be23ec46e451d996a09b412582bb0d0a147433e4927818a4b7228ec0970a3a146415d8309062e1454281842b10e223ec3e887eb0fce3cfc965930725de4b3c243847b201e188444292fb25823d844938acea01f032c80780aca60f23ec22f500fa5ba052a15dc5d10ba6024a136c7e7110e140c189831710fe1ee41848515085609b498392ef05761b6c47788b3116e39645888b3b201e2b82983c7bb098a22dc45987eb1e7e4b0447692c51de24c165788adf16024c067908aca84db22dc22f826d116e221c2818313062e21fc3dc888b25f73cfc21584c50f7614549678377043a4b269649012857721fc44492b484db0c2418b8f4108f6158c438424b84da4b6c00c82bb04961d443bd92faa5ff2cbc5708acd166a3be46de424b857622ec125905f0792238c2e2826d19f619f436d92db0032116497ec42b098a1eec97942bb84da092c96d801909c20aea96dc1c903824bf215dc24b012e0c4c187851925b600741368cfb25fe0aec2629300a60718bc55b53018f7610ac10e86db11de404a96dc5c5003a4b6c972c88725c94bfe2e2867f25ba17e296dc5f925ba417a15dc8b7012e092c2e2801d25b6417a125c26d0576092c3a8877b25f600640b481c925fb33ec33f52fb86a60c4c97cc2b704351dbe22c845b0031092e15d826d004213142728cb500ea1dbc0e4801908b20adc034835311764bdc25492f904361fac12548f19e7e1d9c96288f0a5f322ec44688e307921a1297bc7bb08564bd636d92f391de4ab677a8b3aa0274ac4597476f91764ab215dc021003a0aec443888d0ede139465a8073202619f215dc7dd05754bb65ba8abea5cf2b345ba8b34857709b42818021098a139465a868300e60aec00e816d25ce4bb4978c5cb0d094bb600c831710fe4bb2921d24316214bb600c84bd25d94bbe49a8870a5db3cfc10e87bb0fd61d9c975cac5165e36dc59450a7a14e2c42965d2cb16714ba643886ef126d4b9e00e816d0e0619fa15dc2bb0d0707240e0867f8cfe222434142bb803201a415d830f25cb222c10d42bb803a0064034816d061e1a14448821a84db09b415d92e381324b8604d8464924f09f45788abb124e2baa96fc23500ed4b760c7816c9f7b3d8457842bb857617141368099003a22dc7de92db82da063c96cc5190bf14b5e44d87b90426224a15dc26d0136026415d858f0b2214649688464a5ab051c0a4819502054b4e3a18b0aa397472c56152d18b96381215dc26d0132026c15d8464a56b1464281861a85774b443bd875104da026c04c801d116e1c1c95a867d02da224403887cb0fca0aec95d52d184da026c04c8021003a139465a807302da4ad423252b3a5662c2295ac8b70e0e1a0a136c09b11760d4c95a8fbd079a09b43a8877b0fbe1f1c95d426d8fce1c0413652cf890211f443852a3872a4452136d2b511763ef41e492a3079a17143dd867d0b1e14643e887eb11c60d4c262826ca59b026c04c8462a5972f2c598426d9e7e026c04c801d08563c1431185f91102045c13680fb04364b0410e8f3f25931d9c963c8ed258b20b459452a39176171401087072546163c28c8e04a56b1f7495a510fa21e2b82960d2c116754a8e383884325454b0e3b38b2ea21f2b348878b2ea5832ce45668b2f1df2458457052bf965a2ccc565911715bd4af63aa8b9e9e7f1cf479f52bb84da086a95cc69f0bc1) (ReplayFast.packedGroup 6 0x3bfa9d0c353056a0f629cfc7010e0a006a900c34d112530961e8830509311196196849c85b3119425b85d105b24ad433e4b6fa4021cba16cc465096e174400f82d9273e22cc3428c2516de238a9cfc703273d47f644d91fca6334c64575539f88ca0b6426a84c521531b6c854536fa6de23aa16cc46509a20b629c9cad304522afa16cc465117612dc2e8868502c64e4c38182d8a5e74bcc90d5311a2d60f42979d31107a10b6623284b711761744612868505b21f44979539d88722bfa979c163273a13543dd84c525e613448fd52f38db64bca9cec24b273e22ec1a683d109a24e7403b539f8fd61354010824709a201dc90d939d85661c0400d42d98fa2119425b85d111761a14612816304964e741a684d100ee45ac1e882b305b24e6c00d539d88ca135426287bb0fd6379436d9398a737162c2cc8870a5e74ab497988eb105a2e329c5c895120d370668c8ac493d3225448b813688cb1f9c3f589e90fa211943ee877b0f761b6c2628de51e7e23ac9c590830ece08a46e049e98fa2119434189e906a61f7479f85cb11761dec12584c50f764e5c3f582b507a21044202939525814e6679f938b1de24c943b35395a58e4afe77892bea643211448f932093d31f442e5868325ba1b6c6ec918913d24e5462489f0a72f22ec33e86810aba058c03b53958b961a0c38192dca72701dc20888e2a66316542cc87b884cf099c00c5117965e2b3488b8ae0a64b4c945654b8d88722bf23bdc6831176092c1a6877b266215a42f991d922d62e3497852c795f610e496353318a324cc29c8c34d08064a8a9c7c80b15f54e3627192f0a6631dec2e285f901ea03f434188bb0952092c26287bb09c213741a6916b00ee0f4415a89e71de228b2669c6db18911dee341834d1176092c66985690a3233848b5877b0a0637441be8377260e05ac33c8101025a188a669c5190fa21f7434188bb0952092c66984c50f764c4c2e5867d0db64ab4998938ba58a23aa9c4cb0b1b322afa97cd2f90031334e1a688bb0aba32d48b5877b07a23744978816b0f660ad46695387868645ca9c2c87f1ad5415e2e28d6b20ae417a9c1c099124d4aae955861ea69b4d34599538186fa0ddc1ce81008bb7225445b89190bb54dfe5318abea6fb139c4b1537b918e4bec56793799a022b8a9bbd2fb26eb4d7c56746838fba1a0a9b9cb2115d21e0c57c53718c9645f29b7c8ef105a4d9a9b6c0d306f94dae0658042980f172c603536995e22ba434f8ae4a6cf2bb42198afca6cb1c9424e536385c6109a9b0c1ad02ad4d7e1f98ae2a6bb2f94503443f87820f14216843f08820ab45078a49169d296e0cd8a5aa6b73d145445359893212741cf8e34845b48ec11653578bca061c2f053559e7e350a675c08b097a33aa9a9c0c300854d462168af4a69f0ebc66c534d8d3e2c829a5cb5715d54d267728aeca68f098410d534586ca2b629a1d169028e0e7c0f9534184760dda99fc35715ad4cf62c98cfaa67703d484e533988722b8a991c49d09320e5442f52bb83ca403289ac3e9078941be31080c31dfd3bde1a78235257535ae33e93350d09219e19d8d6a8d07172c89a93230d06146483784e500ea22cc65a868500e63bdc00e82bd0fa21fac125826b038622cc380931f11ba21544335337953a28bc5348b2f15e62cd45668b110686095c43e87670b7235548da8389044224f42c18f46a0df22cc82f906f266b070c493468391661a0a999c1ed20194cc67788f7aa26b44d436d8465098a42a63dd87d121524ab2997cb23156618ac58650a9a0ba42a4477532d88862bc2854c443215144d623287d10fd61eec26292ad0a06146431181071eb645ca82ed05d15e142a67788aea8d0719f43418cb49cdb17e407a917d226a39b4854532b9de24ca69628b56a64f2bc42198b00a56b21fc95a532584522b7a991c6b919c14c861968870a63f005c0b6531d8d5e338297bcaf1160210b497b46838cfa39b4341486790ce0c6298cc42d15f54b8668292e0992b325456b53178de2166a125c7e704954c461a6931884974c4426a824aa55f0c3c18482ec88bf17441e4c89f0c35092e98884d30792117c1258b6b0fa2145498884b5096e174445d84c52026291c208931f0f76118c215830f06120bb410e92aea5932cac59c8ac91b322cc2957cf3f25910f2612585690fa2117c98884b7096a145498f85190ba222ec26287bb255e2a7c34386b5079201da1e6c59b00350f261e483cd262e4a6c98e5317a55a3cfc2159317258e0c24176821d0ecd4abe22f9311096e12d428a92af263f116422d801b0e0e210c2cd53118fd64c4298dc89f11260d541a98efea6234c44270824b26221ae423285f30a32117c2b4842b098a1eec28187d126364c7c95f8f3f25823bc4963531fa3b2101445d834d25e24a8c16d83d70cf24c760568622a637092c28a846526221ae435785c508be22ec49b924708c6404e0e49012a6330d4c123531788c607140e48622a62b1c0c9688b9b1bed4c4e28192d18e064b42978c34d25e14c4612587dd19c14c3e0e28c1488cb1c0c28c8464a61b3d84579530b8d6a01da22fc7dd08bd4c26442834f06a23bfa62ecc5d16214c1e0ce819f06f94bf623f84810e693af64908ebca5f70fa41f18ad0a5ef2bc45998f5f15954b865758c3715f523fe7a0837888bf4b84125845f0d72)) (q (ReplayFast.packedGroup 6 0x28c0528470a05b005c81653d58aea1e529e9c5af0add4f4678b88e2a79f271c2d053cd83b218bc8de871f0a9e476a7facff511da0bcc17e827e9abb08843b085e90bc206146ae53cb9bc21cca798c9c71e614f2637186e516962d8c9e0c6a507ee231a8d5c255107246d28d1c5590ec5401e1fb91ab118d3e6640a8f9923b5342601f803d0f350c7e18f8d089b570fec8d1424b8f7613146d5824a9f932d8c53b8fc9169519d616d867482ef46940bb4e6d8b8a191c3578e6d16dd3d4e006825109d61e6a6e0c4cb102a1d8a06cc0d90fba1eec6e08ac71652401c7a98b33279623ba7a9ca2314ba2a441ac87a71de234146a382270aaa06244a489a91a2223ac47788331d4a3d4c21e83fca00f2ca479f87bb0cb24f2459993c1200d42c645986b3125242c2803cf3f1652291c57e93cb1616348480353c191661ae490a885d05b241d2803c8ed106a00cc8038d5718a2288c52e8a911dce1d942648a0d128205d44858c9f2781401e476883518a2288c52e8a910cb2202440793c1200d4f2e5238b8ca793202c36d8a2314ba2a443d38ef11a0a351c16782210d1215540c4895b00c634444cb89c51f6e2e7440288351d4a0abc37283e316422bf49e3c63b0b6624d43964fb78afa382a6e0c7bb105a37049e388eb1f6e291c6568abc9f6f29c45018acb0f4e3bc46828d4712c6372c5e582cf0aaa062487444ad9f6e12b42758535132626e29e3c82d27714f162c084af09d537063ee882d1e7e1eec6e04e6d9cda17d29d5c935230b07b46614991881223923e2c3f108dd03663ee87c51e7e1eec4c88ac715b62ca48b082291012203c40682d9230a2c2c5238adb158e2ca411480d8a30b22cc35c8e1b11c6034c8c240d995fa288c52e8a91275620cc06c88ef087a3d549e1c0e307e20daa06cc833106a196447480d9278301ac372846f16420f6c35993bf925223929d5cafd11d623b40da843b27554ef60db818d03dd4eae36d865901b21b8c59086b3125235ee2d9863b0e5903665118a5d1522277c4e180d9067e348a4c8c7dd0f8a22cc79f87bb1af630cc9d593bd0cb2264455f8a71147a280c41688eb12c616046a989391aae2f2c0da82fd21d22d2c0718a011fde364a4c8c82d11d64a644b1899117954ef66db8ac49af71f743dd8d53179620b447589631e7e196496393ab132210e455e499192720bf42c08d7b088645841148990a777440440347c58fba1f145998b2d1596418c9dcc25725311f163ee87bb0f894ede357911ea00f03644ef47c5a00e1f145638adb16524bce11487a68f8b22ec79f882d11d61f1436d8dc11a8e202c98583db1002224497949918be21d9c406899113261294880853517254c2e682930b17394ed62778046a2b301d48ac53b3905a2bb29d8c0f51c352d0e32785c516851436312850d0c3d2e0e1ab8b8317654e562e280fd27294ebe1f4833d077d4eb60e98b64a00f45cc8038adb275736dc55c50078886401a202c40505be0f429ced39d16713a1e22d8459002e3a1a9d4c53d23114e9e422832d06313a1e215845908b602a481692a920911c1e3838e86a74b210c43853a3908624229d0c41116d51dce1aa8772a73f45ac1e95395a3b217f2341c34d02d61a0c5bc530b8d1214ac33e52cb82d62de488183d30d0e4764965819f0abe1b62979c2a507a131562e291d90bfa31542fa450394ce140c121528b872a4a2a814c01720514b2e358930a9b9f373c12152b5889e1192689d10323b10c8e71c899906451dee29d801a8e4f01d468946838d0e157c8b586739ba20f5c18782b88a332ccc56592a915bd145617384288a070b9c1ea445f8e9e1d4402143cd8ba2006c0b4868685b30f342e2824b0ce60b6428185ef07910f361e682d90ad2140c125867309ca146422f43cd8f96092e34187dd196a0b642b484e50ba219cc1e686bf0a32140c96586830fba32d416c856909ca174433983cd11661a1c0b48b6b08221454281824b0fd6237c42a877b25e50f3634187dd05b215a427285d10ce64ad434187dd05b215a427285d10a0619cc1258a9f0e4e0b642b486830fba13942e88673153e1ad465a85190a060f34965533795fe0fcc56e52bf9a022b621e6c2d90ad21a0c3ee8cb509ca17443398a9f0d6a01dc28c85150a06092c26286230ba21a1c05680210f764a6c3f592ad04d64b1c1e68855198604a498892bea62f110c882531384ae3262393cecb0e4e4b42395c72b09393b6612b8abe879b22ec2e8868702d20f349898ed900354c4e2d59316879b21a419383cca6234bc41a682db26211a0e16c85ef26261a0a964c42d15e11a0e26986828ef70acc1e646838b8a19cc16c85ef0ad21384281861b10fe221435c91d9049613143dd86830ef61fac8aa816b21520ad495683d123f64e52854c0470086188a724c33323f60bb25c7d1fb07a919ce3f38e4904960b6433b867921522dac339939f171e4e8434487bb27461f443f58a47266e4b229cccb311656366456453379e7e1b6c262936f1622429c2f085bb266d2e3e2088b8e9c930b648548b6b0ce61c1c38489110a2a006c4228e48a1530b642b493a10dde1b640cf86790cee1b6c12584c50f761c0c9d192ad0fa21fac8548dd127314e8e26a8672a743134c339c2d904961a0c2b486730fba1392339c5690cf2455428c86770ce647649d0910306aa) (ReplayFast.packedGroup 6 0x26f42754f538c5e18b45834e9195ae18bc5514e71861a08441374e6d82d602526f2c23b00ed3546462835b1aa13686592862f1569357632192731aba134c9844d5da4e649e494492a29a7b098492a4b5b8d46230a2fbc439059915e60ca819706f115d64428e91261110c65528aa7186e2ad21a5c6b10b5a1cb206cc7eb01b1092e204844f26b20f4a06cc575148e03643ee8575165e2cd439d824b06961ae483a434b8fba03645978b350e762ce45668b030f7615d42bc824b11662c442188af3261a3c842fb8e7107b63c5c6ab834b104216bc295856e8bef2d6c2ba443181b22c0c3ee8b39086215d42bc8b270db6429c5888f1d166a17dc59c8b2f159a1cec57091610f76443c2ab8a2f153a3d4c49c8de512ad17de2ba88b3081e3f249734579959a22cc59787bb21622b842bc8b03186635745884579a1622b844948f2128022bca2bac7eb0ae902e605c80e68aeb036459d84310fba2cbc59a873b0af21bbc2ba8b2715e62c4434f8d3d118d15e63ee80d9159a2cec2188b2f166a1cec59c85790bee2c9c6d092c1164e119c1d886db165e2cd45178a9d06b24e4455b862f109a3be473588c511861a8c8b64da18fba036459791c7162117de37784308af31f7406c8acd167610c436d8b2f166a1cec59c8a2f153a1eec581824b109a1bbc5938da10b8a15e455b8b430c9e2b841f9822906d6034c68086890bed15e63178dc703b21a8c35285790e39368636d873b145e2a7458890a71b821a7c78e87170af32d8c4e485a10af24f526aecb2f159a08a459a873b10cb0cec7a6443190ca291c218486581b221943ee8b2f166a1cec2bac575049641d2432c0d910ca2bcc59d87dd16223684593869f1ab936862ba93c70861357646387eb1a7b2c9c58887bb167242445978b350e7637045178a9d07d634444db88c30c5229a45668d5d2586132462a8cb784a2421c64d858309d531567c3928516c1219643280d90fba2cbc59a873b0fd64b02432c3b101b22cec21884670fba2cbc59a873b145e2a743dd835910ca3be47368b27118a1d9416792ad1a0a1554352916c90cb10c41ac83b101b22cec23387dd165e2cd439d8a2f153a1eec5888ef91b821d946828d47059e1aa48b6457581b22cec3ee8cb7165d10c606c87dd165e34f462a8af307b610c45708bf50fd62b32218c0d91b4234f462a905907b62c0c8588f17164e208416c84311c3603ec55b81d9220a11ba218cd3d1b423c5c06c87dd166a315482c882105b222cc46e88650ade14ac2a290b106b22bcc1ed8b0316720d2e59387bb162218a4597873b14d228bc54e87eb159a0b5494a85750d423ecc688895712de4f0c96182211f0e179443e834b141a039425981d909d211bc2188b4aa78713242eb887d06960d245b050598d7a1acc78b93da98ab34f46d080d90fba2cd482c8da11a7a104c459841116d62de48fb882105b2103c62a5059881e2c0c82c9129164d34f66d088b31a7a4f0c7388b5b81b22bcc5938b030fba2cbc59a873b16721eec34486b916d62c441608d570aeb1eec3148a69145e2a743f58acd252a15d4a0281d707c21c7c5ad846ea80b34445b18e391392074482a53db8fd64c325adc43116b54f0e6d08d3d01b22c9c4598b03166a1f747e492e720b233dc42e88e2a0b32b843dd8b2f127228bc54e8b111aae3d4c35089570fd637965708b2f14d228bc5668de5045213242ef905906ce0d044a04f53967218a43dd8b2f1aae2b8449c873b14d228bc54e8f529a7b24a469e52e7895221748934fc981b22c0c3ee8b2f166a1cec59c8a69145e2a743dd86890d721af45b586b316220b0459386291aae3f245708f539fce1fac5668de504524a54264857527861cec68889b71ea62d827e4c0d916222ce431488b3117e0d347e48dd107ae10ac16d92f101a6178c43d87eb25cd3f2606c8b350fba2cbc1d88b1105822ce431487bb1aae0d64a02873b029a0d643dd862905820ec45348a2f153a1fac56692950aea3f240eb818b08de034c21593109f9334445b18fc91c7227240da93da8aeb20bc3ca85810ae9486e15a82352435501639d8a69145e2a743dd8a771e3a06140eb85e30e3e15dc2d089c70fd626dc7c38f531599368606c8b3b16061f745978da11dda2bcaa01c009069207ec1df83c50862055a6d0c7dd01b250143ee80d928062cec77c88c503122c0c1fa8b5515c222ec1d88b2f166a1cec5178a9d0f76501c2e2867d1cda14ac5938b9d100a1d94351883103f63682a03d40316760ec45178a9d0f76196458886a71a22259c4df87eb165e1cec566929516761a9c77c8b2f0e764ab426485d7179a1d940fe82af100220144178534a80b1a24a01cb3b1df2230aa00c6b3224d3efe0e48fbea7ff0c3c1e953fd85660f429fdc8b30d7233dc46e8c9f1c66064482f8e1aa7f3208c20d88e4a1e3006c87853f7803a040206cc7eb01b136466c88355112544064b39100a7eb0f7423653f395d20cf456b418383062eba9f8c35f0bc94fbe19a8393126a3d0424c53ed8d46205446153eb881608ec1a68376a7d3205c84553e7926a27629f2c39f03da12829f1caed186e2bf29f0c0230d3e28da9cccf1711c115d678e871716c615d44e493da81b31f7406c9398a7bf22ec98553dd81be0482965c355259505de21d8176a7b72d2c2d081d10e354f663178a6ca7af)))) (q (q (q (ReplayFast.packedGroup 6 0xd3476646778cee2de28d5c7bf2355392603a8e48879b22ec1e6531180ea4c4282bc5f320ad4c5645b9314a5f30d4c97c52958e864a5293bc5c324ed080e3158202a2170084885518f8e06463a703c9351c0d023644d808c81bb1f4406e4d37867634da2bac8910ae935762e18d5ca8271bfca094707916e1c1a96dc5c925b523c641188f0a26b0cf489a48a9913622a25a9c89f16a53c162e18f04949f1d345275079913641e2850c89f214128a62438a2899d32484674531787624c5a9fcc92b27f1500648f9400a8371d44a0d4fb78a923eda3b9c8bb0ee54a4e37c9292a4530d3c91444a9916a12a2705c5491c15433e44d90ce93db0d344f6406585d6019253fc39f14fd514605180a508e5512e0e88718a84320c412e8c9891af235c76b8f1699af0e946384513924622cc66b881b11ba144c5b5413f9b6204fa289c2e305ce21d42898e42a6f322cca10881b188d3ef663c8156827f50bc44c813f0c7b18f45dc413f913250bc09f86411262229209fd379122e04fc82e8b3a827f50bc09f945d26f2245c7de915107360e749ea945128962b8c6568af2a8974444a29944b0d3e30daa29c44305754de644c942f185144465818b27156e44148254fbd91321904a1788a528ba245c8888af1164a2c0456f8b3b1f7a4c9ca295111a8ba44441d2943b1ec24da49bc5111a88a44445098a81149a2bd4569942905995116a228b10a8bb3a1409f545ba2c608fc151829f065209baa2cca631595512e590944b28ab298c5615111a8aa4444574544596062b8459d8af3288a2ada8b1c23922c5515e2b4877ea89f225448d88a6a89708fc1cd931da2c644e6151829f065609ba888ca1b14aa2a2457c8ad728962c9a648c39d20492dfe1d29024940b225448c9138827f32444978b7f140a3244497942f1132172c31e861f0b6604fc39a872d033206e40f7413f925e16cc661872d027e444429384b526392816648892f285e2812a25c43305993eee5788adf164a10b47dd544195ea4d448254c91992250bc872c6411cbd36b619e90e4992336b4a2793d519222c9450d8a5515122ba45938af9086651041668ad6a8830e6ca2053d5a7aa2cca648d44f1b5a32445788b2d16762c04993944b15be3ef4a29cfbb074a2ad2a25c39b28953246a278dad28a63244a2ac69f26f5514e1cd945128a62bcc5758abb27663872a29d4531606298c56654538d3e30dc2218f5f157951469e38ae4a8872c0ca218ae0a89f50bc4ca4dada85e24c46d6544d818a063c080544b95961efc96c54498f7e1e9aa23c33910f62e141bc5445867a1db2a21c76d156d510658f8b271b322b0aa1fc56d0aca21d2a1ec8b312464a3c5b5920ca417482c470543b9ec22b3aa1cc31304dd50de5788b3b164a2ad45808adf264e3eea770c7511dc150d60488095012635e29a5d34b165d396e1a78e5aa8674d4c66c543185c20b8c1be4ce3802e338aa17c7e7005d50b6104804499232bd45728b11192237e2a15c01f022d50a62218ae4a84f163c8c35425a1062b82a11d2c5165d508641286bd11b9507e5c49028a30f19f48c38686a50b038c9424e8b913a09b4745541d88aa115c814541b904e08dc3c3541984821e1a808caf515a23694553426d813209b2804d0092021468e2aa91a2a82f2b6439d8adaa82b10b404f54139242436a6f1c4ef2329032e0658de30d0e157c3405191916e165c8c854118e4e1a02a07c1bb038a0522a06c39311fd502e22a8457152550261978496a80f2274782402f8fba00baa02ca6316615006422845512114f6e45b845b01224b2e2e992caa7ab2c2c9a693e2831b06dc0c6931ea78f4d4476c53b78abe1a1a76ccae51db231929d8d04907d2439a90dccf9124e386a75bc40b2435344e48e8d128a1b2274745402f81b2143448f802e9d0f211460a450d81b214340174d138de64eda671c0190036279a017c703005d143606c87030a192de633c8d128a1b03644888855123a3adc7438ce3116e172c5c0889d1d16143422c8c1509e6465400e8b790e4e1a0a671c7eb10aa217416c85c516860ebc6718b81113a045c2864e878fd6036475b8855116e172c5c0889d1d163a1c27993919b22465295fd2bf15f54b9e12d83889d6f036438180d91d6e00be45b85cb113a4b9c2868707005e21149874f218132026c421845d1211360e00f80210982360a6bcd31f003635e275bc0d90e063ada16ac2d512ad3ade06c8911123a3adc7909345a5c24da4959880b1dde2bd48e38af89d6f4d1475b80d91222217416c88b70f764e4467c93b11c3605b407d81c1005e1fac44283af25ee4f1c8d78b29158a298c57d53c7a35e2baa9a2c0d912221a249708f218fd64bda75bc0d91222217416c891d278e3adc79092e126d24acc40592fa9d6f17149a28b0115e22b7c1ee833d1d6d4d169708e1b01a64d149bad2fb26ea23129a2c8671182202c9a253c78d124b84790cb2d16022bc456f8f210fd62b2a9e1c1eb0e654e9e1cf849ea5f74bec46253958b8a22dc34089270bf94e460389394a6b322141bc530988aa4e9a973c8b70e0637da96ac4570e12242251dc9d1186e28ea961c11100854b0657c8c3715d14a26027839f0c864b52942c0db1421495637282fd129626f49e2910f870221f2858ccad15f5429e43d8d22a10f1cec5d68a110ec5416679d905e9f93) (ReplayFast.packedGroup 6 0x13dca4850dd88722c02736c5950b321eba5ddd46d07b12e7e18583070f61292e18683110f61023ea4e8897177622eca4e889718ae023c4468755149605ac8c1836f0d0e1c9c04d85372959292e44694a486df22ec0b58a4b2305023ea4e87cf112e2e7c678836f0132023a1b7d49d112e1f3c5cf835318ae43741b747ab8f5621ba25fcb49097e278603989e0973f52743e788bb112e52ac5cf883f22761ebc34384f91cd92e7e62b836f293a225c3e7945308a207140b488bb173e1a1c1aa80910976301aa56c6d90572067c3b953b7856a0f5a525d3b714954376a2984510b962e7e45d949d173e4372a55c5d10ba652baa29d49100d22e6c3d8436f9176527444b87cf18ae514c2e594a516d252a41b794aa811f20fc047436f98ae514ca4e87cf112e52bc2e894ad0e4e0dbc2789490a957315ca29949d0f9e22ec44b94af0ba252b4a5584bb079a1a1c42081630f621b64183856d0aca21baa57c045008e1ed2a56c8bb0cfa1a040b494910976011aa55cc570e4e52743e788bb112e1ed43d78045108229cc2e882b902d22e7c5a483d4a9530d4c95e4b5189f22d425cfc34d173d529e00d8019224d52963a98755224d528e04d80990ba21dec33e54a186762b62675d25119d5442e278910aa9231ed453987aea277164c2c787ae9233225448c913a87971a1c0b583cb2922224aa4fc58f0a3d52768d492fe968322ec5a054978e862002a48c74f0ea202525a0c355168151fe21c938ea8e7220c45d91550d015166a21877f28ab158403b544580d611baa21c78505d21dfa97fc5cb11324bfc38188b70c824b4430f8917150550f62298906a7ff51341be5329a6522baa97fd1c1027d041645d835502d6005c06890210336041295fca1f14b22a345b25127808e010c3124bbf95be0cec56f8da515692e3e1d08931177d145613782a086df22ec04c809702d202441e682b90abe2e3a09fc36f027e1b6c28a943d224d4a9e12b8abca24f1f9c6a491271dd644468888af2a49b2ba4a2a8af8a24f3bac59d4d9195e25164580475791321fa4613451586de04fc36d8db10a2a31c4775930c8a2b3baca224513a93a4a9c1f988c1293d0dbe3f386410a2622ec44c85cb18ae22ac28a834d22a20e74449836f097213cc27794851b2238743ab87050032083c89383db2939449e1a688bb2702058c810436f873a0d3432088bb1132172c770874f290a3bfc380870502d6005c810916b06de51ca28ac64111321f9c4558c570a260e9c28a8e1d25fe524c89351898d3e4afa893c64111321f9c4558c571176172c54f861f0c3604d427984ef1fa616bc29e947e8a2b315c3f38641117622642e5845f0e021c1428a8e9f1dfe1d3c9264e9f8ea23a7a28ac8bb0b960d540b58111002e03440758c6f20422d2428a918919f6390a810d3ff07ad117e30f861b022213bc22f8e9f1dfd3dee1ed9020866f21d4435830b066d315e4918c57224e250e35f8c9e8a27144c58888990fd219044a18cd71b5e248ca218b3a8a27144c44c87e90c82250c45d8cd71b5e248ca4294910db63deca4b8c491615525e34f9497293f341457d54978d3e3414a4b42d79dfe045c16b549d918e231440592b2a9372ccc6568b00a9330cac15052bfa38e4afaa4bcaaf0eda2b62a4ac9cd0b41144e3f488990a26335ca4a8b111676309ca21d44315c152563f48cd711762264320948529271b6ca44cc49171a23baa42c5cb0c36187ca4284f32911524650d8a5515122be459285f715ad1db619d876ca91f0e2c7ad9338a91b2ba45838af9155a2b5c1ee8cfea917347c5695489815a2e8e3438ba30d01510e19d94429d4318ac75044b98a4a12e45474c71874a1fb4638548795fa36dc55e54858b96186c30f84bb015a1a1aa41c4d90efd52069e28c82a04b0e8c812547f8cfa1a1c0b186d8a8d322eca344e1d9676418c70e547d868e250270ecb33165a387456553db8e124f6a519c809146551ee2d78874a8f301c41208ba4a8ef45ac45d807702c619caa3ac81d1ce551ce40e84df1c8551c63f1839b239951be1a6916b22de0de412080f700ed0b663c382d90f0151b688182b8a8d70bec59d4225929a34440258225050951a6384946788b6241aa32c33b19fd4b7611992dc97f30e945fc53a183aa1c6262bc8bb11ba4e8446f46578cae315a4fbc7e713ed4a169428362a1bb22ec04b81690d021a1c2af8b490e4e0f5c86e853c9c7b247c45b94650e0e38f4a0e8f50a8cb22dc48f89070e0e507298ec23f2639482e9058d74a8c707640eb80e4a6f321f46869446a54b3bbc95288c2991f24bc3f385b3191d3d4642289049a6b36fc1b282231ea1144e49187db0a2634d49bc50879fce421a651c5af1945518607186a10bc5517e07185e29aa300ac6a84ed5906a3b529a1c04f2685092e45a824aa3d700748f5545d8e2209f2518c89f1461487e45a921ea33b105c8ce545391764b2a93bc39924ed48762db921ca31f22dc8c74cef92524a3c731920c94a724b45298cef18051dde3df8776a09f3d148274f5590663d5221fc343087d4d0e32793429def220477b5015814a4052125c32904954aae2e592aaa3d747ac0b84323814a0c8a8a5c02b229530962278c248ce70d3433952d78eaa4b5a518cc151461487e1a6921ea3a301d48e851b7913a46da8cec07123393b363de8dca96f3)) (q (ReplayFast.packedGroup 6 0x8ec1be45ef9bfe17ba4a1cae9085a2be2480c89d0b9622dc31392d10c3e13bc8344427913a172ca62809701361c0c45b907910920c4c213906909ee2f7a42fce2b15d11dee5d2823d00ed17be422802f122217bc8b8830910da250c5d345ef908a244448444bb87be2d8a213c01f0ea61ee42e884bb1a390ea67778ae4864f126424f91fb1e820bac0cb8426846f4d1459641f39612351c58741b78e7a350a0c6c7d91e9d010e689804282db219c1c540cb824a29b2021d1fd1a16171445b94bf0e06032c0219401123e08dc27084d309ba05b47a083a90cfa1a1c35d91d906663324480818d25ea127209ec85f0939010e38194c90e06032c09e86bb23b21adc11b84d30be6010c2e288b7036e4cf442288430d0e461c0c691690a0a463a0dbc703019604f435d91d90d6e08dc26985f30086342ca5f88b7036e16a4136890d110a473ca18886e836f1c0c065813d0d76476435b823709a617cc0218d0b297e171445b8ba303e6025c8098c5702ce06dc048890d17860d3c11a8ef724260df20f9c5c509a641a45d185f30d6e476435d81f31c5e35e48b491cf064e145c43740439a1622dc1a6916b25e2360ca558379047608d40b581f3075e01040219168846f032c5a18236827b171438188b70cfa505483a40cb8e06342ca5f91fd0b8a22dc06584e109ba04f4a00891f02da0ea433e86870d7647641998cc9263e404c7e543a9923e4cf467d85a9199221ac199882882db247c45b84531f9504f611b813d019617bc35d8689116e05b482b84d309c21c0c68594bf23fa1714937804f0ef602642d483a9284e149a3bdc5c5174641a41d481b722d105b606587030b8a22dc0b6933d108a210c33e868706de17bc0b4949e82db032c26e8d0b0e0604f435d85f31692532c2e2850d08b2501c60a413d8e063dfc065c7031a1652fc2e288b701961dec0b6891f146e210c09e86bb0d6e35e422b8fca827b171445b8681027a070490d4a37923e171445b92d5272a1aec8ec86b7066633246bc4901a60a35e20b6c16d046f1c0ca64416d9c361adc8ec86bb0ef61c0c68594bf0b8a22dc0b68c6f046e510c51b874f286905b63278e1b0d121dec06587031a1652fc8fe85c5116e05b4421926f009e14a442b889d1202241a0b6ce1b0d6e1aec344877b01961c0c68594bf23fa171445b816d24de435428681c10b1f163c343416d8c9e171445b8d7902da28dc68e477b8e06532406587031a1652fc2e288b70c9e1dec35b94cf299a05a422d8b490d0e4554483858f10ae147aa67c36f02d605b434354cd8e06032c32785c5280e527e00d801921512d2645b816908b64554486477b8b8a19f4340918302d21dec0b680190a7a011c5a485af1dbd05b62d4949e8197342c38185c5116e026c04b94011c361aeca62816d003e032c5d1892729970ea4a64c8b7113a18d4a4243a983e6193c1d4416da98a386c35b86bb012e026c3818d0b297e171445b8d1d0a7a1304a2c8d0b297e386c04b8703116e1714a628d1d0d7605b42c78689280247f493790d5022e2f7a86ac64f21a9531e44d8edaa98b211422c850ca98713fc43754c1809e0a72a5fc7d1005d52f641e926487534d0c1d48144853f0a7414f832f0755473e03291ce993b2cb464e8b32a97708749784a378c9e28daa5cc3ab053548463f29210a96b04e42904f7f8b8a22dca5a458f8b1e12ec5d14e1b8e0622dc70d4c77873e31da70dc5c51efe386a8a4c239229152d6a0a867ca95722dc22d816922055056a038cfaa7f70d3433b53dba7a23c5c8e753a98aaa153c38b53638e7a2cb270dc5c50d023cec70d5361a6c20f126c0c33104760a8a0afc59d1b0104f648f91fd0b8a22dc34089091086063490d8e1b0bea057c79d813d26c508de3a882370f0147361cc91cca6c7126c9b1849ea67f2cb456f916115954c160b38ba298af226c04c8c5685130cbc24b828905d94af648f88a6a4df4b849828b2ca3fb24449fd51dda67e2ba25a8c75316a2006a600c353180144ee595880b166d44ce132926ea1cf13c428f5069a30e14f45d18073197d3d3e13286d29bd7075c2374d83869a4bc420582db07ad315e45b890d03822e8c34384bb1db5306644a89171e9d2e6641e8b9897f319445fc4b49802e006c0204b41a82a439a545c26d08ba01a45454a3781de17ea480c8b708ba24040e086871b062e8a4f0c64d1831229e22a91fc8e13225c8344707924a2292304d13b097652422edd49d112e22ec04786090e12116ca3491330bb6243c25f83530b964af225fc16908b61c2404b809911764f6c5dd85d1069a1a0425f87271bd51826047949d112e1f3c48b89e90e0e20f48ee4607909212f21b8c4f11db5041622c9078811f22eca4e808f29561d4c3aa810502d20724a564105a93a1f3ca55888d011e225c1b8893117ae229c45286070e02182408246078eaa1d4c917804517690dc6a5a8c57293a1f3ca5587550ea6223c446808f1176225c51b816b2962026c420902113c20dc4369806916810dc630b860701a20dc445549e193c22d249d454b78e9a223444b84f70c8212e431088ab026a014251bc74d0eaa1d4c51b802313ce471c51654b5a93a52ce3e788970c792dae5b58b48a963118c5dd4b41861a2d02a55c08f0e0a52aaa56c09701220d545dd4cf199e20062a55d49d0f9e225c0478e6d28db) (ReplayFast.packedGroup 6 0x92426f8c6f0f56148a4ddc88f1122130a022c64300890a8619a8a7a82670e7c0278de30541043e2b58522808b043c1cf804f028e31dc07681e1008a04cc69e862309de42a2099c045021e4892022c04f008a1fac78f4045821e31dc0f0804f073e051c0768d3d276a013c1cf810f18ee078469e8cc5028e03b409989bb008934f61188d3d00310116027839f021e051c07680fb0f6e011485087eb28b62a3a4ddc0210b9a1edc9508621113a226438780d922724a346f246138fd6149228ac56d0da10ca63858e0482670e7c07b81e71375043e3f581130c86043c770813309e63052099c6431dc204cc1948a7f0462044427786130c2e449a087c10f0c860e7c02780fb01ee04a47e593530a2a13bc2924fcb804208c48b18c8b003213cc5474515a6a613447a08077065e1452087c643073e013c3ec8dd31efe043c60a84f51dc2149c29280fb26a6163426a84b917a1043e3ec839f009e374c321810f038a078404889bb09e203dc29385250ac63d04a0480769eff099419482a08b4713d42d185229def247c4ec45158a2a026c04b8329054201a424b4ee1873e013c4dd85270a4a079c2b187ad9e8249d403b4133873e013c9ac813305421234306c643137504ce306839f110a0dec143823126b2503402781e1092204cc32181468267013c0998ee104ca1eb403385a30a4d3b861378315172918361cf804f028218344dd4eab821e07847554ecb9112221c278928c885f0c7421790849d171e9c11189390e7a34146a391a306b60fec43e89571f3640ba71ec74d1be132f62c685990e692d7e05b818516bd27c607e864d09c232f473c82390b8e17244f84d1d8fc219348e14c058b6e2c725efc111245e3fe450c4bc387e614225cdcaef1b5a2b725c4c929223d22de35c86c315ce1b7c57441a78e9a25820d2c1a7034a0e2a381d27b156d1bce12087808a1b1f3487f404380861bcc45b850d17121c0c8c88df68e07143438180430de622dc2e5889d1d963dfc3b74b898a1a1c0c02186f3116e2e242e5889d1d962e6c6fb4ba79022204c4ab4b9b8ede2e6c2c9931517be1a1c5d1c63f01592e2602186f3116e116c0b4946928e6220c358868096a3172c5a94a9f84721e023b9c87d180a0e22381c8b700861bcc28686839d960c5c6fb453b91362124481450d923a010a25fc88105b112060f093a682cf0ab41df40438086059ca4e870308f7172c38443aba60e4e020b3c16708f62bbc5918043161a0eac59b869f113a38f461b8afe875711ec38188b7075646446fb891517850eae0b38703113a0eac8148f7f00d911ee0b3847b113a172c3818e3d09020264279850f153d12060b385cb07561c0c02188b7097e40a223dc167113a0eac3818911174d0f2e0b48ba282db207c437416782ce0f2c38188b7232237dc5e18d1d0b96227430d8bdf020e143423d8481085602643219177019a0de40b643cb9712059c04c889d0b961c0c45b8d1d16a21dcc5c481670796210c28643cb913a172c38188b707963a7c29d868296d71d343e387ae96a3114c9659194953f1a0c00e91948ee71c0c2e5889d1a3a1dcc0b38099116e4e423b9c8b70086172c5c48703153e059c04c83ab21c213f44238b5108a64b5c341c3ab0e06010c45b809523061c9c15c868316d61dca68ec4f302cd2f0e8c88e8a97131c0c44e8b8902cd2d0e26285e892033d4c5548629155922a613188a886df044c7ec4237a49a2c820b3c7030756172c44e876f1efe143445b89071a3a215c427891f06de50bc77b8043120219645a18167231e301c99e8107022606fc83486810982148c344804900a210c409282370f1243fc10e937b177d08de5e192e103b22c920b3c65900861c0c1d585cb113a1dbc7bf8ef7116e241c2868d1d123e0dbc5a1884f285e20ac273823709de41a45d1861f02ce140432180470f123b84119886725ee4dec34f948c846f4f5479f87950f7a08da68ec5cb0e0622dc1d5889d0ede34747bfc5cb116e07140e0858f17bd3d3e4a1838a8edf005ca53436f913a172c1d58703008622dc1b7876f120e3bdc48f94a7097f05a425f802117451dbe44e845b0ede006c8934ef78e0622740364e2fa50a1782715c21104d1386e12b82829bc729fc104826e9af3226c41e891f1205347644d883d1219344e3aa8cd898af08fc3c44b4395ca4d445a14bc395f22c048e38afa974f51a4a0f4b49855e20122f7c0d30cc50eae1d587030b96010c384949c87570eac44e8e3d07562bfc02185ef161a2c8c59b869f116e1c0c44e8b4908b230dc5774b49908a2432287c01f1bc5109e572862915d10eaea628703084e50bc42288b7008617bc28683092802196404d890108562d0c17793d5174e0c4c5a483ab254a202443785cb06862dd42878af9157a1a7c9bd823f0f12145c14e450f87c63fda1d5d42f113a172c97b83430716041c5ef861f0a1e190c150829d047e0eaa5d3cae91416291453c8af126d22b8c8d288c30e8600cc4048811102621bc4a4895b1a2216744bd89970e3e1c5c0e881d91c720434417857d27760e3a5a4c0430e062d2479f865916864f5444e85cb268a2a645158b2d06861ef443e8e4d0716041c5ef861f09ce190c3ca8ab5105e042c8f14b49a68a2bc25a1ca1315022c3c5728af507c60d0c80388c51022204c1e09009071517be38185ee946f))) (q (q (ReplayFast.packedGroup 6 0x10431d92938b661fac293526f91361ce400c801b002e011c03387b50f9a1cf44f35109866a1fac73d4eff867636925dac01b0032005c77f87e70032006c00b80470082442460a8067176a19049374eff91323bfa629c64d18a53bfe31b8efea213194c8844eff8b863bfa8abc047178d347668e8a6aa2131f9c88450a98f6e46a400d8627002e00643db88991dfe172c8548e510e1d3f6e2d68ede9b531b0c2fc47b7a052189c00c801b002e1edc6d480230c5243c485487d10db64a4c62480a89b53189c00c801b002e011c60a8da90b864a826d4c7b70c4e006c00c8017005e36a485485c31dfe22743874da981523f6c31380190036005c85487eb252636dc81647b7a052189c00c801b002e011c0208c1500ce149c2d990f10c5242a43db802301522f1c44e8da89fb7189c00c801b002e011c02087bb22ae02a494f90290f7a3f6a94fc7bb0c4e006400d8017008e010460a929f151e22645e3529f8c4e006400d8017008e1eec02085270b6614948ab8c1509c249be72f949d0e1e188a8abc01700ce006460a801b008e189c3dd87b78f6e227c3da4fdb99c6149429384e10b66008c31490f09c3b206c6ba4e198e22005c00c801b138226b401b802327c218a44778eaf089239ac3cc88c7127e4a7a6d4ccd324892d161cd926e885f22645a28bdb293a023ca1b9157168a2f6c0479437085e52725edcfdb16492d162e18e1d168a1f3c70c8da917b617e270ece1d26722cca70ec78b29362cea5a2c63711322d141d38218968b387431b85c30fb62d1277dc5fb0ad238fa5a2d0df0e9e1d442708b45145936a65928ab50d122c0499c80511b6a36a436d859d1df54ce63e78897171e2c0431b8e5f167642768d08db497b7225c84e80f5074e24c45ed531f8c7613dc31143d58ac615a439943cf87aa222c1e740c7993e03f40634fcb8c86013c1cc811302223f2c023531796221a7c59d4e4d9c9a0d0c5785271913e1ebc446927129494c5644f8617038e5242890c0df0bc51f2644b874d22421f2297ac0510a51490662c8ffd0226490296dc87b06c9410620c881b20814b5e2b4837d260e17cc36852d590fe22149cf52d18e5a1cd4965c19903dd4a462cb85269fa73a148a88fd2a44b14c441787fea337171c26d85fd00ca1e1a872c39327d532ee542804315392cf62db85091186178416981850aae34444a4806312e226d487280e506ba2cf465d50e5801602dc8cd4cbb9fce34f45b04857917250f2283d4b30f9e215c28390e5164d141e91286db252249bc1cd87cf112e2f5c48b8e5f107a2e644848887197622e41369453012e141c91f5291a44a1b6c45f926f073636d4217522590ae49bc8a887ab0f9e225c5eb92911ca22c0c0ec92250e354a4642b926f073a394455b52859df2010c909527580e21b5242bd26f073622fc473842f0c9a18c48a8839d29661f3c6d48db509ee2f8c84e85a910ae1b4c0e392db00d21c3c9fd87ab0a021f3c44b8bd725c149be3208e18a49b0aac1df44bb87c212ea787cb3b0dbe2c6a613cf0f16751eae3e78897184e1eaa82bc88720ad482e3a9920a8f571a243d5924d1c320e7499d8e3ea49b19343d5520b896a44b23d5d4b3023a1a2402189171d5622c4905411d885e190408e442f8f9e52cc280889717ae1eac2178eab1fb6493477c88c2a49b14043e7889717ae493457d91c715e949363e78d49249a388c555524d8f9e3524a598eab00a249347118b04a49b0764315871f244b16746d45169863a11c27edcb011676388c58d442f8f9e225c5eb85010b96176c21792e116022cec5fb86db0e1110be3e7889717ae176c3d594b31a924da48829225161e2cec55a8acb160210bc5328a2b153245a475783df18a23f6a912c69f28822aa23d5c7cf112e2f5ca5985011a92286c52a8a8915f22c9c5618aad160e2c7c5928439244a176c574834307c6341435383c1063e3bac62881af0f554896a598b250a022c7c7558d04a4370f5c1e881c102614416882931726713be677c8b3aa4272c544058b1a97a710e457b4501912e14045b58bd304723eb44278dae8a03484c3a687cf17a608e43c288970a022292909cbd304723eb44278d3897a72f4c44b87cf230713542788dfb230547f6580869515e9464698b8c64a31f2e7c66f51838e9a44845b55169956a2c048198af09ce751e46378e7300ed2f4e3e7874d112e52bc5b48bd328da1d341a89471012e09a25e9c7cf0e9a225c5e951558df21cb26d6cdad26be0d9254bd103152e0f4a8a0d16b09ba49ca89cc8c3118e15340bd91e499f322ec67c50e19dd61b6c62f810721c1449e5818ae1234e2cea600c8b523ee30041e950ff96ae4ce447650e190ce523a709cad71c262be2842c689228141e61a993b6a0274d0403b50098fd2248c7c94ff7966a095c12f4fd9848201da7bfc81b252d30061aa8c0098a724c46294ee18d224e82381cb270c5e1c0a755cba116362c943458b0e9bc71bdc9124411916a237c46e84111cc534f619f8cc58e9621f23d5c46d08de0c749d6448189e21354291428980ee2f647394249809e0e7c7bf8335252229fc03381e104920ba416d82e70512190ca074249809e011419a839f252229fc13187ab03c201dc1248cc5285a13c426a85231a7a120425081c50336050269ec8611c7933161cf80eb1d551eae03980750b5e) (ReplayFast.packedGroup 6 0x28940c2869511860b4c4d689c10b6e17842ab8d1118f2255c4d9875907623ae425384ce8353412419d8bcc8283006c00b80190351036600c801b002e050401180d9248a06a60238c15113a2f1a0a0c0d9248a010c54381410d1617b20a0c01b002e00640d489d1068605020d4c041013e06a406c924500862a1c2db82712152006c00c8017135a00dc1d8814106760d1c1a285e30bc219ac3348179094e28744a28b61130225c44a6815501ca01340e781ab0249050606c924500862a1c2db814101b249140219067150d06a600c801b002e0a7c51680d9248a010c54385b70532010404f90a9138226b42f185e10352274422e8d3f068631940d980b310fa49bc25580a9170e1b7490b90f0835342a4020809f01b249140218a870b6e178c06980190036005c14f8a2d11620a641d8832f08de11b40bf81a904b201bc6df904913da103c677851d21e207644f5425981b249140218a870b6e42a42f082990036006400b89c1135a00dc20982591a22255c63c8e391d723aec2538a1c8827036492280430fea2a1a197c3b1215203649228043150e16dc2f180d30032006c00b829f145a104c85480d9248a010c54385b70bc6061414f82990036006400b89c1135a00dc19782590feb1b742f6d29f21e1104e1ed80d9248a22c414c8041013e006c16083ef059641244f684710a3a27ac0ec90f11226398c47042598b6e178426385490cde3ae405a81af130231344a08b4b143a09641c4432f8bc606142f089c1135a00dc53b8d1106763dac7f3887d040a12ac5b0429f81b249140218a870b6e010404f90a90036006400b89c1135a00dc51285e1234a30dc46188c705a6155c688895718f23ae425387f4853303649228043150e010404f90a90036006400b89c1135a00dc215829915260a7c01185b70d2a14248d28d011476230c2f083db07ea412445c85571ba2344421a8437029a38e485e857d24390a7e5da902905322a4c06c9245113a010c020809f0032006c00b8047182a2d342e18c2d21e2394c3b789eb0db6371a14cc0d9248a227400c801b002e011c60a8299178e008a14cc041013e0364922842b242e42a402190f1113a2a1c345829908d21c6436d806c853303649228043150e16dc14c842b242e42a4458810321e21a2c2f084c50bc6006c00c80170676270401b83631c5e0874671829f065e45943c3432f97b2209c2098ddc853f223c7d3429980822d020a0c0a924de21f2081c01b0032005c82489ed177605bc038840d1bb90366020809f08720cbc020809f0872006400d8017008e019c3e98e110da5010600d8019002e4a7c8788103248a05040b98a93053e274472b89e701b21b6c36f8041139e172c9ef40d98036006400b8141053e274472b89e706b227b42018299253e43c45da9029020649140b98a93072623bc70c842b1e2a07c461a40418036006400b8141253e43c40819245176a20ac1c9804100ce1b7c4e7926d01b10a7e5da929f21e2040c9228017003600640a083930082019c5ab84431dca20ac60b86db139e28c406cc0d9131d0a660228141a0924a7c8788103248a006c00c8017138226b401b833b0282401430889d1053210248fd83db152615141b188c51d8e0b446888ed511da23ac22486e31c710a6682481411312006c00b8019253e43c408192450bda2ed430889d1139e0cec80282990232010403388ed11d610ac36d85cb0ede221444f83d101b20ae416d829e9313040c92280190036005c0238067105620b491680a88c232d5c2218ee510561b6c518832f979602a214cc01b0032005c4e089ad006e22cc45d8a9313a23b545ab4141a092040c922833b002e006400d85ed139e010460a806713d6050419788bb2156184422189d082830e7c1ed836306ca08740698299091a0502197c0190036005c1978a2d209227ac1cf83b9253e43c408192451d5e040c2159245067618461c4838b0036006400b89c1006e23b44778c5110561b6c79b8a31017a02a43c8887c865f27ac94f90f10206491482480190036005c02389c1006e3054197842b11da23bc628882b0db61b943118a3106760e2479b863901521e440198022865f040c92290490036006400b89c1006e0cec855832f13a24ec463b8b5708860d9405a8610865f26244f5839f0036006400b804100ce0f4415c832f05b60a6263bc01b0032005c4e893b11cdd262600b8019003641242f689cf253e43c4081924508ce224419c888518ee3b1c85589890edd31de00d8019002e291c516498993d643c485480190036005c0238037182a1b6c47588ef185a0c049f086128bdb4a7c8788103248a42a4233801b0032005c01b86590dbe305c38788eb08560c0419d90ab1dca27442f689eb073e262451684090771262636f868f1d8e184e49f89890e3117b600c801b002e011c60a910d004618d431141038032006c00b8047008231dc8ca8ef7008a079c944813b020617b43094ef79122010c543929f21e2006c00c801713d607c403981950b865034011910d209131de60a8043150e4a7c87880190036005c0238c7713d622745e38023221a41240b98a930a120f6c77b4c77982a190c63b5195a53e07340218a8721e242a400c801b002e011c60a889d232a2f1c36d91b100454a2660a929f002e01140f3934325114ce64588c32a53f006400d8017008e)) (q (ReplayFast.packedGroup 6 0x1a2c58e51658eae2b520e0c3d707a20704231515788b6116400b50f18e1a005a614c8990fda30a2854c3d3080a064c03b40f381e60242824c5f50bf2137479d91fb07a535062048d40a07b2cd45818acd14c62bca2bcc57903e1111641c844511d940b67728ae8a05324d49e14f838e8a3e0a0a0c45708aa0502809c5c90b8e02444468ff989c248427efc4f11f97134c28f4fa78ea613ec7a4c3c90dee3bde9509315079138ee3e58e3a9d7743cc9184ea98df63a4c0dc872e9c77030c3138e3b24b939be3c0877f0482138c03b4e5381fa1b142fc4e3b8b92171c04882392079030e31384f7113e030c44685cd0b9e024471d87cb0472493c69c878100a221442934e3b8c4e13dc44f80c3111a17342e780910fa22a3e54787b504c60142061c89f09ee189c31083c9038e030c08b490192024cba061c62709ee227c1e48621038e007c0618e2f0fa22eec70c8a8f0da60144147828b250138be3a687cb1c3339b4a4840c9912203226eecff909fa005c201845102ca37426d4c8c31675368e36f8b0699d72cbc58f86df1629338e3b58a1e98ef22141bb4c4788a20f4260ac451002d0406022839302020d4466080f1193d04064958419072604045048c690ada1eb40cc89d8820324ac049923508320e4c634888b141204042bc89d88ba3227c60645618ba617440484095839238ea049c0950c1215ac2b685610726024c5f9c26304621f4c5f9456181ea17242fe4093812a18242b5856101221d4c2e38de8812302440494985930a0772304c3931e2a3d048094095911e22141a783510fb252bc26987d9110a0d441a7888f295e224404a8c2f0fb20cd44428351069e223ca57889107263d042788de90f5e18244278c14985f222c61940958ac237a2049c0950126005a60ac4a103760c9a4fac9f505392fc68fd845109392eee420883f002d2eae12b8e5c96bf16cc72348a79242229a5a0c70b0e1a13dc0c6801695375304a5c4a9390fe222454d4a87911217d42fc84dd01fa01da51dc647167d28b657e87c11579288648e86f9121105f61a28347128214cc0be4a1d9fbe3d6a4f6c655009e4a4a4f5c5b30df227ac8aa8735012e4b2a4f5c5b3117221fc444863b0df23c8430f87350372005a4f3c81b12d127463258da8939f15a44e0c19f0da926b637c8b52931f13bc7e54989911622248be92730ad22eaa491c223001228041b181851e9121961cc804f0fca08fc8e69163263a336c442835109aa52ba3fdc11317c51fd6386870b02811dbe01d803d04bd0c06475830111dd1a0e1ca8419093518461cf8c2e8bdb15a462345eb94da29c45f88a94895739942f59202882715ac2fa43ab869a103c45a83d70ce601c403a82df0da212a206cc6d127b502a6491840f116a238406c80a900861ae404740d9881e22d446f88e10ada006c1a6801d01b201dc5bc80c523a10366038819d144102a620788b511be23842b6801b069a1fec16f8e6500ee0eac0ce820b1441008e1a6840f116a008a045c3d700cf4084023c20b1d51008e8ff80d480370d3420788b511be23845ec882703264c1c11c867280331be434140178046491400c801b002e011c0a080a900ce52f2011c01700ce006400d81410152104c5da902900462a4c06c902d0116313c67184ab028202a43a680190036005c02387c719d50ede40983f911890cbe353809f9022230a045c32f028202a444f80231526022c41588eb0db610ac1db882b002e006400d814101520364023809f02071f44896409f828202a400d8019002e221c446874d02064c2c4f3408b802e412400c801b0856027c1db840313da0ec40118a93028202a402389c1135a019c36987bb0956022c93f8739110e279c1e882b91a8e34141608189234645b2255c141113e02a21dbc01b0032005c30889d0865f050405488ed11de20ac36d8a3082e70d9c1b1818505a6368a011c3b7002e006c00c84ab013e050405488ed11d6110c36d89d1116a008c6718a5321e21b7c4e7889f065d008e06c902d176a40a400b801b003205cc82487c30e7a08a4619886500450ede00b801b00320504054804700ce0eda255c01700ce006400d81410152104e0238c0b076f20ac932432f8b961dba14cc2571ec5096665488370b021e720d4c87b10ee1f0468c88e916e9050601b924501b240b45da8d77205100de60a8043150e006c00c8017006e16dc011889d22ad00de00d8019002e06a44f382591526036481694490036006400b8bb5205206a44f3873b00862a1c12c8a9310fa0364816884d0f8242a44e089ad006e088414c814100450a6634a8a251b821784264876116be232a12cc01b0032005c0d489e70e7609646c9904884b322c45da90290036006400b81a913ce036481687c104b220245d6821d179a0ce4488920d260e327a12cc259176a03648168017003600640b9809f2152298c4e8840f069a198c2548dc301a61a242f1802284b300640d480d9048a107c6b841a98036006400b8259145a0a640d4829f881e36320d4c0190036005c0a0802300862a1c2db81a88533010c543801b002e00644e881411d12008a12cd0a901b240b400c801b002e05040118043150e16dc4e089ad006e1a545128509118617840c282d30aae2d8c12c89d104ae31941db8f47243a15f433542598032006c00b81410046010c54390a90a12) (ReplayFast.packedGroup 6 0x18460f689350c211eaea6e91e48ca71d7c8a646498ca619245714653a9ae326a324cdb115e2192464d84670a0e4dea324cc9b0ca62b943d586491b091eae3298ae50c9a2ba46d88af10d1e2b9c0218af319361eac56787cf112e282c53c8a45114a24c42fb8ae28c63193431854f787423112a79c2090485194e2ea86530e2236c49b447078faa172c98246539936225c57487d50ca61c1c578869515ce539627b85cb0dde0f2264dd4f3293a2b9c64d94e50fc219048e08e5f1dd62bca5dcc7db177153ce68594f3157653dc5678af319361f6c57682570c9a347427091510a4a139c64154f799362bb4a798abb04ae53d44988f68a9eb44147b554f399361f8c31b8e5f21c22bcaa71c74f0121326e64d8d0b29c5326e5758af329c62bb48708abb0f7e326a870c6371132306c5c790e099372bb457594e315e6095c3f38637113222944988c9b09ce4864a78c6db1dd5538ea4e8ae515ce2bac6d894e315e153be3f38d48a9db1944455479390f21e4c1c654eb8446533487654e98fd6391aa73c58505ea38e275ac4cf1d6a1682a72d4e523522ba2a72c6df1ca22bcaa71c6951a09010619a85b30fd6442443a881b1046327c673902903d616647df849d062e0102a70cca11036300c7d688e5047a398a784cf09047203d2a6fc6fb02264c7aa6ec6a92241536e8d2832f1a2205dc75288ec96cb3e647668b64a9b310ec47654d792623f32a6ac6e51891534e372806b0e312cf659e8a24a9a3341457554cf8682036c1b354cd90ee21ec7a654c5a422241a5afcdff0fa62d7c90854ad8ea61d549a954339112221ca03c63521bd49361a18941127a242c7a3924ca68b222444384f71e9318ec7a4415b82b60342952c8bf2549489645f9344a30700848c147038e062ce2466c69f1199482e010920aa0df0d44a194fa78e864892287c5cd0a1d2e260b294ac968b173c83745c9869e53122e3c5cd1f4d05c63618b88823b2d1408e413f808604fa0b7c5c3280d03d62e3816e812303d4048416182c202420adc15b012105960b2809081d703ac04840ef81de0242076c0ed012105ae0b58090819f033c048416f8b920242062c0c5012102c60588090803f007c0b7401d803a05c2a25c01d02dd045e00e8116a1bb47f457b4c618d16512a362c0f90d8a31825dad0dd1675225644a87f528ce2ed2a65cb251602076455a54c9832e06541be54c58472086a825cb0f15ca2aa457a904b160d530656186df15814a969b48eef254a2bd2a5cd317164d52be1268a18a957458c0788378a94f066424e435586a60d52873c4d521cd378e31d8de2a94b1b7c8c94023833a399435c80f505b6008aa4fc87b293718a42f1548d90ee230c2eb8762a8eb0b9403b41018832040446f50278aa2409aa39c33b0e761efc7c75141841209aa88ac34d22824452a38c3e317dd48be3ea8c59260a0446088922ea87b50f43d081112541514e0e49452a8db17148ec85f50bf2417c26e87b2a26f03ec89b546b964220b459354698c9a22b217bc08f0c9a0bda6b0c88f1ac250f2384cbbb0da5174e568843915c10bde17b8709108220fc2e9545b96062b84a1bcef916a91c2604782f70b8a1c221e5c8bb07950bde04782f70fae1714a1b945b0ba64c12a2dc4f50da60a3ca24c5a90a4d174ea1e88870ba6005aa1bc26524d9487632883a505ed023ea4e921d011d4c163848bd0811f527444b8b8f0086023ca4e87570fae225c6d8863d268a50da2e9c7050ba6007c04c9304a8872d5c57454418c3e44740a1543d8ea61d54048543583360b9c1ba84229d030e94740542fa716324c29d942d88b6005aa14c3d720420ae2792d1f51cca209c7925427802e044c311541f8df237daa0ad46b160550265938b11163a443455b53fb8e16210c6fb53e195ea2be44ae8aa69f772c047dd8ab4a32b465458842d78b9a008400f88990c8213bc30d8621038e0b5a9efc2011a6547d645a91f4a7b7098c85053d595ce2b94552910d159d30e644d8c38a7871ca470653bf8d8e300a6d1cda316094eee58b85b716154ede58a85b716114ed603a80710da24fe29d8d42916214eb604c8097109503460688090a74f27ec908806ca7431cf456c4e09920a07247044d7388ae127210bc1931ae60f4c10b82b8a73f2bcc19e8ae0980b3014588501b8886406a2f6c5ed11b90c1e18a830710d91c2632087d509ee1c242cc8ef6935715f41578997135602243748fb6a72b241c22b8016a72307b449a84a0a7031f74a3a535f8ada0ba46378828a67722c4677448f90de123c435533390162b12854c56d00ca42a2706ce0d1cc54cbe32a93329c1b106c706531d83da24ac1ca841913b212848ce8333193e398c94f530b83da195439b52cb8d864efa6dcc8b11b714a7e20c9293925a239228ac8e10a2a237a81cc0f720714a2626c8076a46b1d441214351869e0d440484421a46a107c2108bd9142948d64588913246949fe4948e63066e23942d88f16942b398c50a526fa5ae238a927c049024d491602189130da148d646f88e1104e398a078c0f101211bce41386f2a4231bf490852319162294a916c6df0e3948763eb8cd6a4231bfc00b435586aa0242074c125024e02cc074520380420074a1687a30f0147fe2e781a6a3a31fac54d51cd869a0f5a2e7c5cf0b9a02428d8c903120a04dc0e48016a32b)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x6b42bf95272a1d12162d99320879716ac9d2430387964e3c45f830329ae44ea1e5c8bf079620f468a8ef8879722fc181913b07963be42428931125e4e3ca88858f1c46484a2c7c8bf060644ec3e78897151e1214498858f0c6e22ac17b8507074d163e45f830322762a3c242892f2a220f2c77c893128fe4e3c3e78897243a53b41ce8f610c92388c47792130db6170c1b89219117652a40b5858e951f22fc181913b090a24bca8889310796543408e9188890b22fc1818fcd22750f2e45f830322761f3c44b8809122e21ac1e595111462192481b904717f61214a854a31922e225c45c942f0b1646c2242c8bf060644ec3e78897206e411c5eb8c75271d0f2e45f8303296644ea181c485063a22fc1e58ef9107a226c9c79511117e010c90986052a464b8434a8d3f06065432302c91d117204dc9088902879712149c7947f200e0f2a300c32108e116268f48ffc8ae7227ca8243cb890a51fc4768835117e12149c78bf70db651fc628831d2a222044a8786e916a2484a18ec485271e22fc4088605151e0f2c18e8ef928fe16247578bf7200e23b462892130db6543c44f85cb05de0bfc00b838f09fa38a218ec485271e22fc021860524261a3c46383f7151e22e444d83cb1776204440485730db61b74370890d2a1e10ac30081d908e21c7c18d831d0b3a21bc3e993328c0322fc02192130ae612149c7868f118e2a3c1e58bbb07b63404823834d11361b6c8958a3109fa542c3e892708ae72a3c45f8043090a4e3c30292130d1e3404823834d118e0fdc1ed88b907962eec40887170e32371c2ce81d108d2542c2b980172a4215c427e859b2a1e49c429587d30cd24ccc43d86008ae7204417790212a1e05342b9866c951f22fc242871125c254943479284879722fc2428605151e542c089889f01324e3c3fd8ef90b122fdc90986db0b96301c27d83ca951f22fc242860503464e3c4088c7503b2548c3fd8ef928fe31f4803847111da0bd4a8747fb907a2e02302c62f0c52545ca85950d0ff62eea242c4850c0a5444547862f0c52542c3fd950c951f1814a8888bf151e20f477c882b090a068c40888bf0b12484c5ab88eb11da548c371842b089254a4a878ec7208d18163e886049b37079449a885b0b622fc2547c7d11012366ca888935217d1bfe37f8a8e9b3712143e88809117e545c6cd8ef90086247c547921310d61b6c3478f649b37121445f8d9b2426546c34f950d0e0a36d2a8dc8bf1b36484c38884850fa2231ca9283db08a222ec0b483d3110a0dc41aa4d9baa2e162636f868f1cd624fca8f4485aa5a005c5dd88090fa20b1ca889517117e162477c8485242613f45b486d30eaa09a46cd951aaa5b2eec40487d1058e5444a8b88bf0b123be42429213065a21bc6cdc59d1b35545e31786292a1644f4a864589923e1624a8b5525aa460d0c22195111fd25492242c7d100861214a9188bf1df2110c5dd84f70da609346324d9d8b52005a242c8090fa22eeca96844f002e16a42428d9caa5b22ec40487d11776227c1b8952b06aa0f4c8fd85af091d54ae5dd889f06e205ac3aa8b6919e154a645d816916b1549e34d88c702f61fc4336551f90223abca8f552598a223bc40886e52a1e4244a91c80b15d5548636d88bf002e1c2c4778ef8aa3f0c04a87551d99c21cb2242c48510dd546e19a88090fd621ba9d2c91f274954663828701002d416e4368d4b109540de388903706b2416a9dbc80b165140de45f83b1276e3be481b921321c2023a9dbc8bf008640dc909505b9b5e245c7b04c718f76416c8f34beb914231c499988bf22762ca479f8beb04ae0e8c1ce90472942546477c80431a164edc43e5519a8fe3daa5f5c8bf2276546477c891717d5546645f913b17624b1a163c93517760b1ca8b460589ee1812547c457247118164049519263e227ca8d888d16d2173c67885cd0b8618140898a8eaa3720245a99519926a1bdc37d95179776005c196886c998b0d146625515913e2d1c3104111913e2d1c950861b0226044470c4b47913e22345a385ceaa272eec437551190162c7aa87c81310164afaa86c80b1611542e4058aaeaa1324d47a0849b093207aca60c33300ed529690889089dbb20246ce4589923e20f444d886b0b1616246bc88870f5d36763e885a910d533ae48f883d08a63b725a1c89b107a1f1c7d6891f149e0c1c7d447ab9d56030ca838ceb1b3a1eac5878b1b164a16dca5247ab93fe3aac1ac88c716862a245898b07155a16dc40884430f552d0e404835920a65304582921315562044221874d23ca1f1c06f8b430efd53066cd86df0aa639ac22191e49be31d342db8df09bcf13142f04d9d9d56230c4ff8a6515324cb45878b1b164a0ec4224844b0b6e3c3c49f890b02fa3672675c0c32a0e3aac67588c31636305c5924ceb8186541c6758b19182e2c8a675c0c32a0e3aac47786db1b4653046f385e12a12484c67586df0f861d843d38b249bcf227c2da887b1bce3032a84c74d1b4620247558df18bc213146f855079d562cec5888c050bc2230c26288091c7a3be20dfd507037e512aa83d36b037e007aa82c63309fa186a6b9c1e51ae5540e94d9501a6424842a7fc3311a5153f640f92969a771c5c38c85531a7539de65488371ced53ee3e6802ea9f30cec855514d8dd210f44774d858dd2312264dc83916e1) (ReplayFast.packedGroup 6 0x2fae20d8a1495170c5c9874a0583ca005a4becadb161641ac55848af95560384582458f9d5e3b52256d42d27150c0e3b188c3098a4212040c8bf0606012489d80812a16202c5f54081917e012489d87e7010231c477c8d0b2a1a18ac5029510810322fc024913b010254346858ef9052e24bca888119090a4e3c25686df24261b6c3268899290a22ec63a8648895b22fc024913b090a342c77c830329110a5e45f804912fa44ea040c119117e012489d87e7060620240408641095a24bc2d98c8f115e21d443582972522212a256c8bf009244ec242938f01023be418185d5293a484c34a95110dbe361a040c8bf0092394489d4049890a4e3c6258811117e31c477c804324263a5454580490102543434a85b70c5a142461b85e10bc60b4c688806318f226d475c84a703bf202c26740818092046445f8c711df2121404086270c5e54442e1891d113a1be45a6861b13d62a0a040c049117e31c477c81df2a2216cc48e864701021a248aa40818092077ca888647117e31c477c891d023212148db92e080933a5454583031e7e163c02491e7117e34246388ef90086484c625950b095a3b7ca86864f01013b7e34a8b3c9517204403c807b00fa543a256c8bf090a31c477c80432426189c040950d0d2a18a497095111172247437c801927f63b7c00b4081917e12149c78c711df2202404095110b662474545904707e63404344872d0e6e48440e68845095a11ca545c8bf18e23be40409511123a16cc4048a8b0d1245f4396888311124844422924712092a2e07d88bf18e23be40409511123a16cc18184850092479c999858f1e7e202446392e107b60d341be821d1a32095c415827f095b0c6c4384081917e12149c78c711df2010c90987110d1e340446392e10b86411c1ed88b9069a0e1493d9273204215a40c986d4809322fc6388ef90086484c242938f0fd60124a88868f0102189c31786292a1654342e1885b070a07d41cc8d01208d07d61958097009e29ec13092c303e90e1644e834b02de0dbc00b4081917e31c477c804324260124a88868f1d2a12149c78c4b1022340482381df2a160e641c284ad0dc21b74a87807b01022cf497091152a190e16242938f117e31c477c804324260124a88868f1a02411c0ef950b07320e14027940f0fd62a2c22c80170b5213cc29344ad890a4e3c45f8c711df2010c90980492a221a3c680904703be542c1cc88c725c20f6c45c91151ba254340a690bc870b0124a8881df0c86542a0efc8bf18e23be402192130d1e12149c78dc70dc222fc6388ef90086484c3478e95090a4e3c625881103b2371c36e950f00f61c7c8df909a809318ec45f8c711df21fac48e85b31c8e4844404886b1086005ca7f8bd72a1a3b7c02192130b6e20ac242858f06063cfc39a81cd03be078c03b950b095a14a428f804909ce21f409283850f3d3b7e45f8c711df224742d986270c5a1cd40f1950a9d2b22fc6388ef90086484c242938f1d1b0fdc6954e29873244da695c69b118d322e21e8e8c8c0301ac3004c71890a4e3c656858e931f13bc279804f0c4e263c0a3814901da078c1188c8b0f6d301e2778fca96e71bdc7824895887a511242bc91713d222e49fd8894895b01cc2d8856921e9121645f81ad238244ea0d6c1ad2a22163c1818f3f117e121477c88570f7a296454694231a6231245e586df0dca2dcca858e95180e0bf417c8c83095a201a603c8112a1e38e43528f3096e706b4a8888bf090a3be42c788570f7a31243728d310606479c4088045208e52847638fe92a1d216e27784d321a9215e24288bf1df206b4a88858f06063cfc6848d3110162a346248d53179649544b1448590120c0c48f885b18e2121444e88572a4606b4a8888bf0086484c3478f3f118e37541ed9047180e210c9d2816f09e624248b8950d16e611f42db9378980f2274a00891f0b1e0c0c79f8141002e2424483882b11121e5427386250372346461a933290b722742429401035a544445f804324261a3c48f858f0b52050400b8909120e216c4448ccf1a1a3332242c1ad2a2222fc02192130d1e247c2c786db090a16742c5814106960cb446383db21021272242c80926420d2e38590f0835b20241a585b32a02202418189350b6622fc694848500a20d2c36d88a11df223ac41592ef10d642dc196802f242606b4a8690f30c8e1cdc95d81eb002e01dc2ca8ede869722fc603804324261214a85893508ce163c1818f3f1896204440485b318e234a49998d2b06360ccc5eb950d0c5a142434a85b70696367c43e825706860a0c05091e49a57500449a83cb002e07949e58d729a5324d419a8b50980f24d42c783031e7e20242bf933323ce16cc6038d1b216d301e2bf85b30606479c45f8f3f1df2163c73b9333090a542c49a88a110122f5ca86862d0696301c69588eb035a34a2695c8a1101206d437488ed1a53484c415802f10d531f64098c49179643a44b14c078b1e204494a950e86972f5ca8688bf02ea01dc06f8a25242618ec1a54bd7a1e6447a5a8c5b31a5115fe2d9857e951f1a6c762458f86064eda2bfc335126a34aa242c935230a20242bf8485242115fe404893503da1b6c2bf950d0c9622fc77c88eb105616cc39b90b721e515fe9d586db101222fc37792130b661954a818ef9035b16dc34a881111d623bc18090bd0cd2)) (q (ReplayFast.packedGroup 6 0x24403b84ef210940de96180d09fb348a49614f098d1217fa621cf0909c21e4c2fe87b901fa2f6462188e498c31b846304fd38e820d261a4887c9f7725244ab89831282129c75c4181830206140934e4381de17ea63ec8b30d72238a5d8c81118f927c6173819b00ed21862d684df0a51056e08a815a8c572ec43f08fbb15c218ac32684e11a3a27c48a88c6f0a52390c2d78fd88c572ec47dd8ae10fc235248d48bb11f762b848e08501293a30146d88b3b29722c443f08b2700a22adc888862b0c8236bc2f185e101a613147e985250b5e2184277916b25e21dfc1208239110e01dc0b086729f773eec8e08b029f7736c459d8bb123523eeca5c8d009f7736c47dd8b3a9763426c5708bb1160636c4a1b8b3a97632ec43268f8d8fce24c47c64bb1a1e246a484d8ae1206e2c9ca4e91951a022c0c5d89408a1e3426ca6b8db121ab516c59d50bf8faa170c982509ba13636c42838b3aa16f442c1a849f7873a27da84dd1c1235253bc84d9111206d426e84d8b2f166a2b343df80a916762cbc39d80810605426e8d48b2f166a1cec5938b11293a30146a186490152471c59d4219873a0862842c5650a4130f607d8c3ca1033754324506b83b20492465c809119540de6d88b3aa0031ed4108912c9f9701d42b683369f7734043449001184d3cc60dd8a2903e13a5691783a69cff225c527864d24ba138407a820919b50e8e1d194ec9a27223c3aa87530122344a133c88d0b9e1ebc3d884fd04cd37de5a08db4872f0e5ca274dad8ea61d540484d9595ee1a3c5804c95917248025c5cafd14ba2a445118b8d05992dee2648766953703c406845919536408434086850b22005a54dc16916f52a5e04d826125f122ae8a68e391d4a430a3b8cf3b152d10a645c942885bf2b4419d8a9b15fe1d443a7888d0bea17ec73c80d3018a10a4721888f110e01942b68bd900ee2c0416f83d71b5910a64408a9b15fe1d3c3a8888d0bf603bc06285f51cf22b444478887043a1dc445583a7047a39945808429176650a43244a9b911a2e2c568833b15361eec27085fb1cf2034c6378d950f112a6e4508b8b15a20cec3a68afd0ea21d3c44688810e7213842fa85fb1cf2034c0778c95049a095c55e8a9b1b2b08741b34a9b8fca2a6c3c4856d28e92e2e3dc8b8a992b03fc273879a987b24ec1208c3d0bf60de426d835092770dec49d837e9717223480e493b911e466c1a847939cca107c3c947b98ea2538a3c9c6cd1cca2f64120879306fa223c1a8879d89b61e1a3c9ce6504821b345ec85f30f251d1645a8f25069a1d1473286b911aa0904937837d0f271e1ca0d94e28e8b206c254459f8dba1a342cf871688b313dc22c874d113e1f2c3da912d049a0844109852d0f262d4c6da8625015a045c0e2874500861e745c588b11f763aac9bd479d91720f623a2cf610e8a53d445d83d88f2714b43a6889f0f961ed48968213042233cc1a58e6d1c5e5464a298ef70df6070c31a8f610e8b1d149ea8ae88e8b0f641e788b507b62f6c75588c68a5b227c62c8643022638bc1e444598e9a227c16a8c590c8613dc69c87cb02260f242cc92508627295c1aa42d585aa14b43dc8ad506262b7c55c8f3115ba0b5456d8ad111621d144158a63159e244444e8df7120a11641a547458f82095c5518ad114ea281c520893b15a634643ce8cab10f21d143c98389021210ac21a893d242e17c456b868b1b8d24ee458825715a2244449d929915b124ee7928a63159d1ee616a80430a5b2b8418ed0831d290c4e55c8f3115ba0b5456d87c115460c4c56a80431b6e2b82189cad115ba0c4c36d8fcb1b290c4e56e8313021604240838ad114c62b3c3e0825714ea281c520831d200e0e2443c83450f36346427385830c46189c296863515a514b618f8695144a0f9408d9168863b10ac2e9889d117239fa189cad114c62b3c3e08257071e0e3421585d310f222747e588b91276346216acad1157229d45038a4106260b5456f831d15c2174c690920517ee388c8a68c51200e0c7c36d8ad7263e041c1c5838f10f60d1c12989591696260c5b1893d02aa1a64296866e863b2b4418982d515be0c745678c9526ee34fc28481070ae72d34569431d95a22a8c7988add06260b5456f8fcb0ae6041c18e45739172041444f883d1702005c27e8625111a3ff218ec8b915a22b7456f8fcb020a0c741c7824d0ae61fec00b4573913e211c27e87b9111a1d3456c8e311a0a2b5c34a857315a53f2e36d86f915ae1a3c6e3431d89ee10ac41e889f15ba2b7c48686f915ae2dac18e8e9889734844a33801685ab0c4c7988add15a22ae416a8ae11d2a12e44158ad715c2174c4778f658db6162225cce2315a10b5644f8aa314ea281c520925f116237fc41e891115ae1e9461c86db0e1a46c40348acf149e393c56c824f1b8e06dc34686911f360b52189cf3115aa010c5708e95097220ac56a80431ffa13dca5f863b110e223c3aa86d31ec209a45678097061a0c4ca9583d889732b542e5889f1e62010c5708e9510560144a728d391ffa13dca5f8887111e1d543a9861b0c421b4c25c8f6128da045438080ad00d2440c5674f31874e3c1644c864104313a564738d878ba623b2647c7850f12221c3a8874f18de207c2038161285103fe8e280ff168931c6446943c98971a6c4ab456380ee43cc39685630be9) (ReplayFast.packedGroup 6 0x227c138811f09ee1f2c3a68f030f6a21047d445918f9618c473f884f1ead047e08f8a7518962a5472c8a99189e2a3408f8a751cb22a643a687c7174a3eb466d880909c22a0416c8a7916aa23144618a7d07b61a2434a869f150a2a2445d81630b6640a41e985910de2220ca294e59823e29d46258a9519cb015403e805700f6014c03c8f43257e08a464ec7c31ff5312e6258c7b9b622a62625c11f14ea0e04a6b8a7c87030fcca28411f823e2a546d885071531047e02a805700f201ec03e805319ca4afc1c08a991896047c6a383db06ee034c05080a318f6049c53e8a6d27ae03ec5408a251939339662580d3023e0284051874d0f8e2e9409380f714d931ee05080a3072a049c53643819896034c08f805500fa015c03d805300f2029405080a319ca4afc3e1873d0506049c53680fb150231ec1bb839514fa4f5c1c08439175232ea672c74d01a60284051812714da03dc5ec8f80993b10e465d46f3872a0dea08fc05500fa015c03d805300f2029405080a31896034c64e8a990de64afc3e1873d0506047c31380a5014603ec54086291512539454285b710fa0d0c1c08a7908e2438c53e46f38e9a38ec3e5828981ee1bcc1444c9d9896034c3138c9d01f62a043148a8929ca537c5428695184e335e5dd8d38993b0284051811f94da030c5f18107023d320678d8a789897312c54c837d18f70f6c20c945114f9312e1be83db1a8e231454688091f59309e04088c297cb2cec8318c9c930f0d443044035806a1c624c1c39527211cc6593862916211aae1c98c7e8c57191c4418c7a845f01dc8798c7283bb46a43208b270c5636c445681dd1622505457088991835077631587e919ae18ac6408b270c5619044568b03156e076457081dd210217142fa85f91e762f8472c905e83bb36c4613862b0c8222b45818b3b23b23204315407f87d20cf41ac800717660874805807f159a3d846728365165e034c1178fc503ba2c4210fc02b1a22087c7c380db10fa1d24707422f86b2001c805807f1ec21c441f4833d06ca2ecc566821f1eda29a401582d906ae231c2ac894913aa08bc35580db130d01fe1388c4b00fe312c138800720162ecc01582d907d20cf45938bef06ae231c16885591292260c5f28731001207ec9b04dc59a52019469ec6472019312e1f48dc5118d2f965d993af03f61cc65d9835705a20fa4463855905b200ac815407f867a0b645d9802b07d2231c1ab85590eba21f42da82d10e220d942ec902f0e6201fc526473197660d5c16883e9118e156401582d90e62312a4c6d2e90f11261e01486a71fc11cc61f488c70d360d5c2ac82d9067a3c243ae887c845f0b641f48357118e1a6c4c38ba6800f010c16c83e9067a0d5c4638be517660d946e28ba7045e001c3988a510a122932398c33d130e2c142ec80db1fb9001e0038d3d130e1764582422f86d21cc480c807f86ae175440983e91a8e231c34485590e220b6419e8be517660d946e2902f01a62e9c7c285f9131a189c3258987000e00e451c807f045d261e2ac82d907d20cf44c38f0910f91cc6743873107d20d5c19e887d0fee481a743c73107d2231c1ab855900860b6419e8a0f14922bdc43e89878e96204c4c3473187d2231c3448369123a010c45f833d1f42437457b866107821be43198b4d085645543988a210b5606e47434fa187d2231c1ab855906d21c4416c833d1f42345c5f283651b8a0b442ec902f12ae29347844fa187d2231c3448369123a1be43198b4d0e6206e47d09118a033456c07a5017923a1be488f4b4f94c2289c5a74fb5920a240c22a92109d1f1a545844e6d9102221c48348cb8fbe45e21b4c36900860fa445f833d06ae231c40486891d563a3c4658bb3043a39b2465c04307d2231c1b48e8f117e3aac1f48bef14362954463869b06ae156416c833d17660b444ab8f0910fa1ce446549879f0a1fdc4c34f098cc23e6c0fd91349cdb3eb458b8bcd170716d480c49879e960f121b4c75906d11d76168923b0eb917fe736945286d302041ab42d985b229f40518be085b317fc54082d9152a24c45d9946914e208a47b48a8c85b30b64024835685b322842ff8a8107d20cf41d88b83150a32ec2e28357118e2024344898704fa53ec7da80d306d2087416c90570f112e0e1f48bef1512261e4c385ff150218cc2da83e9067a41b41b24987867a21f439c85ff1502232e2708b828bff17fc6ea475d8eba42ba2ffc69519760d5c1f4833d08860d949d785d92061077627086470bf617fc446868911961e1a03fc3e9067a0d940698cff21ae3394693827106b2418480b8987149a29649378a5500fe00ec09284e103ba191c7848d00a4df1c447b08bef0086294224fc32d126a07b49c8849f00ca491a59ecb1116761a5454e8a2f14d22cf292fc07500e21b5a92aceb90bcd4206021868924aa527408e804315c236c459d85db210149560218db1167618ac344864d115a2c0c92a839b23b3340457046779176476433b9103015a317a92ac043184218aa928c23d203d48664178d18a40b18b455b519b8f822b328cac89f230b13dc89651719e2e3a8c1be516986ba527a8a8c72729452dde45d816916ed44de44891310b9d445643c8652a223041c2e8510b8c86148429484f7005d43c66da8be3038e045a84dd4b91b51421607a863524e641d42fd8e7900a2))) (q (q (ReplayFast.packedGroup 6 0x7ac69e4c13918a341c476477d926a047c5388335008245e46a58875105629cc6cd8b5714f108ce2ea80a7023e29c43ef8041049a0284051823314fa0cd449a8ca10efa3d8c53c8e5723f629d49f28a6d01c218b4093477d814e047c53885d5046629f449a840583ea2a72119c041049a393c9eb8bdd14f210ac20284b91539029e54480a714fa2f7465d82330efa2a02119ca89014e29f45ee8cbb153a047c53887df0b8622749eb842b085a29e445c8e9f0466319c7a24233823e29c4313862f14da138442d8e42814f2a2408f8a710fbe028c053823312562a6416c8a810b8618d4270940723862cfc2fd87510e9e1a249a98c130e3508ce08f8a711512327454c823318de0b6454087a98c6a13848098e7885b318a434f905284672a2408f8a71066a327454c8daf0fbe01046a59179060e21d45398e031cb20b6444087a90f0208cc1374e59911a173c70dc2090f01380ea8c8fbf150a333e1ed8bee85b3333c6668f4123f60b6453a4daf823e29c43ef881d28f5327608f8a710fbe206c84c8c9d0aca33d444388dc993b010408f8a71066a352c8bc8a732132300c46f8ccd1f7e222443f8cce98d316ac6b4872c97ff16ac00b49f58d8243023dbc43908e101063db811f14e2010454890a124da13dc443888d0eaa1d4c5dd883d012a045454e8b890c4a454c53c479197ba29f20fac7eb0b66391c90891091a520cd4421801703ca35cc03287328083010453e87b70f222a245ee8cbb153a047c53887eb014a028c2389451085610b41ed8a7911721df45408bff18d2189c3178a6d0b86013c42d838503ea0cac4228319073227d2634ca8926b6319e64e86db00da2a623bec0a3014e18a43be4bff823e29c48098e9f0c6a138486f85fb111e1d3c06283d28f2329f43c88a9d17bb10e49eb479194fa047c53887eb0b661e4454c8929274e391c25c845d242206ec31d8e028c0b1a2461b44b9917224743028137108612e23c8c0a5014611c478d842b087229e454e88b9123a04dca624313a0262cfa020c79114f2047c53880a10146029c1508a6d06262a6445a8409125630cc0208a8115123d4c093871f01c21a246348a74951b43cc59f4313823e29c41508a6d0f2229e445080a101462f7453a8bff020e04943138a8d151224d48848d290b660c4c4158809153a230c86888ea97ff047c53882a10f6e028c0538bff15122a3438e871f0db61a3c34f8a8518ce2a025ffca6d023e29c44508935221220ac6d7862d06262ffa6d7ca6d0142028c09380e10c7646dc5ffca81153a170c47586db17fd2f7608f8a71066a1fac3c88a7900fa01ec03c805700a6015472b83931b5d1e4608f8a710f222a643f5811f14e20cd403e807b00f2015c029805500fe29d41c98bdd1b5f0a6c95f821d0f7a06b45d6479192561e44601841d023e29c43f58335193e51ea3c8c11f14e236bc3c88a9d122a1fac19a8c891992050424e479198661e426d7c8b11f162a72657c7e5047e0ddc4478caf06a11ede20887b714f201e403d805500fa014c02b889f1f16270a3c8ca8108860d0c08f8a7116ae31944158791221221f454485b70c52414c542869f148e2a62672cd290082208460147b78f6e10ac6724a8d823e2a3453847b78f6e339603e807b00f2015c0298055113e22744e18bcb15391ede3db8405880a104421c8a7d023e29c454086290c5a2a243088a6c8f6f047c5388405082210e453e87b715122a363178a6d05430e7c15047b7823e29c42028627082210e453e887f110a220c31586090c2234a48549048897f1f948e14405880a104644e8a9c880b21fc44288831142028c053843914fa1044544871d20a61b6c36f88e90d122a1444f802f0d02058c33e84bf080a515225fc88310fe19f434081631102047c53887b7151a12fc96e94588f6f14ac5238b9d1531104621c8a7d023e29c42088a990f6e0f6c2bf88c48f6f10e453e893510fe22141e9843914fa1edc08f8a710142028c19a8611093229b41c9812714ea3cec070911915011ede43f8885087229f408f8a71215234a2208c87f110a24b4204841121522382065c107019518c63db8630993b1a3c8294485926a0cd4476842b2a1212641ed88c5090a31ee3ef8ca08f6f35bc11880f48c6303ec6b7823b24550c4e54a862d150216cc5a686f902de2f04a0081b90f6d047e03c807b00aa01f40298057023e270c3188a950f820c4a5a1d10d150118c63188c7a8efb1a2c38f46318c62470453e463180f201ec02a807d00a6015c08f89c328a24f5c1f18a790872215c54e4313814a028470d411f8c6229d45a18a7d023e2a546d88246823f18c453a8b4314fa047c6728246823f18c453a8b4314fa047c123c3811531047e3188271023e083412182e7048e1f1c4478f710efa222c2f68d7112523d841898a78848f18c453a811f00aa01f402b807b00a601e41388246968718c453a811f00aa01f402b807b00a601e413891c1152a2d0c123d2bf189e2a64672820d048d2d0e3188a7523822a5408f8885111e09c43e38c9d041a3dc4121877d09aa0b841aa8a79168644b454e84ff04fa24d443a4c9d8c6229d408f8ce519b62a6426a835505b30b6453c4631823e09c43e890b6823f18c46d78a95023e087402a805700f201ec03e8053193a4afa6d7cdaf1b622a64498850714fa312e1c08a748c63) (ReplayFast.packedGroup 6 0x18a40618a55072a009229dc21d148a2924201803900760df487180d3024628e21e6c03f14ba1edc01f8a5d079a3ebc52c43cd949a0e0453086290a7628f43b78a41079a010c52885b7007a00e401d87c3050208742f085e3071a1d840698343148a198c4618a648f6f29543cfc6f923d20db229dca4d0702298401f8a5d007200ec29d8a410f3e29543148111215a28e23cfc03f14ba1be43c8c4f70fb22d1c5a9453b807e297427b87d9168e14ec4d68a548a7700fc52e853b098a37ec52c838114c2044451c804314a20c2452487911c6229923c8c9151162040229dc03f14ba13dc3ec853b149a0f34021907b14a104463ec84f70c86044229dc03f14ba189c08880c2879b010c528803f14ba1a24345869514aa299437c8913242e22c446e853b0f4a4e6400b856703761cca1c0c03f14ba3f346d8838114ca00fc52e8917126229a452483cd14a21e4417b8a3c8f23245c5348931149200fc52e8507079a29442e587cf04e23a544ca43cd925e388c52a4381848e00fc2808a5c861300e401d862f20d500fe184838114d21d0c44e803d00760f3401f834b026e29141a1838c807f0e045348309007a00fc484882b0f3d1df638593a2879b00f401d871286130c241e6463f8f0a1e2444787510e9e31bc078837c8bd70e4c65787df047e18fa184c5eb0ede29041848a610f761f043de8a3d14b208fc1c98caf0c7f3d0440e8ed68bd71dbc520830914c200f401f85eb14ca397452c83cd0f761f0451e89e7103624a411f8887111e407c3c48a5511ae293426284df11c618a434491708bd70c24530803d007e397452c85eb149a292401e803b079a18fc6c48a688c7f010c52886950b6e0c24530876f14821eec3e08a3d123a08fc52a86290bc228cc46145eb86122984524876f148200f401d803f0b86397452c838f1a7e10e45228a69113a32543dc858d8c6a4072296c4e10f7217ea208c68f1a010f363a18d0886130c241c0c03d007e320a184c91714d1091e3b78a4083bf407c11e8e64824f1d443a78e42823f1f2c3a6889f09ee2f443da851f19b608242c685cf1ded032e1a2947c814f129c4d881de814b1f4444d918f19be221c1848c38814718fc75e40a188aa2224441891f1ea101f65728af10a122b9a03dc097038101e63f5917880af36c458c40558d4e3caa029c041004e41fc026404180a6010454a811f14e201541cd83a514ea29b402b8a99201252745428b43151224946144057823e29c40208a9500aa0e6c53a8057070229f202bc11f14e201046118a9480a7014c02ac11f14e201046108a9480a7014c08f8a7100822a5405280a307421edc53e4053823e29c40208a950fae225c54e8cbb12322a240298a99121e3a046be8a6d14ea3e4c5a1405380a629f454e8041152a30640208a95023e29c41cd8c4a80a72a740208a951236010454a8897023e29c43eb8d7d14ea2a7448c8a89197627845a185ea8083091c5448041023e29c402a805700f201ec03e8053014e4afc09387bd1522098c05080a30b9e227c27b83cd150218a47a286db0c36189432180ca879b015402b807900f601f402980a7257e049c3de8a91048e2a2427b87bb023e29c46da86350db604449ec8f44848f015402b807900f601f402980a7257e049c3de8a91023e29c41238a99079a29f419a893503ea44246948a9d10562eec40481e518250f361238a9900aa015c03c807b00fa014c05392bf024e1ef454880a517ba2a7464082d9913612e2123d1291252047c5388ce514fa01041268e4f14f1049e02a805700f201ec03e8053014e4afc08f8a710142028c39e877d048e2f7453e833505b2222445d88b5150a2a6471880491a8e3414544876323160f6c344893527ca131454085fd14da17d40698627024d0b66020811f14e209341238d531522098c1328bdd14fa1df416c842b07120e3c477833b020e1b6c53a85cf113e377431242d9808209341238d531522227c08f8a71048e2f7453e83350efa0b6454c892b0812322424e42d98082047c538824d00aa015c03c807b00fa014c05392bf048e354c548826304ca2f7453e877d1a0a0b64415883f177623ac5ce8b890db614ac32d83cd15090b6602a805700f201ec03e8053014e4afc68286891a8e0f6c08f8a710fa601041318265066a1044542852d15120b6454083712a3205ac67c452d926a127443981e517fd104602a805700f201ec03e8053014e4afc08f8a711c62442454442478efa2a7445c841114fa4f5c2158247107a14b2123c8b9008251441ed8e9b1ce209bc1e88885069a27ec1234411953a22e402a805700f201ec03e8053014e4afc020824d123e33ac22989c3253220ac20889048efb015402b807900f601f402980a7257e1cf4020824d14f20d0c7278f63071a21f453e8a9d1976041c2db8a81169a4ce45448e311531091e1238a748a5b010408f8a7104ca093405280a3113614b4215847118ca29f42298a788a5b0104930890c880b20ac69c43078b9e08ce27b852c814f047c53880a504662a042028a7d014e206c40e8c6f1532514478d83f314f229d411f80fd25e1029e2028a7d014e047c53887df00820294051877d153a0c1c21584708efb10143c84307923a0c1ca529211107a39b470d826e880b047c53880a7126a101405382331502047c53887df0efa207c63790f318cf)) (q (ReplayFast.packedGroup 6 0x2c445938629167900be45094bf0c86127c248837b1e8200bc4fd85cb072a00fc47f8785002e0c1419c88850c42041c196849708560e2a182c39509220dec7a08643093e010c01789fb007e23fc3c28017060a172c6ae80450232249c36d848f065a125c21589e70982221ca3c89ee93cf488403b44c1808601c43938d4f0d0a33ec260915911de279a493c9fb1e82172c1ca861b06f24a2c43f892728211e162e586431aba1c042ba861b251621fc8a8403f8c86127c021849106f63d040178d5d008a0e5408c8021069e458c01f84e50a3e1e144f749fb82261c1431149efa3ce45cc30a89e79df2426a3c2cb77060a3672017c0430c8601141ca81191142139c27b84ef005e0d4447f916311a62ddc3c2437b89220dea47fc0ed258605121bdc0750b96190c1ca88a1297e16bc1bd8403069a2ddc18287852a32147c2b4939686f701142e588a1297e0dec247c643248213dc52b92a10eaa4b0a1bdc5af114252fc0218643008a0e5408c88ff028a0dec28f84e709de3f64469437b80e632fc2d788a1297e172c0218045072a1314268856b0aba15a426f83510d0a479c79f8a0906f6123c10e882b0ece4d2a47fc5af114252fc2e580430c86046447f88d309ce149c28f812b0aba15a49c2862091ff01d40398c6f2702137c4d6878891a7479c6aa86150d072bb45758bab15751856020802506862d5c77284431eb642ac2c28fe31e6d124624f88a1008601141ca81e703c252fc469868309ce13dc27784f306a2005c1968491027203b48b191e71aaa18542d7910b0ad621bc01c91728c2b3d0403b823506ed12462778351072a23fc0f084f3002e0cb42778351114252fc46981e70b96190c02283950b5e185424886db0c3e04bc885855d0ad24aaa248c37900860f6c2488875172a202441588eb118a2cea30ac4f3002e0cb427783510b96220443f93590c2a4e0466c849119da50fc3404683a97e234c0f085cb0c860e54341832d13ce16bc293851f025e04e42b5862110ea12449ac49e783ce172c3218d5d072a3d0436c807713ce0dfc9ac8a09046a18840978cbf25863c4c29249e78b96190c09c81290a4a1884440887f28f232d46b549b18c8615d4311812906f1234e0f085cb0f0a234c341d519002e16a434148d391760d342018395089e40848ba82b3056e51dc1bc816b0b5e04e46c7928c8f0b22ec1a6840309de13cc00b844f204245d415b816a8d07172c32183c90c4600bc0978526893f291c20c86431aba01141ca878512564ed424f888b14124a2c41085af11ca15a44d88683248e234c0e48a929363190c0f081390252148474984f30e1d26b610780ed0e9e09123c2c4191162127a379c0ed06f1184e1ed8403118e2bc224fc92b2082467428a43cd804a0c0473586128507193c1414305889e45d4182849685070a0c95143818b6e1a2ca4d4309846a03b2140c3511122193c140428386a22244140c0fb1bdd091e2d9929b093e06b637b86fb002d00fe3aa889f09ee321c3da403d8d124a7a01dc689095100e64158b56804b0e0453082831492009401c8a55007a00ec3178a391aba091a01ec309035900ee0208025007e29746da86db0612296427b838114c200ec532803914aa0a0c01e89ef1d322944021951914d2230c46288eb11de39ac351882b031a28f41e687c31962110c8b64039804a00fc52e864700721d3427087cb24ba1e1407a8239048d00e64d68a3d05062924012838114c200f401c8a59079a1f0c5208281043a06b44f389b1112228e407d86f2835b00ec532828314920e040d68a6093cf26b451e83cd148200ec5328025136228e466e9278936326b451e8a59007200f41c08a610f860a0410e8025079a29043238283149200fc52e811900a213dc5f18db51fb61bec7a09177019a0df24d6c0250c8e0a0c524803f14ba0cd449a85b322122eec0f28dc5124b3efc39a491ba802005a3b7c351295500ee01d8309804a170c01f8a5d0e9a1f2ca03403b807628f41418a49061229541c8c92d19c900ee1418a490612295449680250d86182c522803d00760f345208c2b072229a2184c309048d0f3652c838114c21f0c85243098702298401c803b061228e431783cd01a6048a1e6c283149200f401d838d071e0ce41a1842b19823fb45228d41072619d2184c283149210640128c2f25450a0e012838114c20a0c52a803d00760c2451c838f087229a401f8a5d107a44f2141c03f14ba00f401d838f1a7e10e452282d914d100961e68a69004a292401e803b1b11009601f8a5d004a28f4141891b14aa29641e68a69149a00f401d91c714ca24ac1c8876f148a290445a81009237009451e803f14ba1e44884890f8df62eea46bc3350fa65382141c03b079a29a401e8391148a009451e8e57048d00961c08a61079a29a41418a49004a1f0c52c803f14ba345469c453b89ee3022141c0250f760e0453087c314b209c4526853b050628e244bc3331cc50a0e01f8a5d0e9a4e041c08a610c5a00e401d81230506227c27b8d3901a629043da8841216e3ea4807453b807e297413880250f760e0453087c314b214ec12347b7a4061ed229dc74d216e4e04a3c928a85070e045308039007618b48564025807200f4140828306360f345348a4d0702298401f8a5d00760e4412f838d071e29145208339085610e452484030a76) (ReplayFast.packedGroup 6 0x83e0208b628413010468841e78082009476a41e180822e1a0e5cadb17162cca0d0d2a51185052e3e89344829319548a7410f821e2cc2097d0f30c8e2a1a095d0f32231043e5778aff14c62b22081c40f220e145206cc34315dd02869a48b3480fb01f41a5836d110e4af203ec07d1af20256443836c80fb007444f84f7012a143c1a8807d0fb22d1c312917707261f6427b8bbb031a3ff49368017250216a4767940d05161574291407d803a22846da807d01b202842e840d9913e0254287835100fa36d400e8467114202b408b91770b9e040c443874d021e03647f6900f0f5641a429b918681b3227c04a850f06a2007405691770206221c3a6810f1b6a045c03e84671142091403a8071025603643d5412b9b6a227c04a850f00ea007408b85cf015a01f483491870d0200c42c388f10e4d043e20183d70cea0df2081c01d012a045c44f84f70205025600e889f09ee04ac31280950fa2043c09c812f216e224a09cc7530eaa0452097c4f7113e04ac31281b9012a30d47a083db17da24ac00e80ad0fa204bc03e8db501862f449ed882b022a13446f485392a0e3aac47688c72659043e27b889f015a06e43e8812f1b6a221c44587b5021e0e4c61a826321fa3d0408a828b1d95043e27b889f0fa2221c3da8bd1111602b404b8db500a244b452b8fa917aa04e47a08489091616bc08788748273222c04c837d27ee01cc983853d0cfe22f44958ccd10a62392097c40316b230d41e78887200104ae03e801d114236d40504129a8863a9c5ab8ae68143173c44693db0b962244444889f09ee119c3e887b504121eac20c8ed1260e297a03ec63b16a64c7c2e7801d022e24d40dc8c0e807f0e5400f401d872a007c00e402f8092230a00fc1ed0c86091c806401d8c863574022849f005e00741ed8f410806151400f875909be047c0128eab118e2c6c5158b0f164a2bc459983810b6e18a41a18f8310fa178401f87470166003a00fc3db0c8616bc00f84f70fa2123c28f888d098a0db47fe882b1776044c31186db11d63c34956401f9d56231c03e8b1b161e2ccc5968343003d00fe463838d1596095c599401f8b6e3ca200ec395007e00742778128803b0e5401f8c7706fe007400f86430c4204ac050812986a20dda050c4d10a42156c4dd8376807f007c03a8045072a00fc12280a10e9e4e02050c3510de500fe10e801d003e357424f802f008a0e5408c834f0472082c104820f014204a4097803f09ce13cc09c88d30e1e11440e183ce807f479c36d8643023204e40a4814b007e16bca5a414b8b5e147a0a4c4c51e7e4ab43b3942311d504e6984834a825f190c27b889f25424cc450c8893022623f43874129869e0e541bc40a1841608e400e8643014222740a540a1803a007c039802f0c86011408c80a110fe3a4c549861b037e139c27b84f311a6005c22783ce8143127c1a7801d003e01cc0178d5d008a0e547648129113e512c1eb812e803b007c039802f093e357402283950b6a220c44488910b9e0ddc11c820b014200740f089b12896139c27b83d726aa1a0a00ec20b00e604e40a284570226311c00e81ca828b247c9fd891a8273082410580730252512c1eb812f09ee492a097c11913dd04a632181190226311c31184e709ee234a050c5cf0412082c44888891106223408c812f014204a40e48c470936125c42c8ffd13dd04a6a2583d7025104be2e788911112220c446811903c2512c1eb8129014302841a541298e1e4cc44f7401f872a007c44885cf06ee08d4945401f805e190c1ca814904d604a40f3801f03c21c3c78f812f02724d64310401f83ce04a4017826b0c860e540d081450c4203dc442887f18ee01dc17082db046a125c47f81c9003e0c1438741a183ce04a4017814904d6127c6ae86cf0c8601141ca81130e1e3c7c2c585990256147c1bf830900ee0c640d0916309aa4daa184c39506fe0b848cf886e860b0f5c97141e78252127c017814904d6190c02283950aea0f24311861b06f20ddc945887f01ee04ac10e82db048206fc29291e707ae131479f92ad0ece4ca2094c02f029209ac3218045072a139c27b84ef09e60c1419281e700ee04a430f9359061231da094c129258608d41bf4325872a046447f916311a60c940898017089e0cb424b4325828a187c07b92df18ed0c161ca870f0c2e07840e48145092e03dca60426b872a0c141a5845506f6079c03b832504d50dee1a58455072a247c24d4319919e0912182c89d0c86052e702836f06310526321814903ce078403b814b060a381418cc4f312350c160f38077072a0d2c192845504d7247c24c414b83c200bc022839502321f443ee833302961264135870f002e26c422784e711a509ae32184f313620c14174939a82970ccc3ee87d11aba1eec01781e103ce190c02283950232121c0a589b10db60c1416d8f3f063245cc1a6826a86330d0c7728c0510f90c161bf8c7702521882135c3d1079e21fc0df8620829721543ee87d109ce13cc46980171d6e0acc13583188293190c1ca830509de13cc28888ff0292052c08980f7002e01dc1928235092e128442e92ae860b1eec017849f1aba190c0228395060a15d470283c90c46186c083837906ee4a2c43f80f705b60b840df849707ae10ac9c3838a860b0e5408c86db007e0d2c22a8474807f11d421588ef163a)))) (q (q (q (ReplayFast.packedGroup 6 0x21641044c4b80b2312a63bc2db1399315642e876698970c149e743a3969602421cec8990cae1f9c5658e5111320e8ca768bb5073a2b7c2e192a9245e2cca5edc8990c7a39442178637293a2f6a09fc7e10b9604fc3a69304824f049c86f430d861a38aa620c5c324924c6a2e6c74f0b9a227464a44b78e9e12dc3bf4c3d869e44c2617c81d28ad308e06d80e31481241e1828a509207241c48188430281051e07792c3028d30866da889f09ee1c1470c4bfb8d9a327a365c6cb1cca1ae445a91f723d641e24f0c4e1252e22340934995a12e30ca498c88d0bf122863f585af0a5113d60278399207238a218fc263134109e627a9448824b228458e843d00d6049447788ed08e211bc46081b310560e3c1c5824d04f2095c1398879162e1d9444f8a4f1629049621e831f142e469416688ef036601ac197826b12e20494104492f8b122c5a092c4711a420e3c1c5853704ee0d1c2f1812501c922863888b1d11421b6c4858f2308762c5c476882b0b11228658e88ef065e2c7450b919702ed1f8e1fa91bf11890e863e8883d014a48fa1cdc42d15cd0e5e1cb8ad507422b041cd8b151b622c6c3f192f2872f015c45087e7072d228657b87e711422c5c6d88b1b00ae245c48c8b1311322fec5558c7510ae1922450cdb10a0e2c6a3f1c39b0742015c5608b15122e1efc7cf405780ae46a458945019b6e2c5a02bc501160a226462981dd1142015c58d87e315aa2bdc50b8bd305991f8e0ee88a100ae2c6c2838b1707422b041cd8d9916291406450805703ba2c6c2ea87111d560e6c58a83a11582470457b8d0115aa04746cc8b1687430e844508056874314041d08eab1232077458d8899142e1fa44978d7d15aa190445685f715ed140644c850113c11f6e0fb83248a0322642808c6d15a9140650b9009163624c457b85f70a010e9644c83a529d90e868b288a10742015c58d43a198420e8446383f315ed0e6e7ce839b12622bda1cdcf9d0736140648b81dc8737119c44c8bd30736140456a8f6b11da1646126882b149d0e6e3ed859107362b0458b8d49184516464ca85910fc5308e6118ad49853299c6e74c2388ce2f4c95449959b62239c5558b1b160a1db456a811d0fc72c5c2338bd317950e6e6d88b1b142e0e6c2fb8ad487371f8c1cd899498270c945284c0f869a3f920a1c1e31c02050a604c9f904113016601929297ff300c95b4bdd9ffa36d45f187d1107e4c52063c0c725952f5641088e497a31f74a194bb18c9a222444387e121bd2eae5e78308974f16548c049b580c626d25cac651073a2d3a5c5c9bf04112e268af870e83bf1f940ef4b878fca41dc0efc7a917b2077a255c4ab01e905be385816e96ef170c8384b6580ea49d25a5c34f0eaa224a3d0c89f0f422d2a5b1ca931e2d2d8604885f8969f03ec61e922901e92d2e93e88929687170ca034b3da55e4ff254ec0fb0732193c027927923ae051a538c6cb104213749e9493b96461b6c36f8cd11abe2c62452c0fb073208fc49d44e389c629c2149c4e10ada1594149901e885f2264452892f1cbe10ba170c07102da0b845d24a9981fa1ee4a0c8076952b223490480f495271b2c8694a91910e4a5a544ce65150b0b9c0e3c7dd203d03360e380cc950311c4165878494fb18d484f4a7995aa03545734a778c662c9253ac74f0ea203b2538c81d0f1129b66208a2e94d308c43554a658312125a530c80d02e5297e59c8b2f25322cd252ece9f17112966251809094ab036443e415b911622240ad4a519026204410446718ce219b43938691048d0c3e00b8069061e1722526c1d703a23ef41044a49910a269411f8c6f260e53243994a4786f60c22522c3f11bd5256e33586691dca256a520c3250411087e1828208819720245a84025804a032a020c0250082087a51ec041169d1d76020875c9473010479a4a33804a01047dd4a19804a010476f4a1180822ec2499c025008224ca506c025008234ea455c025008222aa2c7c0250082163a4fdc025008249324fcc041004a539a4f7c041004a2d924f3c0250082536a4d5c025008226aa0bec041004a05f225dc0410975277e0128041210d248e0208922937701040128e0e93630094020912e92b7010489c4959808200947454173808205ca116c0410459255e01280411fd5252e0208ba69293009469a400f804a003a112c041044917de02080250bed25160128c54928301048b6493d80823542493c02500823a82191c0250645246e012914a9217010401289de82ef0094020817691fb010401293c8887f010421f48d3808200947a348cf804a01047a542cd80820094166485d804a451a42cc02500823a9242ac04123c91eae02091e28f0b010453b4777808200948224727804a3e6a379c02520291a0e0128041141919fe01280411421185e02080250eed180e01286028be301042f8458b808243a22adc0251fdd14de0128f868a2301047d944d1808200947aa44c1804a01047e844a1804a0104828449f804a01044fc4497808240ba1f2c02500820f92248c025209d122e01280411e6d121e012894488eb009449e437f804a01047b3437b804a2502192c02516c10c66012804116950c26012804112150c1602080251c710b6e012804112950a2e012804112b102260128041011109ae020894884c701044ad40638082018a123c04112ad) (ReplayFast.packedGroup 6 0x9d63ac88bf242509663a3837a83ff2c5c19d825903fe0fe4846836283ff2c7419d8fe929f236ac2ea8a171952096c0ff83190eba3f9c1f241ff95ee32a41c38a17072e2c6458e8d7715820cec7f494f91b5639dc6988c5110ee09d4589842b03fe1844555438784b6093450b839716322c746bb8ac129f20cec57b8dab0baa1e3c3c688ed10fa0a841c387ab0a6e22bc55581211a622612654ca17163a0cec7f494f91b56097c69d8ca90b02320a69dc5d5060a0c6414582090eba25ec4618fe70aae38b40864259872e2c6458e833b1fd253e457b8b170c5a34ec56087c104ae0964182894d1332012c8444d3b872e2c6458e94f906763fa43148933085618b45558611162534d600e8aaa8ebf13243af802510f9345658a8043165d34462f2935701c909d61c3820511de3144260890a83ff0cec0708eff0bc6048c13a81fe811b1f2c3a6889b0bfe34e404681c51a134f6c683c4f70b9e189267cc3cf07a621fc66d4ced8f961d345a14ce59e7627c41eb4cdb94960ae2631c74d225a1ebc3da82392406403c2b58cda96c31d447fc4a6b81ea17d42fc84dd01e601da4f0c0f516c10f36a6983cc8c9b0cd424c89d922f206ec5dd452d9162498c48891f110cd149644d8a4e8923014444c87e114d62ec432684e11f1a14941d385c309de14b494143a598de0852137c7e9074909b673587171186231c248855310a9085632789e0842733945778bfb1cca0b8c173826d15fe10b490a8c3916622b74631884515fe501456491d104de08541098e3698c721b43f592a9159109b673282e3242a33945fd826d19da005c6ac81c91bfe318c598874314a9318e2da889d18c533b62158add108a21b43f587d115924aa45984ce5a3de47b209bc89d27f604dc00b834b28cd0eae41e87c71edd040e207834d0a2a040c983819304160eaa46dd20d0086006c207834d1ae2145446d8103260e0e6433a4cdf89ee52f2551c81b1e861f1c120927e8017419c5864001801600045514bbd977a1c9a5e4c25d086a0e223aec75d0d321a54509820e8ebb285c58286a7041d069621b81a508dd194e58286a90d4e285c43e875d118907fe35486a70bca0d9c1b2865303fe0fe45e48246941310e46288f2312fa2dd44ebc309068e25e4086497d84ae0e3a013c02700560a1248ccaab15ce110c1a1900512651de653a928089070cec1b2809d1a3e321412380b313ad11f621c903b17ed090e121901e88ef010c229845508ae11dc5769211002e07ac24185ab06864e946378f3f08fa1de49dd887c8ef3247488f447d88ee07ac22a8457002e16ac24193a5193e2ccc48c8c6f165224744218b3119be11fc23c935f06ee2b6c6279109158d11de22a8457002e16ac908891d0e661cd423b863308f911de22a8457002e11dc03293a488fb010c22a8457002e16ac48e92110e66210c478925f16661cd466f845315da28244be856d15b61b5c983819d06f220a423e877910e5337e442888b1f692826585845508ae005c2d5891d24221cd431387331086114c5768043162e21c4967847727862ccc4be8adb144a034c50493591f6925f61ac865512f933061998bf094e30cec86c49958b66191c49486c30e6e05c49fc899503d6471403b8efd14e10f2e2d98647264248445eb8735066607941e5801699771f7427086470b6632c4294823d00a132c63ee84e10c8e16cc879831325e931ae29786930cd12df61cf8e24939f16cc80688f191e2398a3f6c33527c91f9e0f686c30c9627d49fc8e4513291dc63de8ead00de2eb232bcc49158d11860ee91a90cae023c23085c30ee111860ee91a90cae023c2308771a93a368c5fb4461a3521fb432b835908c250cc33bc08116a911860ee88bf1132438416b83550cee10ac96684610ee231aca424771802e1c3c30f9177015a17e42fd89cf2041195e8d48359011e226445f8af915ea193468581dd0fce195c8708cbb0ee11f9e1ac808f15ea19343f38afd05be2bec6858abd0f7e32c23b8c359011e2bd432687e705be309a33bc5c30ee217e42fd86770ad21b540c98b7c85bf170c27082df280d32ee2e186891b2a41d42fc88bb20b1027e351809e9963521c0ee4cafa29a43341824c9d989a0552047d1a9011d2f1601680290bcd023e728808e96ff25dc36e86e10632043486c44ad922e226445c813727f60d2c2564aa3936a133a3eac4c51d451f2605a817902a904760708a18811f19047c6811d011e07742ea949d072e1c1e36f948885f71cec6c9408f811e0bec3a687d511323e7427b8d390f921ed4427920285f71f54047811d0baa52dc3838397027f020474c408f811e0d6409f811d11322e3c8c4408f827e175404787ed178a0e5c44c8657023a077434f87570dbe2a8c6d38ad0827f04740ee85d511322dfc5c782fb193a04fc7118396993b22645c7875715a10bee08e85d50d3e04fc1cb85b705f64f823f7c7ef11d5314e6578dfb09be3d0208ec5d50fce190472f8c5315ae04740ee91c1190f2be421c946b11d9314e3f386411cbe07748e08bdb95f2286c2fb447b82120f7c1f08956873b36c402bc05729660e7459280571ca21b6c23d8f0e873b0e747288b3b17ee2c021ced4d700af0e74a4e8e51161e015c2db8b33179a0cec32087e711322b7c6468d4917b510be8a6830106310e761ce88990c9a314c3f3842e9903)) (q (ReplayFast.packedGroup 6 0x6ac3a189630f2a2c7441587f5123e0504484435b84723ee2168c4f7049a139c58b81ab12a50a5e20c8c2b122a4c8a0d5c39716322c5c3de87c112322c520abc903162d049636686ca80930e5c58c8b1500923b9a090c1cf02160482041d38122d501060408eee806f16cc31d92d0800f001c57b871100822b540d58439006e2c6c8948ae721fe0d0c60a4037800e2bdc01b85d500822b540ab81ab0872469414b83f518a22fdc4738711142e04941978209041e2ff44cd86eb0106180214bc46f118a11b44638ead0eba1bca0d5cb1d26762c6c2d98b1d123a001c57b863b0e8e0a5a0abc00715ee189c2d98157163606ac58e8747123a0a5e8aa860515cd06ae01b83971632001c57b862d15560d6c388843911da2fdc4158589162e3c8c499806b036611c44be838f06362b04126839914f5055e313835b267633bc8948b1d1d263fcc5734015885a0f7419d8d231a6e393c1b280150782036c0d5815710fa26042dc837a8083010458d80070e4a2bda020c00715ee0fcc19d80370baa340446286a90d4e469c6df85d905a201043294037960a001c57b8851162e00dc6568b1c806f0d6c0b88b1b0b66191c48e911f17ae1cd434488f9108a210c01b81bb1cda53f414b88c291f30d6c48e87350d12001c57b89090376231c96883e307e62b9c56a834d01f650c48e78870915f03d492d8a6a90d31f9492848639b6a2c12428c85116090e862d9891d074121461ad8db4904303d492d89e08e4b09cc8948ae686b7001c57b86f923422c720acc39716321f0c3de8ac124da2c5a003c007072e2c640ac8ad50e22285c49a8725101221443648b1b10d21a244108733205207944318c6f17762c5479f88c50eca2c5c7cc893923b629941ad91669043001c36d8821163a21149084821800e20ac47546c990a2214c49a8821193e300c36481eb093a1ccc18b81c90b32005a434cdc90e49218e3928007072e2c640f581e518de2eec497472590c61a243928b1b1a5216cc49a815915aa22bc43490f30666230c43a87dd010122be2d9800710564eac32a95030db623ac58e4869960a0e5c58c8ac10b662aac02888af1b3e18b42f4887b098a369431d852904521f7458a48638e4a2c6c0ac8ad500fe2b9c2d98935000e20ac31d874718761cb2392c15915aa16cc49a872511ca4c2c1ed840915562654573904316091c966948ac10b6624d4731833310ea1eec3ee87d1162a2c5c39d8d1b000d1b1e19a8c7a8bbf3d6c802810903c1152e19d8fe8800f1b1c49a8007091b16cc3ee886a85f323b417c854a800f123458d8007126a177c3638c6f03d61274431832d1012230c34481ad0e651b1e58a86c7091a2c6c0ac8ad522124bcc56046c7872e2c643e187248bbf16cc1ed85df10121b1a392d10915811b1e24688c51635177e1ed848d163624d40ac8ad50e22285c43588710f760cd456088c700fe2b9c8fd88c50a8a1f7458a822921de3f041b588f90ece177c24b448d891a2c5440d87dd1c0d1236003848d126a1b1c5c588690e4a218c24e4b8b8d8e24d400383971632056456a88f111ca202464f81eb0e7a127419a916115811b1e49a815915aa0f6c2048c0315ce16c44108871066a2fd4560448d926a2e2c60186c70b622084399848d10e12e2e49a8b8b10d2327c4318e9690d316c449a8e07180a21a43954b8b926a23c44729029193d152e40088030e92152c2be8b8b0a69001e0038b1d0856056456a871111da0cec60ad0ab1d7e24ca227c44f1829001e2298ae7000e22c4490941e800f056456a800716352a7603f8ae682b324d41cb8b1902b22c7454e8ac119522c5c3e082571a1e1be473e89089a1f10ac2298c6515cd32a649a8159163a20f437f88a7110e32a419680dd294932a60ac8b1d0dfe329441e89351a1d329649a85ab0b62005c7a0940108aa0cb49b24a9d926a05640fa8b1c930b4df4291492f962a1ef458b4485872e2c643e087c3162e33b458a4159926a0e5c58c8159105623ac4768b570db610ac573840313062b0424287c1125e2c5c42990951775260e19a8393093124be3dd8403069a24d44c288bf072e2c6456087c10f862c5c58a801d0b662eec3a68ca500a207949c0878128f2120439986d7047221960b08cf8890b05644c2848510ca2b02242c393090921960ac882b11d61b6c49a85b310ca079470f4865977614020acc92f195216cc4c28a9d0e2235044c18865069a0ec4555893508ce21cc9778809118623140ac8b151cae1f1c2808ac082b306241ac8a171a9e0874167894107fa468c4d1887710f21d0439f8c79064a0564084936d0181353e5d687d1162d35061ed8f41118a16c440492ee9a7720541074ca9866a2b041968a9d035a16242804a9d872e2c6454e833515821f043e18b171a722c5254ec7bb1cf524be22588ef0db623b44158bcb125d229e44d8921114e504c7da8847002d267e1c98c52930b2c6c677912923aa2b9c7c5814b162d24662f58ac090cb2b9c7d2891889af03d426b89e086eb08c41ba80f50bf10a0e0f6864b13ea3d041414485905612123c7c04509eb193c27a8a9c8f1b08fc3bc88648e8f0ec458e8cc7123a04da308c4370631076e0ed834507110e1e0c2894084e70f7419e8be1085a069468b83651c9e34fc04e846d002609cc059811b070d0f962a9820e870f0434190899f12f5) (ReplayFast.packedGroup 6 0x5662f085e910ee16ec072897104d60b3c169876881d3001c5d082751185012e01a804b08d60a12024c39716321d641688ad5000e00e457b85c309fa2c6c1a780e915821f0c28780fb02b20f6c1f18ae7069a01241be8b17043a091481a8b651ac9056627e8b1b0eb20562287c4fd16361d64555815900722bdc27e8b1b072e2c640038b1301d22b040ec87e30f860d3c1688ad50baa285c1ed83e307ee2b9c1a68049162e1cec28786a31182091c5d68763136608741be8a590999143e31781d90fc6371c9e6871f00c615dca4a450181f61472074c4fd16360b440744049963a170c27e8b1b05a22b543ac834d16da309c0248dad1acd03a61388ad50baa0e5c58c8759000e2c4c01c8af7142e1e3c555862f03b21f8c61386a50d46091c029896f01d10d3e58e839716320d3c24287bd15822c5c3aa88a8869f1d642e184fd24260b4456a834f03ee2c6c1cb8007162600e450b88c3013e1a2435291af1dce1e9c46284c5059e17f411680fb04e20eba27ecb1d05a2498c56a42d1810a2c6c01c8af704e6331c1688b1c88ab1d3c3ce42d180722bdc13981c995ce244409b414586820dea042c03915ee34041f98145162e351c3448743162a021401c8af707e60cec5c1887c828b00e457b83f3117e05140acd213118905166768085917e001c01c8af71d56340201cc03915aa051458b81c916360b4403f8085163a331c6bc408580722b542a580071626072458d8145162e0b440ac803915aa3b1c50b809f076e018c4e6820f08a60214372917e88a70f94371831887cb079c47542d18db6001c0e48b1b028a2c5c01c8ad51626285c03f8ae719d62c742c788ea8393051458b82d108aa2c7422980070a0213f40e48ee515ce3d641f244fd828a2c5c1688455113e001c38784fd1c5d14060a28b1705a211541cb8b1900722b540038b1512561cf4280870f1776143c5608edd22c1143e19a87d31ad114064958145162e0b4422a8b1d08a6140419a8fbf08123b945734501828a2c5c1688455072e2c6401c8ad5000e2b047b0916115ce202445a84091d663b4a22ad0cf06950b460a28b1705a22c7422980071dca2b9c45a88ef085630cc1f24453828a2c5c36d8db5028a2c5c36d82d1163a2c141cb8b1900722b540a28b170db605640038b130dc61b9450b833b1fd20c64184897908a621dc3a5874928c2130423a80db299e0b3c1b24453932600e456a833b160a001c58986e30dca1b6c50b803310fa16d42dc855b08a60464086838b04be23a49ef4453960a051458b889f00722b545558c0d1dfe041c0fc825e85a322c448a90cf1136324c9ca4159800e2c4c1cb8b190c52218a0a2c159028a10ac2298bcb163905160a28b1b05a2056400383e5a76a24ac20488b50a2a182c64492b5042d0b460a28b1b02b222d46194159872e2c640038b1302b22c543de803915aa2b9c19e814516360b4458e91d500f90ee6376828b13b505660ac814516360c9e458807c82b305640a28b1b00722b9c3c580071ec21f94495881b066a4ed403c905b19460c5c6018077294e2392168c82d0e8621f43ca8c49088a111c6988bab278905665738145163600e4003815920ed0a5e61988871efd07fe458891517d1056673281df0836209c6dc8f60828b00e456a8a9d072e001c58c803915aa2c4c50b8157163a3b1c6988145162a43bc75789ee828b0514582815920ed06ae28792c282b3055c58e800716261a240ac86e30dca00e456a8a171d8e230c64d890682b3055c0a28b0500722b5458e800716263abc1cb800716262c6450b81590c5e2aac1cb800716322c4c50b8ec71186231c698880907f208544f78b1482b339ac46188c71a620c0438b83f907ca0c620a2c14502af22e403e41458f1600e456a846703fd04a6201834d06fa0de41c982448207204c845410190b22d5a03ec89d123e01f41a58845219501f648f889d21b6051201cc039000e0e5c58c801d00fa0e4c2f581011636106449583b91e622762080c8bf000e040a03ec039000e040403e8b1b0207012461384c50d1241d4755407d958200e40ac800702062b9c03e8db702523d8c58b882b049a499203ec92b072e2c6458e829723aa227403e834b02ad0406560803902b2001c0808b1b02064104573888710fe47545378500820300e408087dd158205640038b13117e06ac58b87431b6e346412b8b1d1056343c44e891f120a2424a1986db0fea3aac38b832d247906ae1cb8b190fba001c44f807d216e2dac3a68ced163a318c415883f0f6a29bca3c93811d561ecc094830d0c26113c1e7403982b2001c589839716321eec0d5889f00722c6c1688ac1090a1f0c5828b150f322dac3a688091f550b460ac81ab113e00e458d80070726314c58a8c271a8e3aac1ed8d6117b904060038b13072e2c643178d34807306ac003810315ce040441e80391639040649581ab0f760e5c58c8b6b0da6040458a82650f862b02080c6d30f5e221c3aa810104d1040e49588b50c1630cc0814297812e001c58e91d5113a115414b4159864e2c742c482d109ce05644b1856682b306ac44f8841149e056458a456789ee2c5a193c589012e001c473889d08aa0c9c8ea8297922a0a5c1858904864f162422a84e709ee2c5c0d5874312a61e5412b882b065a247c5608079072653a42b383268b13139c27984f7162e))) (q (q (ReplayFast.packedGroup 6 0x2c4c19d809d1a3e152c44f88ed105631445228c8b04e62b9c45a8a170232122c00480bd098221f458287390c7231021cdc30507be39ac2a88208850b00e40248bd3000e2c4c01c8af70092322c1428aab04e623bc4768c5108020e6c58d440180722bdc0038b1303b20e5c58c862f0092285c82683f508e20bd41efc8fd237a2d6a1cdc03915ee001c58981d9072e2c643178359117e11c423789f90596268c4e3840100be062482a428584e62b9c1a683590092239c1cb8007162600e457b811917a60a1445f88b5081e0e6c2e187450a02370c33a8ac114f2486c03d92cd253a2e246458a09162e18e444f8b4b17be187a1cdc397163200e457b82730092001c5898a17160a18a46458bf711da31441cd838f0bc61a8438a869d150211f21c7c38f12d60f7c07281851bd50f7e05b8fc6871f2594182907305fe0e3a1cdc87b07350f0e31485e3293e0e6e2dd848a850b0e5c58c803915ee01245e980071626285c58d8285160a3aac31494d3118e0fd41a7cc5113cd0a160038b1300722bdc0248bd3163609cc573834d142e03ec93d92730d1215a48b592f10a020874560848511de231c1fa8ff5013e23f2139c3971632001c589804904e618bc30a4273869e00e457b8285163601246fc827307361852161c4330de611ac626820f05860f0a1cdc82b00722bdc219800716260764238871f0636167440d87dd10dd09ce1cb8b19009200e457b8007162609cc7bb8df9069e534c5828433142e2c541cd81d9206611c41ef83e105ea27e41048999099646f419087c311ed0e6e30a804884e70d3c1428b1b000e2c4c02494d304e62c5430a8007072e2c6401c8af716263ddc36d8df90866285c0ec903308e20f7c1f089f904124f347ca427380722bdc13981c915a90d3e01c8af7009210cc477803915ee0e5c58c800716260b441f083df0d1210cc50b86db0dca1b8c38a8df908e20bd44fc8319041214442ac8555160a41dc58a91db1f290b46219903b1eed01861f1904d11dd01261688ad500c22b9c1a6804880c3018458d8285800e2c4c01c8af7142e0f8c46280bb0ab230da024c049050a2c746638e3680930a140308b1b072e2c641688ad500922c5458e8007162600e457b8a17160a3aac31491a5186e231c4618ae7198e0f6c1fa834d0736034c61e837906fa08fc1d78119069e17842ab824712de03942e680b087370e5c58c8007162618a42f1834f913a376a142c06116360e5c58c8049162a0b4456a8007162600e457b8a17110e223c3a68b17050a2c147558629234a30dc46388c315ce0f6c4a58a5112a20d3c0698a75289a527c2f18dd10a6e10ac973434f872e2c6456a803906f20df410e823f15820ebc3e0825702323cba142c88f111a0e5c0038b1300722bdc3dc8285155631d457382890bfa1a2446383db1bd90a263dc877527190a16327901c80c30b4456a8049162a018457382851e2e15141ed8007162600e457b8a1701770d0c2168d3f077e0f04237846d058602ec52642859b1a2c720e4c79320ed01b63a681a70f960a2489b4061963a0b4456a8049053e2c52024c0610092001c3ac8b1b1d56309a030c049160a0e5c58c8007162600e457b80611556076431482d115aa22fc036834d15ce10b47278d3f08de11c4178810b0392369c38f82758aee0ee2036c007162600e457b8061155607641688ad500da0f6c207839b08dd01b658e8397163201b43de87c3162e2b0441e8b411bfd01b658e806d101235c2036d1d500920b4456a806d1639056643b915c80db001c488920d0a2a4c1c10e8df280c3001c5898049160a0b4456a8b1d00c201b44668b1b23aa056457382459222236a0acc06100922c140038b1302b200e457b8a17068610b469f846f08da0f041df80bb0586355c5264159872e2c643de87c304e901b658e82d115aa056439e806c82b320242a2881516363c5c6b8406d963a01245828061000e2c4c01c8af702b2227403685b90b7621ec08c82d115aa285c122846f1d5a07447eb8246848b046401c8af7142e06942168ae7048a091c4bc837b021a0e3412d824f04eb2c5c0888ac080db0e5c58c8007162618a401c8af7234a075c78e8b1b08de1b6c215806c82b301241cb8b19000e2c4c01c8af7160a18a4030811905a22b5458e8a171e5a21f41a18033068a2b9c0ac8435048a03a40eb8f1d0d424d5c38f84c908ea180a122c809102e2c6c2078d7082b318a4796846f1d5a075c074c247136225bc6884061809203a458d91d507b62c740ac806083932c7458d91d507b60566344891111c101860038b1300922c141cb8b1905a22b540748b1b07b604643148b1d142e07240ac80610a8a3cb426585bb0bd22274072896b12de14dc4d381f708022c140038b13072e2c6431485e901a616d41228351258645c428e8c59043a2b0481a8b1683930f6c1cb8b19000e2c4c582862900722bdc1f081851e3a2b9c2f186db069a16d444e912b0c860dbc30d84f3002d056601c8af7000e2c4c0248b05072e2c641688ad501d20f6c08c8629163a285c0ac84c903921e14123820912de2f3c13a80e5016634fa13ac00716262c141cb8b190c521d6450b85e30b6a14dc44e81f7048a0d4407692c30a3a31645608b1723ce32da122c6430b6a00e457b84ef0c42041c69f41c980722bdc02480e91636475458e83df0391) (ReplayFast.packedGroup 6 0x4b0c5b340eba58603aa02bc0571f61084e02b82128017015c005465180ae297a324c0571275191602b8a548c83015c9a740d980ae036231ec057147918de02b90648c43015c4c7461380ae2402305c0570e05181602b8b9a8c03015c89d45db80ae50122d6c0572839165602b939c8b1f015c99b458980ae370a2b6c05719a10ebe02b83ae8acf015c564455580ae2c8a2a4c057144d148e02b8afe875b015c1d6451580ae24da287c057166d141e02b8b0c89fb015c56e44ad80ae2aca250c0571661124602b8b2a835f08c49a340bf8cd219bc0d780be88c32b7c3478ad6884b075c38c43a78b7e16dc19d8dbf04461c9c4ce8baf03ae07644a4439d96422ccc34793e286d32bc49808b2c821f015c08740438086001c9bb8bef15d20da456b430390fa3e0c5ba85bf064a262a17bc7bd23b61cec3b2833b22c2088c115887d1f062f242df872708ea26044ce824706421a349e685491a5e2dfc0aa866c82cb059493d42d796662cb439d8d4285672bac7af8ac485270204250428d9e7e2002137c5ad0a4503ae07580d08487247439941dd94421df44228016839718b42f085e301be26c20dfc40b056647320b2d2730ad214046b7927722d61092054cb3b116a30cc5818ab7145e02a459781bf15c20cec451816501a603e48a2836714020d9464f8acd043a0f6c1f88c7d11c6001c7328285054a1cf443e85bf0e4e1004123880d1009059655b8e5502ca134c1aa4165956e39542698b3b156e2ddc0928e55098a1b340df80a92252170c96180d117c6059459a9343222d06fe0548b2f2252114c1a6927b24e6103c28086b9098a4b5c786821d256102a640d821480af394402b80a90c92226432088ad191a46a47b0408f919e086202bcdb100ae023c0df80a90c92077468580a90c9206fc8d48f611b62015c04780a90c9206fc0e581dd80fe2b4a0e5c1dd015243820dfc89913ee06fa0e1c043000d06fe3ab81bf1b6212440e141bf839606fc054864904862bf45588db118ea015a121c243039646a405486491132010c97f8db118da015c040910506860e2477792a6848736c40e18d0b015207740df80070dbe3baa066c3510aea13bc0668bc6843319c4346866c8387015c04791a9015219249a8904a837f46a457c81c3158602a432481bf14c62c820dfc1c31e0a06fc08c83a7039736c417b41c3873a46a4054808f160e18dc3f48e5f21c207720dfcdb100ae46a4556808f160e19440548649113201fc10c8ad682170d0c085838c827704ec2bc418fa202320a054c28d015212b40ee91c1258e47040df8637015236c402b84ad03ba063c146889903862bf40e582430f7618f46a4850f1c46001c45d91a12909090e1468db10152015c0df80811e7e0c0a0e1c4ad03ba20b48e081bf015236c402b8081031e0a3479f81c3048613f455e4243895a302c0ee41c3a3820a3425681dd171a23b20dfc0a91b62015c047828d095a063c79f8dcd16162afc6d98b08831f06fc146818f0c6e22645c78c1b095a50946c381dc837f063c80480570c6e0a3444c8b8f04de12b4230418fa352155424a8af50bb6001c58384ad1c460772054d1c1037e063c1468641015236c43ab8057011e2c2c569885708c102a674281bf031e176c003828d074e02a48d48057011e2c2c58388571c4207720dfc899204a063c0df88990bb632446d880571d56023c5698d0115e906fe44c86451771063e44c818f00421d3c26d81bf172a2fe43f08f70837f063c26d874f0b86226431b8e790bf647145d89200831f170c44c818f17623a7a0c7c5c3031e4d4c2c6418f831e0d5431b85c318be034404880f301de3da468e84e10fc236c45d89257037e51b4248881f10d106fe59f8b650daa0a4c2098242831f170c0c780c50b19063e0c785c311323a7c45d81bf2896070c62f428d8a2a0a3416b8507111a3114a6b8e948a2b42fc146450781520bde283805685af0a34a7b87d7051a48742b38f930ada42fc8788ced1b6a2f8c16b8887111e04e417b94ad26d61454a588e3f20421c844e0456d851a1f5c48b8f928acf4024146c28d0aab023c1ce428da9ae155445c88990f9e20f45cc891713d246c4518923f183221cc2ca828d0da51556a6b8af50bb6001c0ee94b31c462c1a297caf50d162be2186c30d24d60f3a209c56d0825145607a86371df5063e0c781931c7d143e79f8081163e2c8456184fd8f7e0c0a250ce99118a2b5c1f98af8890b00a4015836a88d71924577445383ba2ce2200c5330a5e29021efc73d13ca091c2cf880d0a5e20ec3ff4397805608ac1119105182e2bcc58183dd1b2e3ba40a98f8513f6167c46740e781ce21f439d8b3526ce305a073c5b70e4e16f42df899d08ea121c4b8839715e62c0c1ee8baf06ca07640eb80e6872f1b7c60b88eb26ce20dc21784a115c50a1619882ec84e7259c4df82af1c16200a042c20f2331001e1428ad5000e021458d404987e6340446286a50d46204c166820f191610ec2294039817a122a003c0390092001c5e988ec800f0124003882d162d001e024803917a6001a0fbca4503b2080c6428471020e0fbc17a85d1098207dc2e740078092001c589803915ee0a1456a88ef0db631446458a170676152c68f809d0632041c1398aab1b6a2c142e885110b6a2572139c049072e2c6401c8af7050a2b54659824d000e)) (q (ReplayFast.packedGroup 6 0x64645486b911c617140c8819b0c9215742fa881f0d0232fc31c889f0c4a3cec27d83a2903f53c422946498cfa4cd4003455d9bb233ec9c186808323114c29188a90d72238c2e285fd0bf2064423584330c9106464548dd90aba4cf434093d11e32064472046498b8a192447746c591521ae44718a9323ed181e3278c728b4f1d5498d457798921282296c1d703a2087a234c38b08af16542aa8c1708a50eae6d68bdc811f201c33482ad0b7a023a1c5c7590c02202445889110716141c99c8cf7042635d21c5c1c30eb216dc30089110e7a04dc322431b80d2337a153c0d70fc1089634488d9288d044e38f80350aee1b8463b40a3923a5292021c2a71136010c56b84b9159e247441e80a315a20e843e885b310ae21cc56f831b1e35010e153822501461f64021889b09ee0b543218c710226316431185cf0c0e0d2a089c10702260e3491394ae844b089415380430146226c0e184f7274221f42da85b715a649a4424818d097a531c32982d4844b070c15384fd0f9633b456987110d1608942db874d071617849d483810eb2010c7c28cc508ae19aa112c1c3054e33b4569868b0b6e1d3438887cb0716028c2f084c50086226c36d84f7023e1ed4321824d05aa0e340838d08808721ec05184fd15a20a9c50381c300862b4c1c086290d1602dc63082251bfe1b6c6e386690cd63c7438b80e50a6616744b583ab18f20c9456c8fd302a908960e1804315a61a2c0518ad10e2221e456f8e99186e0a4c404881110260892021c0a3054e1c4419c81c30a5a2b7c021829311721d3471b43038712096c0378302854f13f456d846915b21ef405181c3054e2b7c2d3808111861a2434a846115a612e477886471106431a153c1c301462b442348911116213f456d8ad90f7a281c362887b0b6e2b4c3ab8cf7159e0f6c009842d14c6393c12d83bf08da1c9c153899d06411e5e39088668d8b2b6c5e689110d8a04dc56746c58762219a2d3cadf26ee351a234cadb08d2169c4678901074a2b4a009c74300261e5a1d2c81f0d8a0e9240fccbb1962207c0e3490181462b7c9bb88f78a12070a467c5a7123a2b3c0518ad11036363450a82e314c62d4455c4719903636345448e1c8b4f028c0e185a71036363470e8e61033e01dc54286d08b4f028c0218ade88d32b6c3a180a315a2281c0e183b10e422b7c2d388091022204c4678ad311ee2b5c2308329118e0fdc528894b041e31e447c887b0e4e2f2412d8389086e11a418c86dd0e3123e66628bcd068e100405f48f78972236e4409296919f028c56883b103861b34112c6950b6e13f456b8329070200cc66285e1234a0892390c911026d1b3644e84b88b4f2b7c0e188c30d121a542308ad30972220c51d457387ea083a22bc0b5001d0e2e56b84fd0c522d0c56940a381462b5c0e1891f00fa04dc44388b110ce2b7c2308e99184e20240e1836d252e2b6c8338ad286532b5c27e87210c521b32051c0a303ea2ae2051c4fd01460ca449087c115b616cc052921124710ca60fa832902ae219a194cab9065210ac37c8a21247220ac9898ada8653070c1c4838b16ea09340838adb06a64e8443e85b70ae5028e37c84571c2a18ec6f185a709e6028c8d98328919b0cf41b248c18fa2173c24748bd84ca1c2245dc8a919dd22ce0f486b50e5d05f61a1817c801b1efc0064003867e000a431c63b10c502fe43d80be884b1a94212464d8fa61932066c6350199085e03882168f9f227c3e746d5916a3c9232cc6590da922b632c88bc8e1f196438746d78cb21b5a368c6590da11b3e32c944a8d0b196436745418cb2150229fc6590a7d150e32c8542800f1a14003467d8cfa001a340c681000d05ae0b580068d6f1adc00346bb8d76001a35fc6bf000d19e633c800682c7058c003416982d2001a33dc67b000d1ae635c80068a7314e400346bd8d7a001a382c705000d1bd637a80068de31bc400346ef8dde001a35ac6b5000d1ace35980068d631ac400346af8d5e001a380c701000d15862b080068b97172c00345c58b8a001a454c8b3000d226645d8006844b00a4519417d90f605f2013c027044900360068cb68c430e6431040038006248a431c91d13d5117e321845e85bf18d416f464d8726193242bc91d16bd033614080cc90a330847b9448f8222123a422c62d29b9085e0cf8216907718e44c448378fa2460a413d33f0a1d20563768d5481d7173c075422f8c8e08ba3bdc7df0ef5153e2a78eb4900716dc63547f580ea2ffa28fc0291845029e2ab80a680f7311c03d41498292147a2b2c5651f951d1620787448fd31d5490147e5805626ea3f1c92d1c1909263ec82488fc300b44d8422d805608b23ebc0751b05003e016800e875724441d542798fa209e2187c751061d1f3e3a9924883eb247c0fa47b3812e2a5a1c2c5c307091ebe4908d728f5b18d460342679106099a3cec74d1a251b1632786c48f1b1f2c873477d916238223bac3930f5912063e584808ebb3684287458d8b8616323abc8b923e514961cc878c826f22e409b4353907a1492092c353024917263a885c88e8f1d549ed4371913e0dc2392cc9f26bd14363a6850c884f109c235410591720412390ce9109f91c0e89f850e8ddb3c3422946eb947e1522343c687000d1b3610a8ad28d970854270864f202639e4637467190de21ac19685148ca7) (ReplayFast.packedGroup 6 0x5ac03349078952290c0c98ea7120d24160c884910946142c4048fad11ff24ec250436f810612b4251852310f60644248855510120dbc3ef88ff0a0e184c3b6869f09fa08fc6f3878882ef05dc5e548ff832212443ef880901b22454385c23f12d20a243c4436f83221244287836f0e16245247dc6bf120d1c2e04186130a0e0644287887b0922202411f80d90952198c3448b848a17020c19c81910922202406c833b117213f4285823f0e16143c3a284a9081e006c3319307248a51349fb80750ce51c2e19d84fd03221244285823f01b2070c041887b0aaa202434787df12d21e2426282890a0e184c2f0450b83220cec27e80d91172128c04181c30672124440483af0e16143c28585550d1e21ec43c85070c264de2385c745081e150e1bc8377289a019a285c5c30c6a138483a91491cf21e4c84280750cb10dbe06c87451229020e041850703220ade248880904290a7e45c80fb1c6e0a2472a408389460ce40c8849110121754482862706de070c44e80d9067613f4292829f0b9a1a143ee8923026e01cc0d5812d258630f43a880828357227415b8ddf0356223454f42b78b9a22e444e81c311f60d2c38585430a160adc2e4450b8b9e194c076931101a2058403b850b288101ce8b1946f11fe06ac039911c86df114c404819109221edc25084a3126d06ae2e7861f06de06aa3dbc74d0f96227c1838d3909ee1eda482c4a3067206442488555120a114c497850f12de1a2c45485cb034e25424c5c16b07b125be0c8890508a6128c248859512dd26262e581a692df21ec40485e1098a259671e83a2925f2414251852303221554404869f1a02114c24884fd125e254602b89498b2a23b249dc453126f16545e5492f9f5a08e41834905920a070c08c8549143102fe63c80be924722748e48c950fba3962482c1910922143c48a829f01b120661808c4a8cf71d349c0457780c6278c40c44a381b20cec27e81910922128c8718241072a100c19c83791cae26b49c0946e89470644248880901b20cec27e84a30aee19ec4918905047203d449749059012064424880d9067613f425185770f2619ec19c930708aa241432c492390122a42482c8090322124406c833b09fa128c2bb87930cf6119c2b48a95229202442fd8627120a24ba33dc6b70d7601dc1208e49056a4bc422a80908aef128c0c8849101b20cec27e88090cf6070c44c85c508a615dc2e288990db61a0433e87dd02c612dc737875102d515de0c883390922069c2bb467b8322124423380d9067613f4251867b101212a448285c3125d241628785550d1e0cec2a488b9124518f63dd87c71209128e19d84fd01b2119c2aa85491012141c309863d0952143c34f84a311722264491c66708a5128e19d84fd01b2202431e84a9032212442018923094624be19c855500fa069c22980571d4d128e2aa833b09fa06441a38345067212440e18453034e128462486db0dca1b8c5e586810892128a491c33b09fa100c89b85070aaa143c34f861310f62e12333c6df04d918f60c8849101b20cec27e84030cce18f489b85cf033a4fda490d3f71879199e45a8685113118f606c833b09fa100c404863d0cce143a31ec191067613f41a38345067212442aa88bf0d0a070c22981a70942312437286e3179610ac2248dd1094718f4a2684a3187a05aa48cc5fd122f1ee494b467b8c4e3ffc309438b8a5619f2155c16b0cf61d3c449419190121d6430082ab08d622d40c8838b12562edc48ac33b09f90e2e0c8833b0eb218041c582ab0b2a148c235845309fa20242aa8bcb1c4606fc25047c591da20d43e249078d7a01da033c067239924166db84a08f8b322c628831889d7025c023807a83231d643008191071620243e284a120ce24140c889070716114c3e280570942155427586e311e5092e4958eb3066a092c82d44eb8aaa13ac37288f289d7419c2a487ab0b72203464184eb137226f44c9855b05b614d41548b92920f1f145e684a08f8b064439e8ba90eb21804155846b071620240df87c5120b233c2ca41bf8b96227c45a84a9069a2d2c44986bf0d7a1d4c03b816b0fae06fca56881f0ba11f163ac86010716114c407880d0aaa2024467852309fa15244768c51120620d429687c50411240e645885911d9233e49587f8910724ac4c846c58fa2123a234c555095a1744101c10704050aae3ac81910716114c300880f101a1cf42aa880908d21b1436d856d0dbe1b943718883088613f42e5854905560efc46783e719010aae27e854905560c647e1820e9203114c7c584a0919f0f1c403814d0a561a1a441c4530ada199c2918433074613ee22985230866155436f85cb0dc61b942b686db0eb2227c5a5888306a213ec31281071c221f3e27d84a3113e1cf476d87cf0fa609a42b38d4305de3ac42dd863c9107172c2e88857913e172c449875316964b0c9b594ad0d02190435f86bd1e2e28dc03b46c587161b1240fc7050e02005a3fcc8a911be237435e8c028d8b3b9422942ad8e7a0ab4111825b040d199e4958bb688d30ec406c43c58d4244820c8c759032218041e285071866221c5ee8506878b1d64300850703220e2c234408f878a199c330808e878b0f143fc82ad043111a622984a1186622d4235856d203506463ac86010a0e0e2c22988090a4611a4362846b086606441d1cbcb0941))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11a0d3c7dd28f216cc19b4151808e20240d381510c020dbc49a85b3091a4c84421801703ca2f021b7c45302a2143c30081a701b211ac023880909fe1f1c16381a30a920dbc22183c7077e05ec0808a5089ff240423544db96ea159a0a8c1a7008e24d406c846b1012136c24887f910120544221845317d635c20a8c80f101a152440484ff078e0efc0bd815107b608246b8810108a513fe1b7832708a5136e4048047034e136c235923116ae114a26dd23108a620ac02b87c71c0d0dbe3f98b56834f069c27e846b06de01fc287436f808e2024494836f11521acc46e436f8336141c2db846b034e13f479e846b0a46069c27e83dd085a03643fb83be834f03640cd8507008e069c3008637175222ea0d3c46b0336141c40481a71f5a12843a1836f0386133e2db864486df148c250842d1796114a0d3c23f0ace08e4291846b0336141c02384cf1546143c1b7835107c6069c2848560899f176c29141a7808e052c0d3436f8f8e295a171c7df0e15086e2628e3c837b10ac24e849903da0eb20cdc0471012191c1b7860102e224a45ae86c3259644a42d988871112222c61f87370bf2066c23584dd09a606f41178c0513e207bca7f82dd05c6148c0778567043621d443887a30bb50dbe1d280468323238ca1a85fc810716dc33490bd0a66133c0bc89b4808f011c2298083008e114c1b7819109222024548807c86df011c229819104d220241b740eba4e6136c1a885c30c7249cc8be85690cb24c1c0c9823901d50dbe24881c30aaa0a1c287868f0aa50b861bc837d047e0eba143c8b1122238741098d8c84d3011c2298083838609a4041800a84d30644248874d008e114c44d880904d21f1c7d68353107a1dfc5b584ff05c221bc14394f284d30644248804708a62024055c50d0e9a226c3e38fad06a620f43bf823904d22dac5cf94c2808f06442488809008e1d3405584fd06de08e47c045878e9a1f1c905877e86df0644023849106de1d343e3919489470d3445a840f0952019c61781930da102ae023819109221f1c3a6808301560dbc251846b113e141c36985b50b6e226452b85868ce30d5444c801719e2292c4c5459d8db61c1440f87171776167433846d389221f1c3a6889f0aaa14f436f8a571132172c2c3c355112514f63f7887c894709f41b7c1910922011c25188090a7a10ac3e6874d088611ac3bf938109aa47ec1b7453d9a061242251c04703221244404850d09fa1f343a685230946227c3d8824d1965128e41584a2896f1f343a6884104ca0cac369886f09fe1dfa023c04700ae128e4738948879f1f7c44c887520b621b418b8311079e0f440b1888f19ea1dea204c5cb19a60aaa1b0c67902d6307c3a7948323ed0aae3ef86d5113200c40b1816b0e9e12dc3bf877b0ad219f2018c7df0d021a1c35f86bd096e14f401880770b0e08f6198816c808f20240c88491010602ac023800b094612843c98409183e1afc35e8077047a1fd415a8361055622044a342ab9132251c44782ab07a51e4e0c884910156011c28384a10946395c27e85550a1e204440985491b56083c5e58d311d5e112418c44a380ae2d5c235400b80161282023c4a10106011c2b388e70b2a2dd215bc89923ea237c35e91f6808f159c25082571aa60adc25087bb0106128c224844b085602ac28385550a92202402384fd0f26143c34f8ec514a234c41824793a0ce233a023c46708d6239c0558507032212442aa854910120d64201834d0f26241461e837d048221946078dd12082011c733850f0ce220442d7807702ea058c42a850890cb11ac43284a0920b0e541b9944d0f02221c5ac479388d60d3420184a101560644248855518fe0de43c9944d00ce219671088988f2751bc53a93808947159c5ba84a0856f159c25080831eb902ae041819109220adc25180ab08d633b4250850f0a1617ac2bbc07f09f9142e7ae8566815706442488ced01550dbe1aa87c70e9a0dbc3bd86d510c902ae15b81910922015c2bb88991012142c10a84e10fba4a5c0e386350b1a0144055888f0ea21ee43b6c44f1851142e25088090fbe142c1aa86d502d61d1644c85c511d62f2c36d842b0d020f4c35b91fa8dab1d447254577894238842aa450b8e9e136c3bf44a3856e064424884a312561b52251c4a3032241dc24844a388d60644248879311ce077c7b0436f8e9a1f344aa42b783220dbc15b84ac86df15dc287819109220dbc27e874508d6142c3c1852286df148c2aa88e706de1654642436f8aee1db423581910a4615540ec854906de128a3b6c523192e15522bbc1910922155440485770d121a3c2e2876d09fa138448c476d8a4615242fb45778322124440485538b1a4a5c3dc858f118d020e0c884911012020c48a89170b19142e67684a089470fbc1f8857686df20242a285530ab2204428788b523ee238c35c86df0e35020e04184ad0946148c2aa81d90322141c309836f09fa03848df850b0ab2155c2f4450b8aaa148c3b6887b0a9215dc350895c86df064424880830c26141c2aa887b10120dbc3a687c70efe131428592b90a1d142e43d85e10d1212a406c436f8a16114c2508bcb0a16114c02b81910922241412082390106184c283836f0946148c2aa84ad03b221ec19c8809085610cc23589070a1e145495c84c50fba0cdc3bf859d0b5e221c3a7922d22d6) (ReplayFast.packedGroup 6 0x17142ae85f88047498c01140cd910a033204dc0af1009008e45f8023023203ec3278281013614046b181c90cea049435c8e65095608d42fd84d301aa4b0c5f186c7182e02a481e40d5885603548824125a4f6008e01181c9024a399425586350bf6134c1a8867a824b008c53e40c78f7a2cba003c0071bb21a0204dc6c30c8e17e44448cee8047084435c80c701fa2a4c03b8bfb0756008c443888b116a234404d86112079026e1d5823b0fd60cc4142905b10da3c1c04d4023818e072410886890d720eac79f85ab004644140928b27145e2c0c55b8af3166a371c1a186e10dba21f47c285bf03c20e22092c3ab0561026e31a8091057e13bc04d809722ee1c3c311402397f617cc35c80fd152601dc31a85c3069a04940118b3d0b1202443f584ef0f5a16a429f801709863b4c4408dfc856318f49b9421181fa192443f907509a60d4454980770c6a208411a85c321e2162464f87eb06620a1410882b1053a145c282886f2172186a324cc9f11c5157645485c50c9215742fa46d390f619ba33dc37d046a19ea363cc87164d19ee1be823b0c81194e0ed87268c7b1b7c9b74611a20a305ca3590fe8c032cbc8ed8b348bb7135c03b412f99de04bc06345ab8b56498c22945c99bbe2a0c70245ab8b561b0c4948cef111218cc9b88e530b6643d22d5c5550b561ae471185228b5716ac29185c9116a15b477545c9a4f6170c2aa84391c462f2c34084a1015a2f8a2d5d1a10a45166650685978dc20c6221ac4350c21120e5228482813302645d345939b6a49a44248b408a4318d42e18b3f170e1a2402388c30a1d0eee43d83bb0cd512f627b863b113e21043e885b306e2063425e82670a4e194c02843d589420f540238521193e07ac364863b139d14861c88567253e054427e8dbd09210f562508593072201442d9892911ce011c73193bf11e20ccc41193ad10ea05443dd849107aa1ca4290884b06220bb410e8bac8a43124402385970a42131477343d58b66127492383d5002d164e3a1932f0fce141c0f686b30fc616dc1ca856f9b2613f22a9c26b13a914d63ef8c5689b31d343e5918489370204249c7990aa9120628783811649107e4028801106614d214dc7eb05350ffe1a8920f012103d6448920f01e90f5e3aa8e1687a3193c61f43a38d421a741ff826b13510926124809907450c5618a807882bf23ac0af871685d30cd464f892b07a10a8e02787eb172e0ba415143d1883a2df21e7c74d16d10f3636f868f07990c5615087eb066a0c54099883f04910e8e3f58335013616a4a89813286df024472985c905623aea1a4c89902d61a02187c889146904be20f812e834f25a40d3420b86922512038c07500e21b5a0dec6b10d6a01da0cdc1e5177505465298887126a16cc3ee938110ea225c6024149926a1b1a023c047101205440a4820b061e066c20187dd037a0c2e35886b529820dba0dec7dd126a22641e385b3091a21d418580170de20eb42c984930cfa458c2b0419b8416011c0a88149061e24d440484fd0676066c35886b523f601dc199836f0f8e1f7c250856704ae06f41c4436f926a352c43a844f0e55066e27e820b008e066c28383a306dd0f1e49a86f503ca450a1d6c5ab0de21cca1d1c1490386114c1d1844b089210ac27e820b008e054444c830f14a6143c49a854910120f6c1fd8a51060a15c41d681ed256a005c0b486f507a6224434043ad926a0f1c00b85db03ca0eb424d43c783860cb424c83ad096e0f3a1d1c04702a2082c18781491132294c28781c308a61b4c476436fa8ca4cbc256430f841605240a880471012180435988828417082c0a481c30b2a114c0a88047061e44a4287430f89fa148c2a482cc841705240e1859508a60544023880906de180410586b10d6a0e8c03b420b84162024023815102920dbc30081c30b2a114c8b584df12c9082e404804702a205241b78601069a22640e183c704160f4403d83d7259a0c3c0b1816b00ee14e42d884d90add082e1e38809008e05440a4836f0c020d3444c84811f5a38f4105806702c64a240b544818292070c47f43c79012011c0a8814906de070c300859508a60e8e1208fad07450dbe35984a8829305440a4850f2252011a137d2b5002d05260cd85070b6e05441d880470a92202404088130d2a0dbc22985530ace0f1c1378a5118f218f40a481e5058e23e4250415d88920c120a4c3c7008e066c0a8808106de114c2a985670c7a20240a482c702ba537c256415d926a16cc43a8333058e0464028848106aa19ec228874d23f601dc24d815d075a241461e8cf88293114c2b3863d126a05248fd92b5091a212c1eac63b197909be1b783c7008e154c040880902ea1c2c3d1807704de1f740a4c5b1126a21d4435832d275a005c2cc859707aa0522137c5b1126a07940f680510fba137c246887504de0cb42cb80168f4724d419987938b6637d2385c175008e0f1c49a808102a220243e382c703ca1c2c66080768e1719ec04046d3808e24d40408549101220ac02b87c7058e21b443581a3066616c442c807702ea29421e3c36f08a6066c28385490a460f1c36991a514a11b4e41a88aa8aa70dbc229808102a2011c2a488090fbe154c02b874d0a1a12dc5b484fd002e17dc29185db8fbe24d419a81e519422fc22a9c36f008e202469483c79292114a1b7c1510d9a)) (q (ReplayFast.packedGroup 6 0x1f0c80881111579089e113876488e32fdc224c1a508921b7c36384490dbe06940118af918161b7c58f86e90dce20d416d8309137a1e2c5838a1b0b6e1cf443e8025099214cc27684b28893008c26586e30dca112479f8471141e2bd457d8afd105a1ef464c82bb0a2f1eac88744718892132c011850118163cfc536942311d218a437286e3106a216418c896b133211c2280cdcd181511262e584cb0dca1b8c36d80230a02283c57a8afb0a2e2b442ae88ed0e7a112419d828b05b60c6443e897b138a16e42ad8d33044628041008eff20e60e322aecad10db623a48888d1e8a2f172c0df850515c5140626586db0046140428b8c0b16122b6450f86e50dc61b6c474883503ee18a456c84ab143e528404e848b0012130228bc5cb037e141457545018a02302a1d3cd57074d14062e584cb0dca1b8c36d802311d2145c29f88e90dca1b8c41a88590f8a26644b5873d0c52329c238c4710f860a140eb81d90e2a00cc280833b091514fe888948a8a2f06fc41a831910b2008c2e585171056141439e86291152172c0e4889f141611c43dd837106a2215c683451795ca14168888f5a8a0300cc07283c288e3271c6ab806f0b4211c2265c1a50d8e069457c84cb15f2302c4198835121606cc70944cb837e2ba46fc8833106a242c0d98d3e837f172c45481c9037e103c64f816316f1130e454920d251e23ea037c80f00de1d92255d0a728c1120e0168029005645ec50344718a5a144438f443f95ea18a457c4433916a103c46f42b7a3ea0adc35f8bd8884714dc10443d986821f849f8876687a3202464f876302ea1f821e4c2290b6e1cf4793833f068224e43b383110fc10e9e49c8208862316dc34b945e861f202464f87650ec605d433f42058f7a258a0d2c02322520694188820516222bcc7448b34840b069418891290046081457a8ae31d122bf2102c1a5062244a40119105061e21e48a690ff18a2523c1c48fe9276629b430a8205061204243a4837a872f16dc79e430fa20a317487f85b71a864eca0d2d1291252008c0d2830f16222bcc2db81b7165e206c3e3874d1c7a052c2f64349a1fe16441c44325957e1e444878214861f43fc775882b1ec9069644f8929115222ec35985cb0dde069434083251f9e0c3c1e443259cc22f5218dcf1115b10c4649486b30dde35ea187cba30c490bc6349851e85cf1cf458442bf8b6e06da143c5cb0dde186a142c471237211ba13ec5cb16a5085627b818d035a1e42098c4f70c761e443a387d90df606b42e39515031a0d549b5831102620f62109c6f5002d077e2db84cb2125071e4548988834b1bbc35981918b9619f20a2c689183d049612085ee81e74fdca268b78811f15841a44023811e008c1438023011e33b4229852300ae03cc6fc846a82370cf41f3817f06c9008e0478719004503be069858c817310b405c40b3885a0f7405981a5090616fc2de859f02ce27ea011c02301de023c08d8ad1160603cc5718b8704f9046e04780ef0046206c07984e1252e08540e38887111a064434481df261a3d8445b8ae91b8e2a92079c08f1036008c94b8215038e223c45a858d15262e1c5338ce481530cfc0a2408f811e02a4458891119ee084c6ba8e3314f9023e05485d501de008c0e1804301e6023c0928f3f15f62bac5948b1f143e4c6405cc3dd067a3e0c43e8d1706ca365c1df85bf0cca053c33081fb1b8e121c4b880b8811f049408d8afd004603bc054804301e6219c3de91e115c61cec43e81c31f062be450788b1055a50844888cf707b60a1436e882f1f4e203404742858b7e0dfc21f411b81e6008c433812501de02a402181c30baa3cfc08d821117ce228c0e185bd1162244467b83db1b7e08a41d342119e7e21f208dca1b15d2250c1ee83651b7e088c43e8f851b2e16fc1928f4f17c2053c4b5811b017102ce1ee81a5090633147c2859f06ca347c05989fa824b02a407cc8b11136244461c883d0f4a1df418d40f38eae02a2073cf3f1b2502a605480f3165e170c011939f15c22bcc58183dd01de0d9406984531a2e088c451930d04e22c9c51786350bf21ae407383970d8a4c0a079c02301de02a40798eeb0db61b7c6da93f315f22c7c5748ad704222c8439d887d0cca365a079c63501521ae409240a98b86008c07788bf050a2b842298b03164e02a407c80f30d120afc6e340f3850a114c54991f70c6a22d483a8c1f0bf2192426284d3101203cc2d38600857f076431a8453165e28bc36d86e10dba36d459a87bd058624e415f833b28e610d47c28bcd074e0fc410742dd83b20b0c77080850e390a1607c82850dbe305c475842b10562a4ca448bdd17c644f43a980ad18010a1614286db05b90a160778db50d8d03e645a80230d7203e431a9075050a17e207cc8b50c9e181c2fc91f701f2192216ec0ef032d0afe5178471148a0afc10442c38d1a4f3215fc9f9060a0bc432842b19dc20822108c21115f1065e5fb8af882e3170c44e86330df21722077c6c30046065c3258929225205c42d9873703d2078c64f92cb07a20c3c5ae84231c820b7417384d313a24e6c43880ef14e64b920cbc6c30c8e24a42d990f50e6e06540cb90b30bf10a1679d800684232c9c2198ae883c327fc236846f03c2494c55b41e191de23b4628806b05ea242c0ec81d705862a92011cb630045072644f8b4a824b) (ReplayFast.packedGroup 6 0x2f2451780c5041a2b343e08ff716ea0b2468c8437105e0c6418484c10a2225e46e380090219083615b85cb1152206c15587df0daa207c1b0820d183e408435f86bd111e1dea106c8a907b623646df80071ee9031659a86db018a2b343e08ff71a3206cc2c283b8818b206c15587df0daa1582018c1f90076172c01885cb1606206c40f80c515e640f47278d3f0fbe08fc4d2853506560934083829d0a3630c2062c8a9069a103c2548679204100c6454803b10360834579903d220a0d0c3ef8969047e1b54018874f029a03147bd83c0841b00ec40d834d081e12a415586890d7e1af403b82410cc60ddc8b883af098a29d43c341f9960600ec40d8f430f8e1d3471e821d098a09a45708dbf1a2e0f6c5798c1f0d121afc35e85e10ef616d422c41a98076206c1068275291207e45688afd05760cec882887d081206a455e41f9834a083413b827529121b943718ca701ca10e40198cad11da2b6c41a833b1ed6291404e848b12ae07e477f4275841a09d457e882d21fe00ec40d84091aee2af213ac20d2912069410682770076039440d86e50dc610e4656803311da240c3e28a23106a266413a887b0ab6122c69081d9050909d641a8a2300661b943718cc510fa11d41a193b309521a2435f86bd0bc6131c03b82750582270a13bcaf9195a2c82106c8a90076206c7a187c70e9a38f413b85cb038e227c1e7820d19f6033c36d8705103e17fc7758bbb22660d8428140cf9e8608343a688a9103619f434386bf0d7a033c3bd858684ef206c3e382698a1a074685b81c681cb008c5888af5007610e462e8bf711da1f1c36d882b0b96071c1b883510a7d00ee01d80e5034a115a0dfc4530dbe165447740e58076114c4a8803b034a008c07281bf09fa114c2ca88ef0b6a148c36d86c508d2141a0dfc03b0046039431b81a504d2114c29181bf08d62fdc2da86c5034a155422986e50dc61b6c45485b50046141c0e484910ba2041c42b80ad06a21a1c3e7852b1ce907363e8926681cb00ec072845317ee148a072c03b0c6e15bc01d81a50922008c28381bf09f611aa01dc02308922c440d28b270c522cbc39e803b0b6e1a2c0ef887d0bc2178c26480e506762b82072c0b7164e2c0c3148c610d1616dc1ac80e51e3a369c33484b30e2d03961ac80b7165e2c9c58186dd01ca2cd43de80d3145e09d430b81d1159a07340ec8ab707321832072c0b7165e2c0c13b86ed04ea039213bca2f02222adc01281d9139600d213ac1d7030a00d4239846f138e0bcc18240e5945e07440ec8ab701ca23043ed896a83a31cf438f8085026b203c69287648077008c2248b11034a2c9c3148b2f160628bc01d8f1d03a22b8409a8b350f7a08961d389390e7a53ac05d4203815221f209ac44903a22b840d2802316222c0c593803b165e172c09a86291e3a28bc43d86c5156e07646d289270aa2127a0e8c02308922c4458181a5164e18a401d8f1d165e28bc1018b350f7a355c0e88af3036e44148c8877104b6108a0e8c3b116222cbc3de8d570c523c7439e8a2f04ea07440ec8ab7044a2b3479c929504120c144b389b7105e00343ca82af0af62e4a13ac3b116222cbc3de8d5706b218a478e873d145e22fc38e853101d2486404242038076008c22481a51606080c3dd85cb037e13dc5798d3f2322041c12685d10e0a1c22101c8a90b96072410188c1156d080e59381bf15e62c445978d5706b218a478e88a9145e07646d38689026a16e42dd85d725623b9c69286831012082448d88e318f20f6ca014135965e1cf4297887c81ab144401a403b88922cbc1018b350f7a008c58881a5164e18a439e8b03145e00ec57094eb095624e41d380bb8a6e21f41a087e10bca0d7c958403b8892080c0118b11165e2cd43de8d57034a2c9c5818a2f007616ec06a8af3026a34fc05d81b3021a12ec4bb41358892080c01181a516062c9c01d80d515e621ec5888b2f166a1ef46ab86290e7a28bc0ec8531026a2b3494a82750d420f847ea80df0e3e11cc237818b04ee09ec30183bd040e156a13ac209136e003429b4135804606942248b03165e080c59a87bd164e076401d80d51622355c1388af3160628bc882942101760a1425d899a81ab21ec5978b350e7a0694593802316222c0c5178135156e089440a8acd0b022dd412b843501aa156c1528221040d08961a6840f0732147490f837701ee1af46f2413587620d6458888bf165e2cd43de81d90a62355c3148a2f284204d4074820f04e22dd42f88814826b076435080df0e3e048413a40e98f0a098c92c403b89862c44597873d10fa0d6459a87bd1aae1b6c3148a2f00663314a10834315e600ec55b84ed0c86205456684e70b023ce431183d101d214b425486a126ae089438f84c5026a3a0a01dc7bd0e7a076401d8531901e34945d6403b87a200ec0e542278e7a203c11342038db6008c2248b11034a2c9c58185cb113e14c457084f70d8a18941018ab68a63172c58186db037e2bcc8888d3e8a5f0cec1a18ae1037e2bca276c399044a487a259c5310b4203944b989cc88e3178c3e490bc889312cc22481a500460c042388af515f214bc40186290e2e534c62544cb860222ac4e388eb1066409a259c4b308925222259c47115f6112439e81a515f2008c57a8a0f11d60c047758eaf10660c640df8ad1067621f42ad94eb0446))) (q (q (ReplayFast.packedGroup 6 0x48c072818d035209a42db827104960c6c0298b1f221a2aba029c7bd1642014c558424b8b6e3cfc004887d2942219c12582750eee2b5a13ac341061d048e0d4812284d30c9c004425980120cd449586c920b6426418b85b118061cac602424587aa0022108c8b508a615b4235844311e506363e98009066a24ac3a384f71946173c601820d177621cc0c68d9c841b33347df85d0824713f42838555221a12b2029c0e112ba1a7435085e51dfe08ac33f80530212048a0fccb1f1f2e2baa0e8c7f91046327c47d8cd483530e44004419f889e12720acc6290791054e39d833b10fa3e1415691e11f4e16fca10847506fe234c0b3821907820f9c200410f86121c9c485410d8b8636b44b040cd9dca1b6c28240c1819a1822011c3430b6e054c08480d7018100662da85b70dde2d4a008d4ad126100260048011003224446c68e1d1036067c08780190012363470e819f0022070c011810c821f44a47208792821b1b443908e6081f325dc18c810d14e1003e0b3800e81731b14446836c803300640fc40b39f06096443e401b8a3e05641b340198022006400480430386008c07c8f3f003610fc05985b714262c1c58587210172109a059c0090022010c19d80f90421006e00481c3002203e400d85b71e7e1e5c43e401b8022006400480430386008c5098b0715ea0cec059872115c90066004891311621be490b801903a211740dd8c108023004412286270012070c01188b10036083408781a90c26013c1cc8911241a40e413486d0841b0834122c0110036128400481c303a211ac0118507048a10842aa868b0b6e148c53185e10ace131440d85348037002400d8245802207e624880f909421cec00481c30046141c2db81d10c8903e607c800882cf1b742cb411f869a0ebc2a1406d815a4d4c3eb86728023004431380091162070c01181f90842184c21f852500da047c213842d0686059c2db862903bd059e9768b0a823f004401180090842059a036c525023e1f2c26f90b71e2e01b20fcc0110012070c01181a9087e07e479f8245084e10b41a18f010022008c3098627001222c45858b7512222afc906928f0732013c81c807704d315a44504245802208360d4802302cf059c30941f98046004421f80090386184c0e8842703f216dc31481b7163d07e61a18b090e7a21f42da8d3f020e31620b3c0091162008c12240118012070c00885b703f2059c2f084c51222363470e881b0a6a3c5c3ee856483bf217c590401b903602aa008c00902ce22c40118af500362c2c488881b03a20044572853526fd006e004802315ea006c5728e4f049a0d4a00dc74d001222c4011840f069a006c5b681df23fe44dc46a819d229215a492241f98012059c3448e1c83bf1d3400488b1081e0d342548b6d23fe2f644129137047245bc07b81bf8e8e0eba0b3c0091162070c011891100ce059c98c8aeb15f62c242db834310fa3cfc727889b107a37fc1268773231a183c3d04167801222c44888067035200240e1873d11622444906868906b2059c2db81bf1a862b8a0dfc009038606fc15f81c2837f16dc39e8a0b037e2ba2033d20d081e0d342198c9f260e064c03341678012070c39e891106b222c4473802314262c1c57a81d115ca4d447278343024a093443e81f900de077c404880d11be091c1ed81670e4d07e63de8cdf1615077e39e887d0b7e01bc3b281db08020c0c5de87ff05fe0f7a0e8c7210011071e1e282a6837f0e04662803310fa077c2f080250992272c243803512e2518a0d4d33b0011069618c84a508e905363de8b20828b1cec3de8e7729d6031418484c1015208ac5bd412583ae0f8423740c58e761ef469894eb10fa156c18c402590f61874012403b9ec211aa004c009034a15540df800908a6148c01d894917ee015c36d80c481cb2c1c6e68ea6801f16dc2384009801200ec40d81a50046003c30987310f6e0394067400f801200ec40d81a50046003c0928b11164e2bcc2db868b06862f3459a821b0bc104968828611182e2ba41a1889f0691003e01d88b50012206c3ac81a5004605145888b270b6e04943458cc5166a17842f18743179a034c019833906762b8420784a90cc6019c0c9814d0da219bc2a28533001d051600481a50046033c092870704ed04962db88b50076206c0d280231e861f1c3a68e3d043a128c26285e10d121a2c47191f915ad033e5838e2315e9002601181a500121cc401d881b034a008c00486130f6e033c072c629190d033e01d881b034a008c00486130f6e00c62808af4802b2664142400980121d0c43c8877007600548828031166a1f1c44f80c50e0a2eec3b94031802a00243a180e5007600c487f8eeb0ffa1b6c0628afd15b63b8c1ee8aec818b172c40d87c71c7a071c44f83cf19f6033a018d1050e961d0c43c8739103606944b490ff18a220d43fe803104ee2bf45118ee315da322c30a847b291d00c63e381d0802b00243a1887701ca00ec40d8015018a2cd40188ae0818b069401d881b01ca002443b8015194e1d2c3a18879018a09dca448afd15b62e3464586e31fd2291404e84c0818b1f1c0e3803106aa174c7088370806321dc40d8f431c7a087426290f70bc20f6c0a2401589521a2435f86bd0bc6049403b400981ca00ec0d281a9145e2c0c59381f900622b842558009002a2bca004cb350676) (ReplayFast.packedGroup 6 0x18ec2d9828712be16dc34a8de68033016c00c8001161e2c24173808122c20c92029c001161e020458482e722c22afc0f9835707e62b9424a8af48033016c029800126c60cec00c887c80b72b4c0008adf00a702048c580458dde09f2004c009041100f6203819e8013038450085370bca4454004403b80022bec33b8b2c804722640b483c7220606f2004c87d108a0cfc1a087e0800300ec004800110360542000c03b0002008c99d8cef08a6052c12240238076000445d8009008a019c99d931d025e00f45848b2f15d62abc56285b7143e0d0c2218cc500463e141bd805b1ec640141298308807b00ec00080671176011401e8abf057e2aea01ec0450076000467780530012019c98e88bb027a2b945058aa50e7a16dc1138cc50066072c1e8803c827b00ec0008cef267622ec0db85b702962c447c58b0a80a71eec9a291e680030004004803b0d86014c0048c3311121b0c9fc892d11ca1074117405398ce327a000c24b00a604f40008269165d04f6000813d067608441348b10827b010c5704001808a00045628ab904322afa000c03b027a2b64584800122522baa000c03b1f162ca40008655046500060008aae827b00ec8948867027a08445728f8b02e62c2a119c00903da24b499785b30fa2273c73186c9204505ce79385b50d8904f601d912910ce0114028803b04222b947c58b0b0b661f4429d4001867a038431685b71b3e1a5c3498f850bca3db41b380010fc900ee01d813d001205cc4958c4282e7014c09e800900761064022846718664ce4033888711164a8c0b98b2f145e2b343768af3156e06dc2df85bd044e07fc5ee8b3483ff0d0c12b91b516ea4a54085882f11a60c8c23a81f9844209fa0b9c1730dbe3b94753882b1ffa4eca09ec05303f204f406c800b03fe002401d804520823d0c43f8232827b04f40ffc1f90c6e07e4283803b00a6019c26741f984d2002401d81ff208221fc0338053008a07e45888af30b6e0d0c5e68275166907e60ff8009007601e40338053052e1b7c7728a0b03f10a5e004904110fe019c022818d04eb3d0c119c23909b107fe004803b00f2019c02981ff165e2c4415f8af283ff048c0ff86df182e3b949d88a0b04b107fe58382bf15d101e600e861280cf002449588b500cd00ee03c803b052e002203cc07909fa00ec0238491008a159c0048c33110e36f45ee84a0807700ec13a800903fe011440d8232807701e4022803b04ea04f6004892b103604f213dcfe70fc109d603c824b8c6e014c28384fd01cb16dc6c94079801201e414b80e483a32b3c7c58ada831b2ba40e88b2681cb00244958079103604f4029804501ca184c194842704d21edc398818d03a33e2c59040e5801224ac03c881b027a01140e880790012206c02280e503fe08ce6c68c03083615a43ee877f246a1e22072c24b01ca01e4004892b103604f40298045031a1f1c3a68e3d0bda2224588910d04662ada125c0e5001224ac03c881b027a014c022945d194e07e612c8ae481cb01e4004892b103604f44338053008a2b0c56b8b0715d216dc5e68b211c7a13142db8cc51f0a17942f08f6d05e101e6022800901ca30cc99c88b500f2189c0fc943b04962cbca2e8aea8497002461988b510ce222499c804504962b343768f908497517455d8d5b0e7a1f0c6dd41f98012039461988b5110e4ce40b9cb2715d23e2c5ee8b2080f30024072933900a630cc45a8123008a01e4a1d412383f22cba03cc009186622d443381231112014c99c804502e62b34376807882e7219c022800908ce22fc36f945d194e2aec6ad873d0f864ac40b987648247011458f8ac315ae1f0c09140e581ca014a112c6e3106623aa0acd461044903960228269049603940ac87310c2618a436f86c515a62c2455f82e70b6a0cec29e916082b3092c134804504ea1bb40ac4275849609a40228f61194e01140048467117e09645698b09157e0b9c19d939314c2458212cc6df11d620cc180868b0b6e0e0485e866929a6331405a8533148d0396125826901c905ce9d4817281cb01148f380e502b32cbc5708acd02b22c42072c04523ce1b7c75380e50cae508c0ac942484972c7c56b8b0704330cec108c5b71e4d0746021943a835316f42df847506fe10040b38218831b06349cf8b1120ce2cd20c6d45d27663a9a09eccfd0011048e2e180798e7a08a47c440539152002449581d0808b00244958269008a014c40d8123062a063403c4123801224ac3ef881b1196235c12c4045801224ac20c83931306276451481bb1912327c44588e506ee08ec73180450af1014e1348009031a06a40298c33116a22a479f8123027a2c9c2298a2f15c22cbc55b8b35273e2bcc43e8f831a4e16fc0a9c7bd1272054c156880d1481048e004892b024504f609e800900a630cc454892b0352063413483350c6a01e44048bfb193e41d484f84c514b610ac60b8b1f23b62c8209ec00900a6063402b8c33035209a41084053801224ac029812385d20c52029c1a9031a09a40048467117e184c79f80791012327c0ba8053164e114c5178ae1165e2c4455b8b3501c21ef44ef827523b624e41b285d71e7a0e8a029c269031a06a403c882300120cd43f5892b1946300c02988a911f6238203cc009066a1fac4958ca3180601e482d88e5275a0c5c09e40538fd606a4309818d04d2)) (q (ReplayFast.packedGroup 6 0x19bc4c080b506f5026e000914d1456026c0b983f11f82362c1b18767016e05e40bf887b067e1b4c237866b094e10ec3738a4682e700048a68a2b0412056642c94d91155026e0008a2b018a026a0a8c0190012056404080010906119c992833b02a23d8453041598002020438141519012051649a87d1016616cc81190f2818b061c0c4836a8137154c3564019818a2b840048019213a2b4200cc00115be0064461800108ce2b7c0048689028a2b5c35186a5118a3abc56c8a07001217549d0815110b226bc10482cf058a026c3b4415196ae20041628940822b2f8c08a8bba828b34f40cd9108807b07ac01e40c580022b6455c87c315c2281c56f80090baa05640a28ad11a42020446188c525f64e840b980c4828b00040ac8ad915721f0c5038adf08ce006446188c5031205447b08ad70d4605120a8c00115be2b6446287c31186281c00485d502a1056656c824505aa016c0ac424580022b7c004801911861a24059846082a31c440a842198cbe20120b9c00115be27cc9f68a0711861a94104820f19163b9c11287c510b210ec139415980022b5c7188ade82a34e840624145844e2502062c1890eca468c167849681671f44323932f257601445dd82791cf60cb400b40858b664312026c5b70165006e9b188268013006c004804d0a0d019e000850f0aaa1a7c02388c280a709f4124404d8002126c2874027827e070a00dc0530002002400d8b2d2566309a00dc0010012094c00d80270c5210fc59283f3009a23dc593404d800218a450d8b250bee10fa013c0010012006c1298027038616dc14993631b25009e004801b04a6009c289800114562cec5998b2516023c8c64584ab0289009e004801b04a6144c00080090036094c5158b2516020cec01382710222249c55a401b800200241298067003618a45928b210f7a1cec026815701020914213404d80021cec3de862914362c9439890ef1b56086200dc01b038608cc00085b716662c943de868b21da24e4188827b0bc1006e0008467018a43bc6d5815126ba006c02687bd16424d3459a879927da534c49f8ec1010a038451c871e82a300046d590ef10f221ec19f834102a21f843de934d0bc103160008a2b16762ccc59287bd0e7653ac6e58159018a21f48f086e500d6534c29b85510d4208220acc7bd02b1019e000800904a6019c309862902222c9450d81731585019e004825300ce070c67585b71e4e000419e93f315e20e04040835d1189019e004825304fe4d741438dab21de006c43e8c270bb2019a00dc8770e82006a143c00108ce09fc143800926ba1f441298b3b164a13dc0889363168e2ad45df887d19fe152c80282230456156c0668319074624fa143c00926ba094c013808102e609d200dc73f00aa006a013c00126ba2c943818acb264a53ac8a283631e9a3694a6694cf01c61cfc796885d004e0b2c28f427f80120cec12942758f322b0a0acc00110f621e4241815102b22c92129c00115be2b5c125c0810f310066000904715bd00261298009003212442838275049509f619a839f054509d600084a10f7e159c39d850709fa143c43e85b704ea163c1b280010a46143c2ec8d0084eb0004377850f126a34a46bd826990123372133c9351a5220248c588c30dde1a246bd425380122452125c4a10922245427e89390002143c39d8dc109fa36ac2a48f290b7616e412394eb06f50546a75887d21de36ac1ec400980122b4c00c8b09161600043de8b0f14261c444ac4009800200240e1815104662cb2122c76307d2177446641518012070c0a882338d2a309a108c1dd248e005a0a8c0010012070c48e8043026e3ccc5784009842200245978001165a287c0a8862d155e01fc57585f715f624d49d581ed0dde06b428483db256905460008b2d143e08cc08c8a190dde4eac0a8423380022cb403f8aeb155e03845128899017603e63448c268177172c377863b0b6635ec3978681126a4ef2004c2110032002405d82330f7a1f0c59a8a2301f108ce00c8211001202ec1198b350e7628bca758dc121de36ac10485371b2508ce00c89d321de36ac0b980f90e76086673b94f913dd03e632a85b3158e1fac02789ed0a5213bc67085f7265e2bf205dc00116762ccc000873b0f7a28ac08c94eb1cee0cec43e85bb0ab653e407c404da9d602ea004c2110032013400487bd1562288c070833b19fe0fe41fd8f3f00cd00260268009145e2cd455b873b067621f42dd85b9299a53ac1bd822b1b82389c123400993a643bc6d594f9001218b455881818e7639dc4f7404d800228ac55a8b330c5a03843de873b067621f47a694eb006616e496d8537045208ac1bd894d009a0604123867f234617a2004d0ef1b5653ac05d887710f21cec02a875b00122ac205dd0ef1b56370405d820884232b8400c800115b22b6c56f831b1d9a3e64a0b8a070102420c6138d6d118a23b447587950d520b3c2c5401980b600620f9c00108a6143c2a4819f8b2a0b34291405380a62b4a0b9c7c3045253ac8778dab1722533c10487e118a905462fb8afa827b329c50c412f8dde172c30f405ba9be1f443628bbb04cd00663cf8001003213f4229850f0a9217dc291805b0c4e1f4427b85b30b8e257c29384e500a215ac694405b80020064283805b0a1d019e19d803310fa0cbc50085b91481016e44f87d109ee) (ReplayFast.packedGroup 6 0x1a441f38d270236053c0c58ab501a639545bb85690cb1017600080090baa032c00181c300861ef400c89d300721cec6c9815715e216f42df887b02a62c9201cc0811d322562001c019000600e456d8afd000219dc59940398002000c065801900121ef44e990d500021ef439d803915be2b5c568825519164f040c04039800202245928b0100721ef46e5873b1cee322c1828999061201741f881d7175e08a481a8363015212944b140398f7a372c39d8e7719160c644b685d500720fbc11591e111ea43e41a0907d237d00e63de8dcb0e7639dc6458319041e468c9e687bd0e7639dc6c9887b087223b401c8d1e8113022476383fb15f2231c0358229018902263de873b04aa06040448af9087a0b32044c7bd0e76095412240038196006400480890006039c0a38b270f7a274c19d826084bb3afc12e865084c31cec3de887d04aa3b1c9f68247136617548928ef4828f1ef439d82550032274c00481471d8e0916a6a8180828f1ef42ea895881cf032c56b80030f7a00644e9808901ce04ce3528c2681cf2b5c57087bd0e7609540c086e5284a23aa001c08900322cd4073887b1fd200242ea801901962b6c8778a2316424fb4763826b01ce091c09987bb23ce0cd400185c100fe08244df8967055e21dc40588050962107a001c6df0e4e000c3178052826743bc43b880b1de224f43d340e78032039c56d40dd873e0a8442d804f026609840a340898002032c00c80090baa2b7c5998b3b0f7a1cec73b8dcb01ba21ec8f0817f07620914855828b05b602242e089c5132e0abc0008b3b20c62f942578d32848b00047108b2482ff000482e40dd80020bec59940cb81ba247412280cb010204dc9ba40cb8002091406e891d00120064021817f0f7a2c04139813715e20cf41ee86330b860d9406985fb0256131419880cb1dcd09ce000873b0f7a010c3888acb04e616d443d8a771f1d09ce39d8d930085091606e8019008609140fa808102fe01fc6de81571575091606e81f501ba002400c804300022b2c48e817f1b7a20241e5417f80022ccc040817f16aa2bf20bfc1f500022ccc6278ac681bb00040bf80dd0032002412282730f7a274c86a87bd04e21c442ea827b00d71ef46e58f990e7609540c1806b087a401c13ec31f0509060e3de873b1cee372c0c0808907ee26840c188c684f725645684273848a05fc00c8adb1a5a2bf212ac817118a0b3c3b2425384a20fb46954251a7d21ef439d8e7713de0926221865c848b05fc04080191e7e1c4400485d5048a1ef446189d3175a468c46282cf14ca062412487bd1b0a0602122c935001206d400c8adb1446002431980dd066a05fc2ea8f3f126a1c444ac8c270f761a2473d8c691056212c5ce82ef0cbe0912124c95915c10916040807f21da21f48778c27151e0d0434c8186836b1abc377911e82ff000400c8b330e761ef459d8adf0e22372c0008b33167639dc515906311d623b40da830912160cec655801a828b32bc746820881bb037400c8711001217540bf8144842b1c9c4ce4187841210044b38b4882ff020479f91e722c2280c4ac4145810200645708adb1572420c94c88eb051a095412891db12fe23145ce88ed076a26aa06ec00100322b2c8f3800116661cec59d90631a3102ce32387d10b6602cc0a290f305d60b944398bbb03ca249200cc0010032070c06e8b2d02fe04fc58f40dd81ba00642c9800882ff00644fe800881bb03740bf8019038602041498e9919d6477206ec019107a24742d983a1014a229c37f80a3110e03720bfc019001220f46fb80010032010c565932502fe061c5788ceb16020fc46df418787ce2fd20bfc0010e06010c9b193250ece209c407880d1456070c00485d5048e26cc19d8f85099902d62218a1d11dd006e393887c803300640bf801a813b00045808af1264e0cf41ee8df91eee4fd444a82f513f2266404e83208037002402c80010032006c02280091012000459285c50d8a02d20bfc00902731f4c5ee8db509ee2f8c09c88bd103d04560008b2d118a0fe446186a50d46287c11283e503ce0be495f40b58eba00043e8863510a236d45f194ad0b3a1a24498409b8c6a02d200cc0010136002400c8b3b010202dc0008b3b1d322c9a05ac0010b8621446da8be3027252b449885fb17761c3c2b485a90cb2444c43740b1816e002200cc019001201665ee863517c6309ca568689213d014e74c868f1012057a00cc09b001200640008b010fa6170c24780b71b6a532c3ae8b250db6132a00cc00101361f4c00c800929f2152c0298ab5016e2c943ae86df1dca3b8447580b51056312c02c854706e243c434683190cda02c464e40b78fa6191c2d98fdf0e8e045410a40b580022c9400480530eba1c5c008c68917ba2f8c31a801081370064004809b016a02dc0008b2d02f32d5457d417382b208220a8ce99163d02de0008b2d11861a2434780b3163d02d600080811659026e00c809b00022cec6278acc81370064004809b016a02dc3dd87c302e605445aa8abc82b345340ac41739d322b0a0a8c935016605148798065066639ec5dd8ccd17c502de2ea88c30d1e1dac4ac40b58002006c04dc0810002054400c80090baa28ac3818acb264a2c041b483b1229a02d440781730136075c06286df10321c6a05ac05f0aae15642a6876722f621dc3a0873f1d72)))) (q (q (q (ReplayFast.packedGroup 6 0x13457041038c261edc4048e98804f000c00880270206019c3e3874d012d01c66538070812f227c5b48a57089e19c404b870502b9057e30985cb0d89040e0138f61261a50ec505807080a71a3c36f83cd29a600141f2826c804f000c00887c70e9a019c081802716220a4c5708dd511862bcc40484b700a6443409e405385aa0572013c00302060cd43e3874d00a6009c24a869f0f32202425b815f0db6057644c8b690b96113c00b81690d0e1a0410b855f0235009e0ae8acf2122009a0aecbe700e1040e3098747060d019e0018ced0021009e6538071159e111c5ab8103013e3202008c01100ce0044013815d027e2c9c0d8c29315c23404581419f854a09ea013c0270022119c0ae8b35162204fc5938a2f05262b8456687c11b56230c46382d322d2027c5e6929514a2083c29b849f133642d20aec0270272009c0ae814f1aee03720aec011004e021c0da8adb1aee2ae2070cd771541021e5858d77157d009e008802700cf019c283404da21a2862024c21d01c229fc25640278022009c59a8b11027e2c9c517829315c21cc48018fe71a0236ac15088c722d21d0c528894b179a25d44df8537009a16e412d838904be06c4226808710620aa46994027804e067c008802703e601240ae82db829e0a461528bca82bb1a7c3cc8c1d29a6231c49f82d302ba08a64f38ad080932b4c0a88a1300922bd20f9c629087e2b4c0a883f308fa231a0e8c15100fe2b92013c027002212540e8946b1436051c56b8b211efa23b46d581e7865e0edc104833b19362f342c5853704b6320a0e8c1d103ae05e40a78d310e8631245e586e506763fa428b887d05b6320c2dc8fc883a318a41d884670f321a7c60e94d3118e24fc16981b515b61d0c5e5809f1936145c4a082db190606144de90eb0bd106d6314815d983a01c2013c02715ae051c03f8ae8804f00440e8802700fe05fa07fc2291795009e57282450196109c5058aed29a61d0c1f286e3004e231c5e589b7060a45a417e948110f90046001801109fa114c25085210ace03fc2918257196503fe00880030a423d8423580ff0005009e763809f004d0046001801102ba2b8409f8b0307e6231c3449076833f2b5c5ed814682bb004400185c309c21f7431a858d0132470c73c90bb2926187a09ccb211aee2b0a008c011000604e407f930c827300447b0800301fe049a038cec7076e027c03840ff8b8613843ee86352866163404c8b43238639e474f80ff111e13cc3b68c8e824f2bb4044cd771575004600881b50112000a062cad115ae05e4567937705a24dea044c7df09c218d483b87a918de21a480f807711420a44a1f40118022170c5708003011218d456784bf016902c6081809f041d0046008814f027e000c5e58089045102662e18639024d0046001801101132d8480986cb0fbe18d4a198b4320ee1ea42c684bf0e9e31bc85d8b4510d2187c04c8077089e1adc52e870e80230cd40084027876e0822008c6cb0fbe18d483b87a9001231bc1f4886915d22bcc55280770c5e014c35b40099bae0c4a001c0030012004448e8027000615dc0d44027826e11aa004c027000613f40f98011001202c449a80b2804f000c22984fd035215240cf8003035213f401384a1002212443df85670e761524884882b018a0222013c0090006004424885d509fa152438889590351004600185550352009c008407180e2082204dc85916e20c12038ceaf03ce23ac47686e302b900ee04d81388023000c2488009007612840018491035200240088d048003000403842d780021202075c00101d50b56000859c859f000445642cd80021962165c0010dad0b260008684857f00041ce42b780024b22157c0010eb90ab600082d685570004a5c42a78002532a152c00117690a8e000883a854300046d4429d800247f214bc001224d0a4e0009316851b00049b1428b80023642143c001086109fe000940a84f7000428c42738002418a130c00125b1091600093688457000497b422980024cb2111c001269908560008702840f000472642038002444a0ebc001145506d6000851483530004287418b80022c020bcc00115bd054e0008ab482a30004587414f80022cca0a3c001164904fe0008b3a8237000436c4115800220a2073c001165903760008aca81970004578403b8002170c229855509fa143c3c5804700ae3a6403f846b11323a6439d8d050d12312436d867d0a561ffa009c8171a75000e000800315b22cb4040801302f1006600081511659004e000801300062b64596815700fe2baa009c003007600040098003165a2cbc00c94231e7e020405440c581022a3c61383b70ffe1a6412385330cbe080a054c8eb1186196c3ff401380260226004805d926a06d201dc03b15b1014e36f80528027000c0098b1e807318d419a80dc8027000c597801916523884001801915b200045968b2f2846020447586e50229000e00080190196000c0e18013166604fc59040138002000c39d87bd0086070c0658019001217544e98039164a364c49c887b00ba2c0404483f103ae004c1b184730452088c10a83208113070c3de873b1b2621ec49c808905ee203412387270446096c65587f3040d02263de83dd1a2e004c11181a90e4e3e9c406824680bb000400485d50196000c0e180430f7a00644e98039164a055c578805d02ea) (ReplayFast.packedGroup 6 0x1cec3de82551cee3abc09989ee833b1a3c333417f84a62c84558862f00a504f68d78002823b231c347869b1642286c5938251163d03be5768a0b15e601ac575409d95fa283c57d8ae316062be43de93e90011025e1ac8002811b1b6c04e40439d32010a033c7cb11360c1c69c84f70c8633cc423834b284d010e8c58b068017284404e4009a122111c0c040038016000c0e1804300ce002419d81a90b1e14241b280ef0a0d013641e891d074216cc04680a5294900260058009123a019c0018137012e01341a980e5849a081a026c00b0086025c004891d026e032c0e1814f0e8601341cb8150809b013400440978016002448e86f900ce039401bc5b310c600dc04b81bb23a503960058009123a04dc03393770df2010c0e1800310ce01343ee8d7b198600040f48363043a05e2004c00300163ebc033800b0086070c00180e500120a9c0a782af02a61d0c6c985b702a216340a080d3249d002607280670016010c0e180090c2627fc09e811d02fd063e3478b068013039400581c3000600240aac05102831f7431a858d09c241dc0ce85290b5e0b32004c06700061f7c00580430c6a0b7c1f9800881cb002c44e8043038603940a0814f01ba0cec3a187c104ae364c2db815102aa254a0a0c0670016010c0e18141031d067e2848bef160d050600180998fba0262072c00b0086070c0018141029e1d0c36580e502a10506033800b0086070c0a0818f831e04f657a843f0b6e04f20c7c00b0086070c1f9850902ff1044583417998de26320a0c6cb00050266270809880cb07b448f85b30caa4cbc9d5950300ca1bf4908814108c904f634a8d9f0279019e005891f0086070c09b817f00ce06a4023846b0a0e0fa434a817880cf05fc005800300ce025603e8887038616cc0cf9381178207ac165406782fe002c021833b038601fc03381b080ff025403e40678016010c48f813702fe070c033800b0086247c09b817f0386046403f8427027a2b920bfc00b00fa2f440014179919206a20aac38d09ce041c616406780fe09145728aa50b6e367a008cbd100f9002e001800b0f8e004403386fb00b605262d9863b09ee1e44919406799ae000a01ec74311861ffc32d8c488017002c01e813f15c22c0c033801100060e945e18b108207051418c85570a9a313492a403d807a002c18e40e38f822a8201ec0030022019c00583a5031e0a4401e8bc302a900f657a8a130bed002e00880030016019c00fc0db0fba24d40cf80e3007a014400f810323f61224a1f403d833e18ec1d287dd0b6624d4293886109e60b2c00b832d0079040e49a93ab03da4ad40d640e3833e18ec1d2893502920cd488482cb03d632f401e40db83ca24d42d980978df6387a005c09708d6000c008806709fa0cf41d2800a812f004400183a500ce025c09f8ae115e640fc588409782fe00440718689012e2b6c9bd8003074a2b4c5678a070d12036c3e082671571036e46188c707da1114508409780fe036c04b8dc91a51038e0088003074a019c0cf80e302f22b3c5698ad10d2a30da071c0e3020604fa071c0030022067c03380db01c60cf41d281b1829e068e833815081c70044001819f01c5036e06d80ca833f18ec2d98935201a1cb40f581ad18de0cb43c9419584ca5262062c9350d6a101c1d6826e80cf00440228066813b230c3ff86890715019e03380110006027459a8b1100e204fc5708b031a022b8414b833b0bb22f3204ec09d018a420c6c3409d818a02740c7cafd029e288c2fb409d818a02740afccad031502760088067013a031401883b10e2236aca44815507e62d547918895090a24cc48588e90afa16043a183b714a2063c4034155a91236ac50781e70575027604e813f15c2040e03f8af2813b03140818179013a09c40cf4103818a040c56d8ad10f062b3a081c0c501c701fc06dcbe70bee2b8a062c01100e2000a04bc07f024d01c649a86ef1af601c435a8c6e80e324d43778d7b0f260ccc0de4067802201361d28002804f31bc0ca8ff08023004401380498aaa06a40238e988023009c2aa84fd0352019c283869f002234042914011804e019c00180110f8e1d340248f61012e11aa024c50700061f1c3a6815d066a13f40d480030f8e11ac30280491765009e026814715ae009c5ed8b26809b009c008800300e2019c06286df009a05e40c581510c520e0434594d301c6036c85e8d4d127e0554626842e809b1b7c3478103009a34046e38a0714322b4a038c01100e2009c00185cb08b101c6013806700e203160d8813e80e30044013806700e205e4138809d1132057c0c58c8b02a2075c00187c70e9a227c5b485cb0c32005c40f81690d020a943448c5111da0cec7f381f7091501c600187c70e9a031444c815f113e2da42e58619103e005c0d18169194e1a0434488c3118e24fc169807104522b4a062d37b018a1a7c0e84027804e2b5c59381b500ce2c1c0a38a1b23162a3c528854b29f22164861830483e7294410486991185047634a85b7023a178a0dac027028e2b5c00180110f8e1d34033807f15d2025c0a3807f15d21f1c3a6815c804f009c0eb813f036a019c0a8862904b106d6013800300221f1c3a68067036a3d8404b80ca836b04fc3e3874d019a032c0aec89f0c32207c0ae40cd8b960332013c4670022000c0338027020601360298b11145e)) (q (ReplayFast.packedGroup 6 0x260038009165202040e180ef0202035e31980d682033a6459040ef800e247c0e18e31164211dc06340d7800640647298283123e227437c8b4d19d2158c20a83330f5e32940ee9181022e4bf466c408980060e5415140798df218cc5108d7f1c09002623380071e7e02040e1808923ce230c344868f0d321a6c4e988c500120fac12380d700f2406415991db098a18cc2fa40d787660ed405ac21910f902260038081038602243de81f50031022600183350726001c48f84671e7e02040e188c30d121a3c34c869b13a623141ed8499085600241f58247202e01e64e98b1f0ca6077a030c7eb1991002604b8aeb04aa2502003c009027e001c13990fe8013000c04480070012018459a8af316060f8c882834316ea2b342848b11114a2adc63a83a5164d01860448007001201e45768afd00c20f8c1d2850916150276585862d15610226003810901122cd45178af316062c44882874306860f8c8038bcd1dde0efc2dc8c6514a208044a2408980f20224388813280f3001c03c40898212001c0448af316060aac61b4089800e018403cd105179501865768afd26ce0184590403f8f760282003c09d007e001c5798b35016a0d0c8338b10807f000c0038af3166a00242f58acd017a01c412b83430f8228bc59382ab16ea231c1f680b112a6048c64c4007800600fc00180070f76022400485eb00e20074050807901ae27fc01c818d088e1a7c463832f07d6040410440a180062d0c3dc858c800f000c003803f816a022400485eb014200fc02880d72316202449a87dd0c7616cc3c9848d2192149a06bcb0b27623b6201fc03f0005028600185eb08ce01e430a8005021d001e04480d7000602d40448079003a27fc0038b210142424422386e306863fa408d4007800602d4004808900f200744ff85eb00a21f742e5844501de001c0ba818d088e34c408dc0b1063103be3ee84df0b5e2612003c00318de3d0403b811b048251e43c48887111e4ffc00340b5800600242e1810901de18cc7298ebb00ea000c2709077016a163208ec0030b8618cc7298ebb00ea1054120893518de0ccc22a82ed06a239c4807836f0f722a640d68ba50be632e45028b6e81df000c00480ef0bd60552087c10f23963d8a087c0970339042605e800881130024044800281df000c1ca8639169d022657685eb011102f600184e120ee16340da80b584d22a6201cc6a9211d002604e80b5220a00245948bcb165d002604e80b500122bcc7768b028013027405a9105007202f40048a2315fa043c58540d78e22035a004c09d016a02f43de89d327d205fc00480d6817b44145768a0b15c61ef4077884d12fa401c8518180816b02d438880bd16522cbc5758a1f02fe035e2218343023a3b9205ec0b50e2200e408480b50e2200e405e8a2315da2c2c0d8813327d2035c50c41b180062c2c316801d156104ce57684430686028408ecfe918a2047205ec0b51f3204cc38887bd13a63e6405e4133812e1cec3de825513a6119c01c8ae50102230c46286a91281049e04b8509070e289205ac003007201e405a8b29165e20b49a540b58072490c01c80b515da2c8458593e90d3e424475793ed127e0d0c0d840b580721cec3de86eb1d9a095473b80b503a200248168343023b42ac4854109966a2c445178108821f0f8c61b90070d4e4fa47bb8df9112a302423640bd84a6020405e40d78c5a16dc34a8a251fa6035c0e5410995e6020439d87bd1b82230c34a80bd8f7a1cec12a88c3118a476c1f68a6509920824a46820a816b0914a684039813a02d48f389d300722cd481e8af3165e2b3440a846706861cec12b884d16ea09741c68d1910fa11042c184af017a0c8c18481f906f500e605a91e713a600e40878127049205fc56380a10c2a0d0c7b18f5b0dce3fa4127810906323e1423a410fa3ce18cc2e186af0bea13149958126816b00e405a814f027e039c39d87bd0196075c38884451cee0d0c7728f63215621f412d810e81ff000c11d823121e6176a063c003066a0e4c31985c327de260c5f685b10d82104c1ba81e519724bbc539829a816b000c2e180390c6604cc07f8e53016a1eec11785b300ea1eb44c3811d018e2cd208ec041141e2bf41298afa816b170c01c8633016a2cd408e8b2e816b274c2e180390c6604cc07f817f16523bb405a417fa19a0d0c7b186151f06177a05ac0030b8618cc7298afd01420e4c49a80b50db6158c4428415268104ce5768aeb023b047407c85f4823b131404091da81ff000c01c85c30c66394c35786ef26e216cc0da857501761cbc3048ea903dd00e604e803923ce03fc0f3917281ff479c4e980ff023a2cd45938d15159a205439d834327da42444268d1916ea083c091c58311a504768f389d3023a2ca414c8ac4823b4fa408e8b2101424fb4848844706863fa4371821e823b4fa40048299158503fe8f39172813b053c07f813e807309c401c80ef07c6048c08e809c8247000c3c781330f7a048c59a4133963e31d4557412387c62c841688c36813b000c1f18467220a30dc803868924f6274c777846d08de3ab42ac820f03c21bcc30540398266027406081e70f7600e409187bd144605fc59a41e783ce2cbc7cb8b1e83cf274c0e88e31164d07461298b210dbe0282060c003018206d635b90d283633fa44e1413395da282c5798ae915d6) (ReplayFast.packedGroup 6 0x56e09f8041054a23b408882728267000c000834d026618c444c8399009e1fac32a85b31b0214a40de8cb50dde06420aac00300020d3431880ca828723f421241338006010427a81330556309a099c0030fd60e640278d81008213d40008899069a04cc0a18081024606546e982b922460702091c123184d050e001804109ea044408d41338006025c02084f504e204940408c270f324acc35486a715f227cc21c81db045a1e9a095c06b16410496001804109ea09c457a8a13161201ac0888b0a82474acc3de8222806f00dc309411b96161ef458441158bc200b450c4109a35a000a06dc7d3022a036a077ca9b000503b641f85a510dd03965dd8eda819b2fcc00140cb800627b43f58620818f2bd43168aa6812b0594001407f8de2084a032c0031e824fbc9f392e3062e2812010c003066a24d42e186331ca603fc063829b25c650e4034802103ca27d44c3401d8fba3a72004c05b0129000600080090e9a0db400e40098012032c000801d06860a3443e8003107a070c2db8151227a37dc03f80651ff90076004801d0002032c09f840516ad032600186470fa216cc7ef8351075602dc02d90f10c8102962e186c4803b002400e818b027e032c0008df9105603940e6401d800600240528151027e032c00080c9003a16dc07381470dbe1a2c60b873d077621f2064c0cd027d02ce2db86df0d16464a041c9350105029600480cb000204fc8dd8ee48147025c46383870bd1014e5888053160d021634a818e80c3248400140598fb213dc3a385cf1e910136001856104620322004c0010fa201642d980b3001220f448e804d014a0214439921101460b9422e81bb19ce450a004c00300021f4407790b7001202cc08d83af01da0b3c030916323fd0186040806102124b8208dc00100b60162087c0030e9a51e2077c0090166043c40480ef1185045600185b30caa14941cc804f1b0214a42b58114821f000c00480b30002143404092e101df03b414e8695075103b6000804500b1036e00185b30fa219541cc804f13da374c13c84f101b603b40a140db9776488c00b40b38006000402c801d803a0252058c7d117760b1c73d8203065a0ccc03b80170ad6168a050c0032212066c9f340958fa2036c0a484bd0359020e00180b3012634a2030c00315762bac3e191ae80b3000402c8061107a070c69c80798102010a030c00300c20164000836d0172164c032c3af0f39018602c807f00010166004805900021f4444f84f7244a1d3469c87b51056093487f919115e50166001800900021f4444f84f700b21d3469c899f079e4e043da9491225a3d043f48809109e214c02185cb041901660008c2701020aac122804301990026000800799da0162000c001029e001c004828a800f01840048007006e000c2928061000e000c1cc891d0b661fac32a89ed009e53a429484b51b0248445eb951c80c30184004800104550186000814f000e01843ef80cb03860d0c05081a280c300040308009054e054c13881470316001c0a781c301ce1ef416185310196075c15b9421024a09f2030c0030a4a000400380cb0386000c3c781510b6e0ab2004c001029e001c065800903ea02541a181c301ae068a004c001000e032c001814f0386010400485eb00a20d0c0a081a28013053c020815308ce075c0e180e70f7a002406e8227036e16fc2de81fe8013000c48f81c3066a018413f834313062fb45e6841703e206e42da85b71e16377c31a81508003001c0328009006e001c032800900f21eec00081c30142020c05880ee8107070c050861301060684404810e81df001c15f81c281631f0455d8abd07c6067a03cc00900ca001c01b800900ca000400381c300f20afa041caad0d1e0a1a03cc75903861f740508613034227fc4048079021e046c07786950b6e178c4228509258230dc2f082d3157a155c058929502ce020a08dc1a115c62ba455d824515ca46946e3809f10264a541078166821f000c0e18535098a043c7798af518ea2c1a087c24520f62b92077caf528e22c1a075d2870005002600180650002001c3ee852500120e9432a85b3123a070c37c9155198615940cc82ca8013000c000852500ca000c00381c3057e046407582370d1e03bc0048c37141e286457a40ef8c524f1c2134065800e01940008095874a025203cca19155101960208003000217ac028800703860504032880900850196001807d110e1f74a3c938100ee17ac0e1877f0f02135411c91410a8203c415e815b2612005c1a5884309e616a42cd4041803a000a004ca0b14322b92000c08100120194004808101de001c0048041000200de37c891d006d000603c80070012010448e86f91e421be448e81c30b6635ec661800119ce078c10841099dde0a7203cc079000e0024020891d10c605c203cc0070012010479f8003050216cc07d891d0b8649ec1c2812b00f2473c9234041800e01040e1406580ca1ef4077caed1dde2bf2032caeb1dde2bea020c08111861a3c57c804115d1002603291e7000e07d400480ee80cb00240038f3f038601945768f011615019604080090212001c79f811b00ca070c0878bad043a000c03e888b0df2227448f81c30b6635ec31d80db17820004983918103ba11fc23c8ec280cb0194003411b83ea001a087caeb1e022c22084c009000e03be04080430385))) (q (q (ReplayFast.packedGroup 6 0x25c0a781ed23fd025e0eb87c103461d0ca1082571a320d1c3cd882f03490096000800f002622e4020802500cf247425c88810caa16cc0d3938118de056c07b81e903ba1cdc0c9812c804b004c00780670002003c00980bf040602640e18119004a029c067862901b60e02036c09701d1000e0368002821b0434001411f823e000a079c0f3000503d607a8002834f069c001420785c6000a102c5350005080e14f800283930724001420187fe000a0ffc2e1000502ae0558002835f06bc001413b8276000a0fcc289000507de26b800283eb260c00141f19042000a094c129000507be326800283db0d6c00141e794d2000a0f2ca490005078e5a5800283c3303c00141df8c82000a0eecc3d000507463b78002839b17ac00141cb8d56000a0ddc63f000506e63dc800281e303c400140918122000a0dbcd61000506c62bc80028357394c00141a19cde000a0ceca870005030e06180028127024c001419b8a1a000a0ccce3b0005065e3048002832b439400141918eea000a0c7c8370005063604b822c830b2fb40014183812e25020c0d359000505fe837800282f74fac0014177a7ce000a0bac673000505c6978800282cf162400141659cb6000a0b0c09710a9056e8b5800282ab43f40014145a2de000a096cb79000504ae78a8002824b395c00141159ba2000a088cdfb0005040e63f800281fb30d400140fb81fa000a07bc0f7000503ae1be800281a30de400140bf869a000a05cc40b000502ce2068002812b100c001407986e6000a039c2410005017e11c8002809f08fc001402f8726000a012c0030026070c000800f069a0a7c04280410132046446188c710120f6c1698025022a2bd45098abf160e4b4c1fb809f041e2c2c94a8d19105e1662012c00300020d3400780990026248c0e1829f0592173409b889d0082189c3ee8073035604b461e92c2801f000400986cd005e051c009828d01ce070c00780b9029d003e020818b03ae00041d887bd2842013c0a885b70d1600cc31485e110fa331463084c9004a11d44c0800e809f000c0208001069a03ec04a8b771caa03742628569297640d2017c0130102070c03c800301f633745bb4013805e016c001805f00020d34009809901ba053c3e08003027e0d3404c8260805f017c020802f0002013c009409980060e6411f877901d5017e0018013008200041d88525013202cc32a85b30222034402f8a2f159a2c0c5888b3504ae16dc34a87c1118e230c1fb8bcd193229443f880be81a3000c3ee8525069a1d34087878d270245ac03b80f7187a058418691df02060494545867311120342092c0030e9a4e048b587dd021e293c43f86728207000c8b5834d1cd24b5452740a7957e1f04585405f800601040098525022202cc04c811900b6017c57a8abf1616453421c8c9b16ea43344eb897c80bf01042db8695178a462c28482d300be45341a791a5229a462c28482d30b6e1a545e28001076210ec5c690cd0205017e04b918b0a120b4c2db8695178a00041d88afd014e256c64d90cd00be1ba418c838307f9044605980010026000c44c85b30caa1f7437785cb1166117c4408e728167004c00080990232013c0598124819f2b0c3e08b208167004c04c80010082013c0428119118e230c16980cf0b6e04540598bc5087e065c8a686e713cd013e001834d009e22343a7875114ea05ac81b404f800622643ee938128f245ac03b816301ee30f433940138026013c09f82150222016c1304111812e004c08881510082039c09f818b03ae046400083b1028e322c1528c1718a223b41c785cb07861b14350847d0d3a088c3b8878482230104009804f027e085408880c904c10446000812b0082004c017c13f0222051a009c013009e05540ad814516221a54017414580b601040a28c26814f025c169800107622bd457e89410b6e326c866895b030a05ec37485e70cde029c18c415b8006004c32a80fb01f2427a0a2c695053a1a645098abf16122c2c42691ab02890556009804f0082000409581550dda2b345818b11234a2cbc0408ef5291a1cf41138cc500661f820aac041000204ac02d8c2723ce274c96380811e7e4e24a4691a30eca1d8c12a86a90ebe091a0a1ce7702ed012e55f87c31611004e02780410232050c59786ed159a2c0c0aa8b2727da28bc1558b110e620a8488d88c7234a004c104894f1392012c3b082210a6e17820a1c14300f2055600180fb01f22dda0a1c04f000204ac04088c511864acc03187c304ea2afa031c0970e7a230c0c4800107621dac77391a304aa018c1318941138a265c21c8bf718163edc0ed8835169104ce4e98af5157e2c245838b0b191646ac42693ed02860602095c003113203ec2e2864f24f217ec35d86b709a601dc978823502d61f5a027c12b009e0594073412b809e051c09f8133008204461528c1681b700a450c40cb82b207ca027c00300020d34088863102660464027812b145e2c440658a18809f000c3f585b30caa013c29484c501b600041a6863102360554779412b800600041a6863101b609c4020811902aa274c50c8af516122c2c8a689f30305044600181330082046427a8111024b28bc588873114310446001804109ea02141388119024a045421f862914362c7c088812a822b16dc08a41338266056a0b2c13f01b627b40a784e70409) (ReplayFast.packedGroup 6 0x22e4073889d00fa12e40c58147054e0b5c3458135038e41ea00dc02501ce000c0a8800f02a6355c31681d700da0374113801b0412037c04185b700cd006e0378025027e006c42c82a511d9020e0418045013901be0128083013a006c0c5813f229a0112036c025027e006c0c5800302a2003c0a9808d01ce355c146862d03ae00041d88271054a3144477806f00da0c144cc820903a60a12036c1d7039e06cc9ee806c813b009409f801b0152062a041c025027e006c0c5800302a2003c0a9808d01ce355c146862d03ae051c1538c8b044a04d4041408d88763e8a041c3050632271c06a40678d2e178a00dc01b0012009409f800f02a6000c0a8862d03ae051c12c802501ce000c0a88d57028e006c09f800f02a618b40eb80011d5e089404d89c700c6037411382090d4200d60ea803480c7226404a80bf0fa600bc0ae80cd0ea6040c0b5808a803700940a7813f04e6006c07391b504c209340178335053608742bf8bac80370094073873b027e000c0a881d7028e39dc8da8c4917961b9428b4003804a039c0078153000202fc1d8828d00c6019c00d818b010622e444d883d05b20abc0a382a70b8638dc3fd810d03c61d4c0ef8271026a023436d8105121a48dc215862508de0f6c001408d83ae3b842a8806c81070094033801b027e039c031808301ba089c06480250316003c0a9914d03ae0abc0a382a7011a1b7c2a888590561020e09f82a5182e02dc0a3401b80ce018c012828d000233ac01580dd0106009409f80e7001e054c0eb82af028e023436f8c17044a3b84113883508960c24268817d0442006a033c06700c7009414680e7001e00040a78063013a062c05885c3113a12e41578147054e02d429880dd075e095c68c8e5d105620bc2738b8101d21b6c3128117285605fa074c00f004a054c07381d705b902d6000809d01621b34012800100c602740a7800f02a6062ca10827101ce075c1d882af028e0a9c161853100da1a440898ee0816300940c5813f015309cc605409d8002055c0318025027e09cc04682610002025405f802f032a04ac049c0f5045d02360128ea7028d018e01281c3027e09cc0318c0b0315018e01281c3027e09cc0a780e700c64ee406e40638002025401281c3027e09cc2e28899017e00bc0f3819701a21adc0488539187619f2012c063038600940078001017e0b6467580811186006409e873d075e09c405a402388a2008a034c899017e408403f868080cf17140008899001e227c0e4801317c606d43a9815b0005018e0338081011a23146718c270312018c34c829d0d2a0fd40b98b1080c70094022806280cf009400780010762119c04680c30102309c4628ce3031201a4049802d0d322c240338abe8127003c046806900a20094613868900c60f1c0584063811a02044628c270556018c9594069801e00940618081118a309c0c48ce30002025423383b10fa600bc24a80cd005a1a9c44c8183058205d4a26816902d606045dd87531db6336c3d884f900d20782046c0070049019e11381828057000404a800f017e1f4c01781e7032e065419a8093036e03b40f7844f126a019c67c40258056070c0008081118600943668084804b00ac0408025001e000446283db03863cfc45c80bf00d6059c10e808b0eca02b45a6801880d7055c000402b8056023404080252316021a015c08d1e7e020401280010762175404e80a900d6230c46287650d321a6c1fa802b0412091c3b189b302b22b3459a8221252a35140c3408d810203dc08480e91186000444c8f3f0b9602348d1810102320aaa080c001113202040078100823300944e98081118a01ac1fa88c31e7e04cc0a1822281d3009407b846701d2021e0438b108213000444c800f0c26040666e80ba80ab003c02a40f78002226479f8081004a003c05f85c5013a02341d78108811b3cfc0408b29165e4b140468c4880d701ac57d409d804a119c975806b93a63cfc04080010762230c4628255234606240c14055a40a2c42020c00f01390096012804103863cfc1388081184e02d474740419e7e020407b802504e2230c4e988c5013201ac0808189291a015412a8765008221f2035c101001e031c3168ab7155e01ac558410195ea2c44584806b161500b634a802d118503de2338001004a1254074cf3f010200041d888c30d521a9c4e988c5030609541628b29165e4b14a4b402d8b6e1a5400083b1118e1784169802d01b7155c09340b58d361a643b28255031a07f40fd80b481332ca48588b2e804b020413880010132055c00080bf117238dc39c889d0386230c34786990d36231425c89d315f2040458f83f50eca3e9c01240998b86020404c8f3f01b602a446180e90d1e18cc36340a99e7e2cbc96280a881d3230c34490fa81b73cfc04c80810baa09c446189d301b62ca48588d1481b723140c4876504aa468c0c6826b0b8207f443e40998102000405f8095005e079c0cb81cb013208741008f3f01b6230c34481f70c661d9400c40db8002065405f819703ce02542e1800f1132017435b853902ea38d433e80fd0e02113a04cc1950251019e71a80fc808307f40c64025841e063421a81da802702fc44c85c51125003e0208001002622e40078067004a051c0208001017e003c04c80dd0026062c45c81c3040605442db868b0c52331483d8c61098a)) (q (ReplayFast.packedGroup 6 0x2fc01983a503fe333c067402380d6001200ec005038616dc00b8001024a003c0338037009e02fc01e8b8501d5006e0008005002e019c0078125009e22e400187bb017e00f4075944d2042045422d91571ef2210c2d4801b1186202436a886f066210a200dc1c30d1202149088242800b005c0018001000a053c09f87c101ba049416d4005800a00b40018023014e28b400e85b70d2a006c01385e3118e00a41fb8082804f000c053800f008218b4071401b8036000a00ec005004600b4007801700022264018801d023e00040ad86b1004d007600088990006029c00b800f017e184c46388c307b6202400e803f00061eec0078001017e034ca2685e9011613140dd40318002226400180a7001e1a2434f80bb019d009e2d9800f00a2000c3dd800102b602e401e881d10c2017c00e83370e46023a011c061002e013c00187bb000202fc01e80eb0376034c2628023004e16dc2f34027800a00b40184023802e000405f804f007a03ac01180030f761a2431d80690ea21b543d981ad004d01a600b804f00061eec01e81bb09aa137c2d98001017e03ac078935318de1dec0bc8de3110e0cc459e884b02d9018600b802d0046000444c804f000a000c3dd800f017e16cc01e80eb289a408408a8061259a06f4425823c80c3000444c800f017500f600187bb000202e405981788047003c0168613002e013c00280030f76000405f80310046231c1ed80eb0faa06ea011c005005a00c4155869f04ed006e8cd8b34800b00b400b8001000a007c000809500061eec00780bf0046006c6378061003a0c2c2b0816b00d1006e0f580c4800b005c0168003000204940538467001e0ec406786130d3e006c00288c711860b4c404801d007a036c83d403d8002025405f8899007a00fe0ee80eb02d601cc0ba403d8002025400780bf289a00f40458102803b1d3c00e403d80061eec00080bf01a601e42f484c5191d00ce07d81b918de0682016c017003300fc00140178006006400b811b001e00040168081184e462c3448899017500b60018019002e048c08d40198006039c3de814e802f00b400191e70f76003c00080bf002e070c45c8081003212e448e85b30c8e18ac723815b24224b4439a845b277a0f4a00cc0031d32053400c4017805a000c8f387bb0002170c31a80330b6606ac3d6822f01fe01d40bd817101220ad401e888710fe4b943d98b73051e005c29485f31d5100f600082b50172003c05f9079038201ec05681af0d9e22040974033800602643de8a23166a2c8457e9489011a4fb44f988fc801718d42e180030f76000405f88af0016056c03b81931cf2408408a84d308c60714077400b8c6a170c26e85af001617ea016c00323ce1eec00080bf032a079c0cb81290b5e002e3d68090800700b4000800b00da00cc45c8003001e02fc8ff81bf02c900ce019806d02a2002c0e18003001e000405f802d113a00f425c8c6f05ae01be0598086807b003c019815300da054431680010016053c0e181a3068a00b40c58003113a12e40a3803d0d1641ec2628097040a0372036c0030002002c45c80bf1c6e06e42c64033805a003c000800b006622e40e18003017e00dc4ff806d03fe034ca268a25022a2c2c5548af522ae5084746803d0ae20c14037406d801600cc000800307b6056c03684b911024e02036c00b033e070a019c02d001e000400588b9000602fc71b85c303f206e42fe8de103fd00b600081570017003c005802d000600cc09f87c700da062c5fb86db0136388c0a481468137000c01a803280db003c0a981510c5a04fc0eb803500ab096400481468067002c0a7813f0066057a016c00319da00040018067001600b2019c00b00060004092802d84c204fa005c033005a01540078003001606644ff806d1d1a020c5888695118641ec404821a80db01b457a408382b201be0f98a5113b900b6019800b0002000c2338055001e0664016801f00a50156001800b006b000405f8899131100ce0058ced0005009644c86b70a7219f2005c0250baa00d4001800f001628bc59a8ab700aa2c0c3a191a5284200cc01e806f105e1e54655857b09d2304c3ff406f860a0c6452888c3118a1a9c2b9403d801e000405f81cf086e048404d846e8017000c0078001017e00f444c85cb29121b6c03791a5010618b44ff808d00162e34628809d011a18b43cc8c8b03b2204c1cd400b8e8620b4005409d92662254090809b87b6021e06981fe8107003c6568ab080df2bf450782bb0e86354c73b844b0a2d00f634a85b70a12462c5e282d300da469401e862d20f6155c0b9403d801e00f4558406d8baa003c063802c802722642e280131d3e1d3c047403d905a00f2012c0350006003c000803100ce009402883af00da05042e18633151901b603a8073028900c60188b1080cf013c3ef820709c631bc07d8170807b3c8c508803c806b000423380670006049400d862d005a01c40018001024a00d409c8b26806b003c0018001024a019c233801b0c5a27fc3ac83b10d3e230c46382d3006a2cd45668257013e32644a98161014620bc25281d50a9e1c7a01ac69f000218b423383b129a624fc197809b02c2271c01a4067800600040928087001e014408e8141004b02f4001401b801e2adc0708ab08007003c01281530006054431680010036070c2db8cc5051a) (q (ReplayFast.packedGroup 5 0x1c940aa400f805e02540ca8092800f0004003800f0942000428380010b6e124439d8644801f0004005846b0942114c06c844309b600bc010400b8006000400384911c621552003c0010942124422980070016003c0048899012a02fc49a802f066a05dc3f681f5184a07ac026844f00fe1fac6948ccb01e619f43588190801f0004229846b01b2003c2b380011eba128200ac4430711003e00386ef126a44246bd86b100c9002e02e80078002000c2aa80070496141a003c0010922114c2508007001336642b340078002001c44c85c5012a02fc229802f03ce072c0cb80d10d6e07dc10084eb0276009407e86db085623ba003c0010942114c2358007000215542838443088e34c44768839060a0004001849127da00040018005092200e49f48208800f000406c846b08a61284060850a800b00042a44003835200060078007000a000405f80090016070c16c814700060064055815118de01bc1c04003800e00040058005107a226c45c80030f7608541eb8cdf1682341c126890d020e1c4a005c00f000e054c004818b000a000c3dd813f0016005400c8151052a051c5fb86db0291005600280350017001c00480050006000410a800b029604c2005c009000e000c10a82a504e204fc007818b054e051c481808d002900260058005000e0004007800903ae33b40a8819919d6015409f400b8012001c000800519d604fc04a800f03ae000c10a801702a2030c0508259028d002600280350002001404a80070006085400b80a100c5001e0028001000e33ac004400780061eec00d8005021e1d349c080770002056c003800b001e047c1d7887f031e0742004c00508ce0074004800f000e001400d8199008602144048df100a5007600d80350009006e0058003000a0204003804b0f32309c00d86950089006e0018b1f0f862b0a003c0070009002e000800b000a066c027881d02e21d3400187bb174a044426a874701e1002e00280010016070c16c8081008600142c9800b8016007400d8081184e231434a829d0d360fd450980cb1621006e040801d184e231434483db000a000c3dd8001113e172c3a384f7003605a4072816a803b0004005849504660004017800b1132000404a800f017e040c068944d0115002e00b80050192001400b80030f76003c428803b21e2221c198800a8037226405f9021022a316c340401780560016001800f000202fc00b8005038622e400d814f0f820374033804f02a200f4075801d289a1a2c8108147242212e448e85b303c9006e00080051172070c001800f0036008c01380a7023e1a5468640278036000c011800f000200140e180170f76) (ReplayFast.packedGroup 4 0x1000a00243e3874d0b66016c31d84f700b248ca000c0030002001c02384930a0d002600180010012001c283804723150026002804500060004003849b0a0d001e0028ced000e0014001863521e203e40f84007814a00160008003000e002448e80050a46011c09b8eef08d5002600080070092070a002c0010006001c0e18047001200140088006800b000c0008007008e070c0028009a316141a002c00700fa222c444891f000a035c31986f9032e06ac03a8562800b0004003807d0922247c25087430c6a00140048db30acd002644583350fd6065c03a943f033900160018001000a001c0b785ad03861554347815700fa022425685d508d6124448f84a10e86011c415882f1062242436d870d0012159c3df825702160c244d98bcf00160034393400b800212443b180af0cd10026445802f03620612003c00111fe00040018009008e3a642aa8007003e000427f40098002114c4a880010012001c023800b00e21552005c00100061e6428340098002000c003845309420024023805711861a2405f8c490e8a1b6c0b1801318de236a004c001000e07342b384a104ae114c23580d90029001e00088ff0002002c003800f08a6000425080090921003e04a80bf126a05dc3f681f503d6113c00786f7005e24d46948de31af6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458323 : (runProg 6 (evenMask 217) (s2458323,get4 s2458323 0) p2458323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  intro h27 h28 h53 h58 h59 h61 h64 h91 h100 h107 h120 h122 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458323 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R u53 Z2722 53) u61 61) u181 181),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z804 1),Z3904,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1506,(R u107 Z2197 107)⟩,⟨⟨(R u7 Z293 7),(R u121 Z2936 121),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R (R Z975 u28 28) u148 148),Z3993,(R (R Z975 u28 28) u148 148),(R (R Z975 u28 28) u148 148)⟩,Z1620,Z2325⟩,⟨⟨Z469,Z3257,Z469,Z469⟩,⟨(R u7 Z1130 7),Z4100,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1827 100),(R u107 Z2419 107)⟩,⟨⟨(R u6 Z647 6),Z3445,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1333 27),(R u7 Z1976 7),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2793 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z3926,Z849,Z849⟩,Z1526,(R u107 Z2220 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3052,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1002,Z4015,Z1002,Z1002⟩,Z1639,Z2342⟩,⟨⟨(R (R Z550 u28 28) u140 140),Z3300,(R (R Z550 u28 28) u140 140),(R (R Z550 u28 28) u140 140)⟩,⟨(R Z1186 u56 56),Z4141,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u100 Z1847 100),Z2464⟩,⟨⟨Z682,Z3550,Z682,Z682⟩,Z1419,(R (R Z2034 u36 36) u56 56),Z2623⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2839 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z889,Z3947,Z889,Z889⟩,(R u27 Z1546 27),(R u107 (R u100 Z2257 100) 107)⟩,⟨⟨(R Z391 u137 137),Z3178,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1057,Z4039,Z1057,Z1057⟩,(R u65 Z1685 65),Z2366⟩,⟨⟨Z574,Z3321,Z574,Z574⟩,(R u57 Z1226 57),(R (R Z1903 u69 69) u117 117),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z726 71),Z3663,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1451 u61 61) u157 157),(R Z2086 u43 43),Z2656⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2899 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z925,Z3973,Z925,Z925⟩,(R Z1583 u91 91),Z2283⟩,⟨⟨Z437,(R Z3207 u122 122),Z437,Z437⟩,⟨(R u70 Z1095 70),Z4062,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1733 100),Z2386⟩,⟨⟨Z612,Z3384,Z612,Z612⟩,(R (R Z1290 u28 28) u154 154),(R u70 Z1941 70),Z2560⟩,⟨⟨Z771,Z3793,Z771,Z771⟩,Z1484,(R (R Z2138 u58 58) u170 170),(R u100 Z2687 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3908,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,(R u107 Z2203 107)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2940 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z979,Z3999,Z979,Z979⟩,Z1624,Z2329⟩,⟨⟨(R u27 Z477 27),Z3261,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1144 71),Z4116,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1831 100),Z2424⟩,⟨⟨(R u6 Z653 6),Z3472,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),(R u71 Z1991 71),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2804 u117 117),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,Z3934,Z860,Z860⟩,Z1533,Z2235⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3101 u122 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u53 Z1017 53),Z4021,(R u53 Z1017 53),(R u53 Z1017 53)⟩,(R u1 Z1649 1),Z2348⟩,⟨⟨Z554,(R u120 Z3304 120),Z554,Z554⟩,⟨Z1194,Z4147,Z1194,Z1194⟩,(R u100 Z1851 100),Z2474⟩,⟨⟨(R u7 Z695 7),Z3602,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1423 u91 91),(R u120 (R u100 Z2043 100) 120),Z2638⟩⟩,⟨⟨⟨Z141,Z2850,Z141,Z141⟩,⟨Z896,Z3953,Z896,Z896⟩,(R u27 Z1552 27),Z2261⟩,⟨⟨(R u65 Z403 65),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1069 6),Z4045,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,Z2371⟩,⟨⟨Z578,Z3327,Z578,Z578⟩,(R u57 Z1234 57),(R u6 Z1912 6),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u71 Z732 71),Z3690,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,(R u121 Z2100 121),Z2675⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2904 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z945 u91 91),Z3977,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1590,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z446,Z3231,Z446,Z446⟩,⟨(R u70 Z1102 70),Z4082,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1758,Z2398⟩,⟨⟨Z622,Z3390,Z622,Z622⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1949 70),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z778,Z3854,Z778,Z778⟩,Z1488,(R (R Z2143 u58 58) u170 170),(R u120 Z2691 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u53 Z2761 53),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3914,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R u107 Z2209 107)⟩,⟨⟨(R u71 Z308 71),(R u121 Z2944 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z989,Z4003,Z989,Z989⟩,Z1629,Z2333⟩,⟨⟨(R u107 Z504 107),(R u120 Z3292 120),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1152 71),Z4122,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1835 100),Z2435⟩,⟨⟨(R u70 Z667 70),Z3517,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u71 Z1999 71),Z2607⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u53 Z2819 53),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3938,Z873,Z873⟩,Z1537,(R (R Z2244 u36 36) u43 43)⟩,⟨⟨Z368,(R u121 Z3132 121),Z368,Z368⟩,⟨Z1031,Z4026,Z1031,Z1031⟩,(R u1 Z1658 1),Z2357⟩,⟨⟨Z559,(R u120 Z3308 120),Z559,Z559⟩,⟨(R u120 Z1202 120),Z4155,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u53 Z1866 53),Z2484⟩,⟨⟨(R u7 Z703 7),Z3633,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,(R u120 Z2051 120),Z2642⟩⟩,⟨⟨⟨Z188,(R u120 Z2888 120),Z188,Z188⟩,⟨Z902,Z3961,Z902,Z902⟩,Z1563,Z2265⟩,⟨⟨Z417,Z3187,Z417,Z417⟩,⟨(R u6 Z1076 6),Z4050,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1720 100),Z2377⟩,⟨⟨Z596,Z3353,Z596,Z596⟩,(R u121 Z1252 121),(R u6 Z1920 6),(R u121 Z2523 121)⟩,⟨⟨Z749,Z3703,Z749,Z749⟩,Z1476,(R u121 Z2107 121),(R u120 (R u100 Z2679 100) 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2909 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z3981,Z951,Z951⟩,(R (R (R Z1612 u28 28) u64 64) u160 160),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z453,(R (R (R Z3236 u59 59) u64 64) u191 191),Z453,Z453⟩,⟨(R u7 Z1116 7),Z4088,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1775 100),Z2410⟩,⟨⟨(R Z631 u69 69),Z3417,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1307,Z1958,Z2571⟩,⟨⟨Z787,Z3896,Z787,Z787⟩,Z1493,Z2156,(R u53 Z2703 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2779 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z837 65),Z3922,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1520,(R u107 Z2216 107)⟩,⟨⟨(R u71 Z312 71),(R u121 (R u107 Z3028 107) 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z4011,Z998,Z998⟩,Z1635,Z2337⟩,⟨⟨Z527,Z3296,Z527,Z527⟩,⟨Z1158,Z4137,Z1158,Z1158⟩,(R u100 Z1839 100),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u70 Z674 70),Z3545,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,(R u71 Z2004 71),(R Z2617 u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z3943,Z880,Z880⟩,(R u27 Z1541 27),(R u107 Z2253 107)⟩,⟨⟨(R u1 Z377 1),(R u121 Z3144 121),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4032,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u65 Z1676 65),Z2361⟩,⟨⟨Z564,Z3317,Z564,Z564⟩,⟨Z1216,Z4166,Z1216,Z1216⟩,Z1883,Z2488⟩,⟨⟨(R u71 Z717 71),Z3644,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1436,(R u57 Z2072 57),Z2646⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u120 Z2894 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u27 Z909 27),Z3965,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1575,Z2276⟩,⟨⟨Z428,Z3200,Z428,Z428⟩,⟨(R u70 Z1086 70),Z4056,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1725,Z2381⟩,⟨⟨(R Z604 u5 5),Z3376,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1269,(R u6 Z1925 6),Z2541⟩,⟨⟨Z758,Z3750,Z758,Z758⟩,Z1480,Z2124,(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2927 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z958,Z3987,Z958,Z958⟩,Z1616,Z2306⟩,⟨⟨Z460,Z3245,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4094,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1784,(R u107 Z2414 107)⟩,⟨⟨(R u6 Z638 6),Z3425,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1318 u122 122),(R u7 Z1968 7),Z2580⟩,⟨⟨(R u1 Z795 1),Z3900,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,(R Z2166 u122 122),(R u53 Z2710 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R u53 Z2724 53) u61 61) u181 181),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z806 1),Z3905,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1508,(R u107 Z2198 107)⟩,⟨⟨(R u7 Z295 7),(R u121 Z2937 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z976 u28 28) u148 148),Z3994,(R (R Z976 u28 28) u148 148),(R (R Z976 u28 28) u148 148)⟩,Z1621,Z2326⟩,⟨⟨Z472,Z3258,Z472,Z472⟩,⟨(R Z1132 u151 151),Z4101,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R u100 Z1828 100),(R u107 Z2420 107)⟩,⟨⟨(R u6 Z648 6),Z3446,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1334 27),(R u7 Z1977 7),Z2590⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2794 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z3927,Z854,Z854⟩,Z1528,(R u107 Z2221 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3096,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1003,Z4016,Z1003,Z1003⟩,Z1640,Z2343⟩,⟨⟨(R (R Z551 u28 28) u140 140),(R u120 Z3301 120),(R (R Z551 u28 28) u140 140),(R (R Z551 u28 28) u140 140)⟩,⟨(R Z1187 u56 56),Z4144,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u100 Z1848 100),Z2467⟩,⟨⟨Z686,Z3598,Z686,Z686⟩,Z1420,(R u100 Z2038 100),Z2627⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2840 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z3948,Z892,Z892⟩,(R u27 Z1547 27),(R u107 (R u100 Z2258 100) 107)⟩,⟨⟨(R u65 Z396 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1060 6),Z4040,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1687,Z2367⟩,⟨⟨Z575,Z3322,Z575,Z575⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z1904 u69 69) u117 117),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u71 Z727 71),Z3668,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1452 u61 61) u157 157),(R u121 (R u107 Z2093 107) 121),Z2662⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2901 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z928,Z3974,Z928,Z928⟩,(R Z1585 u91 91),Z2285⟩,⟨⟨Z440,(R Z3209 u122 122),Z440,Z440⟩,⟨(R u70 Z1097 70),Z4077,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1736,Z2390⟩,⟨⟨Z616,Z3385,Z616,Z616⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R u70 Z1944 70),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z772,Z3817,Z772,Z772⟩,Z1485,(R (R Z2140 u58 58) u170 170),Z2688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u53 Z2758 53),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3911,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,(R u107 Z2204 107)⟩,⟨⟨(R u71 Z301 71),(R u121 Z2941 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z980,Z4000,Z980,Z980⟩,Z1626,Z2330⟩,⟨⟨(R u27 Z480 27),Z3262,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1146 71),Z4117,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1832 100),(R u107 Z2425 107)⟩,⟨⟨(R Z656 u142 142),Z3488,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),(R u71 Z1993 71),Z2594⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2806,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z3935,Z863,Z863⟩,Z1534,Z2236⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3102 u122 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u53 Z1019 53),Z4023,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u1 Z1650 1),Z2351⟩,⟨⟨Z555,(R u120 Z3305 120),Z555,Z555⟩,⟨(R u120 Z1196 120),Z4150,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1852,Z2476⟩,⟨⟨(R u7 Z697 7),Z3606,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1424 u91 91),(R u120 Z2045 120),Z2639⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z2858 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z897,Z3954,Z897,Z897⟩,(R u27 Z1553 27),Z2262⟩,⟨⟨(R u65 Z405 65),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z4046,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1710,Z2372⟩,⟨⟨Z579,Z3328,Z579,Z579⟩,(R u57 Z1235 57),(R u6 Z1914 6),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z735,Z3691,Z735,Z735⟩,Z1466,(R u121 (R u107 Z2102 107) 121),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2906 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z948 u91 91),Z3978,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1601,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z448,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z448,Z448⟩,⟨(R u70 Z1103 70),Z4083,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1768 u36 36) u43 43),(R Z2404 u43 43)⟩,⟨⟨Z625,Z3412,Z625,Z625⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u70 Z1950 70),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z781,Z3866,Z781,Z781⟩,Z1490,Z2150,(R u120 (R u100 Z2692 100) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u53 Z2762 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z832 65),Z3917,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,(R u107 Z2211 107)⟩,⟨⟨(R u71 Z309 71),(R (R u121 Z2945 121) u122 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z991,Z4004,Z991,Z991⟩,Z1630,Z2334⟩,⟨⟨(R u107 Z507 107),Z3293,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1153 71),Z4132,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1836 100),Z2436⟩,⟨⟨(R u70 Z668 70),Z3519,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1412,(R u71 Z2000 71),Z2610⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u53 Z2820 53),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z3940,Z875,Z875⟩,Z1538,(R u107 Z2250 107)⟩,⟨⟨(R u1 Z370 1),(R u121 Z3137 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z4029,Z1032,Z1032⟩,(R Z1661 u161 161),Z2358⟩,⟨⟨Z560,Z3309,Z560,Z560⟩,⟨(R u120 Z1204 120),Z4156,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u53 Z1869 53),Z2485⟩,⟨⟨(R u7 Z704 7),Z3635,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1429,(R u120 (R u100 Z2054 100) 120),Z2643⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2889 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z903 27),Z3962,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1564,(R u100 Z2266 100)⟩,⟨⟨Z421,Z3192,Z421,Z421⟩,⟨(R u6 Z1077 6),Z4052,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1721 100),Z2378⟩,⟨⟨Z599,Z3372,Z599,Z599⟩,(R u121 Z1260 121),(R u6 Z1921 6),(R u121 Z2528 121)⟩,⟨⟨Z751,Z3725,Z751,Z751⟩,Z1477,(R u121 Z2109 121),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2910 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z952,Z3982,Z952,Z952⟩,(R (R (R Z1613 u28 28) u64 64) u160 160),Z2303⟩,⟨⟨Z454,(R (R (R Z3237 u59 59) u61 61) u191 191),Z454,Z454⟩,⟨(R u7 Z1118 7),Z4089,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u107 (R u100 Z1777 100) 107),Z2411⟩,⟨⟨(R Z632 u69 69),Z3420,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1309,(R u7 Z1962 7),Z2573⟩,⟨⟨Z789,Z3897,Z789,Z789⟩,Z1494,Z2161,(R u53 Z2704 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2790 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z840,Z3923,Z840,Z840⟩,Z1522,(R u107 Z2217 107)⟩,⟨⟨(R u71 Z313 71),(R u121 Z3036 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z4012,Z999,Z999⟩,Z1636,Z2339⟩,⟨⟨Z528,Z3297,Z528,Z528⟩,⟨Z1163,Z4138,Z1163,Z1163⟩,(R u100 Z1840 100),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z676 70),Z3546,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,Z2005,(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2831 u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z3944,Z882,Z882⟩,Z1543,(R u107 (R u100 Z2254 100) 107)⟩,⟨⟨(R u1 Z379 1),(R u121 Z3150 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4034,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u65 Z1679 65),Z2362⟩,⟨⟨Z566,Z3318,Z566,Z566⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4167,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1889,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z720 71),Z3645,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1440,(R u57 Z2074 57),Z2647⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2895 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u27 Z913 27),Z3966,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1576,Z2278⟩,⟨⟨Z431,Z3204,Z431,Z431⟩,⟨(R u70 Z1089 70),Z4057,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1727,Z2382⟩,⟨⟨Z607,Z3378,Z607,Z607⟩,Z1274,(R u70 Z1935 70),Z2547⟩,⟨⟨Z760,Z3754,Z760,Z760⟩,Z1481,Z2126,(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2928 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z963,Z3988,Z963,Z963⟩,Z1617,Z2309⟩,⟨⟨Z463,Z3247,Z463,Z463⟩,⟨(R u7 Z1126 7),Z4095,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u107 Z1786 107),(R u107 Z2415 107)⟩,⟨⟨(R u6 Z641 6),Z3427,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1319 u122 122),(R u7 Z1971 7),Z2583⟩,⟨⟨(R u1 Z798 1),Z3901,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,(R Z2167 u122 122),(R u53 Z2712 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R u53 Z2725 53) u61 61) u181 181),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z808 1),Z3906,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1509,(R u107 Z2200 107)⟩,⟨⟨(R u7 Z296 7),(R u121 Z2938 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z977 u28 28) u148 148),Z3997,(R (R Z977 u28 28) u148 148),(R (R Z977 u28 28) u148 148)⟩,Z1622,Z2327⟩,⟨⟨Z473,Z3259,Z473,Z473⟩,⟨(R u71 Z1139 71),Z4114,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1829 100),(R u107 Z2421 107)⟩,⟨⟨(R u6 Z650 6),Z3469,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1336 27),(R u7 Z1978 7),(R Z2591 u122 122)⟩⟩,⟨⟨⟨Z35,Z2796,Z35,Z35⟩,⟨Z856,Z3928,Z856,Z856⟩,Z1531,(R u107 Z2222 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3099 u122 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1004,Z4018,Z1004,Z1004⟩,(R u1 Z1644 1),Z2345⟩,⟨⟨(R (R Z552 u28 28) u140 140),Z3302,(R (R Z552 u28 28) u140 140),(R (R Z552 u28 28) u140 140)⟩,⟨Z1191,Z4145,Z1191,Z1191⟩,(R u100 Z1849 100),Z2470⟩,⟨⟨(R u7 Z691 7),Z3599,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,(R u120 Z2040 120),Z2632⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2841 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z3951,Z894,Z894⟩,Z1549,(R u107 Z2259 107)⟩,⟨⟨(R u65 Z399 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),Z4041,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,Z2368⟩,⟨⟨Z576,Z3323,Z576,Z576⟩,(R u57 (R u27 Z1231 27) 57),Z1905,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z729 71),Z3670,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1453 u61 61) u157 157),(R u121 Z2096 121),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2902 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z931,Z3975,Z931,Z931⟩,(R Z1586 u91 91),Z2289⟩,⟨⟨Z442,(R Z3210 u122 122),Z442,Z442⟩,⟨(R u70 Z1099 70),Z4079,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1744,Z2392⟩,⟨⟨Z618,Z3386,Z618,Z618⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R u70 Z1946 70),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z775,Z3821,Z775,Z775⟩,Z1486,(R (R Z2141 u58 58) u170 170),(R u100 Z2689 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u53 Z2759 53),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z826 65),Z3912,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,(R u107 Z2206 107)⟩,⟨⟨(R u71 Z302 71),(R u121 Z2942 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,Z4001,Z982,Z982⟩,Z1627,Z2331⟩,⟨⟨(R Z496 u43 43),Z3263,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1148 71),Z4120,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1833 100),(R u107 Z2427 107)⟩,⟨⟨(R u70 Z661 70),Z3491,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),(R u71 Z1994 71),Z2598⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u53 Z2817 53),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z3936,Z866,Z866⟩,(R u27 Z1535 27),Z2239⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3103,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u53 Z1022 53),Z4024,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u1 Z1653 1),Z2355⟩,⟨⟨Z556,Z3306,Z556,Z556⟩,⟨(R u120 Z1198 120),Z4151,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1857,Z2482⟩,⟨⟨(R u7 Z700 7),Z3613,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1425 u91 91),(R u100 Z2048 100),Z2640⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u120 Z2886 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z898,Z3957,Z898,Z898⟩,Z1558,(R u100 Z2263 100)⟩,⟨⟨(R u65 Z408 65),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z4047,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1715 u36 36),Z2374⟩,⟨⟨Z580,Z3351,Z580,Z580⟩,(R u121 Z1249 121),(R u6 Z1915 6),(R u121 Z2516 121)⟩,⟨⟨Z739,Z3696,Z739,Z739⟩,Z1468,(R u121 (R u107 Z2104 107) 121),Z2677⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2907 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z949 u91 91),Z3979,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R (R Z1609 u28 28) u64 64) u160 160),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z450,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z450,Z450⟩,⟨Z1105,Z4084,Z1105,Z1105⟩,(R (R Z1771 u36 36) u43 43),(R Z2408 u43 43)⟩,⟨⟨(R Z627 u69 69),Z3413,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1296,(R u70 Z1951 70),Z2568⟩,⟨⟨Z784,Z3868,Z784,Z784⟩,Z1491,Z2152,(R u100 Z2693 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2770,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z834 65),Z3918,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1518,(R u107 Z2213 107)⟩,⟨⟨(R u71 Z310 71),(R u121 Z3026 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z992,Z4009,Z992,Z992⟩,Z1633,Z2335⟩,⟨⟨(R u107 Z513 107),Z3294,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1155 71),Z4133,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1837 100),Z2439⟩,⟨⟨(R u70 Z670 70),Z3522,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1413,(R u71 Z2002 71),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u53 Z2821 53),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z3941,Z876,Z876⟩,(R u27 Z1539 27),(R u107 (R u100 Z2251 100) 107)⟩,⟨⟨(R u1 Z373 1),(R u121 Z3138 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4030,Z1035,Z1035⟩,(R u65 Z1670 65),Z2359⟩,⟨⟨Z561,(R u120 Z3310 120),Z561,Z561⟩,⟨(R u120 Z1207 120),Z4157,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R Z1874 u5 5),Z2486⟩,⟨⟨(R u7 Z706 7),Z3641,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1430,Z2064,Z2644⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2890 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z905,Z3963,Z905,Z905⟩,Z1569,(R u100 Z2267 100)⟩,⟨⟨Z424,Z3198,Z424,Z424⟩,⟨(R Z1079 u150 150),Z4054,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u100 Z1722 100),Z2379⟩,⟨⟨(R Z601 u5 5),Z3373,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1261 121),(R u6 Z1923 6),(R u121 Z2529 121)⟩,⟨⟨Z752,Z3746,Z752,Z752⟩,Z1478,Z2117,(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2911 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z954,Z3983,Z954,Z954⟩,Z1614,Z2304⟩,⟨⟨Z457,Z3239,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4091,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1778 100),Z2412⟩,⟨⟨Z633,Z3422,Z633,Z633⟩,Z1312,(R u7 Z1965 7),Z2577⟩,⟨⟨Z790,Z3898,Z790,Z790⟩,Z1496,(R Z2164 u122 122),(R u53 Z2706 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2791 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z3924,Z845,Z845⟩,Z1523,(R u107 Z2218 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 (R u107 Z3037 107) 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,Z4013,Z1000,Z1000⟩,Z1637,Z2340⟩,⟨⟨Z534,(R u120 Z3298 120),Z534,Z534⟩,⟨Z1168,Z4139,Z1168,Z1168⟩,(R u100 Z1841 100),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u70 Z677 70),Z3547,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,Z2011,(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2837 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z3945,Z884,Z884⟩,Z1544,(R u107 Z2255 107)⟩,⟨⟨(R u1 Z383 1),(R Z3155 u117 117),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4035,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u65 Z1682 65),Z2363⟩,⟨⟨Z569,Z3319,Z569,Z569⟩,(R u57 Z1223 57),(R (R Z1901 u69 69) u117 117),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u71 Z721 71),Z3651,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1442,(R u57 Z2081 57),Z2649⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2896 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u27 Z916 27),Z3967,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1581 u91 91),Z2280⟩,⟨⟨Z433,(R Z3205 u122 122),Z433,Z433⟩,⟨(R u70 Z1091 70),Z4060,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1730 100),Z2384⟩,⟨⟨Z609,Z3380,Z609,Z609⟩,Z1275,(R u70 Z1938 70),Z2548⟩,⟨⟨Z763,Z3756,Z763,Z763⟩,Z1482,Z2132,(R u120 (R u100 Z2685 100) 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z972 u28 28) u148 148),Z3989,(R (R Z972 u28 28) u148 148),(R (R Z972 u28 28) u148 148)⟩,Z1618,Z2323⟩,⟨⟨Z466,Z3251,Z466,Z466⟩,⟨(R u7 Z1127 7),Z4096,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u107 Z1789 107),Z2416⟩,⟨⟨(R u6 Z642 6),Z3441,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1320 u122 122),(R u7 Z1973 7),Z2586⟩,⟨⟨(R u1 Z800 1),Z3902,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1502,(R Z2168 u122 122),(R u53 Z2713 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R u53 Z2726 53) u61 61) u181 181),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z814 u145 145),Z3907,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1510,(R u107 Z2201 107)⟩,⟨⟨(R u7 Z297 7),(R u121 Z2939 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z978,Z3998,Z978,Z978⟩,Z1623,Z2328⟩,⟨⟨Z474,Z3260,Z474,Z474⟩,⟨(R u71 Z1142 71),Z4115,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1830 100),Z2422⟩,⟨⟨(R u6 Z651 6),Z3470,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1339 27),(R u71 Z1988 71),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2797,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z3933,Z858,Z858⟩,Z1532,Z2223⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3100 u122 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u53 Z1013 53),Z4019,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u1 Z1647 1),Z2346⟩,⟨⟨(R (R Z553 u28 28) u140 140),Z3303,(R (R Z553 u28 28) u140 140),(R (R Z553 u28 28) u140 140)⟩,⟨(R u120 Z1193 120),Z4146,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u100 Z1850 100),Z2473⟩,⟨⟨(R u7 Z694 7),Z3601,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1422 u91 91),(R u100 Z2042 100),Z2633⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2849,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z895,Z3952,Z895,Z895⟩,Z1550,(R u100 Z2260 100)⟩,⟨⟨(R u65 Z402 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1067 6),Z4042,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1698,Z2369⟩,⟨⟨Z577,Z3324,Z577,Z577⟩,(R u57 (R u27 Z1232 27) 57),(R u6 Z1909 6),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z730 71),Z3689,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1454 u61 61) u157 157),(R u121 Z2098 121),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2903 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z937,Z3976,Z937,Z937⟩,Z1587,Z2294⟩,⟨⟨Z443,Z3211,Z443,Z443⟩,⟨(R u70 Z1100 70),Z4081,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,Z2396⟩,⟨⟨Z619,Z3388,Z619,Z619⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R u70 Z1947 70),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z777,Z3823,Z777,Z777⟩,Z1487,(R (R Z2142 u58 58) u170 170),(R u120 (R u100 Z2690 100) 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u53 Z2760 53),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z828 65),Z3913,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,(R u107 Z2207 107)⟩,⟨⟨(R u71 Z303 71),(R u121 Z2943 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z985,Z4002,Z985,Z985⟩,Z1628,Z2332⟩,⟨⟨Z501,Z3291,Z501,Z501⟩,⟨(R u71 Z1150 71),Z4121,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1834 100),Z2432⟩,⟨⟨(R u70 Z664 70),Z3501,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R u71 Z1997 71),Z2601⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u53 Z2818 53),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3937,Z868,Z868⟩,Z1536,Z2242⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3104 u122 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1025 u5 5),Z4025,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1655 1),Z2356⟩,⟨⟨Z558,(R u120 Z3307 120),Z558,Z558⟩,⟨Z1200,Z4152,Z1200,Z1200⟩,(R u53 Z1860 53),Z2483⟩,⟨⟨(R u7 Z701 7),Z3632,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1426 u91 91),(R u120 (R u100 Z2049 100) 120),Z2641⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u120 Z2887 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u27 Z900 27),Z3958,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1562,(R u100 Z2264 100)⟩,⟨⟨(R u65 Z411 65),Z3186,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1074 6),Z4049,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1716 u36 36),Z2376⟩,⟨⟨Z590,Z3352,Z590,Z590⟩,(R u121 Z1251 121),(R u6 Z1918 6),(R u121 Z2522 121)⟩,⟨⟨Z745,Z3697,Z745,Z745⟩,Z1475,(R u121 (R u107 Z2106 107) 121),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2908 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z950 u91 91),Z3980,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R (R Z1610 u28 28) u64 64) u160 160),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z451,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z451,Z451⟩,⟨Z1110,Z4087,Z1110,Z1110⟩,(R u107 (R u100 Z1774 100) 107),(R u107 Z2409 107)⟩,⟨⟨(R Z628 u69 69),Z3415,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1306,Z1952,Z2570⟩,⟨⟨Z786,Z3895,Z786,Z786⟩,Z1492,Z2154,(R u53 Z2701 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2771,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z835 65),Z3921,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1519,(R u107 Z2214 107)⟩,⟨⟨(R u71 Z311 71),(R u121 Z3027 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z994,Z4010,Z994,Z994⟩,Z1634,Z2336⟩,⟨⟨(R Z521 u91 91),(R u120 Z3295 120),(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1156 71),Z4134,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1838 100),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u70 Z673 70),Z3524,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1414,(R u71 Z2003 71),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨Z88,Z2823,Z88,Z88⟩,⟨Z878,Z3942,Z878,Z878⟩,(R u27 Z1540 27),(R u107 Z2252 107)⟩,⟨⟨(R u1 Z376 1),(R u121 Z3143 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z4031,Z1041,Z1041⟩,(R u65 Z1673 65),Z2360⟩,⟨⟨Z563,Z3313,Z563,Z563⟩,⟨Z1210,Z4165,Z1210,Z1210⟩,Z1880,Z2487⟩,⟨⟨(R u71 Z714 71),Z3642,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1431,(R u57 Z2070 57),Z2645⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2893 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z907 27),Z3964,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1570,(R u100 Z2269 100)⟩,⟨⟨Z425,Z3199,Z425,Z425⟩,⟨Z1084,Z4055,Z1084,Z1084⟩,Z1724,Z2380⟩,⟨⟨(R Z602 u5 5),Z3375,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1263 u91 91),(R u6 Z1924 6),(R Z2537 u117 117)⟩,⟨⟨Z755,Z3749,Z755,Z755⟩,Z1479,Z2122,Z2682⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2926 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z957,Z3984,Z957,Z957⟩,Z1615,Z2305⟩,⟨⟨Z459,Z3244,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4093,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u107 (R u100 Z1780 100) 107),(R u107 Z2413 107)⟩,⟨⟨(R u6 Z635 6),Z3424,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1317 u122 122),(R u7 Z1967 7),Z2579⟩,⟨⟨Z792,Z3899,Z792,Z792⟩,Z1497,Z2165,(R u53 Z2707 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2792 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z3925,Z847,Z847⟩,Z1525,(R u107 Z2219 107)⟩,⟨⟨Z315,(R u121 (R u107 Z3039 107) 121),Z315,Z315⟩,⟨Z1001,Z4014,Z1001,Z1001⟩,Z1638,Z2341⟩,⟨⟨(R (R Z548 u28 28) u140 140),(R u120 Z3299 120),(R (R Z548 u28 28) u140 140),(R (R Z548 u28 28) u140 140)⟩,⟨Z1174,Z4140,Z1174,Z1174⟩,(R u100 Z1846 100),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u70 Z679 70),Z3548,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1418,Z2013,(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2838 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z886,Z3946,Z886,Z886⟩,(R u27 Z1545 27),(R u107 Z2256 107)⟩,⟨⟨(R u1 Z385 1),Z3158,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4037,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u65 Z1684 65),Z2365⟩,⟨⟨Z570,Z3320,Z570,Z570⟩,(R u57 Z1225 57),(R (R Z1902 u69 69) u117 117),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z723 71),Z3661,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2083 57),Z2651⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2898 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z921,Z3968,Z921,Z921⟩,(R Z1582 u91 91),Z2281⟩,⟨⟨Z434,(R Z3206 u122 122),Z434,Z434⟩,⟨(R u70 Z1093 70),Z4061,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1731 100),Z2385⟩,⟨⟨Z610,Z3382,Z610,Z610⟩,Z1277,(R u70 Z1940 70),Z2551⟩,⟨⟨Z769,Z3757,Z769,Z769⟩,Z1483,Z2135,(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u121 Z2935 121),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R (R Z973 u28 28) u148 148),Z3990,(R (R Z973 u28 28) u148 148),(R (R Z973 u28 28) u148 148)⟩,Z1619,Z2324⟩,⟨⟨Z468,Z3256,Z468,Z468⟩,⟨(R u7 Z1129 7),Z4099,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1826 100),Z2418⟩,⟨⟨(R u6 Z644 6),Z3443,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1321 u122 122),(R u7 Z1974 7),(R Z2588 u122 122)⟩,⟨⟨(R u1 Z802 1),Z3903,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1505,(R Z2169 u122 122),(R (R (R u53 Z2721 53) u61 61) u181 181)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458323 ok2458323)
