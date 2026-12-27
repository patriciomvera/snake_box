import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304224751809) (lf 286739) (lf 286739)) (lf 1400875) (lf 1597507) (lf 139103053766813)) (node (node (lf 954862087519248530) (lf 3506485) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751783081) (lf 1044953874766004360) (lf 15772442787)) (node (node (lf 4093878293) (lf 3285391) (lf 4093878293) (lf 4093878293)) (lf 35737953542169) (lf 6107619411) (lf 61030211084331)) (node (node (lf 15235080355) (lf 119859250413626) (lf 15235080355) (lf 15235080355)) (lf 139101174472891) (lf 136903762043093) (lf 2056439))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (lf 1417261) (lf 55531042086981) (lf 6376054815)) (node (node (lf 117657945956498) (lf 3408193) (lf 117657945956498) (lf 117657945956498)) (lf 12550840499) (lf 981897982156300482) (lf 130307766132933)) (node (node (lf 2214846487) (lf 3539321) (lf 2214846487) (lf 2214846487)) (lf 136902151184553) (lf 48933972369429) (lf 129207851638955)) (node (node (lf 99517413499043) (lf 117661971955796) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401632412) (lf 16711884953) (lf 206716307046488))) (node (node (node (lf 10134659219) (lf 3227925) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 56630687948871) (lf 17248805073)) (node (node (lf 101715094446217) (lf 3424597) (lf 101715094446217) (lf 101715094446217)) (lf 101716973740181) (lf 14832771277) (lf 13208364209916567142438)) (node (node (lf 14966579351) (lf 125354526933016) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 121510330671253) (lf 13429788191944845393964)) (node (node (lf 6912548903) (lf 1785946) (lf 6912548903) (lf 6912548903)) (lf 105565935583406) (lf 121510733439131) (lf 16980598971))) (node (node (node (lf 46732801187861) (lf 3227943) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 14564335815) (lf 6778806339)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (lf 1396149973103820822) (lf 16040730831) (lf 66527500755045)) (node (node (lf 864779649745649816) (lf 136350717116456) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723570860085) (lf 135804250415303) (lf 61030076833839)) (node (node (lf 89464347826474012186542088) (lf 138555109113976) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197744825) (lf 51133398294557) (lf 141304224653501)))) (node (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 97322144410151951708749891) (lf 16980353229)) (node (node (lf 47830433718291) (lf 3424567) (lf 47830433718291) (lf 47830433718291)) (lf 105564995961000) (lf 12175256455500821782594) (lf 59930162520133)) (node (node (lf 10537361557) (lf 3391859) (lf 10537361557) (lf 10537361557)) (lf 66524279119897) (lf 6107586579) (lf 13355938164705535279146)) (node (node (lf 29139809902627) (lf 1523770) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 14564384921) (lf 2056419))) (node (node (node (lf 647199) (lf 3178765) (lf 647199) (lf 647199)) (lf 3288703013) (lf 14295802051) (lf 14967070879)) (node (node (lf 18143619768341) (lf 3391811) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 1679437) (lf 1062977070778040516)) (node (node (lf 4228112411) (lf 3391869) (lf 4228112411) (lf 4228112411)) (lf 1116998273120764072) (lf 51133264076869) (lf 9224444023324234301610)) (node (node (lf 125905692598437) (lf 128657088397396) (lf 125905692598437) (lf 125905692598437)) (lf 4362592315) (lf 51133398278219) (lf 1693419987324829752))) (node (node (node (lf 10403111059) (lf 3490073) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486564) (lf 14430036163) (lf 17248788689)) (node (node (lf 7969822190145161576596) (lf 3424599) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973625493) (lf 15906611405) (lf 135805324288167)) (node (node (lf 35736342749209) (lf 136349643374616) (lf 35736342749209) (lf 35736342749209)) (lf 102816351084699) (lf 990909030104334484) (lf 139104127639757)) (node (node (lf 96218610196643) (lf 1867876) (lf 96218610196643) (lf 96218610196643)) (lf 1581121) (lf 138003676356811) (lf 1135045110511911098))) (node (node (node (lf 99516071190675) (lf 3522857) (lf 99516071190675) (lf 99516071190675)) (lf 12819226795) (lf 14564253833) (lf 6913024035)) (node (node (lf 120409073868947) (lf 3424613) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 14966972615) (lf 136904835916005)) (node (node (lf 3422855203) (lf 116560312827956) (lf 3422855203) (lf 3422855203)) (lf 35738221977629) (lf 9076798002144061571222) (lf 7449927727)) (node (lf 128104447402149) (lf 141300197728441) (lf 68725718556701) (lf 1153060609606910140)))) (node (node (node (node (lf 1122313) (lf 3227907) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 15235326147) (lf 9298154428528259072156)) (node (node (lf 5838659603) (lf 3391803) (lf 5838659603) (lf 5838659603)) (lf 3959857203) (lf 120410416455883) (lf 57731139018789)) (node (node (lf 12684894365) (lf 3539315) (lf 12684894365) (lf 12684894365)) (lf 66524279021593) (lf 14295916739) (lf 138004750246123)) (node (node (lf 55528357437477) (lf 117660629778496) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472885) (lf 1777877) (lf 1859763))) (node (node (node (lf 1695919) (lf 3293453) (lf 1695919) (lf 1695919)) (lf 7315234853) (lf 125908377182403) (lf 122610245099679)) (node (node (lf 88520954929301) (lf 3227975) (lf 88520954929301) (lf 88520954929301)) (lf 33538661834789) (lf 6241755205) (lf 1062977070777794724)) (node (node (lf 6375858207) (lf 3539325) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051498) (lf 12544200349672429731860) (lf 68726792478821)) (node (node (lf 1026915284316102818) (lf 119861129461846) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 4362592287) (lf 12765570287955625000986) (lf 141303956054201))) (node (node (node (lf 14161240211) (lf 3244315) (lf 14161240211) (lf 14161240211)) (lf 7449485359) (lf 15503909063) (lf 999920078052524192)) (node (node (lf 1269787) (lf 3359067) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 6375989323) (lf 131407143297191)) (node (node (lf 10805829789) (lf 105564391079976) (lf 10805829789) (lf 10805829789)) (lf 9224227824150619963546) (lf 52232775721031) (lf 1135037413930598604)) (node (node (lf 95668787273890) (lf 1884262) (lf 95668787273890) (lf 95668787273890)) (lf 11806208975238779568160) (lf 8191345281055680184474) (lf 208915598770236))) (node (node (node (lf 117110136283283) (lf 3309867) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 14564237449) (lf 15504023779)) (node (node (lf 1286173) (lf 3359079) (lf 1286173) (lf 1286173)) (lf 8120639541) (lf 14027448525) (lf 136904835915945)) (node (node (lf 6644097059) (lf 126455917625396) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 1777753) (lf 131407344877774)) (node (lf 101716168319113) (lf 141300197695649) (lf 14832853205) (lf 1153060608667254972)))) (node (node (node (node (lf 11275534473) (lf 3449251) (lf 11275534473) (lf 11275534473)) (lf 129205167022243) (lf 14161633475) (lf 52232909938719)) (node (node (lf 118207768879251) (lf 3195197) (lf 118207768879251) (lf 118207768879251)) (lf 417827) (lf 120410416439491) (lf 13134568224772871192612)) (node (node (lf 14832607389) (lf 3424633) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 14430134419) (lf 130307900137643)) (node (node (lf 10773348923201055662114) (lf 128655746220096) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139100905971869) (lf 14564368537) (lf 16712130775))) (node (node (node (lf 3422724115) (lf 3244303) (lf 3422724115) (lf 3422724115)) (lf 12684992683) (lf 125908377247941) (lf 17248805085)) (node (node (lf 101715094462601) (lf 3342667) (lf 101715094462601) (lf 101715094462601)) (lf 11363464596172608782372) (lf 13758980293) (lf 61029808365607)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 11584834533905444192282) (lf 119311307530389) (lf 68726792478765)) (node (node (lf 1368103) (lf 1753174) (lf 1368103) (lf 1368103)) (lf 516143) (lf 122610379350219) (lf 1121531562716496056))) (node (node (node (lf 46732801122323) (lf 3277089) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 1035945575865442498) (lf 1153042465383121056)) (node (node (lf 102815008792731) (lf 3277149) (lf 102815008792731) (lf 102815008792731)) (lf 3825623063) (lf 7449862223) (lf 9076843046387410583718)) (node (node (lf 106113677893785) (lf 125355600674856) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026805) (lf 12617996333166656897046) (lf 9298226494919463764140)) (node (node (lf 1384489) (lf 136355146301546) (lf 1384489) (lf 1384489)) (lf 106115691421857) (lf 9224371956382669815962) (lf 1711436585126035516))) (node (node (node (lf 117110136348821) (lf 3375413) (lf 117110136348821) (lf 117110136348821)) (lf 1369121227842879528) (lf 972891882010476680) (lf 15772475619)) (node (node (lf 6241361947) (lf 3391851) (lf 6241361947) (lf 6241361947)) (lf 3825541145) (lf 5839167571) (lf 15638241449)) (node (node (lf 12013838499) (lf 138550545711156) (lf 12013838499) (lf 12013838499)) (lf 95509714816837451367415836) (lf 66526426865689) (lf 811091)) (node (lf 8560081976655523119240) (lf 9445602264933595545760) (lf 121510733455565) (lf 770110))))) (node (node (node (node (node (lf 548883) (lf 17249050817) (lf 548883) (lf 548883)) (lf 58827831894059) (lf 5033730115) (lf 14832804045)) (node (node (lf 954862087519273109) (lf 3522869) (lf 954862087519273109) (lf 954862087519273109)) (lf 106114751766697) (lf 1663051) (lf 8634112179769926238370)) (node (node (lf 6241361941) (lf 3309935) (lf 6241361941) (lf 6241361941)) (lf 66524816023605) (lf 5839151171) (lf 61030076801067)) (node (node (lf 15235113123) (lf 125356808634426) (lf 15235113123) (lf 15235113123)) (lf 103916399665325) (lf 119311441764505) (lf 2023651))) (node (node (node (lf 1679517) (lf 3178761) (lf 1679517) (lf 1679517)) (lf 3288703019) (lf 1459212463857246274) (lf 12913148743045081579550)) (node (node (lf 117658348617879) (lf 3440961) (lf 117658348617879) (lf 117658348617879)) (lf 12148170915) (lf 1053955576194228418) (lf 130307766132901)) (node (node (lf 4228128799) (lf 3187075) (lf 4228128799) (lf 4228128799)) (lf 136902151184537) (lf 51132995625029) (lf 9224444023324234498250)) (node (node (lf 125905692565667) (lf 119860995244116) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808193998979228) (lf 16711884953) (lf 206716307046456))) (node (node (node (lf 10403094675) (lf 3277077) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 1468220762757849154) (lf 14966988961)) (node (node (lf 119309428007061) (lf 3490133) (lf 119309428007061) (lf 119309428007061)) (lf 99517816152213) (lf 15906513101) (lf 13208364209366475784230)) (node (node (lf 14966841503) (lf 126454038577176) (lf 14966841503) (lf 14966841503)) (lf 105015911276715) (lf 990910679573217476) (lf 139104127639781)) (node (node (lf 6912532515) (lf 138553095848026) (lf 6912532515) (lf 6912532515)) (lf 105565935583390) (lf 121510733373595) (lf 16846250203))) (node (node (node (lf 10182836931263069331474) (lf 3309863) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12819243183) (lf 15638077639) (lf 6778806307)) (node (node (lf 102815008776339) (lf 3260771) (lf 102815008776339) (lf 102815008776339)) (lf 1396146674166186006) (lf 13893198023) (lf 57731273498665)) (node (node (lf 1335331) (lf 138549740404776) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 122609976533143) (lf 7449960527)) (node (lf 89464347826477860678582280) (lf 106115691323553) (lf 68725718605901) (lf 141304224522429)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 13356277955) (lf 16980353181)) (node (node (lf 2080579607) (lf 3473719) (lf 2080579607) (lf 2080579607)) (lf 105564995944616) (lf 12175328513094859710530) (lf 59930162520101)) (node (node (lf 12684861595) (lf 3424627) (lf 12684861595) (lf 12684861595)) (lf 35737953443865) (lf 102157552558725185994768402) (lf 13355929156955920744490)) (node (node (lf 55528088969251) (lf 136351925076026) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 16711885015) (lf 2056403))) (node (node (node (lf 148439304618014) (lf 3195149) (lf 148439304618014) (lf 148439304618014)) (lf 4094042157) (lf 15369543875) (lf 14967038159)) (node (node (lf 84628054252200188107210772) (lf 3195205) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 837768498751226002) (lf 5167996997) (lf 1062977070778040484)) (node (node (lf 6375596059) (lf 3416479) (lf 6375596059) (lf 6375596059)) (lf 1116994424494424216) (lf 51133264076821) (lf 9224435015574619766954)) (node (node (lf 125906229469349) (lf 1736788) (lf 125906229469349) (lf 125906229469349)) (lf 4362592287) (lf 51133398278171) (lf 141303956300009))) (node (node (node (lf 12013723795) (lf 3522841) (lf 12013723795) (lf 12013723795)) (lf 1433647) (lf 15503777987) (lf 17248788641)) (node (node (lf 7969822186296669536392) (lf 3490135) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 8707854109071898132676) (lf 128108608413863)) (node (node (lf 35736342732825) (lf 138548666662936) (lf 35736342732825) (lf 35736342732825)) (lf 7010609527555859234970) (lf 990910679573102740) (lf 139104127639725)) (node (node (lf 127004935774371) (lf 136354743648356) (lf 127004935774371) (lf 127004935774371)) (lf 35738356260913) (lf 122610245001371) (lf 2072701))) (node (node (node (lf 117108257235091) (lf 3162411) (lf 117108257235091) (lf 117108257235091)) (lf 16040452267) (lf 14564335813) (lf 7181459523)) (node (node (lf 837756402579759250) (lf 3457381) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543157) (lf 16040714439) (lf 15638257893)) (node (node (lf 6644080675) (lf 117659824472116) (lf 6644080675) (lf 6644080675)) (lf 68723839311925) (lf 9076770979996205891734) (lf 13503516619794991923246)) (node (lf 101716168335497) (lf 106115557105825) (lf 12839352759550854397980) (lf 1153060609606779068)))) (node (node (node (node (lf 17716936713) (lf 3326211) (lf 17716936713) (lf 17716936713)) (lf 102816082649251) (lf 13624729795) (lf 1826911)) (node (node (lf 5838725143) (lf 3440955) (lf 5838725143) (lf 5838725143)) (lf 3557187619) (lf 120410282221763) (lf 13134568226422340206660)) (node (node (lf 14832378013) (lf 3252619) (lf 14832378013) (lf 14832378013)) (lf 106115288703145) (lf 14295916691) (lf 131407546245323)) (node (node (lf 55528894308389) (lf 119859653066816) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472877) (lf 16711885013) (lf 1728691))) (node (node (node (lf 13825851550) (lf 3326221) (lf 13825851550) (lf 13825851550)) (lf 7315365933) (lf 14295867589) (lf 1004422578034032798)) (node (node (lf 84122774184073) (lf 3342663) (lf 84122774184073) (lf 84122774184073)) (lf 33538661834773) (lf 7315497029) (lf 1892455)) (node (node (lf 10805829787) (lf 3383707) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051482) (lf 12544182333624451366932) (lf 59930565189709)) (node (node (lf 1026919682362613922) (lf 125358687682646) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 516155) (lf 12765561280206010400794) (lf 1153058410315186392))) (node (node (node (lf 7748434236364146507923) (lf 3277083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3154468903) (lf 127007486173379) (lf 1153043565163249824)) (node (node (lf 10404224882845128286226) (lf 3391835) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 7449731147) (lf 9076870068535266394310)) (node (node (lf 106113677910169) (lf 116559507521576) (lf 106113677910169) (lf 106113677910169)) (lf 9224218816401005428890) (lf 52232775720983) (lf 1135037413930598572)) (node (node (lf 126455112851618) (lf 136354877866086) (lf 126455112851618) (lf 126455112851618)) (lf 11806208975238511067168) (lf 9224371956933029675162) (lf 208915598639164))) (node (node (node (lf 99516339658901) (lf 3178801) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715651750) (lf 15637979273) (lf 15772459235)) (node (node (lf 2214830107) (lf 3408231) (lf 2214830107) (lf 2214830107)) (lf 4362543145) (lf 1712335) (lf 15638257833)) (node (node (lf 6644129827) (lf 128654940913716) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 66526426882133) (lf 131407344877742)) (node (lf 128105521160357) (lf 141300197630113) (lf 14832853197) (lf 7449862207)))) (node (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (lf 837765199746654370) (lf 8338874188302428700867) (lf 6376087631)) (node (node (lf 118208171548823) (lf 3277117) (lf 118208171548823) (lf 118208171548823)) (lf 417811) (lf 129206509461699) (lf 13134568226422339960868)) (node (node (lf 8117414157133615939732) (lf 3449251) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280873) (lf 14698569923) (lf 131407411962059)) (node (node (lf 95119098552483) (lf 1572928) (lf 95119098552483) (lf 95119098552483)) (lf 7084401006900703232156) (lf 136903762026649) (lf 16577781975))) (node (node (node (lf 1812127763) (lf 3260687) (lf 1812127763) (lf 1812127763)) (lf 15906218155) (lf 1026937276964839618) (lf 14967054545)) (node (node (lf 119309428007063) (lf 3277139) (lf 119309428007063) (lf 119309428007063)) (lf 11363464596172608782356) (lf 14832738507) (lf 13208364209916567371846)) (node (node (lf 12819095707) (lf 105563317338136) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 121510330785941) (lf 68726792429645)) (node (node (lf 2751782947) (lf 136353804124246) (lf 2751782947) (lf 2751782947)) (lf 516127) (lf 138003676373211) (lf 1153058409375531192))) (node (node (node (lf 29139004497941) (lf 3178789) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 14027382981) (lf 1859683)) (node (node (lf 120407194837147) (lf 3342685) (lf 120407194837147) (lf 120407194837147)) (lf 4228276247) (lf 14027448523) (lf 9076870068535266164902)) (node (node (lf 10805813401) (lf 126455112319016) (lf 10805813401) (lf 10805813401)) (lf 68723839311931) (lf 12617969311018801217558) (lf 1135037413527748780)) (node (node (lf 57727112241161) (lf 138554169589866) (lf 57727112241161) (lf 57727112241161)) (lf 141300197744829) (lf 1810525) (lf 141304224768237))) (node (node (node (lf 810733705035423890) (lf 3391797) (lf 810733705035423890) (lf 810733705035423890)) (lf 1369129474381430828) (lf 1044949476048404616) (lf 15504007363)) (node (node (lf 2214830101) (lf 3441003) (lf 2214830101) (lf 2214830101)) (lf 8120639529) (lf 6107603027) (lf 16712016041)) (node (node (lf 15235063971) (lf 105565599039546) (lf 15235063971) (lf 15235063971)) (lf 106115557187765) (lf 1549304248486510616) (lf 811059)) (node (lf 8560118005452542083208) (lf 9445602264933595480224) (lf 139103053766869) (lf 7382745150))))) (node (node (node (node (node (lf 548899) (lf 17249018049) (lf 548899) (lf 548899)) (lf 10994520702001000833058) (lf 5033746499) (lf 16980353237)) (node (node (lf 1237015) (lf 3359031) (lf 1237015) (lf 1237015)) (lf 97318457409704) (lf 58829979623499) (lf 1876069)) (node (node (lf 6241624093) (lf 3482023) (lf 6241624093) (lf 6241624093)) (lf 31339638497305) (lf 5839151123) (lf 13355938164705535475786)) (node (node (lf 8338730055520019054755) (lf 126456320278586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665309) (lf 1777879) (lf 2023635))) (node (node (node (lf 1679533) (lf 3211529) (lf 1679533) (lf 1679533)) (lf 4094009387) (lf 1459221259950268482) (lf 14967070935)) (node (node (lf 117658348609682) (lf 3522881) (lf 117658348609682) (lf 117658348609682)) (lf 12148170899) (lf 1053962173398221003) (lf 128108474179749)) (node (node (lf 6375612447) (lf 3219847) (lf 6375612447) (lf 6375612447)) (lf 136901614182553) (lf 51132995624981) (lf 9224444023324234498218)) (node (node (lf 125906229436579) (lf 125358553464916) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 1794139) (lf 206716306915384))) (node (node (node (lf 12013707411) (lf 3227927) (lf 12013707411) (lf 12013707411)) (lf 15906218149) (lf 1468229558850871362) (lf 17248805025)) (node (node (lf 101715631349897) (lf 3359063) (lf 101715631349897) (lf 101715631349897)) (lf 103916265447589) (lf 14832738501) (lf 135805726957799)) (node (node (lf 8191210140627843104918) (lf 128653061865496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276699) (lf 990910679573217428) (lf 130307900350669)) (node (node (lf 6912598055) (lf 126459138850916) (lf 6912598055) (lf 6912598055)) (lf 105565935485086) (lf 122610245066955) (lf 16846250171))) (node (node (node (lf 10182981046451145187346) (lf 3408169) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040468655) (lf 14027382921) (lf 7181492323)) (node (node (lf 120407194820755) (lf 3375461) (lf 120407194820755) (lf 120407194820755)) (lf 1396149973103722518) (lf 14966972619) (lf 66527500754985)) (node (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 9076798002144061571270) (lf 7449960495)) (node (lf 89464347826477860678565896) (lf 141300197744801) (lf 68725718605853) (lf 139104127525053)))) (node (node (node (node (lf 1597603) (lf 3195139) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 13624713411) (lf 139103053717709)) (node (node (lf 47830836387863) (lf 3506487) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 12175328519692063703115) (lf 55531981545509)) (node (node (lf 14832345243) (lf 3473779) (lf 14832345243) (lf 14832345243)) (lf 66524816023593) (lf 14430150867) (lf 13355938164155175485482)) (node (node (lf 55528894275619) (lf 138550948364346) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138605) (lf 14564384921) (lf 2056371))) (node (node (node (lf 1433759) (lf 3244301) (lf 1433759) (lf 1433759)) (lf 7315267629) (lf 117111747289283) (lf 14967038111)) (node (node (lf 84628054252200188107210760) (lf 3227973) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1482805) (lf 6241755211) (lf 1044961022799544484)) (node (node (lf 4228112407) (lf 3441021) (lf 4228112407) (lf 4228112407)) (lf 1116998273120665752) (lf 48933972254741) (lf 9224444022773874507946)) (node (node (lf 125906229502117) (lf 136353669906516) (lf 125906229502117) (lf 125906229502117)) (lf 532543) (lf 52232909905947) (lf 136905775456441))) (node (node (node (lf 14161207443) (lf 3162395) (lf 14161207443) (lf 14161207443)) (lf 3288719399) (lf 14430101703) (lf 17248690337)) (node (node (lf 7969822190145161576584) (lf 3539287) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571364) (lf 1695823) (lf 135805726941383)) (node (node (lf 1297054836638056472) (lf 98967321215016) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 9224227824150620029098) (lf 1761367) (lf 139104127590605)) (node (node (lf 127005338443943) (lf 138553766936676) (lf 127005338443943) (lf 127005338443943)) (lf 35738221944865) (lf 120410684874907) (lf 68726792364093))) (node (node (node (lf 99516339626131) (lf 3195179) (lf 99516339626131) (lf 99516339626131)) (lf 12819226791) (lf 15638077637) (lf 7181459491)) (node (node (lf 981871590655615122) (lf 3506533) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639465) (lf 16040845519) (lf 128108608659625)) (node (node (lf 2886000675) (lf 119858847760436) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 9076798002144061472918) (lf 131407411994831)) (node (lf 128105521160359) (lf 141300197728433) (lf 12839492372788972978204) (lf 9445872513899808129212)))) (node (node (node (node (lf 17717067785) (lf 3350935) (lf 17717067785) (lf 17717067785)) (lf 129204361715875) (lf 14161600707) (lf 52232909938767)) (node (node (lf 10256777031044749778962) (lf 3522875) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3557187603) (lf 129206375243971) (lf 13134568226422340206628)) (node (node (lf 12684861589) (lf 3375481) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 14698602707) (lf 131407546245291)) (node (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472861) (lf 14564368537) (lf 1126035161941164210))) (node (node (node (lf 1543675923) (lf 3162383) (lf 1543675923) (lf 1543675923)) (lf 11879686315) (lf 15369609413) (lf 14967087321)) (node (node (lf 101715094462613) (lf 3162443) (lf 101715094462613) (lf 101715094462613)) (lf 29140480991253) (lf 7315628109) (lf 57731273482311)) (node (node (lf 12819112095) (lf 92369177608216) (lf 12819112095) (lf 12819112095)) (lf 11584834534455803985946) (lf 12544200348022960848916) (lf 59930565189677)) (node (node (lf 1026919682631049378) (lf 126458199326806) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 4228341807) (lf 12765570287405265141786) (lf 1153058410315186360))) (node (node (node (lf 1220629) (lf 3178785) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 127008023044291) (lf 1153043565163184288)) (node (node (lf 10404368998033204142098) (lf 3440987) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 6375989319) (lf 9076870068535266394278)) (node (node (lf 10805829785) (lf 117659019165736) (lf 10805829785) (lf 10805829785)) (lf 9224227823600260169882) (lf 52232641470487) (lf 1067481769849749676)) (node (node (lf 126455515512999) (lf 138553901154406) (lf 126455515512999) (lf 126455515512999)) (lf 11806208974138999439392) (lf 9224371956933029609626) (lf 1711436585126035516))) (node (node (node (lf 117108525703317) (lf 3211569) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622121) (lf 15638143185) (lf 15369789635)) (node (node (lf 1946378261) (lf 3424615) (lf 1946378261) (lf 1946378261)) (lf 4362543129) (lf 1712333) (lf 16712016101)) (node (node (lf 11208532131) (lf 1474612) (lf 11208532131) (lf 11208532131)) (lf 95507501207548606221221916) (lf 48934106603545) (lf 131407344681134)) (node (lf 6789194545579406164104) (lf 7121298999747529801888) (lf 16980353243) (lf 901214)))) (node (node (node (node (lf 630813) (lf 3514795) (lf 630813) (lf 630813)) (lf 1053937981860438178) (lf 1613893) (lf 6376087583)) (node (node (lf 118208171532435) (lf 3350935) (lf 118208171532435) (lf 118208171532435)) (lf 3959840803) (lf 129207314800843) (lf 130307766132963)) (node (node (lf 1302559) (lf 3473785) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 14698569875) (lf 131407411962027)) (node (node (lf 99517145063587) (lf 136352327729216) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697964) (lf 2040025) (lf 136356019618006))) (node (node (node (lf 5570224147) (lf 3293455) (lf 5570224147) (lf 5570224147)) (lf 11879686309) (lf 1630279) (lf 17248805081)) (node (node (lf 88520954912905) (lf 3375445) (lf 88520954912905) (lf 88520954912905)) (lf 11363446580124630417428) (lf 15906480331) (lf 13208364209916567371814)) (node (node (lf 14966579355) (lf 116558433779736) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 117112149942421) (lf 68726792429613)) (node (node (lf 56627600613411) (lf 138552827412566) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405487) (lf 122610379350171) (lf 16980599019))) (node (node (node (lf 46731190542357) (lf 3227941) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 14564253893) (lf 6913040483)) (node (node (lf 102814874558611) (lf 3318163) (lf 102814874558611) (lf 102814874558611)) (lf 3422871575) (lf 14027448519) (lf 9076870067985174806694)) (node (node (lf 12953329821) (lf 128654135607336) (lf 12953329821) (lf 12953329821)) (lf 33539064504365) (lf 12617996332616565440534) (lf 1957999)) (node (node (lf 57727649128485) (lf 2031736) (lf 57727649128485) (lf 57727649128485)) (lf 106115691389105) (lf 51133398294605) (lf 139105067180253))) (node (node (node (lf 954848893111279762) (lf 3424565) (lf 954848893111279762) (lf 954848893111279762)) (lf 97318524526761) (lf 1044953874094915720) (lf 15504007331)) (node (node (lf 4093911069) (lf 3309933) (lf 4093911069) (lf 4093911069)) (lf 8120639513) (lf 5704933443) (lf 1117020816129425576)) (node (node (lf 11476983971) (lf 116560715481146) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 14564384981) (lf 679987)) (node (lf 8560118009301034123400) (lf 9445602264933327044768) (lf 121510733455517) (lf 7382745150))))) (node (node (node (node (node (lf 141841429446674) (lf 141304157634752) (lf 141841429446674) (lf 141841429446674)) (lf 10994736874783114616866) (lf 6644392003) (lf 14832803997)) (node (node (lf 1677910035) (lf 3408183) (lf 1677910035) (lf 1677910035)) (lf 105564995961004) (lf 58829979639883) (lf 57731139264549)) (node (node (lf 10805813403) (lf 3359091) (lf 10805813403) (lf 10805813403)) (lf 66524279119913) (lf 6107586627) (lf 13355938164705535475754)) (node (node (lf 1351717) (lf 128655343566906) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 16711885015) (lf 2023603))) (node (node (node (lf 13691617436) (lf 3227913) (lf 13691617436) (lf 13691617436)) (lf 7315234859) (lf 13758931139) (lf 14967070927)) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 1053962173398212802) (lf 130307497435301)) (node (node (lf 2080595991) (lf 3375485) (lf 2080595991) (lf 2080595991)) (lf 864792845361676440) (lf 46734814781461) (lf 8781713157805590528170)) (node (node (lf 99517413531813) (lf 126458065109076) (lf 99517413531813) (lf 99517413531813)) (lf 4362592315) (lf 52233044189211) (lf 1693419987324829752))) (node (node (node (lf 14161191059) (lf 3277079) (lf 14161191059) (lf 14161191059)) (lf 15906349229) (lf 13893165251) (lf 17248788697)) (node (node (lf 7969714099905612644488) (lf 3408215) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447573) (lf 15906480325) (lf 131407277777063)) (node (node (lf 1318945) (lf 1245208) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 972894631594852500) (lf 130307900350637)) (node (node (lf 10847144907794660253730) (lf 128658162139236) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 105015844126878) (lf 122610245066907) (lf 16846119099))) (node (node (node (lf 86321931657363) (lf 3457321) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 15638143175) (lf 6913024067)) (node (node (lf 120409073901723) (lf 3391845) (lf 120409073901723) (lf 120409073901723)) (lf 1396149972701069334) (lf 16040714443) (lf 66527500738601)) (node (node (lf 2885984291) (lf 105565196386356) (lf 2885984291) (lf 2885984291)) (lf 35738221977645) (lf 8191327264458147414166) (lf 7449927759)) (node (lf 97318121824421) (lf 106115557171361) (lf 68725718556749) (lf 1153060609606910172)))) (node (node (node (node (lf 13020446866) (lf 3219847) (lf 13020446866) (lf 13020446866)) (lf 129204227498147) (lf 14161584323) (lf 139103053717661)) (node (node (lf 5838675991) (lf 3359035) (lf 5838675991) (lf 5838675991)) (lf 434227) (lf 113813212455107) (lf 59930430971973)) (node (node (lf 10805813397) (lf 3506547) (lf 10805813397) (lf 10805813397)) (lf 66524816023577) (lf 14698586323) (lf 131407546245347)) (node (node (lf 29140078370853) (lf 116561118134336) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138589) (lf 136903762043033) (lf 1859795))) (node (node (node (lf 1695903) (lf 3260685) (lf 1695903) (lf 1695903)) (lf 4094009381) (lf 125907840311491) (lf 122610245099727)) (node (node (lf 84628054252200188107194376) (lf 3342661) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 33538930286643) (lf 7315497035) (lf 1062975421309026468)) (node (node (lf 6375596055) (lf 3473789) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 12544200349672429731908) (lf 1941613)) (node (node (lf 810742502202319010) (lf 138552693194836) (lf 810742502202319010) (lf 810742502202319010)) (lf 4362592303) (lf 12765570287955625001034) (lf 141303956185273))) (node (node (node (lf 12013756563) (lf 3195163) (lf 12013756563) (lf 12013756563)) (lf 4228259887) (lf 15503843527) (lf 1153043565163249872)) (node (node (lf 7969822190145161560200) (lf 3178841) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571348) (lf 5302214727) (lf 135805726941351)) (node (node (lf 1297071879269629980) (lf 102265856147496) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 9224227824150620029082) (lf 52232775721043) (lf 139104127590573)) (node (node (lf 127005338427555) (lf 128658296356966) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238779568176) (lf 9224371956933029675210) (lf 208915598770268))) (node (node (node (lf 117108525670547) (lf 3244331) (lf 117108525670547) (lf 117108525670547)) (lf 16040452263) (lf 15638143173) (lf 106993846205060452603936802)) (node (node (lf 981886983818403986) (lf 3539301) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825639449) (lf 8781650092566125297862) (lf 16712016103)) (node (node (lf 3422871587) (lf 125356405981236) (lf 3422871587) (lf 3422871587)) (lf 68723839311901) (lf 9076798001593970114710) (lf 131407411994799)) (node (lf 128104984289445) (lf 141300197728417) (lf 12839492372788570325020) (lf 1139548160517701820)))) (node (node (node (node (lf 11342651529) (lf 3416479) (lf 11342651529) (lf 11342651529)) (lf 129205167055019) (lf 15235342531) (lf 6376087639)) (node (node (lf 87421443301523) (lf 3178813) (lf 87421443301523) (lf 87421443301523)) (lf 483379) (lf 129207314784459) (lf 13134550210374361710628)) (node (node (lf 14832345237) (lf 3408249) (lf 14832345237) (lf 14832345237)) (lf 136902151184565) (lf 14430134467) (lf 130307900334251)) (node (node (lf 10773132750418941878306) (lf 126456722931776) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100905971885) (lf 16711885013) (lf 16712130791))) (node (node (node (lf 1812111379) (lf 3211535) (lf 1812111379) (lf 1812111379)) (lf 11611234469) (lf 15369674949) (lf 14967087313)) (node (node (lf 101715631349911) (lf 3195211) (lf 101715631349911) (lf 101715631349911)) (lf 31339638464533) (lf 14027432139) (lf 61029942616103)) (node (node (lf 14966595743) (lf 98966247473176) (lf 14966595743) (lf 14966595743)) (lf 11584825526706189451290) (lf 12544200349672429617172) (lf 68726792478797)) (node (node (lf 1026919682631073957) (lf 128657222615126) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 4228341791) (lf 122610379350227) (lf 1153058410315055288))) (node (node (node (lf 46730922074131) (lf 3211553) (lf 46730922074131) (lf 46730922074131)) (lf 7449468971) (lf 127008023109831) (lf 1153043564894748832)) (node (node (lf 87421711769747) (lf 3178845) (lf 87421711769747) (lf 87421711769747)) (lf 4228325427) (lf 7449731143) (lf 8781695141208057757862)) (node (node (lf 12953329823) (lf 119858042454056) (lf 12953329823) (lf 12953329823)) (lf 1548349) (lf 12617996333166656897094) (lf 1135037413930401964)) (node (node (lf 126455515504802) (lf 1917034) (lf 126455515504802) (lf 126455515504802)) (lf 106115691421881) (lf 9224362949183415074970) (lf 1711436585126035516))) (node (node (node (lf 117110136316053) (lf 3309873) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605737) (lf 1044953874766020804) (lf 15369789603)) (node (node (lf 4093878299) (lf 3457383) (lf 4093878299) (lf 4093878299)) (lf 8120705081) (lf 1728595) (lf 136904835899561)) (node (node (lf 11476967587) (lf 136351522422836) (lf 11476967587) (lf 11476967587)) (lf 95509714830349899919622172) (lf 66526426882073) (lf 131407076245678)) (node (lf 8560118009301034123428) (lf 9445602264933595545776) (lf 14832853149) (lf 901182)))) (node (node (node (node (lf 147339658756124) (lf 3547567) (lf 147339658756124) (lf 147339658756124)) (lf 1053944578930204834) (lf 55531042021443) (lf 6376054863)) (node (node (lf 86871620378770) (lf 3375425) (lf 86871620378770) (lf 86871620378770)) (lf 3959840787) (lf 129207314768067) (lf 128108474425541)) (node (node (lf 2214846491) (lf 3506553) (lf 2214846491) (lf 2214846491)) (lf 106115288604825) (lf 1744981) (lf 131407411765419)) (node (node (lf 125905424130211) (lf 138551351017536) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697948) (lf 1777817) (lf 2039929))) (node (node (node (lf 5570256915) (lf 3326223) (lf 5570256915) (lf 5570256915)) (lf 12685025453) (lf 56630687883331) (lf 14967054497)) (node (node (lf 101715631349909) (lf 3391829) (lf 101715631349909) (lf 101715631349909)) (lf 11363464596172608667668) (lf 14027432133) (lf 13208337187768711561254)) (node (node (lf 12819095703) (lf 117657945423896) (lf 12819095703) (lf 12819095703)) (lf 103916399648923) (lf 119311307415701) (lf 13429720636300764741676)) (node (node (lf 56628003282983) (lf 125358956118106) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405471) (lf 121510733439179) (lf 16980599003))) (node (node (node (lf 46732801155093) (lf 3309861) (lf 46732801155093) (lf 46732801155093)) (lf 11879702699) (lf 15637995717) (lf 7181475939)) (node (node (lf 120407060603027) (lf 3342687) (lf 120407060603027) (lf 120407060603027)) (lf 1396149973103820838) (lf 14966989007) (lf 1908841)) (node (node (lf 12953329817) (lf 1376296) (lf 12953329817) (lf 12953329817)) (lf 33539064504349) (lf 135804653084887) (lf 7449960551)) (node (node (lf 89464347826477860678582308) (lf 2064508) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691389089) (lf 68725718605909) (lf 141304224653533))) (node (node (node (lf 954862087250813074) (lf 3473717) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751783085) (lf 1044953874766020744) (lf 15772442819)) (node (node (lf 6241394717) (lf 3342701) (lf 6241394717) (lf 6241394717)) (lf 35737953542185) (lf 5704933395) (lf 1925227)) (node (node (lf 12013854883) (lf 117660227125306) (lf 12013854883) (lf 12013854883)) (lf 106115557187741) (lf 14564384981) (lf 203416228479026)) (node (lf 8560118009301034107016) (lf 9445602263833815416992) (lf 139103053766861) (lf 17249050873))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22841e84ba9801603a44524ba78f26127c50a83490bb12e962808b7697470d843e94b558cba2d525d0c931117e0ae25cfc7770e452e76150834e923324643d14b9b851e0ae25cbc055172d2e6603882d286530ca403b832c972f10742a34b958d061e525c9c1930d2d2e4638e8354971f163c5814b8d957a0d3a5c5c72f0d252e2622886ef0b1611fa5c3c05f0579222648d888891eb246c47a48218dde1eca296c77f120e208443c88e5057a14b434b4b858af2017c40bc8170a612e0e1d487f8970315e418787a4911b232c470888c8d070024005868296ff231c495890896fb0d5c3e94b7b83260afa5bccafb12292dde0478558918b22f40478821118a15625b9cb7305752dd627c852e96e72bec43c4b718a3a03aa5b7c4f90a612c6658c869496db28e434a49f18efe27c43d34b6b8f7e2da62fa87ea96cf0ea43fb4b658eaa1fba452c4a30bb1207e40f88a496c7070435e4b61875a0b7a5afc29705c127ce4f988e896bb1b843d04b5b8a06202a5acc08f16af0e9c1704b5583821afa5a9c4fd09fe2842399c65f0e6610843494b5180aa0b42514c7310fa12036492880c901f203c20f8a289437286c0154b3f967e1c2a5a7c28f05c12d363af8b049567017c5594b4b8ebe1af25a4c30305220d6415c4b478de61b4a414c829003d2d161d287f693eb0dac181881990321f4a48cc9f512312d0e27c805f0a612d0618487a4967f095c1024a17874a0d32405c80b142d2066496881912321e9259ec36b0fa52cee02f82ba955f27d447449038f861454557476b80561dac41e88dd120522d649188b4873f103425c843a873b0e7c010839c9673143c2e94b378096027a461c39511852cd626184bf0d512cce28a850d0c212cc659886090e9a1f9a598caab16592cbe0ae860b0ca52cb63f387e90c16230a3acc4c9004e182c3ac4b29898a10ea592cb250e9a1d3c5944b2b8ce21ab2594ca27004e2c9e1ca87ea964b1f9c3f48393144f18045134b23863e057c0664b2187220b3a57ec44f0da521ee57e887a952f160c54b4b1f80ea181c2a54b1d8c262bc258dc91d0f452bc63ae87f49107220c57887a2963328e43d04b17839207ea58ac3ef05992c4e00b80cc962306e436e4b0f8c0a2c3621b854a961709441e94b0994ee245a583c243004d2c161d687f696070c743db4b0194ee14da57fc821118a155a57ec92b10c9232648d88c895f724cc4624af98b421eea57bc3ad0ff12266492889895eb16442a24af38a820b4a578c81f12412bbe150837b059920fe46f88158056205441f4aed86c20cca575c7910e492ba63e1879495cf0a3c15e4ae581d20d52571c3910fd521a640f886895c31bec3dc4adf886e1aa256ec9f310f92b6e4f988c095b3197435f4ad791ce219256ac7690fed2b4e22886d295a309b401948978ece1fd21bbc89706ed2b3e18b87b6959b24ac43d4acb8b0a15a2473c92b11cd2126470884895931e645284ac78c06227e2198542910b2214499889e958b206448c484d92462132561c9191236228a560c14307892afe3fc84d90fed20de01580d5106e213e492884e957b0e943fc4abb85961aba55cc6170ff12ade2a1878b0fcd2ad621c8026956713e4299486786b61f4a40dc81b10cd2ac63bf88791266241a557c62f093a1762556c42d0a852aae3a7802695531bc4553c3210f692a9630987f495471f4c550c917153f24ac4944a9d8f32161c54dc8050f652a6618b87b4952f14342b54a95941221e2549c6fb14e92a463df85d2951f1bec5394a8d8c2615a2545c6310add2a2630987f8950f1d7436a4a7f8a1e29fa542ca7b05712a0e3ae87f69503127c2ec4a7f8be2174a45fc81f1105205e40b88be94fb184c3fe4a7b90f6205e40b89170f49230e1c98026903b20744614a79918623844404a77925622fa53ac7990b161ee2539c31b0f7129c6475887e94df19943af86ba94db1aec535c8f112292186489886094d30cc4447c821111d1336266803294cf155c26b87f494cb114452c4a638dd21eca530c7430f7a1fa252fc5970f65297622886d89163244c4584a5b8cca1dfa30ac5010c2a11042ab4a598a1a15fc2b54a37946e21ea52bc29106c20ae252ac28f05da070415e86bf10f223c649988f094a7197434a4a3d897628f2528c50d0b0215a2527c4eb1489293610c872c9497072c37886d894931e5c3ca4a478cbe1cc43824a4584e200ca521c4bd0476009a520c21306a928fe25e85d6947b12f43f34a3b8f260cfc2e94a3991ce28de4958916920b222c47bc90511ed28d60e181c513f327e40034a33869e050c2e94a3181d2174a517c3bf069d23ae40d88ea945b023c1704a2b902e21ec15d4a29901a001a507c007032a283a513c5ff004d28961c58a0694471c943968247144312f40134a1f8b1a15aa50ec26d0309286e41b882b803e203c4154a199016016450bc809000d285633f849f0e55284e0308a11800e283e00f8809124620a2506c2df14172454504c9331109281e3a58749004d2816150837b069d280e1d987f694030dac3e849ff88a215924fec44713f7126420d49f980562034492883693ef20dc01549f58f9e27ce40c892c93e3241c499891493df104420687228a33145c28c800e93db072c36c49eb80ee151a4f4c1ab0d59279e21b854293cb0bc417b896693c727744e486e113a1) (ReplayFast.packedGroup 6 0x7741e74cf18d5a1aa412281ae99cf339c2a24cef86ba33b60c782b899d71bd43d94ce9916a20a2673c54300aa1a8415d8ce586ae1fc2671c3070f492bfe57f891499c30ecc6634cdf86461eea66ec84110a1336e33886e90f2e1b4a66cc6710d51335e1db83b51435335632f88d099a3166c6684cd3908220b2596c7bd108a183c3068a071659334619187b6999b333406948458f7a1f9c3f584cf872a281a222c8451071001e2678445000e22ca667c4210a5d333642789f69997332c18683031299332e4a8830712cd332617d82f11299246e1ac891a998f0a5c16f4cc584161ca2661c4df09d211fa660c2190ea532fe03c838f059d32f617e82fb126932ee21c86ae997309ac1378184996f073c36e4cb5975a262a659c4290a9132c627484e5083532be0a080a2995b13a422c4b4b8cca2d2a652cbad194932ae09e80ea99532fac653c7310d25329657b897a9947197c3494ca193ae1cc44e44c9f8d02327615187949937144433f8794993310cc23c4c978cf61b4a64ac2a30f2a05ec1664c93859e0b5415181b099230bcc17a8934991f19fc640c681001d31fe2a381170a852fce15285130f292ea603b80c896631034216893294972b743e849338e46242c3ad490782ee241a495c19314ad249616882cf048606c2491c59717a1246e14882ff03260ae2489c3a705e60f3a488c49f0835243e2cb890d8dea1ee2485c72304761cb2483c237035d221614b83a705e6070416f8885079d24060c88a5291c70a3c64048e190062cc246ec7c71751234e3cb8a4a913b097c63f401f913a007a003c89d000d00ae46e802a8cdf2404337482f920220ba409c90110252046489881090bb244c42e484592262112420c9131081209e4898826916f249445b486d924a21b2435c92310d520f648d883c91a324ac5f9440992561022465c92b11a522464958890907724cc41d48a79266234244ac8a71129212e453884a91772384465477f92221dfa454c90f0efd20f6485877e9077241c3bf4833921a1dfa337c8e30cdd142e45d850a881322a4204402b907a00aa417c83b0055007e419801e905b20b400f4813905e007a003c813000d20464088006991b1b7c372895f035610dc356878f0cea19dc00780710a921e4416981190d62091c2648026949b1a043e28a4c8ea71f143a94b95809e2e525d4c51d17512bae3e28aea94d719745354ba78f862e9a645c7c10fd530e61928c38980f1bac6034aa78dee2a9a618c32518612cbe4018b2e949719f45254a3b8f1a28ea61ac23718690f0e3cc83c29877200461d4c89862e2bba60ec313183929963cd8a64942b1f0c50a4be989722fa2643c6f70f71321632e86670cd2202600381991012248c42d4c838aee2dda640c77b0532065c34a4c7f846a0a1a63ec025074531ee24e872a98f313c423c4b6987022da252dc4570db92426495890914b530ee3e08c3a98ef127433c876d0e4531d624e84ee98e70bbc5164c7198ba1e92637c3b90fed31b600b80ce98d72a942e74c698c2e1fd2569c79b15a5319e1908c3c98cb0ae443ec91b10f9318e3cd879498c3185c4d148f9925623e2554c7971551317e3a284350d613176494891698b704f41a74c598a02268262bca070fd13156108834c98a7040c3e94835906a00aa628c23b0439313e1b987d2989b097412d82de9897040c15d4831803e23744184c498c2e14042ab4c47958a1e8a622c1170ca1310e3c9834e918f2a7c4634c418f32163c3db480d901a001a575caeb069922b648988ac987f085c1a648ab924a22aa61ec59d0f7530ee1c087e898731bec57c4c37808604240404c3582ee06d2619c17f02fa0d32238c4710d5930c600b85a3019930be047893c925324ac49487d0985b08dc1a649ed8f361e3c4f68518985706e41714c298f161592613c4f50ca130963af87f4984708641a64c218f0a159a570c79915c1307e3cc87b8983b06ac5774c1b8892159260cc15701ce051260bc0171645305628089a2982710d4354475386aa0d340858a228ea31d440128752972b01445ca4c118f861c92607c29707660cca606c02300421d52605c50f0bf61fac59c8c098b9e091c0858a3d004d301e3388a51889e1b621e1c13f028629421e0c3c3005a0f02602c3bb180718843fc4c01946e0ae25ffc60f0c1a009a5fec6090c16009a0f9c1f303e212025fdc023004a0e6a535c6e10f4629ac35f4bf985a20b3408a807c97ef261c1ad899897eb0bcc14b83a705bd2fce484877e97e3067c3554be583822f9435d4bef847e0e6a5f6c50d0b02151220cc5d30baa10642514beb8cba197c4e74ad795ae078241ac92310692fa620684a296ff1dfc5bf855697cf0a4415c4be5920a0b7a5f1c7310f9d2f8616486ac9183246c46048e9923623a25eec3ad17b92f7e39085d897bb0a3c59e82eb17b52e4e32e86e317252f362bf8bcc96c719943af8b6297b724b444482e097b301c41674bd78e420d525eac3b305c12f4e02780ea90431e5c4104bd18dde1ee25e7c1cb0da92f36286879b13fd2f2e1d68b4e97930a845e3c673178b1f143ca4bc38dd21b525e0c7ff0f652efe3d08bbd961214ba5ddc6eb0d512ee62868564976f19c40d586ed0d592ed604782f516ee0eb45d9c88d05c12ec650488bc975f197c34a4839907200aa536ca6d0f412eb61d987f89757)) (q (ReplayFast.packedGroup 6 0x64c32f880f0f2e2744470c75f0fed203e40283b305220cbc3db8323128e203c43c8acd107613dc6d78a8d1371203e14882bd17ce015402f8357101e26aa126c8050c262cbc42289d7049a23844e0878b0f02185c3d989b90dbe1ba42b289d1087a19943af8be499cf18142868ce69a0f20142ce86f50f661e04593c8e10c162c9a50cc5930f6d07760ee895e908b21143058a1898af18b4315803298530154299483391d620ca5c9c19303c12aae3a68aaa964b18140f2c50d0a8907760f289df03ba2c3e5c1899a83cb36a40f28bac9433211443a839387262ff243ac7bd18ad203e3028db28fdb20d4293c823002509363df8b2483cb184c4ee89df060e1fb44dc8585165e079448b87a30dca1b9c4e889c908a21e6c61488e083cb0c1c1e4829111ce2b346838a1913562c3c4e481930dce0af43d1805f0a4e016448e8915101e206c4128875002607940f0824d04f52c3e2c28b2f1b6a23844eb878b0f021efc2b289c108a213ec48489d0943318145878d9b179a272420e8b9313a11fb61838291065e185c6d789c10bea1efc6888b25135627242b981930dce220c6718357122e1fb44738acd11a21cbc33086631a2a108450c4db78bea18943294a19852233bc68d82bd143220a26dac7bd14c20e544704db38fd61e2c2a24daf89f214044d58d11138136a65d68daf03ba201a587c5850c0a14344f341dd8c260a444ee899b060e0ea41ac8b0f128e07743d1891712422b34448881f05760ccc1988abf0fee0f4407d812b04ae35c20eec59f13ba0c1c4cd8359110627241d486df0dca07744e88ce30ce236a44dc8db195062b4a6d4c6170ae627046d489aa961f2774183899b06b2220c4e482911b621e8c48b8acd0576362c02a89ab0b222c3a6d8c99b13ba1b944e881dd19c62e042bb89ab179a26e20eec9dd060e245c4908acd103e07726d7c80313bd36b602f85329b5716446d4c5f10a1e279a4ffc58513fd07764ee81dd1335369e1b287d284b7094412d81e29ad719c45418d6a9b4b08c43e84da38e721f420dec669037a1af26d0cd6f0a91367e413882c9b3b13ec2974d9b8a1a36662bf8542806b00d404a4d978b0615126cac24f03c5364e28785fb0a8935a63de8d689ae335c40a6484d8522176c2d38bed066601544264d9190fa0aea6c7c5a31219363637a86aa9b170c1459d4add95ba0aea6c4c997184a26626c3ca9f1519361641b87f6983f163c60f4d8386462f463cb85a317a136062c589fe9aff32ac2eb49238f2e248a6bec59713cd35ee27184a29ae735cc2e74d798d5e241c39541dd86b207726bbc6810f2935d63388d6a9ae704f42eb4d71905e21626b7c109008601ea6b6c1090a91359e1488d669ad71bac569483785220aec199833100b204ac41b4d698e861fba6b3c35f1895359625a882a9ac721b41034d358f3634d26b0c1890579357e1008c1094f70c1c53d422786c61f4411383309abb0edc1da89f697ab1cf44804335852e2f5206ac331066a0a7c06a4a0d8dca070450687a29ab710dc5954d59886e355e2868546824f049c01d80d491b31974371869691af0a441b08ba30fa212d453485eb01f2040c199884d857621f444945eb8bd619be40988d8807f12d414883610bd6235c46d88d9109a007c67782270e7221e445f8337124203543d18001000600fc372866f107535560c2802d03a929a61488a6899a7334c0324d53886e1ac26a8c4370a8d353e5f38cef031228426a6c4310a85142e00080050a1529ee53d8d069a932afc1488361105e20d44298d4917461f442f385e9105229a6677822714d221e26a4c291125a249c43e888f1a920cca6a5c703040d35261488d1b0576016406a4d4789fe01642984d458c3e1562533c61f14cd155e26b85569a87187c44b486b860e0a441b08917122a2a7c566889117461f446838be71a360aec25a818900b21494414882d102220ec426886b0cd6035410383369a231efc2fd87e70fd6143c6888c089a831e5c36e4b5f810a2d7a407c8df10761a5c14e880e91bf198c330880c91030bfc1ac83a9052221e44408acd111e2074450833306621fdc3fc83d1079e04ac12b84d901e609dc41a89f7102a2154414884f11be053406a862300be15d42828b6f096214ca69fc445025e0b8269ec4fd09fe203269dc6730d5534e60be821a951b221c17087f9010a2a32675c5a319d534de41d88e50d2934d62c684510ad534ce128825b03bd34c65628892888b0b846268445012934be2c685689a5b348c1034d2b8b162082694c65f136d349e3df8601164d31061918c409a4b168c4104d2389fa3486335883c9a3f1a041078c109a3b13e42ac4d1b85220d7c68cc0610575345e33987470d5d220e0c986e711062f9a68ac1930d3534461ca88c3147a131c2eb8d110a9120de12b883698131efc3f587e71812174a689c4e517d1302e3df85fb0fd61f9c123850f1816343c08a8027147a175c688c0431955343e28785fb1a1b165c2a24d0b8cce19a44fc4d098eca1fda683c30719df0a446774d05857a149e3bc85270d2d340e0ba81d0952b2a5448d4d018f32162c6754cff89fa13fc4054cfd8c2602145644cfb99921e8a284c50910211d063a0801f11fd33e61db87f899ef16043cc87b2972f064c4738acd0d2e2e5c15e4cf58ebe280a679c66b1693141c46841dd9692) (ReplayFast.packedGroup 6 0x394e3c682ce9ca304340764c0185e20a3c60087a29c9f0b3c169831b0361393633c8e4b8f361b72507c62107621fea3ecc36b0fb12406210841f141d062e52989010315392604686210ab128460df8d330d79211640188448317062c5084e47831a0a4c15e4e45811e02aa721c59d10412c2658485329b9f1f1433c876f1b9d390630b8b829c7f1cf471ec36d0fa11ea637387a89c770d9c0ca82be9c7309dc0c881de9c6f18743fc4e3590062daa717c5011c5d38ce3ae8c109c630ec450d4e2f8c2e1562716c5cf1c5713b43914e29824604943fc4e2784c60a1a450ca9f1141389662e87a29c47055c32846b18df21ac20b7c16f02ca0ae2710c29b09fe23426f2cde505a5387e1c382d29c3b15d45bb4e1b8bbe1f4a70cc4fb0bbe14c2676c36719d908a611483ce9aaf160c6ab4e1789aa1aea70aca9f1679384e13883c49c230dac1e74d1986d23462561c7a515860f42707c7c10fdd383637887b89c17107c4084e098ff22afc3114b4389f615d45a18617118930f64028c3c9c0f074436e4e058ec620d2701c7f509a616d2700c3bb05c204bc3fc4d158e7634546ffc4b10f9d37f601b80d29bf70eec04582e09bf31e945bccb790ab537de33986ae8d2322a43bf88d1103a22fc48b8533057a1a443d34df58c0a1faa6f9c50f0a9102be00a80ae9be315cc3d24def85a20f5c1694ded880612226f5c3df0ca537a604985589137204c44d83749bcf20ec48a4de586ae31c26f1c37b06993786132828484af0c2412b4ddf8c2e06226eec4fb0a61376e2b98b6e81fb0f4c07e83ce9bb3375c1e880ff01f62dba6ebc10502022dba6eac15f0b3e194a6e9c8030fd537461dc8c4d0fed373e10b87249b9b184c6524689953e1f3c53b88d10d1214ba6e5c15f07fd2db6373819316da1e8a6e4c6131759371e2c38dc5900a2b3a6e1c6610cc6202a525ca4b057537064028dbf8b3a1eca5b9c4f90aea017c5b98b76976b15d45da4dbd8c2e2bda6ddccad08f136e6210841f1421249e41d89269b6713942eb41e58afa07925d7c195175d36be3a38745004d36b60e0866705c602444084da980ee0b3a20ac41509ba11626c5c43f088227e26c2c3970732009a583c7e90fce1aac08c8b069ac70e241c58d629acf0e9c69f82e09ac72ffc01384c70fcd302e60585fb0fd61f9c1c4838b098e009a6acc4f90aea36b26a7c0e10bad352620584589a7f23444434d318aea2d0a696c23b06a528ae51588869a471e043c3834f06aa08e41d14d21869e08e41aa4bdb811e2f6a68ec1330ca1094e129816d0409346e5ce835304d23142677c1ab0d55339e170891b075620d2671c77b0571077630287e70fd6091c0ee80270986193c32c83e7026f04dc0b041dd822204540ee483390661a4a507c18d141d33461b88be58e7a1f4259dc66305262342495c82b125529ee504883b05c20b7c3338087011628d253cc2bb14f214c2534c31515dd298e09c809e926319ec33e800e9257135409889f692370b8412c82e291fb15142a381191569235e35186a50995233637387a2912b10cc6cd488f8c36225a441c307110521e646c841d0a8521ae30d87f4909b185c4d9484b89f616c2380c04100f516b648b87a2860b00fc4af42578af2017c5a08199946e0aea0c4c5731a3905ae0b5819882e715cc27c855916f21e9201fc173031200fa103c80519a106265d683b3040e16842c9894713560c140c44207840e0bb40c4c361052216b4496892710fa223c52b82bb19de0cc419987f7157e062402c812b04ae20e4015881110e234b22d6c36105222e8c3e885e70bd229a4418882b11fa16b439f892b10f2223c19883330fee2afc095825713ed16b614885a710fa348c15d80591a9d169e44985a6840f0bb44d5836105221c04496892710fa223c52b82bb19de0cc419987f7157e062402a80370256095c41c802b102220fc43889c1040e16b4690470193560d845d188d70c2e21344dc452b9096233201fc173175a0d8414889dd060e220c295857119c629ec48b8a9f159a22445d187d11ace12d441888fd0e7e00fc2d3c3310e021fda01fc917153e2e8c1b087d1096a2b341838d671122220c1db83b519ae186c435803e8a572774183836105220ecc2958879117e223c498833106661fdc5d182570256169c6a488d68a5727741d9830706c2220c4e482910576015444a89ab06c2246c1838291057601646c587f7157e14ac5d1892d111234fa295c3071a360a441b082bb0a56177c6718d31106d246e1838d1b0c3e185c2b98ce3122e22446c24895907e270430b8d59137122162a285db1745220649388a70b5d203e44a893082e705cc4af470382be194a126c301167507763ff86050a96151432c878508da1eca0b9c1dd175a09344ef829113360d640b985a10b26161c4a389ab1372362c30b888082e7266c17f835907521ffc3098291065e298c4e0861b0c3a185c4dc880f10f22b3444788a106620ccc3fb83cf0b5a095c13b883b13ee1c0c0b98d62901f1ffc3cc87b305fe0d64148891b17ce0aec4e48189101e339c4e889ab09f6016444281c104ea331c4fb8887101a199c4684a638bea1efc32987e70fd60444123839a849b09344ef48df91be27da41fc50f0be21512311c83f0c45237e46f883a901f1e5c531424d8b3a201442289d705220ecc176824d1392))) (q (q (ReplayFast.packedGroup 6 0x8540194fbf90062b8a7decbad12fd3eee3c981a1072e0b4a65dcfbb072e0e6465d4fbb8f261e2c1698fb70a762aac3f74fb986a604ec0764fb78f2601e41694fb586fe0df40134fb38dd62bf27d8c7ef1f5f0e2c1c480269f5b121450d4cbb8f1e009c5558cba9f570eb44c84fa98f161e3c5268725144a091c25e875a86530b3419482d29f4f255418689909f4b1fdc55f876a9d6f08cc75b4229845e08a27d1c2f3053206ec5b04fa181da009c09d83891f3f08341a64f9d85d20b446644f9b8f1e1e0c4ff4f999f32256437289c49f331b84373895a9f2f273437389629f2b08cc44d4e5186a60d3409d8e509bcf13e46f38df09f2713f427f8a349f2308cc15c4f8f8cba1b843494f8d8bfa17e40134f8b8f2614442898f8985a23e1e0ce800e9f0b069c0134f838ae61e82758c65f1d6106d612181b49f0319d433b800e9eff36143f48f7d848a0b4a7bdc7c30e453de63c78f77898e13242a44f75835633bc3568f73898e3a127b8c3ad1335324e3c187851ec1316e123824505a928460398315192511ee377847b08ee168c00c48ef940e1c92472c5650ade163404f4869821a3cd21e5c041013d0dde0a18c5a84570bb40e086e30cba064c34b88e511de23c45048869117e3bac35f82df05c628440ef82b9057a135c096822b0796040441a83769edf1e1c3c886d9192e3db613781d09ed7180c30380269ed317e42eb4f678e561c8c135821a9ecb1c8c394868104d2086a7b1ce710fcd3d8621b89e70d521ab463f84c91ebf09140134e0d8f2e38327aec4e3082612827adc497004e17dc06d85d29eb31e5c37886d494bb1bcc52e4f5785523d56153800e9ea716143294f3582723cd27a8c10f02c13d3e37586d49e9b03841a94f4b889a15927a4c0171d3d37f62d985af025637f24f8c65f13e13d1e04e800e9e8b04fc0294bb387660a5c5d942e787660a5c1734ccd827201246664f43839607ea7a0c5870ac93cfe31087f9025a157279ec49f092e03840748027143a003a269c8a70ff21fd42d7825d09a61daa653c65f194d3cee14b89649e7312ec2514b5785d62d5a493c9270f9d3cde2ec85cf021a03aa79ac04901d53cce04c8081019d3cc608a83a2945728ac5164f2f88b23cb623e847f097e10ea795c72f0e463282760c01703fd3a5e137803296230a5c588403f83b200fa247c67f091d32a617a8ec096e70a3c5b94baf8dfe32a23b9c735175d1b6e08480268daf1b6c36b47718ee200c43b94305855a0c12247c48f1d2d2db61838b6c96e70bbc5b94b3188222cc2676c2ff19d9001e202800697ab1b8c5ea4cb78cfa32da74ac7c11d293a363408e8c98ef1f0c63b4b258afa2c9269cc2671a7139560bb8e5494c701245314afd95fa00ca794c1af0d5d322e1c08c8a9e4f00240d28bf897370bac5cd4f25854e1e52791c1750db13c86004807a9e3f0d845254f1d80be0bbc15d4b8785de2e1a78dc61315793c6603b8f1786320b4278ac3610fa13c4e0d58f1186260b32543c1b9150d3c3e37487970f713c360bb81b090470e1c3f741e39046004c0f14f0b8b321512784c2190e493c1e03b82d2963723ac58d4f0580120202781c3190b3201dc63643d587a20f5412782789e031bec2404eff851e0b8a77ec08b01593bee33181650d293be63b487f704b23baa5f2c36317c93bde473869298e70a3c6394ef5801601ea779cacd057d3bc6116823307a93bbe11582789ddb0ec43fc4eeb8cba1af2774c7310cbe28a434a8357030e0b32773c17503613b9618688cc9d271f1c7494ee381fe0f42598c43116613b8600480ea9dbf04b42ac4edd89f22efa76dc36f1db317a43e94ed7819e033402080809dab0bdc1724ed3874a2a0a768c51b0f293b3e17a805f06d60a3c5158ec09d9b017c15f455789b2155a533cafb14cd3b2e28e80e90f8e174a764c1a505a52b561d78ad49d8f0d6c3e84ec580fa0b4a761c36d079d3b061d68a2c9d7f127c2e74ebd8f7e1fba75dc85502993ae620b84589d6f08b41e74eb58f4228e434b4eb381d20d4a758c7310d29030e06180829d5f178c3e74c53959a2a7c1b98c53057d3ab62ef87ce914322841e84eab882210ea754c0e90bad3a9e468888714593a96026804b0f2935861498d609d4714446a64ea1883a1aa236dc7830db53a7e06680cf0082029274ec0770a893a6e0e581f89d331a5c3bd82bc9a9311fc6a484809d2f1d14217872309d6106a74ac3871d270a841a64e9196c6261a747c00b00f93a363e282190e553a1616882cd022a3a12745c2a1059a3a261c18385004d3a1e151867705a20b3435586ad022a131c742c247004d28763408713048a28743a94e838de229ca740c7810f0e0d3c1aa81190472009a73fc31b063a006273ec37f01c2046a73dc271078e00bc3ba4e798a1a16042a14e778992046401345098a0e142273ac2a11b5139ce2e785d10f8e04cc666c10701d516d631584ee825316d42d7812901f23332738c7bd140e0e643f54e6f839a1b526e3c7991b8d39b63fb8abf1c5209444fb4e6b803e23fc39f4e698d16338a588c3b314060b7c3ae8b109ccf01c403c80ec9b67143c6d98b389ccb0a3c17582de882b120420a847c9cc7045403d4e6185a2011c5fc4e5f823204341a84e5d8b22279a72dcde70f41396625c84a09caf08fc14347fb875a1fea72ac2370435) (ReplayFast.packedGroup 6 0x4296518800ea11304ec007851d0ba53d9628790890ba533161388cc51ec90f961c4838b086a009a144c28907ca0e9454490838f8e28c484190a38f8e28c484785cea14300cc2728ea98f8e14747544b99854a2e6284fc9db13aa2d8c4b1509d92ea0c144c443e587820e9454483e49d232614748894e87cb11bc23683e49bd70f846f5509ba1361e844ee509b922e22444ba8aed1311426670882d2a12f332c3d15095931a0c144bc4fcb9f9625fa641d05912fe320c49c50938856003a848c99911c2265a847c40d001d422e287908b0ba142364c48f1f12e9422e83e8544a11341f42378544a10f0c6416750858c4e00ca841c51b001d42064f282eb133941fe3d58794a0fb010c832507b8092298c83280cea0a7414c3db506799421f42829c3df0cb1411673986509aff008c01283a085130a246bf907b0066419c3e3905320ce0a246bf87c70a1e2fa48225067851235fc83d9067006541ee0a1813b167217443e18be8a0cf419c34087c320dd419e6bf802d08de00241448be91e36419a835c78920d5419e28790670ba141e665089dea0a71a048374d7f851235fc3e390530cee1a9483b803301ce050c2e88be904321c943758776a0ef0a9c136907584260612829cd7f05120e7c22f8f1b20a541a67ea87a2a0a73a343e383a50ba2173c0738785006609c465b903993a223844eb4ee592aa3b944c84d7f801a002481c87890f1e1a7c21d839f004635fc2e75039851211b423790530d4a41a45f487c320de40e40195073941a24d2837c27104d21c92834c3a520d22a24837507192c2262c01f8976a0df174406d803315a209a40c287930f1a173a829c00d08760e7c8368023001203ac8295069a0d241b60a1813b0ba317443c585d4a0d300cc568906904d241ae3c68184a0d300240198ad101d609a42eb87930309419e2a29065821203aa576c29115d90f9632783e50ca12c2658487a0a0c7032c066810f0101418633286bca0bf26ac27c89b8a0af415c2ea4289851241760178031078d416e3df88c30fdd41664bf84f912f9415e3e1877108be11b4277505588de117c2b25053874a414c54485d4a0a71e2c54485d0a0a30c546d4504b93b623844ea504193b223844e94fdf8fee37564e3875f138936ce37b904085130e94544828887c70c6c7e642898f8e0a9c7ef904b0a1e36cc19e80e1068e00c401780090b9e12442718027177211bc23986fb0a8a0a240bd81a10f2a01ec3d58dd507890f764e689d512c625e4115c28f04550a26018802f04920a241ee83e319123a7c03d504f8cfa2922825cfdf0dea412a826c9d1184a275a825cfdf001a10ec1cf84bf08be1bbc78d904697d72fac4e38665138941060ea81849fbf189c820846f08be11b43758fdf208f3a343b884eea0831f1c8208db3208e172c26d846f1fbf193c32883e51fbd41264eb895f139227744ba865f16d9411e3e390410a1e4112820cf1b001a10ec23784bf2082193c32883e5100d411678d85cea0870b34169831900f91b263648794a0831f1c82084911f6141063e385d5067a1fba81fc28f14191b2e36581849fbf1244153800d00121f1c81e85d3068e0cf407087ef100e1eac37a86fb0f2a05ec7ef503d8f8e143c21d86f51f62201a81dc38b004d40e631481350ca140de7e289e6a06b1e6c2b5503381c204541a94d0b9ea2194253dca7b10760ee4685502f842240bc01380e10f8e14542ec85d70c262af4740502f842e1e0c3e38515092e40bc7bd84c90bae40c60738032a05f125c10887c70a2a18bc8178d6509923dea817c497042208643e38515120618bc27580e91aca003c262841a9e9b3a247a6502d84da0f12394c13900920292393c7290f121c9a0f0c19305fe078275fc7c30a363afa518c51d146140ae0d5831305a940a625f84c50cb1387e1508e1ea04f143c6d9902597d2175a811c0271c2230827a1c19d1e8540862628e10a03f005c2cf80cea03b1644803501b853e20ea80cc2a3202f0a94007501580aa033a809c79105a1160e7e285831d3940462c1900d00ee15142628bff1b0a403e0d382d4a01b01dc6ab500b8ce21bb436a500984da07427d9c6711f65401e33886eb1ec1203e40783329e9715fc7a5500590ee0f52801c63d0c72150a800c28103e93ffe22a800e9ffb0dac1e84a4589da050c5224ffb8ede1db40194ff990ba20b27fbc11700f90a1e0fe81fb047a0a1a7fac0270872150a7f9c23d05093fc62ca8f6b0a893fbe0d282d09fdb2a8443348d785a20b3c49288d71c213fae226856c9eb718a47ad4fe984c20a127f3c4c90fba20047f383fb0226009c11d8351069a04cc15485f501d93f9e26487dd0482009c72f825f050938163b28e0496f315cc27c8b791f05308603982ce8adb30842b64fe58af22d027f1c2f10f453f862ef85b29fbf00c4017802701da12741448751049138461c7838d004d35962e985cf01c2125c01346b9875a1ae43fb422d86d6228c4968e1107a2280459e822d1cda03fc6b24fdd8f161e3c396890b1a713f6e28d8fd98a3a003a5dcc7990b022ee27ebc7c5071231527eac2fd05ee24ea09bc659026e193a7e9c7e90fce18346c2475987221e1c3c082cd0fd22b8c12287589fa3067c3564fcf90022cb27e6c19d05993f2e182896a9f9320143db4fc7834a1aba7e2c50d13713f0e00c84789f83)) (q (ReplayFast.packedGroup 6 0x43e432890b50ba2411440383f107de0344021815f059e3cec820909b139a26f44d784f91065426e84d90c5a18a26aa84dc7a121fe426a58ac61320990f9e23783e7162a3c6c825d04b204e44142a24b1587ce11b422f846f0dfa107436f87890f022c5478d883f21ee1b747ce90fd211543de20e86df21ee43f63099102a1ef11b4237908b21f219445f4880702ba00c40af807b00120742835caf1196d2c561f3843308da11bc37e8f1b107e01e40388027162a1b1c7ce908b0c4e1dd4135800f034241aa7cec4e717d12c563c6846d08be11bc00791210342172487c8651100e0fc458a43e7883a1b7c594843b073e008c01283e70b9e175c8878d730c2632ac5e98009036232d47ce910087cf2ca41f3875d21fa2a9487b50fd87ce1d743c6839f16522a94236846f21f217443289045100e0fc4004804311ad0f9e594841d0dbe0f9c87b861320e2332488050f78f0211b422f846f0dfa107436f90f90ca24154403815f20e2431c86290f687cf10ec01287890f021bf422f86dd1dce1e341cf8b2908da11bc20e86df07ce4484004804300d244642e88613135632d486290fca2431e040078cb7208a447e314908487cf0b441698d7f07d20f9c32c4ca7925a23a4653511d875a25ea88dc62921f10cde1b08336a23315ac88bc041001d4456340820f0e55444e3148b38a21b036c072910d004d4446013806f80de003a887c5cf220a175a886cd1f001d3cee1478f3aa217175468e80eaa2130c5406651078f7e409c6c99105827a41f287ac7bf21e9440e65a91012206165465e5103a20232f474e8cc8a2031fe43d190fb21ff245c4738ca6a1fb1e8448b87f911ce329c87dc3b31319329e1d98ca6a1f311bc236864e99eb26344ea8cf513b5329e6538982a1ef1e043c487a1197a245c48a88e7141243e487b8b11131943e63c087891622260a87bc7810f122c44653cca7130d43d62e7904b073d087e21d839f004a174473984ef0266002401981d3043e09ca845c5d10ca204cc8454edd9dba260a878cdd5140541064c583b32081437e0c98978a0ff17ec594504b8b9e3d940178be89dbb0e9c4ca49efa17a1f4c5f18bf68513412c2158288903b27443af89d687c30c5c167428987c21f1c82589ef0a363b74208840d103a0a24262841d0df61bbc36f851b21be1f1c2ed83a520fe43c2879c62709dd43c683c90ad215623cc84f507f98760e241e287e91c0e3b5c83f50df8f8e0e9401380e115121762825c81d20961a7c3528d8ca0970a2478dc4c50be210ea772cbeb125a23a434989c89daf0a8486f481d9dae10ac40e4e0784d2098c124481d87c23b5c4f78429103927be208840d0a361f1c395906f13de0d1c2ec81431c0d207614485f5103924be4d589b9215e277240ec3e10f8e3b5c28d8edd05121314237846d0822102c20685db074a107436f90791e3617dc013904b0dbe146c3e385d9068a0cf41a386f321de20741de803309de1b143ca481d93ba0f141318249030e41e44e4869b11d6207448e892f1dca1f3c2b989aea1df1e6c2b250ed8d2623ac49789df17c6275a476d079103a26e434988eca1d723a456286970f460bc44b750e984221caa76bc2890be23b5a825d0ad20953b760a18edca1cf1e6c872cf570f2934a669489b2a1c7273c81f895ca1bf0a9c0d950d18f221a0486050a78542429a76bc28908de0f84262841d0dbe2ca434f86a508e611b437586f90bee009c76b90918f8e41bc1088c110e5641ce24e87769daf17d42fb85db074a437c82089df199233ec848891714ee2a7c4ba87d321a21fe430983df20e6057c76b5073a1c614dc29a85790efa41ca871c2b300be41ce8398942a1bf17d41508e891d163c6c16983df100e437c196509193ba33ec48b8a9f12ea2cf484850e18422092286fc0bf0cad43760a18032a1b742bc7e550d98b723dec2768776a1af219c4c74a0d85f6283280bc795193e405a86ac5f7004d0f8678d83e0998b26bc27c89bc87c3331421583e0a1a343444d44def9bde384403e90d3862a0b32868c8e1134d433e08b811905a543364bf808f127142a6708902a87c33314352828908de11b437c84c5078242a41ef909d1c220b3402290ca87bf0f7c1f08656a1530f0484e8def2152432e151800ea193061400750c792fa0c144b450c58af215cc49f50a9854a37ba703c4ed0065331670387c30512331470387c3051217c48544c7b8f86083c019868118f5430e1b0835b12cd4306029800ea1530e7c594800b0a3642a285fcccb1922267285ec98310ce265285dc46f0ac933160a185b9198a0f1a85bce11059d381e14485f11c0d42d62b2856d0f023cd42ec50aba0f242aa854d0a90bb13b76017813b17d21762703c289073e2ca4005851b2152381c3df8f1b0bb123b64d28edd1395207647688eb103a24743d089ad16ea26ea703c3a51512107414484c5073e117c5948eab08de176c36f90b71c0e1bbc85a4e078a36002c85485d90f0215942ed86df21621e0400683a50dbe41e485686f30fee1d7470350b9852e379a85bc2891652146c262845f073e002c85485d90f02107475585db0dbe09c413686dd216b277c83c83a5215942ce32b83df0f6d42b65f590aca16326bc4de89e1215f13e42b98bbea15b1f3c49688e90d263f7a855ca9f0f9e277a854c10d027603aa853ce8905a5) (q (ReplayFast.packedGroup 6 0x11b475482a10dfa003c746819d0ee243cc7f6878f1d22422e2e7907f9ee22a2283ac0e70c5217427f6cbb5039200ca762c9a70ae626d25dad07500652e563c28bb5172a00ca748c2a106f629a47624cab80820a240bd8ea911ad2f4e746800e954b3dec47ad1030eed235e35282a10f8e10d474490a7069a2e7436d87ab841a003a0bdc2a10f8e12e41cf8e890d4a0d345ce90a701d21b6c106908e80830104685817b0f7e41fc2e4c7ff0fcd013e3c6804e87cf1e1c3d68bd304860b3a0bdc0410dde010437d909d02f610cc0208593107e0a2403c802707ce0c5c70888051b8a0fdc3c3823d05990f9e020817b0b2620fc03880790a1e342c78d8e9d08da04dc3d583e7173e20742e48aa521150f9e3e18c9f001d05ee0bd80410df6427210fc92d11ea3a420bdc0411a161bbc37d846f08760094011845f073e11b4594828911ae35fc10f878907ce05ec0d848d78df611bc18b88051b8a43e43c287870f02443c2eb88d7001232aa10fcb29073e10ec01280231afe0a2c7f6878b0f861dc487e8b29043e19427f6c3e7036205dc0ba80090e56448c88587710c4e09cc0194d0b8dea01025e9c7870f5a0b425cfc50f221e409c5f48833805e41f22e4cbe90b9200bc26d8d0a8a6f1f0c8818dcd173d0f9e027807b05a61474887407b85a60b3418e807c809f1e4c2eb8d7317a5010602785f513ba013c020807a816f1d74419404188de13142ed86a5083a1b7c22f84370df214dc28a80b707ce18947088fed20aa15b408b878700820b3405a807c87cf425467d8917153e0f9a7f6c515098a189484c878720a902de236845f08de176c36f88071fda189405b856d022e010403e80b10cad3fb666587a3122e2a7c89d9094816f1454236845f08de189482a856d0f0e0b4419680b70cad14de89b90db227e3fb489e8e112266015429b90c500d20c5486582cc8a6f1e8448b8a770a6e26aa899d01921313fb67f69132a27f25f4857897ea2671e8c1869132a27b263c8578990a1b7436c8634bf583822fd289dc7d32186259459e897aa273430c8838964988f24b46658c46a26f26bc85789bca26b2624433899aa26725547c189528abf157c3ca51318a2a18942e7404f80f6013c3df87ef0df210d46c2909ca083023c19a49bb8b2a3a72027c9bb009e410403d4f119c223c42884c05505a541068209109225f1454236845f08de189482a86510ada1e040ae8f350ba5442682088070c4a43e2820c6eb0df2410421a86a5225e42747089109014a028c02590d2a21310dc37586f9213a11cc237913102be4422898c81d0dbe26b43d0891d11ee3a465018e90a25f1bac4038b1521f144b67a88652a2570c144ba40498092003a545c5151515446e3c287811ae544064c283a9132d415e31490570ba126ee237846d1376201c88d404f80f61bac0275057826619526e6c7c31b9938b603a85449b9b127471643f384fe0922027cdcd08da11bc4dd905721fa432403d87c30d3e174c1f991010f3a013c3ca50579b9a11b423789bb00f61a9434f87930a3a3f64894849d0c4e440482b43f3886a0fcc28a845f08de1f0c352869f0ba641542b687870092003c894cfc11c4537364038dcd21f1449e7e081849c571f0c24e8e2a87e714543e1802f07e618c42e95125a1921f0c31483f30ba543263e1849d0c4e173a711cc111d2e43224ddc6291c4526b686289bb135a15d44a4510786d625ea880c0eb020e320e237846d0ca12e563c98cb91fb501ee03d87bf20fe2e54287851d087611b41cf802308de448c64150f59ff2065a7b2c3a7133534765848103177d320e03d87bf172a143c1cf907f0a3a10ec01180eb21fa17525dac033196e003a5cac07b20fe2e54237846d0c523474548419983321e8a5cac07b20fe1efc5ca90fd1ec92e565ca807b20fe1efc36f843b073e008c23784730b9e175c8878f350c2618943f388450c8a031c4c5cc83131626ec4d6899d129213e414b8bb49907320c48a906899072bec5d68c82972b01ec83f87bf21ea189c3128be90bae443c883843b2202008c5ca80eaa21b0ecc4c44b958f3a2e52883c7bf220e18f43f351018876008c012846f08e61bcc5e980eb1e6a00243f387ef100619141cd80c7065a249203dc07b0f8644043c7850f0a3a2ca421d846d073e008c012846f0e461cac7b3910d224718a4885512186260b42886c7c301d63f0427685d4a20301ec3e18f1b220218a42e9846f08da3472880d0fd2201440e391826b0e55440603d8f1b0f86173c7b2839ea1ff280c4c150fd8c2643de5d68988a1d72eb44c2504b8416003c5d1c1c903092ace4ba82f1057523ee4de89af12f22acc4a54833940626321f9c02d0eee44321f8c02d0eed0f9e4c48ba312e901ee03d878b0a1e1474594843b08da0e7c22f802308de0f9c3798b1522150f9e28e878b0f0a1bf488586130c52189c019906b1fb501ee1f38f1b106601ec237904a80f720cc3c6846f0de6151458a86f317d610cc236847308de41e420e86df211643e4328848317d2201c0ae83f107de0fcc0af8031004e426c03d881d208200240eb81f5030e43ac47d87050fee0ecc4c3509b834e0b32840c8070caa04cc0b05045a10225d2419c43b073e008c37988330b9e175c6558b950c4a1e72419c6f30876008c58a878d0de62fac237845f073e11b483c841d0dbe) (ReplayFast.packedGroup 6 0x423c2ec417b8f8e1a7c2db81b30512117c236842b227a1dc40bd84ef0b7e170c641417b851206cc34f842b227a05ec37c802122821f1c35285b7098a176c20e86df11ba1b248588c4707e600cc07390a3001d311e4ee8c4722891b2637c842b0f8e1b7c28a9055001e1e1c4ef820d103a0d341ab8fb50d921f4a8a2c7d3228725d41b5899a8d9324b456290970d921fda857c9d9215e26a2712d0a7054208dc71251418be206ca89ec7c721d2170c85191431a4144a64cf89d5169a276a641c5d921463484154908e990308e439547af9f6a0d422ddc3fb0f5e0fd22dbc5b70b7606cc2dc86131e36104488f83dd190516ee2dd81b30bb6107436f8625125d16de21585b68b7b2a8c3d045bb885216de0d98289008213142de8e810b7616dc2f8843b1eae3202851c2a7041a0d52823c4ed0ee93e7e15087949dcb0a841bd83171ce70d3412f83f699071bbc82643f39f6a0fcc0134bd78f86171a4b3c78706990f763e1910283670f740d9800b081a146c7398c82836706cc87e475f875a259a217c7f50ff21d7c65541b387ba10343e3851b0bae03846b98bd7084e10bc31380330f8e0a2401382090de606cc1508e259d120d326e6c427004d36ce1f98ed7069906ce00681b31b6510be352842f004e36ce3098c77210a35061be83f298ef3dc43fc43f384120fca5ebc3dd081a10443e385c716291b261d6899c83d308240f482488b930bdc17d89508b8f146c6b98dcd220600ca1eec6c90b8e01043e3832f02f6107436f85c917ae0d5c63b85cf0ba6428c8a08a3b17d20d048278389048600c46a090790df60f7477290669a831a7c6d94c818d3e1e5263bc0410f8e171c3648bd70b92344c2eb833f208e413c58a4bd78b921b242e380410f8e0a245eb90a322820a9c7cf4bd78f8e344c6b98613208e0a9c619834d0426060c01984e909da350482645c98b8e01043e38e250b9228c42e785d31aca28ec0738243093a003c34091288b931b2402087c70b9238941448041227a31dc6408289008244f42e387c702f612e42e58bd7073e3ed423785452286045469187949c4b01043e3828918463894852513b86921caa712c28900821f1c6118c770f8e4512640c6f50d9338942e380410512320489e86c9229244ea364c28900823894640913d0d9245265eb8c768d9338942e386c8a27b1f1c74685cb0f552f5e3c887c70b962f5a611c2a7184544ee89e84b921431f1c89e85cb0f56450c1aa8211042e009c08a800f227642828a3c7c7154a45162e5834f22870aa400746c99b9a320436480410f8e0a2455285cb069e1eac3c3910aa27b1f1c2eb83410e551eae15387aaa27705040294c819c4a171c02087c70512173c2e98d65093a08446408e239eae0d32640c21101ce1f1c5188a3b048632047114e258082171c144817b0d9244f489d8b15054e1f1c36f9141041a0d341ab838906fa277482290791c4a277a89ec0410b8e44ec36486f9227945063e385cf0ba612e40708026a27f0eb44cc513d8d3e1a9421a8b150f8e0a9c2e785d317d20384018802703aa1b2a89dc5c70082428c823cd1318ef3aa400746c980821f1c14486c918ee373c82382a7043244ce01980e706a9411e36486eb008219e42e387c7051211bc862861322661e1c3629047182212e41cf85cb0422009c2a28115069d44ce3e3910b801e437e1548794a18b1f1c852504795e23dea364c5c700821f1c1449047204e03a4007867d054e1f1c81380e10866009c106834d04861b2436550478dd6171c02087c702f610ec1cf80250de63aa46b985cf036e003c3138a41854e19f45da81cf00651b2e10681848b8f0104287851d14820e7c5e986cb00821f1c2e4851d1482143c36586ef001e1dc421d802502f61bec0db802308be0e7c236879300821f1c144907521e6411c01983a3042620141aa85c721f1411e3c9878f0f8e0d3c61985c7208e2ed2365c0410a1e29041cf851d17a61b2c52086fd0082143c22f839f08da14740bd8289001e1dc483a90f3185a00cc61a81ef03d307a41394b95a1be258a365c50f148210ec012845f073e11b402087c702f61bcc0db90c50fde41d428e878f001e2e5431386caa18b2904287817b0de60e7c28e804117a641e48244a4188de290281ecf710fed32ae1d689968d9732ac3c9878f0f8e175427783410d9532ae3c9878f0f8e1b1c276818506821752616c7930f1e3fb2520c51d001e10d43c980410f8e0a2461686270c52171c5208032985b11b43c980410f8e0a24328864f207a0fbc0ae8caa8f5708641aa417b80821f1c14482a102f61eac26285411f1a3a2461690a69fbf26541d68fde8f5711bc3d54cab9f3e009a3d5c289008205ec287854500e201e415087c708663a2401387ab0699235e3098c2482f701043e3828902f613145948e89173a03a446b455f8a2a157c2e7417b80820a240bd86df195610ec236845f004a431437d86ef1d521f1c41182a120ea003c7468beb0ee243cc0198213069a0d5c1bd828b103a274413981b90d7a277c4798a9f20cd431665590c50876009401180410f8e208c144817b1d5241d4885800f05421f1c1bd834d1d5205dc748510b8de60a2c40390f90c4e003c15087c70cfa00cc0e7821304e60d5436285c70f29436e6e78032a197171c1aa50c580820a240bd9075195610ec01187c708be))))) (q (q (q (ReplayFast.packedGroup 6 0x27be3a189ef213a42ee12187430ce606946c284971ecd42c640e8c42a14707a479a4d0b94062622621ca031a1510660178629083107a620381e915560e2c30080e10e8620743fa90390c260e946218a908acf145431285850acd101e20389dca14316644f5508193723e0c4d54407880e1be48408988a13f01cc16a5081940643dc3f9829712be28344e84f359e6a26224f5c50f13d5408e2b986229e6b207450144678ade119c2b44e33852e2832449c89306621fdc1008e329bdf04bc6f74e9186c20a441984dad8cd236b26cac1bf1b2937be09280ac971b052c50d4b458a1e17c44dd469d8d4205ea203c1e9080e36bc3a3874501c223b45a28fb50abe184c34e8719093e0d4c7598f54968b03844038c770c26157c08890ae8d3b175c3c98b8c8abf35942e887930e320d4a203c40703d21a8c350869d0df22d141508def0eae008c25e84c91d52157c7484def86f60a840128021047633a47598def077e0ef428781d50d963cd25a2cb450eae008c25e84c9098641fc81f4b4585420e0c11d8ca70699157e28785430f2a157c3ce440783d21a8434e86df168a1be42034ce986fa276611d834c880f1dc43978ca720461d5c25484bd0992101c58a85ce880f277c2d287930a2a277440e8cfb0fea245c48e89d9153e23e447b87d121460d5c082861f069a08044ba837113ae1c243838407091333a42445023804a0df4120823b1d660d343d78793054e039c8114b4583d21a8434e86f9103a2d143ab8023097a132426187f50c2640fe2e888070c9e167c8404b45848208ec1238771194e20741a8834d01ce0a9c81f49d9922e247454f88f70f9e427a275cf8d167110be07083a283d301040f4842f0ce61abc27589d9144e35a41c58027092e3aa45e949d98ce6090c848913d1ad1235e1c48a26885f07a45a2842f1f0227644e985f511ae28c2217c6f9168a07a42fa87e71046200c8508613085d42865188f80968b1be40f480410d5e37dc40e8771120e42840d18175144e1f9c3f7880307160a2c01384f5099612445a28f7aa1431abc6fb81af048627be2fa87ee885f332c217913f13dd40c60e08b63051e24145b04f7b854e0d5413990309d670aa47594df7904606b451349efa1c625ca275c51b09d516e6744834e83d307a433989ef1c5616e483790dc8b7338ac552849f0b9617142dc84970f5642848a349ef83d219cc4f7851b0a3a2f4c24e85cd1fb608643d58c1120de1dda4f7c04103d237dc33984eb13de2f4c7bd8497093a08640d18c111aca009c3bb906f1cbd27be15480e907d628c42ec909120de125c24e802713de00ca7bdc041001e13ae24f841b1ef613ac55241e983d242c458a82a1103a1fdc1d283eb1f0142c658a81e900821abc40e8b45216116de15080e90b6e28c2858c1a51fb6069415083eb035a23b42e985cf01c2009c249800ea15b112420d41e98df207a2855c51b1d57174c2e780e10926009a0f4cca703d21e447c08b1507d703a45188d2111d907a658a8ca700820fac07386af120e07a41538354994f20745a243eb9d56010485581af054e241c1a68355021609f401389dd06ae06bc0ba89070ee2329c019827307da0fac85689dea15f23b461f50ad8dbe33ec48b8a9f0fa6176c61f4ca78082329a855c907103a1dc411e8243034640fe5a2834d0f260aa4811c1d304e63cd601989fd93fa003a755c0410d5d33d61be8c330d950fbe32783ef0ca1329e278849111da132a61fc65508ea194a0f4c90703d206ba545c315204527be09f811700a524be8378c3e91db17cc86a48e98be2150a439c1ad214d1b2641a887304f5126624c80328b6f176425d8e8909df2e741a98269043911ce4ea896313c2267c4bc830d207d09f612183a2843f0bec81f41e984860d42020c17b0dde01020d9c317124903ae28d803301ce1762020c1b30bea16dc0d985db01d61e2c3c087c70082102c85d827c81d705ec2db81b3043e010422f851b081a17640868f35001603ac0f485db04fb10a420e86df125d087e8a0821f0366131422f817b0b6e176c20e86df073e3aac21d846f0a3643bc85885f7004e43a44ee86c920f21f3c49688e9158a26e46518f831349087e375817a83d31e6c545417b836617d40d9817b03d21bec237841d0dbe09f410f87810f86176c2398dc5213911ce83c8beb103a1fdc8768edc843f09f48a081b3098a05ec0f486fb0876146c005846f08da3aac1cf85b70bb61b7c2ec85f701d600bc0998aa50cae201467a881d043e27ba144c79920a909f68a081b3098a05ec755839f0bb6107436f87c70bee009c874907917d643b44e441e9a28205ec0d984c50876146c2db85db083a1b7c0f487810f861f1c82a89dd20f244dc3e78ca7215907a60d984c5228205ec21d851b0b6e17dc1cf85d9001611cc237846d1d56117c2ed841d03d23cd407590b5005e04cc32b8aa50dbe2fac37e88ed100e2c8c4d641e9836613148a0817b1d560e7c21d851b0b6e17dc01390e90bb2039c236845f0bb60a2436f89dd0dfa1dc485584ef122e00cc3d1827d03d20e0c7da89e49a17261c4c28b4d12f505ee0bd842b1a15428e4aa89b5136e07048304c478f8e1e4c2e08d208d9342bc4db417b8dea05ea352ce89054201ea34fc7991e8105ee0d985f50f8e16dc0d984c5051205ec01380e102320d3c3c982a70552) (ReplayFast.packedGroup 6 0x4bc71483eb0a5228c617e89468a531614189815f002e2c8c0678099222e323c0ce84411312419417389030372449a220ca4d093a3fb21f5c12f03b20fac4a385791bde02ac8b9801500ba367a1f5c5850626057c00b8b23019e026488b833505ca323c0ce89890372049610c8184816f201c0f489dd0dfa02dc092861307d627444e4851f03b21b7c2d289df133625d418187a30fea245c4908ac50ece1da454f8dff103e08b471f900487d716442f8850f168a20fc2a1807908da04da092c5f121f223a205bc1e913ba1b7c05b86130c4a27444e4865d135626e47c18573122e247447b8441153e19743fa87f913361da44ef91731a6502de4e880b703d2277409286df139a26544b78fe306062b141d6822c824b02dc40389dd0dbe26ac1f58c3f028e04944dc865d1f06247447b8441122e248440f857313be197454f8dff1df245cc4cd89751c620c0c7fe41258dbe07a41f5880713ba1bf40ec85a50b0a193c231856713ca02143d18915141231dc092899f179625e21f5c5db13ba0fac4f287a287d7245c54f914513bd02de4e881e9139226ac32e83eb100e07a44ee86fd0dbe169405b89b909f23e0c2b98917122a28c453b8a9f11a2299c1468529187e306c5a88d7f09ea0b3481f8187092e41e458c4b51983626ac2948b5117f2009a60dc10f02220b3a5fcc021034e05847428bf9005e04cc005851d0ba244942514b518ae613e42cf815b02aa193c01384f30442069c16880551bb614cc01984b10496277c89e8ca48a53176c4768ddb034e2d4205bc9ab07d6201c0f489dd0dbe161460d85f70a521c143d08579016d306e2c28515187e193c23185670aca1e0466685d28a53245c54f85a50dbe07a437e89dd07d626ac51885150b0a2df42ed88ed034e14a25bec78718364062518c1d905d232944ef8125824a266a294c2cd16fa277a05bc8ed03d2201c2c291290cba277437e86df016e1e8c17489470a5242c2382c51508be0e7c85a4529834e14543e190ad203245ac74280090d02445468f904b20e502de47685db03d2201c2c291290dfa245c4738a9f171614a48588319034e1454856901922d60b347428b7d016e347a294c9391276219c4a543eb83d2272432e81e90dbe277437e88070a521e8448b88e7171623e454f8a7713560fac4dc90a514620d5c744838509ea40fc241849720f22074833870513b528c63e38a310542442483c903916320e940c38b9d01c2410a884c7c714620a8475f800f033a0864821903305a5429615085db0be623b46ed8e89034e44221f5c2a10f8e14542c291831d5644a481c8e891d16429c1d2831907d62e74070807c8a5326ac36f85710ae614a44dc87a30a2a0ba48948e8b1d571f1c0d3819d11da3aac85251298be613d432745298ae626e432e891711ce2e2c54f918320f23e3c29487cf2251460e28a87c7215a460c5188c3f0ba63594864800f02660e0c0d380330d0241dc611518385421f1c2fb85f311da3a240d382111d66410a0bdcc5b02f5406e67f901b10151b2e15386caa3030a9c1a9517f874a1ff28bec28f0cba064c1768b631a0a23ca8bdc269069d2dc6148883a8bab173c5b885d4a2f308241a64fc38c7e057c7e14ef39de6245a8bbcfb5077a0fea682c8e7159a34144685175801201f2580cb01122d437e18981a703e91a0e34190de856b0ad458443d581fe0f528b9c73d163208bc3e851719f6a3baa802c36b167a0ec42f5802b01fe40128b7c50f0a8545b61c181a705420b326e5c31f1b9545ae007901900d23c5a86bd0d712f945a607087c311da157c0888654a2cf125c7464f4585520fac7a28032a2cb1f0c7a684970e553d361508f4d004d458e3e1878f0b7e43a25d7cd850fd5062e398865d16c623cc4738a9f1c422ebc8718be3083e17a40c5515f8f86457a8b0c7c301d20aa41f5890306aa18c410b803299831a041538cc0a2bf3a3461184971f69457615483eaa2b724b41169159875e38c2220c76708821aea5eac88717e927ce5ea89f31c7d42b633f849f2159455e1508e891dd540ee7758fd7207545566c287ee9dd71f0c7754da78bd2369a775c34f069a03848a84d33953e37fc718425984f203f2127cd330fee093c12c81de824b1e8c48e88f71df2248440f89171bfe2a7c76d8e3f229e20c44158abf10ee27dc13c812507a5244633f8910837f06fc3b48eeaa2a712d434950af804e057485751518422009a771c921103e245c54f836f1dc61f4a6ffca9f11ce1cec6ff8f8ea29f197448b88e721c6247447b8ef9153e29dc3f981310d7613548a6d13d0c45452e3b48c6e9d87125c265427784ee3b0a8a4c4b30f9d3b661b98ed8a28f245c4738b8b11d3143c2c888e897171b7c20e8b8b02f53c3611b8f0ca283062416d8de69c633b6c7184f7b8f8e3dea89fc43d010a15b289ec6210ae627dc41591378bd2375c3e950ed88861afa871c4210e761a4a6f6c4d11bd924ae48b891d11ce2a7c47b8eb1175e2f8c5148a6f1df2238411784b1020a24aa774c8e7153e3ba286ec4c702f5435609990bb820e0582851ca6f09aa2d2c3d1891711ce2b343b9873311c204c412c892b13ee01847238d3d144f0a3c46849ef93a22d2c4eb41e983d21f1c3e18f348d3b0c341878934880f42ec51341e98df21a7420390a30e8619cc35781e913dd289e0d68a271ad1)) (q (ReplayFast.packedGroup 6 0x28b44a24d5f8486042c013409d88ce357c04e80329abf42b40074d338962454a666cdaf0e2617dc6664d1191da3d6c2e74ccd81b61742647c71f0309310e24e890a8743288c11c83a097f304d409f80cc97bf174c666865097970c4c0ce82d497170c4c85b4b6fa0be23aa5a9c28307e92d464c48ec713352d364d789bd1a6225e2488c4bb0bb124061ad8a9f11223b1c198872f1abd23ae14b88d085bb1afc16e883a87fb0c7c1fe45c78cfe127c2e348db8f1e03a45ef8eb28c031e1c16745ed8a362442294c099001d118e03a88ea8883016448041e999163442095c5fb0a1e1efc3f587e7070e361426384bd221e37ca027c1e9009e272205bca070c021efc51287ea809f27744e886df016e013c2f685f5025625d432e87bf099a11044018591107e23a46458b9e87d735bc813412b816e013c2f683eb0e5e281c07889750cba1f2c36f85a5128e0c243d1891711ce29dc5c58a531f1e23a40ca89ab0af21084480801f0256351a1f5c5ed009e07a436f804107d62fac4e888e912ea110640e89ab128e275c1848fe5123a1fd447b90a287d701041f585290dbe02dc02785ed00820fac220905b11d226b43d08917158a224475e88db12e911061f580410bda02dc3df85150882416c24b8ec30a6e175c23184750f06298c2b54441816e0fac2f687bf0082145485685290c4a161489285d32176194423184409647259418489389523084475945ed816e07a437e85ed063e005c2fa880302be167c61f8db70c523a7a2f6c4cd0bda27724c5c5ff0fcd23ae2878f0a8bdb17b41f5804f016e1b7c4e8899b12ea197418187a3122e2b144738891171623aa495c4971f5d23ae2cf88db0fc2281c512815b1312194c3098b0e91b7266c1ab85291f5e26240f683a905222c3c199878f0c26034454845ed87d6013c2f680b6912701d441f483794062c144bd45ed8f7e1f2c36f85a513a2266c4ba865d06061e8c48b88e714ee2b3444885ed01e23af439786951f1e0654449898907520d641488b67161e2afc19988370c26034453f89aa9127056c01080f10b4a03842af811b0c4a015403a89b9135615cc210812f16dd17b63df854f940e1fba1f5c5f5016d07b61d483590522224a027c9dd016e013c1c88e34809f02dc0f486df009e16445a2883f11d201e42a78beb171623ac48e9068809f02dc2fa83eb03d21bf436f804f135a07b440e85ed070e310a2f6c81d17d61efc3f7872f181a2c640c38c430542410c00480e91a3507b60f486df07d61bf405b804f135a1e8448b88e70bea1efc2a7802322aa1cbc2f681ed030e067452991011fb61fe43098ebf15221c1606f800e83db1b7c4c586131d7e406475f87bf004645541cc82cd05a607b40368109001e17443408719030917b63df85f5004645541cc80210542038481d8f4d0abe09a488f404f8dbe0c642a8854f17d61c146c290dd1b0a13d41c38551002e167c2fa87bf08f21244265872f0fc217b48948cad0a36013c8878f168923124424984588e0b17d43df87ef0e5e17b440e82cd0542310a2f6c1870d2a23ac48e90808a9f17d43df8a070082153c3f745518b3e0c64039815b18d9153e3df85f51ec636143f0852989ea3b0a1f5c0b703d20fac37e44cd93a2266c5a689d687d714542fa862515220fac5a288e908be1106531856687d7145431285f515221efc898839f07d614542c2862516fa17d454887bf226242b424b8d8522aa1d2c50386db01be3e1c16943eb903a1efc3fb8c43074a3a5441180e114850ee662d8f8c82f7143c4dd8077214205ec7c642afa01a0abc2149018855f40344dd902120a102de0f489c913a202dc4ef416383924002097c01f0257236c2f640b7816e07a44ee86fd0dbe04ac0b1812f0f421e8c3fa82e90b220ee43128629137215dc4a3815f1e91058e32e86df0c2604bc3d087a307720fac0b189b90aa2153c2bb86bb128e23cc5a28a9f11a225d41468291055e1fdc4c49067074a45c21f5c43311d10ee617485910be2143c40e87c314fe173c24b8163137215dc4a3815f002e1ca4066416382c60b66178897482c716442f8850f16fa3c444748eab225d04be32e9146825702dc0f489dd0dfa1b7c4d5812b025e1e843d190810ae215e4174894702be005c06780cd05e225d43fa80730a2a18945be809901361d7440e8c8f07d6445c0ce844121ed04be32e8917122a239c57d8b8b0fea41343fc83a5025e26ac32e89b920be06248a082d911a104be3ae8515215a43dc6609161001d04ae4d580b703d2277437e86df025e1e843d18f83210215c42bc82e9128e057c00b8b2301360bc44ba812b0b4a1fdc68583a502620ee41bd83f50c460a04266412b93561b7c3d08579128e1e8c1748571002e057c067908105e225d403985150c262df459180990136021432e85a50eba20743b38769191e408c09583eb222e14a40b1819d110e110454f88911bfe26245f28c0f052e0d945a988d087d71f0c28a90ad093e4154382902f0e5904be4d5865d016e07a44ee86fd0dbe169448b891d122a247c49588e714ee2a7c6ff88f7141221244eb8b8b1df22d443b387f307d625d4668914d025e0bc45a74b51923a23dc77c8917153e197435d87f709aa453c098902322e50fae32e875d0ece1fcc1f589b90ae645cc89e43eb8c2616942a685150b0a2df48568623023a) (q (ReplayFast.packedGroup 6 0x262281fc59d121940ee0d58bd5206707fc0fd826103ad40c676187f8a05f3724025502386421bec3dd46b98d722d82810c3270f75404600c8d48a00b167c0aa86529e9301842984d5f86d6357a7a2c7c71e8930ee0048f4883bb1ffc0ee4a2b851e28aa3f2c7e5187528461c78a10943b0a9c50e50018f8e42aa7f7c7c722b93d3e33f8f4e9e9b0c647a64fe189f63f825ebc49f17ad3d8e3de8f62964f200c5934b55875a2d527a2c0e91e893f9e83a912299071f1c6414fa1804245a22afc7c50abd2a963e18aa49e933e8407741dd8b260772323c6471e913f0e3218fc29f530bfc8184e73877a39ca277c2a109dd33d61538cf49eff04e483d4f6f84323ea23f2c7e51fcd3cf638c8f3c9ed300947bf4a118042284250ec21914393d963708ef89a370a8468d403f855a00fa666c6291999101e3e184069dcb0ef477249fd9fb627f20dfc6e3037d24be3e2892e81d71f1c0754e25804a38925cfc541173d3d6e0a190889e9f1e3c8684bb5854e2ed26b2c7c51ac93d3628690109e971f0c7ad4f41801a3dba78fc2911e3d302e3df8c0a96fb1e4c5be44638bfa118a157c50d055d310e3e18c4295231f145484eb38506437a5ebc67f17ad3a1e3e290e89cef1f1c7a6433785220cda1f1c2a307c527fe3cd89fe9cb31f1c8194e318a1a3d2a6f6c6711e9d36d637087a68b0715342c14d638a1e3da2477c7bd11dd29763cd8a5c9ac30c1c6b04d3b8f82358a698c3c92001319e33b8e30987b17ec8b7498b8f7e262a255c4ab1bd930be3e38eb298471f1461147ab8f8a1eaa604c2a31fdd208e3e0882297bf200c6da4a9d881a3962452c2471ced1d863a18d3a838b1d840e290608097027402587ff0bea30243c28dbe911712f43aa42ab89c611fa0bccc2f1341012e04e888b114a1e6428a8587153a012c85887c30ce62df43ca404b914a14543cc85870ad2222c04e8f411e6a1f0c339879500960aac0bc86ad0d56116c3a388ed17bd23ee5ea81ab03fe07ec14081d6914b027445288fb17eb0c5c61e4b5b8a0a2d6a5eac1a51d0d2b6e56d8d3091f72f54452412f91f612c40974bd5931202744028c67225528ae02f82ef1455229645289de930f168480248a59312266c04e888b130e22947b28bd513a12406541890097ab19cc5fa877b17a92fd61d98b670eba24044438bf49ecb19cc18d8f750b3a1e1c547498791163cec4c39021130a41644bd8965075a3d92810c99b013a408c81089b8a047430c3398f3b134e25c47679101060a0bac4a18b55045a1684192808510fa2e6c15d818700aa1aac064815b1b5d40864ba89ab09f23cec1d48f6585d608b4444883d0d7239924c3cf3b2042261482c897b12ca261c1d682eb1ec94086452899aa00b0c943dd4ecf87523b3a800cf2705ea24da7b2cf6504593ff603482ce9fc7440c72a872a9ecb199441e4c3f863a363a5abc3251b1d222e4ef809d187e161c44588051b8e3f8c3dd488b931227244e88c3f0a2a1e647a085870ad2021421e809d1356266c7b2888b128e2d544ba831d0f712d5614b82eb16ad222e76782f512ea0cd4547888b12be23dc3718b5499bf20142d08cde987f30fc402809d0b3a1eec7f6c3171fc70c8484e4c3f939226244e88c3f0b3a02747f68fe3002e3d241928c310f713d263248f49090130c63c087850b9e174c1cf87290b3a005c618864d09013fb661f859d013a1eec192831d213930fe61f89d09d9f0d6c1488d5e96b30a5c17a8b58987f26e461f865d13563b3c18d8bd4987f16744d5809d0f763b3c3dc809d0f0a1e1c3c08c3f0ba61764324839f08ee104c27184589d9f266c4a38ecf12e93f96444822c9e9311fc2058f1a9e4f0bac177893a9aff20f41164b57845a22245ab4d5f8602017c693cd910459327614b88d1110e32a261fcb99059e0b446bf8d5e9733010c084807c969b1b8c8be4a95871e045c30045d592be26244e889c912ea266c54a8bf4813b013c04e87bf169a1ffc2fa8b6b0fce091c2ea839b022230fa2eacb6b0bea1efc69388c3147a130c82b85d4969b013c04e87ff0b3a2dac8948d84914b20745b3409d93a2013c37d809d21390fc601783f090d32d344a5471b89921d6a04ec04f0dea02721f3c6771939027604e804f07ce1d44233c04105150f9e287804f0f860f9c020843308521d6c12382451732003c1518c9f0f5a3a121f3c04f0517143c2f8818b8b26150a04ec04f0dea02720abc2a31e4d02764ef8157009e26240c586fb013a43c20d9d1171249062e02786fb02ae027436f89d71356062c4af409d8a2a013c3cc858b0aca11242268b7d08ce0a243e18c9f0f2a21a404e81d3222e1c6c39081b3078209cc145823d847a08fc1694157809e1bec4c48f4917d6013c5ea859d100a0c5c6e291290f0a1e1c3c090af1c2200841f382cd047a0fdc1ff905d02be055c03e907d001622927a4c9c9009e1bec0278f4913123f8e32e8bd49e9316743e18805062e371489487830f0e42bc70882cd046e091411e8c110e560fdc1ff8271093a055c0194bd592be2dbc5ea899a9e2f05d40074f11830e3ac2785c00b013d3b0e1d9897c9d7b15cc4d5498b8e9a262a755c2ed12ed21a62e788690bb1203e04782f905c511060308440874f0a5c1ad8ec7074e203a718c74f03461aba6f9c1ad0d5d37be4e88bf593362fd44af4db7936e) (ReplayFast.packedGroup 6 0xd5c611834d001e0a343c38ebf174e1ee42ed872f05d2192c4cf894b10d22ec46544a2b937226ac4a38f71145625d205bc083005a00c405b898708333dc463b8613083240e24b7c995138a1ae44b74419842e1f1c7f7841918460d340078791093e28ee541872c88333fbc10b87c7147617cc47688a52312311c50a841894773fbc75f8a3b001e395c3408cb91981261e2ce86fb002e261c1928d490c9a3a7a05bc7ff11ae02dc3fd408381060a1c5da86fb17a52ed65da84cc8933267c1d69192888f13cc223849921e52ed604182870ea600cc313849d1fde2ed40078c230f56465c7464bb5893a189c143859d0cfe3afc8c285db0be623b47758e87051a1e1c39787b905d2277c325c9b9128e3dc45ed87ce8107020c3258bb517a707547b890390ea600cc3138fef17a60a9c61182190d02395c0c24bd389e6189c0078447150631d25dac59d0df6005c4c383250c8e1ee488f8c308c97447c46b44199aee003a143c7c70b3a1ffc2fa87eb07163ebc27a81368107167437a898b050e020c00c9021083200c46a486490c823b2c840441981060a1c4c586f517a6075420c80330c4e3fbc7114083850e1bd43e3864b005a028c5da851d055203a40298083228d2ed67c0802d0062387400781c9033e2ed270ec42b22f623b483f90009a47264449d8c8389f23872325c28713161bd43e38bd3083200cc3138fef1f02192c641819f217627f43568c33086a1b2c0134c8397e2192a4fed0bb15c1192e84989fc8833262c37a87c70b3a18a40738fef014205140a88d230f66192c326841920ea10d4248847697a71f1c3a980330c4e418a3a9c62922dd0a1e4c586f50f8e16741438c8317a600c43a9908100160aa407491471a420d541d1802311da128c8cf50818f8e3e0484082a704260d341aa8e5701c22b84355475380621f1c33982170ea609bc8b5908115cb0aa4572516ba2d6308a840d09319e11d4e10b86730ea60aa4840516b854e395c5da5081842e19cc660872d211e33c25e9c59d0dea262c64181d5210200cc67586270f061e143c38fef17a6388a4c5c5f513152f4e55280331dd6189c24e90c9230a22947f78bd2a103075437a87c70b3a1ffc64180330c4e3fbc7119063893a43a42fb918f11d9388e3e38f812102388c8b5842b086a1a9c831800ea2d71ab467889072339388e35486ab0856241c7115081a1021ab435490bb04f9420621584351eae003c72b86ab20c71b2c3ab4e578f8e241c840827c990718a4073916f02aa3fbc8b58f8111da311c641917a850f1bd43e3859d002e261c1928287005a3a7c3228fef014a418a143c28703ae067c6198e5703fd467e3e382130682437a8cec2a70699466e15087c7173a0d3407080e91e1a01ea8ccc7870f06085c3a9519781c22b82352c2450d49465607387c71d9641d420c85d320ae1e3c3924e818f0a1f1c74085d283f300b401887c704d63a5c1aa834d03f2038413e5193937a26bc4bc8a2b12954646765821304124004007427f84fe45da8c7c673042236bc395518d8ffe02da4c5c7c70ffe262c3f54a21a2f62884354518b8646057c2d080c89e3b0a3c78e50e99d7e3b2c5e990e90ba146263c387830f8e3bac74088a50b861caa8c3c8ed1ac9461624f8ebf11da229474351839c520f428bec7c7212208444528352a2f71ab412286a8a2d7039c3e3916b20e941b607580e70f8e3b2c83685d31eb6415c3c98f6f06a52b7614782eb15b945ce1548bc6a2df03ac0738fef0f56003a075c02d005e03aa8b5c651096e106246bc7c70ffe17d45b588d719160e2c7d784c3147a195432790750b4205828b4c02300421d6a061c7c7055203a40198053228e0454061516789921d5a8a9c58b0f8e1e6428a85650ad211342248d770a2a003c88b9161077a3d128a7c1d703f91f9640087e51915453607091469e4b19dc7925147a2f60d4a89ec5690aca02642248f811e4a003a868d0d10e4d35de1538d76a24714542b285692246113489e4d5f851e357a6f7cdef1311451618e8c1ea2830b8419a911ca27b298c79cc5d91e72174a897c47d08223cb2893c2eb05e62532892c3ad20712d3e1758b4e9b130f141a64083822a020a3fdc613103a1fec6c44fa992ea257c7d489d6a24714542b285690826298c2ec5115848606da570c247074502de05b88d68b1f0c942c78ae095bb2b743e95109893a437e7ed85d6954b437c55250e981c236ba552cfdb1549363e1918d8ea1bf1d148b350dd918220f42978e0b85360a6470550d98536204246dc0e90f1e1f1c46d85d921a3125c7444a3f8eb61c6c51f50bb804642ea861c6ab0d5a131c35290bb80421d5a85bc6730542069409245b785421f1c2db80e9195e13bc1638052a16b3a243e3802701c213ba856c31d21492a9633987c70e8a125c8818aa50a6e436424785d901d22f4a855c6f706363dd2852c2a11d123a2c16781ad00e6009a57cc6f515f1428e3a28e769bef1f1c33987431bee1abc02086aaa143061c5cd50899a420872840c0e106a91ae614782eb0d7235fa3ecca9f0fb1262e4c58fae921b0c9448648d78f8e1f9c46b87e881d7127c075507b893e1cb2839c43d08ed41963fc87f5074a41863ae8cc09aff0a3c1d682eb1afd416e33f8ed0924f0a3c4935057893e086400750558b3a1bd43dd504b87fe098c1fc502fa05e)))) (q (q (ReplayFast.packedGroup 6 0x11ea2ddc45313f515761508a488a570a9c8274491a2de436a223c6d90da609bc3ba44418f2e1bc40e686d8885f33043b780328833112c7a044178f8e1b540e7817d22650fce3dc846903f90f7e36c8e970da50d9e3748671218606940074183889610ac2f6418189ce138c369412f804a17cc6b2404b81061e64312858700961f1c09788051882454c891412f8106189402587c70f32145434f812f05421e5420b84cd0f8e0a843ca8c9f11b6003a097c0830c4a012c46b87c70f3214542c385690d3e04bc4d58975089a11241b387710d06003c15387950306060465382a70f8e3dec1a68355047e10ba1b3c0850f8e14546bb800f222e458415480e901323d14793828f074a451c1708357110e2b3413fcf1d128d04be3e385150c4a1a7c2c387991e4a44f4224912322e6003a041d02f010620142ce90230f8e04bc1508c8906f60c5c7728ff320aa0ffc1678f0d02be2e641a9412f81062014143859d025e0efc1de827f0066189c279864f0cae0f7c2ed88ed02be1edc3c183670e5e424483c4367883225d2143c7c716d109fe1de83bf100a167482a9085077a0efc1ef84f3006504be04188050b3a408c3e387e5025e0d9c3a884410c4e18a401982870f0e09fc1f980410f5a39cc7da85f3099619642488fc287e720142ce902319be404213fc7c709ea190c7da827f229a009a143c12f088218a404188050b3a408c3f2862700660d9c3a8907912ea1ecc3db80410646106400c85db088e0a9c1548ed700fe003c14383f302ba39f2223c6270f8e111c6568eb91da1111e7e1847909ea3ed48bb825f0699110604188050b3a408c3f2812f06ce1d443b887c71fde44a47da84410f061e1c740834d01ce038461a802719ea3504007844700651106041859d100a44a47da90230fca3fbc09783670ea241e44ba87c70f661edc8578323083202842ed8c190c9e13cc01991911b650d9e041897513561f1c3a984410c26189c01982170b6e0d9c0528787069a0d541ab8c37231626e45b9894686cf020c402859d20461f943a984410c4e00cc10b864b0e5e16dc309836712ea26ac3e387b705d20c8c00c84190bb61a943c88793054e003c24f85d70e5a0cfc13285bb028e14ac21e8fc3083a251c4dc857509f223146ac452b92ea251c4dc808f0aea017c27c855d0a563912352c7c722e2416c27a84c71b75192e2db915f142a003a2dbc7c715c91106041859d100a408c3f289751fde44a47da917118461e1c00787b71d7e2e9c19185db0e5e10664d589df1372251c56d87ce86cf20142ce902319be1ecc00c87850f0e45c42f984f521923522097c083100a167481187c70dea337c3d980190f0e04bc31386291a9213d43218fb507f60d3412f8032825f167440286f50f661e1c3c190230f8e44a47da8e81069a0384483802719d23632041c083025e329c8c6841906ce1104744875b00422a4435244418f8e17cc24b90751d52384c1e28a4d04d2003c33f872c86cf0a843e383670d0219fc00780e911b6189c31480331c2609a48689146883319cc55283670e8e23b473b82170e3241d41e243678f8e41bc848836722ca0f14476851d20ae41d2097c12f010610648cd8e89070613342f984971d523dc463b86132002003c83087f6883304bc04187c70b3a1bd44c5841908821e0c325886909ea10d424085b7003121a61508e8913b21d5a325c6ab0d5206940d68435216916de40e84410f0a1e0c37a87c7215a008c2f98435144231aa2afc6650e0d110637a82a10f8e30fc81f8441001214740748d210b6d11064c582a10f8e3e043ca8fdb034a430a20ccaa522ad04be04182a10b3a1bec547831b0f061e143dd90ab0ffe04bc1d2903905421f1c1b3841904e2098c136826903ee1cb40d384970eb510663e383c5005e18a4073877720da45f468843678f8e41bc84883c511da18a46b2412f810604bc266428789ea124c265412f8b3a2a3c3c29157004a17cc83f8d648107020c1d29039010604bc20c83670f8e46344d589df137213e463b8287088225d44cd8a01051e0dac496887d111220f45cd896f0cba064c4ad44418e5e41bc32d899b1afe25d2143c61309f21f1c1e2802f01ce04fc3bb906d0bb623b410882870f9e25d44cd892d051e2f74893836b118221f44448a4b0572154c5ba844112dd0a1e39787250f223d3c1a9805513360d5c56e8974825f020c1d285a5050e04bc8a18a2a86cf020c1d2898b0c96277c81c8673074a1f1c1b3827104d241bc396872f0e8e36bc24f88ed01c2252c1ab87f90fa2184c4968d6510fa3f6c83b89752142266a1b3caa50ce61f1c1e281d5005e18a407380eb0eee0d9c397874711da3444874855f1eb61e4c38c8357030a1f440c3892d10fa25d45cd899a8c97020c1d2903901060e943e386730c9641bc3a38daf11da03844348a890ba5252e3e39147185e3d52434c02d00623f6c0cf8c2c8c972a9433985a501060e944c58419025e1f1c1e2802f0c52039c075877706ce1cbc3a388ed1a2241d47ad855f0f261c640cf8357030a06e424cc7d1125a22244ba8e6513350d9e314909111da4652097c9bd135e267c4bc894b093231cc2ba836906ce221c53b812f10d110662ce8017064a2fe41e28031130d02de5418a4c8107020c05b82870832133437d907f016e0a1c7f78083042e1f1c2ce89b91456) (ReplayFast.packedGroup 6 0x9a25fc59f063e12fc0af8c6c897f025c2cf831f002e01dc034807301622c5c88b84bf08fa11240524b17801a06745ea8b17006602942268f2c897f445c2138e11004e0a0c65640978b3e0c7c00b86f31e86337404b8033089e31f423f847d00ee01a488b84e1085644bc56980a4812f1bcc18f80171e86167c04b813f02a6003c636844b00e611fc23e84bf19df38445a9802699bb073414081fc97170a945c54cada29e329e018802d050207f456883f498fb0c7c00b8c6d08fe11f40ac84bf18eb3844807802698e70c7c0af901e8ee7002c05242b191ce3ac40c68773153e197c5f18a291a660ac41b988d1105a14242f54bbb8ce22eea635c7e709861962623c6f50b2e324a304c7ff0fd21f9c3048d84986f0a841678e8b00f23d7a61ac7971bd90d0618083ad1fca32a20bfc17f0f1a1e1c3c9879114a21b543b787131ae600ca143c7bf173d07a63388c628247277c28782870f7e17ec59c85cf03d217ec3df859111d2364c5f484b908522e7c0848043005e00c47d78f5506823622090c12302420b82143c9df20fe184c401828721ed07a640185f503d130c60dc8a5c985f26442b9898e92930bd44a44c2d8482091c1fd4c19835a1aaa08fc6ed19dd03ce08f80f31ae1302e39b873910590c464a8831112752f760a683d287fb054c1fe4bdb8dbe1b5a03dd0cf00f52f4e66e8062954b026c697421b893a1e0c3c28c430e5a2a94004821a976b05f40e84ba78cbe2e6e1788ba6923720b441488111736024448d49258cfa249210ec23704392ec60d5831905992e9e1478de6973720d440580911a892b964ee8ae513912dfe005844911c92dce00b903a96d3197c5bf488386b2220a488c6f312212d761fd80bf07ed2c4e7cc87a295e7332c3d24ae58dce257a56ec32b07e92b6e4528f7c954b00bc24e8f3695231be47e84a5f85e20bf449b4a4f8dd619c48bd4a43863e2c4a11ac23507e928ae4ef897506c226224edc9db0cbe2732510c44b083527f65ad88d08e07165438141a38cee068c35549fb9556009c3f782430d550d061a08a430fdd27ae5ae8a391f1d276618c8f74931734ec3f5498781ca3ce24bccfd50f4925be35080409297073480549299f6a0d32488c1cd0dad243615090a7070608dc1a948dd86d62b7246dc59b1219235e3398f6090d3143c43443b98b36143c74e8077063a0ee42cd831d13d601043dc4869a21e15123dac35b1252221a3d6c597151d1a96452824515e518fe6058c3c8257143c2fd812b0fd6302c73185488c771bd452f4635854a29222f6c76f1cdd17063cb8d80882f1e5c528844f09e6105a2dfcd23131d16ee39786a920f116de3b7872c8553331c4c44265863a2f42061c7c700960314132867b0cfa19e406180e702860aa2075c6710f1e1e5c228858b225e15ac3dc80b90031030e02586ef04ca031431380eb100a1894025867d0cf61e3c3cb8cdf0f6a1ecc54c80a30186003a075c04b0dde03aa1b3ca3d1d5103ae0258797018a09940fc80eb0c4e19e433e867b0f221f1c2ce87b30f721ffc007803301d23aa48a38d130946120473f88c4855300b400782a9085d0996062862900961bbc06287c700961e5c22980330d0604bc13287932195099602587c70a56012c3cb80c508a61a0c019812f0b6e09941ef8367001e104c40285bb07f618fc3d945bb80961e5c1b387c71f6a17cc2eb833f0f2912661d6899e88a713a427686d2885f42241aa4367a0fe0312132c26504c21b520fcc63b0c821eca097c26704d61b52075c6350c721eca062c04b018a19e4338867d0cf61e3c0758805155204bc352800e825f012c0078ecb1652114a075c04b018a19e43c780eb0d4a24c2075c04b018a19f433d87c7005e00c400783c522b9031602580c50dde2014097804a818b012c3778499085e0a9c0068009009603ac0fc8031005e235c3e3879714a2072c0ba817d078a0d5461985c1018a0d9c4fe86aa818b1e5c2ce844f09e61ee47968651018a006224cc869085d114e27985ec885f012c3e380eb1fb607e446b8797085e1ba43a880410b764392217c04b0f8e03ac7ed80310f2e29440c085d901d2003c22986d309c207443cb84178b3a11fc0f587b883f31f1c3d6849d0eda310c7ed88ed0b9d03ae02580eb03e32014721412f8f2e36fa075c04b0dde04bc15380eb0f8e012c3cb81f103f2290401680e70eea0d4c0be86d483f30a9c0ba81770daa190c1a641f180961e5c09780eb088e16743dc800911ae1f1c21781f11d120e141628e7f0be613d45208fe717d212020f8d07906ae1e5c15381f1222a29040168775082e1b541d281b90932277a0f8c2a703963d643ba82651972190c0f881f8885f1674006800911ae012c1b389fd0d561aa40d1827d08b623b40888650825f012c37780eb00961e5c7ed84470d4a112c00740eb80961bbc02580eb085e04bc7698219054e1f1c3cb842f0d06039c1a98135149a1b4c36a8f6f0b7e05d4595859d0923116c328442fa2de10ba097c86901d7012c37788d700961e5c7ed812f230e03ac3e386831fde12440078747093e00cc3b7893281d7012c3cb8fdb0f8e03ac88546a58f8e03a43528eca918b008c63e47ad893a1eb2434c2a70f8e413c02547ad8eda29323a9c20d06a51a9648888dc8d070f7c5688a4f0da9192e8a38f448c8709c43ba45ed889e)) (q (ReplayFast.packedGroup 6 0x1e1c3c980710cf2003c214844b14421c4c3694bcb897a2882267ccb3099e3ddc5e54f39898e1522659c7930a2614447c3912097970c4c62d90a90eb5133e1898c5b099e2ffc5908bcb0f260a94659800e9e6f12dc39147b58f6a3382798c15f0b3e290a797c1c114d52e962bb8ba49e4f0a5c4bf4f1f8f16150c2a284331e0301e4013455594122eb42aa83349daf023c516888d1c5d3b462ca8db296c73e344dd490596c624146bc4cd3831a000472382b90202334a4ecc319002e1be40d589d917aa40ec59582a521253b2e3c387b69d671fd412e87f89d531f0425f8aab0c160e2c3f54e9d862e20143dd4be18dea243c21b8c470c7639fc24086491afa152c3c78be09d2b15dc3d24b078ce61d0c3de87e70d5213145834e81928e30e44af4e7d8f7a1fac30588749cef131c2a1407b8ffe01ea73ac031078930f62cb8c3c9caf150c2a284c70db501ee1c387c10fd6395c03d8e638bf6030a72bc3870f821fa43f584c91cae0a840048e5110ea009c68d80431ed1394601081171c9d01ee1c387c10fd21fac2648e570542394411d8bff004e01ec08b81771c9d08de15083870f820c7473a82cd059e030c03980691cc608dc01387ff0fd213243f54e73854203b48a383c51739398e15083870f82398a737c0171e01398e7dc8e949caf0a841c387c10fd21fac5308aab0e9e043486781a509dd388e3408fc10e4938761cb87e89b2b179c39b87ce9af30bec0e08ce08d83225c3b384d50d811af63728b628a4f1d0c3398d78837b245450481c105f6247447b86e50d7a1dec17182df025a199c36081bd1036023c0488d8b1016149c6ca4dcd8b6612bc3e74dbf860608b21a0c28f068136ee4468efe878f0eb4175828f078d243e623890e993313d464c4db38c0a15126c9ccdf100a35bc18b87ba9b131bac36b4d818b2218144f34d7f804208444774d738a0619ac4684d718a8e13145f64d658b0a11442b64351823218421a5c3510f1a0d2a613c603184d103e3cd84511e5a44bc2078c970db227fc1378c568ac71e6c2b1814107bd2e3e3cc8b8e9ab33fcc1fa4d478f2e19c466d8c819eda1b6232bc1ab0d4e006424045b98f021e1c2dc41138c9e195c089816095473f142a248ff900a1674811484395461e8a344c8a5023219fc262840d1902009a252c5110862152445286ae88bf0c4c8b642b3953e29dc27d8e1b0f9e14bc1198101096620a4409801f108622bc47f868900c60acc22f84a511a11a2600180390d12109222fca770a5e12cc6a3845f1015212e00180371fc2212c697c4d10915349e2a187e70fd6131c461496f92de0a2a691c593107d2fce64d8bf3001d34461018330982b0d4c1a6813b1c2526c660a89b1134133f63ae883699df0ecc88e417982f20b92656c3ad132530564d88c1498fb267c2ef898e83eb07d44de47d586b61f5263cc44b192d305e78f910714952e366908f31069d2e2e3138b4f89e6193a4c5c7c10c0a262a59cce890866403258bc7cf0fa612bc07b8f9495a31f1c59c48fb914622246528cfd228123960a083ca8ea73dc44cd8b4f12e91cfe2ed8e788cdb0a9c3a945b5a136009a278c62b1fd512fe3e087e90fce0e245fe44a59b8619ac39f445f96760a4c39f84118cda23421e3c36b1a4d0e9e6d48e9d114a3f4a0fac97f074e26420f7c3cf07a209d45c641d7804e2aac60941638b3e025a0a9c7910f26106a058c65d1631025e60b831f002e167c04b84bf0df6013c0a982af0132026c56881f5072223ec00784490a2e075c5be88e516420b343c180b1034e07bc01383f5084e058c252847883af167c04b8153055e2b440fa809911f6003c22483910136005c0eb80330502200c6e541d78062137c0eb84791d6637320facb1708be058e0a9809b0132025c25f86fb009e167c56880ed063e005c0b183c7050209b40fa8eb3033a009c0078427092a1124208841a878f00cc1e3844d06f60a843e2835304220864013800f084e31e20b1c09b01320c7c28b800f033a058c53483c688bf2c5c2cf84bf012e054c37c82af0136026418f80170ea22e2c00784f1033a11b422f839f02c600cc3b885b49717167c5688153012e12fc37d804f002e003422485170822129423c84271c22009c0d38eb31c0e075a568c31f00e605660ac8c6c894b11b420d84b709b61292208c1530a2e112404d859f002e1e0c3c8841116fe11e426f8ad11d6613d45454b1782a6026c04c859f063e005c58b84f1089211e427a859f063e2e2c636815918e92e2e18f8073016233ba278d019001e06740b18033089a11e42788e1105992c5e0a9809b0132025c18f8017162e02c40ac8b8b006631d4213800f033a058a5c5c0311716003421381d71d66009a5c5d0191f112c5e0a982af097e1be422f809b0b3e0c7c00b8c6d00e633bc2139117033a058c019862b162d054e2cf831f18fa3c0c03b8f8b02a6151c4dd80a5098a2e2a63ec59f063e005c63e815f1d3d31f625f86fb0dbe167c042831f002e054c636807318fa10f45bcc9ab13ba2de44dc4c7d827e33bc63e9117084e13d423c4c7d827e33bc0a086f9001a2c5a4d8c4fb09f226c258bc4f508f22ca432848fb833a0a8c1c89042897f025c2cf831f002e12fc017809b02a623ec7818b17001a3cba58bc59f063e12fc0a98c6d00e6026c04b8017005e352481981a709ea) (q (ReplayFast.packedGroup 6 0x328433c81ec97b334943ff89df100a276e13289db12e916862d08bd184ca25d22d0cd830b412d5e4e08a739ee22ae2537c79701862d5c84e45a18b4234944d5893113b7266c1d189b913b6292e6de89c093b7166c41f898780aa0f1a2d0c99b055a34941d189b90a3e168420e85a3130e277c6de89c1018642741928e6f002e193480a83c6930f1ffc69245a1874626e427c8d250a5e1684498c7ff13bd168628f82ad0bbe27042d080c313b6427223fc5010cbe10ba1f5c19307d510be14781931a6d0e8e1d184178dde34d42e08099813224c21f5c22d06d631921d1cbd106461e3c7b886ef1b610aae2878f8d0a86151481384330db504ae37d812a847f30941f58a6e825704ac20b9079047e0ba4192831b064225d41478d23051617c402a8d6f204e277c3e38c1684fb066c0ff423f847e105c2c98d23051617c43dd87b90f0e1e045cf9027008609f484d83e3216a10b4007427d882e0a2c2f89027100a348c2c9850f1ade422c5f484db002e0aaa11fc12b13be04ac3a884170516010469180550b260d5c83c842f0f022e7c11f84331d1108fe20b859302561d4414580411a4617c483c835700aa10bc3c090271b2604546b7827d07460c9411f8ec0885f29cc3dc897505d20a3c52543eb8c2610f45dc40e5882e165c072439b8f222f6449841eb851617c41f540e581ca105c706832107362aa4691828b0be235bc7ce907f0ba1039620b8e0d0de21e5c287898703d600cc21786d50da6072c225800f01ca17c43148f1683d7113c36b81eb09e611fa217c42f0065261e20b839b155200c40e68f590f12143c691828b0be235bc812442f926219f43c887891c1a0c8407289870c26050c2178ca49553166c4edc3251c19105e0258417064a168470645c18b822b4a20bcd0f018604ac554841720f2251c4ed8c791355276e4ed898d198a26f464e899e98f33cec4ba805f13360c0460b4417882e14740258ba18c4a27fa554c8051552012a4c3c51d001600bc4c3441780961e5c3788e63082e31e2220ca0106d634c45d044178096398c49884170896110220bc04b0de224c420b87749cc7012c37887971262003c0e586d50eba030c47f88369a1f012c2ce839a987b1e441518ffe86cf0d9c4cd439b8f2e3a0a1b3c9891372251c82f8c9c825704ac02582cb8ffe390a143c11504860b2c1cd412b825630f41438d0e82571efc3ff8e63018618fc3f5859b1f5e0d9c0954fa99f52266a803c26d03a9400649b8305127129760e58a5c9fff0a947ff8c809f5b1f148734487890e3eb20eec59303ba1eda4abc61712ad26fe55c896a909b21344df45c18b161bbc22885c109da158a574c51515d13fde21886ae9edf13244528f6e9feb167c3284fef82be167c32c454f8f7a153a640cc810da536361518d8c9fd70c6484f4f6387222ece40187f096ef3d8c73e88a50c111d2604782f917662dda293c5270e913e2e6608518987f1bd461f87830f0e3f447c58399190d11e63ff86091fce0e645554011802211e27f3c7e90fd61d3c5fe4fe180da003a7e8c74f18313f0e3c1878721552a664028a989f731e6428c8f9e9b1b1e3415082a5211e3d9a643c31d184111c637b903b08e2321a530c3f907fe098c14247498f7a19cc3a18a610fce046401382431b19149e3de87490fce28f426285269f171bd40eb4f178a862fa42e848d78b2e235a723ca9d09ce1c92363c00d00123c5c36386aa9c7738ec15e8e47057e0a541b48db89f1314640f4488191021f3a7c3cab9137139d60178e749a7f0a841a94cc7852e34fc6634f818f161e3c7bec72509ce1caa52dc76d14b53dee3c785170a2a3dde392872d097a1282766c36b1d993dce1a9834d02760f127b7c34f19d204340134d4d8b2639ec2a28d4d00dd2e1e1478b8695a317c45684f6d9d7e43127b4c67116563dcc3554a818a362a02608c7c5043246021dac769076a1fda5a4cc111eba1c9a333c66716913d7e2898511001e1e3c7adc43715213d564a38577137109ce01981cf1f821dbc1394f4f8cfa073c65c86d49e8b19ec22a8f41a1de18ac2b1d0350ac643ba738c6eb1ce139ee7b58ff49ce32f2c2b88d5b200d2ad635586a9035a2ad2730c0790c0e15126adc5130a22003c0d28d5a979727744a3857913552c8633886eb08a52b8e12281b088a7114c1ef41fb8dda07ea3acc7931cc116d60a08e9e88d31e1c16643f7877e0d321c7c3bf0065079e4e18617137904d60118021071e01cc815875a80fb058c1c88313100601f41528b21059a01b412281ab140e009c3ac84c915c6322c3c486f308d204d41fb828103ce1b545288774826b04d482e868288d30ffc1fc81e71cf61b5203ec80307220c4c03e8c5b1ca62ff4571407d9006060403e8ff71ce211a43768c0c88d30e441898e7115c61e243c68e531eea303403e41fb8ce23dd20c0c3130302133c26384bd09923d040fd839117960b320fdc181099e131c2648f41176e0c4c2da81cb033a19f40c287510e2a07ec3c286f30da907ee2a186f303f611a436b4f4180e2144c2a445b58302133c26384bd0b692f2e0ce85b5801e19ec2888a20899f0c4c65f8e110b69060637984cf0f0e0a941518791001e1e4c1898429176e2f2c3aa824503012f2e3c98791179506063aa828303ee07342258a210da606043ba4cb38c2e2eb2267c4cf0546) (ReplayFast.packedGroup 6 0x14c6d5806d093a1c6438980db01be14545d040df8066073c00488ed1bda1e143c38185014a06940cf86a320e2431c36b8fcb199213e42b9843d023237e430985d30db6041c04780df0b3e194423280c681bf4334182893681b701b438980530e8e23b46d7867302a218a47a587851bda05d43758b2b0da6116c22e865080db014c3a388ed018a1f0c339806d01b61cb469c80df005e189c10d8fb281bf00cc88d8dec81b71db4666803280db08542db40539b56014c0c1800e80a71d1c476851d21921f0c6d780df008a175c38980c50e8a19cc37580df11da14742e986290066189430980db0f0e05fc036805301462a2c652417f82321b5c0e68cf120e2431c7e58cc9083a13e42b98df102e6245c0428a771852014a08cc43d1f7a40c465a807f05d227946648cdd002e2eb459140db806614743ca83df12960a9421e9071218e3f2c664807f89f215cc57f8df0808b1d1c47680c50f8636bc3a1867300fe002428e80df0ba6353402587970c6a1e547218045100a19141ce811a80ff1d1c47687c30ce601fc007851b1d7e127c88f8d4d00961e5c374812f0b6d01fe0628daf0e8a036c03f82a3034a3a1418e83170782046402580791a4504660d282a30f8619cc3cb8a490dd23d3c57484630142148c0a8814481b71d1c47680c50f8636bc3a286730db6036c691804b0f2e1ba40bf87950b9a11043b68fdd14a101fe3a388ed1b5e19cc03f87850a1e012c37484630ba212743898bc319b604642ce817500662cac0a8849088c71f0c31486270b8a11060198fc10b6d01fe3a388ed0f8636bc2eb90c91e961c4c01981190096118c03f8d228233073c61a407f8e8e23b46be807e818b03146d780e10e8e23b42208613023111063e1844121bd11861d6898e88831eac5228a4c82331f0c24f87191eae2af41aa40c59b5e038424787ab182204642e887130f86174c3c287430e8e13ac06287451f6a201c0888357074a13a439786731f42194c230857108d611d42cf8a910da61ab485f8473030e31c44bb899d051e1102247c7c31b5e03845408f570e8e3db4247800f114a045c28e864a89d336bc07087c30e8e1d1474485d518221c6427485d915023f62274c7470baa1c546d780e10e8a3a2460887c30542451c1bb80331fb6240c2d1910909d22f1c60e8a95219e340c18b86a30dae1e722eac673214645922d1c6731c561d1473a9156891f3db43e38fdb093a176408680e9004e123c007457b89f215cc53345538ae613e45de8df08a4f057c7fa452380661db457e44c18b0a13c2217c2fb05fa257c0b1894688431de43e785230d250fae0108b27155606a437c87890d550e9e37389f087470e4403e87e884c7098c7f942ff85422f12115c83f00aa0f1c4ef87ff0c7d00460088097812e27041d1804b0646243c4e483a712ea274428785a304560bfc1dcc28f0cba0bb43718b968457004404b89c10746012c1d38975051e08aa1d3c50f06462d8c1dc8077071a1802115c01106460e8c04b89c10096243c4e489d1014e08ac17fc8ff12bd08ae479888710ca070417686e3045606fc3608e010fd9025e00883230792168c1d189d1014e025c14782ff1d022be43dd8c4105da272436f89b90cba064c280877f11a210bc45f8f91046d0bfe4028010846f1b8c0e08865110e23cc0ef8e01037e1b04364422b83820bb43718b9281e70dec5778ee51fe60ffa04bc011012e1bd466f409780220c8c2d1822b0f3226e430b83a312ea025c079904c845700442d18dc512e903ce5d6898905420dec50885a501e63c347fe837b0f8a34fc1fb80ec81e729a487b40118022270407983251526078653989b8802300444cd85a30746012c5a2883f130e25d2079c95f074627440e0899b05e600447b880f30dea05ec4ba831d228a243c4dc804b149505ee7f28e6481e73dc4008895f074627444cd80f30f3e029c4e4865d160a1d9c40e87690f8a07844ba82a1063a08ac0bd89c1157226e411b89ab05fe0d5c16782cd190e01a47868e73066700b47b942ff8bbe13ec63b87d30c3a24b441a8839119e15ec86e423785422ce46d4422b933600444af8f71139207844ba83a3183e26e455c89c1168a012a0f0c2f3051e0faa0bdc17b009503ce008898913360d6c1d180a71312266c1d4895f13a237bc14b82f30fee221c44487670ed22244451833301e60f42008c9df046e26e400889750ffe2e3a008c9df0ffe08dc4dc858f12be266c15687990b460e8c4e880a70f6633ac36f89c90baa3ea414781c1074e0cbc115841d13be1f040c9865d05fe1bfc2d089ab0842149c0788d1900c221d4503887f14aa3ebc3f3881b087a130400881e08a4f20b43a0882714a6004c56b43a785fe33b443d8e38846f277c4cd83a313a2029c2a6823712ea154c82f87ff18723a0417581c112ea0a3c5b0888711a2242432e89d70a4e272211bc54d0ffe0e8c4e88c3f1392197411b8989063a168c61c8b031d9637bc3c28781110e0e9c5b745538aa6272415683a313a2029c3ff8c391d0217543718fa90b431f042d08389144a2ffc3f345a18fd6183c43a45538b46311c37a8bc08747349449888c11b060e8c4dc85a117a20ab453788891ee21d4c2a987f89183360c4ed45a18b42230469288050ffe277c5ec826514df26ac4cd892d12ea28041b5872f1c3627040618a6f1312)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9440e87970d66262c0ec8f7106820f1c116817b1372016c43e816f038e143457e88611815262e1e48587103a1e5c3dc82ad00220c9a30cc67b0cfa003a165c2cb103907762c987ff0f6e18143e0898b1bea07742a586191f5d2e8628082ef051e3a9a5cbc5931b89161e377881c8a2f161c28b87990d3e15ac3168f0a97270d8478e46e98dd23362519ca33228e174c2eb84e5006528ce0738a32971f0dc46d28ce296ff1e4c2a14b6f872205fc1664b63862a2ea247ec3af1a1121ae52888351c0a21aa115c99b0186164c11544a585a206b447e8547059e10c480c42d185a2129416a4b398f8e030c3cb850f0f2912963c884a52031183e5ff83970c1d241633b89048c1f183c5ff8aab035a2ce416987911fee406259ccbff035a183c55585410d5e319c4824b23804a1d347944b1f8f8e0d52586c62d16412c2e3cd8d350b1a026c59090ee960719f43ca4aff8c2e2e92105c20b0e4d03be77a8f2101dd2bf614783ad1b0e2802479c1150695219e2f2882c8e7f14047534619817e31aa2acc5df10cd0bb617682f9126d08fe2ac88f3047d15664738a9f0d261f3c20e873e811b140430c808d0ab10ace2ef82b295f318ac7184ae98762460a450c8a10fa508de1478193046e234427b83b895bb17946274ad79ed61c0a565c62b1799104614c8410956b1e6c4f6856a81331e6c4f690350aca026c04c8452953718846f44a958c2e45fa549c29705f60e9a09cca930272146a549c049027203b20c5c78503152a1e44b87671c2d2a06714814e94df1e845508ed894d30bc41478e0094ab0a3c17883731896210a529c3ad1b7d294630e8eec9497201469549f19ebe3d824f2c6131799276e2c98a9a9327164c5f0840e92ef327c00749658b363bd2410c5971041252e1908922835f05d40d7493188a2145431290ee8c77311c31d49058cea003a481c7ff0c0a164c3c287811a4d1bde0c686f71675235e2b9897e9097136412888348b174064169440f8b161e6454780191a562e24377845108fa103c3208bb8805313ec2d885af1096034c014848a919f06a45fe48c99976069403848c18c5a026c6b2487f8bd221ee02e881690eb37c448b8a9f0bce45242a948659db6365441491591c0a1fda431cdff1eca286a41ec3b118051fb61d787f6856729dc1598e188f632c2c3fb4719852a016415e46f78ef21df468246db90c6071a35ac4290a851a8e33d867d222d192e6d78ab485cf1e043c4892d1112280c54382e68c8b15fc7b04635852e204440688391aba34422f6c78b0f1211442c28f40834736cc30280751d462aac73d81a300d517562ca85451d4601aa2e2c0710f2907be18581ee82f70bac0bd45a38ef636b20d9d0190365147637289048a270c0476645118a2e2dfa077c5192231020628b8f4480e31444040400f80e2003a06ec0dd001d035e06b800e81c7038c007406780ce003a035c06b001d01a6034800e81d303a4007405180a2003a023c047001d0206289800e8087010c007404d809a003a005c00b010103b600580ec80130024077451b801203b204fc009013d028600480a0814b002405244eb98fa264a274cdaf1f0112463d186e512bd123e279844d08ed11d603a86070b2a2c32238c61901260622231c74301be0464231847088e72c144c98c69132111c647f83f888cb3d5c5e3446382321bdc7af88d6820f04440838c10888300444a3439d80aa386208cc045073a110437a88050b3a04643d94441873a1bd466f859d0dea11041d2839d01be01143a184630f32119476190fb225640047e58965130211ae2ef8b4288cb1e043c38daf0e8a19cc7da8c23069e33c406e909288c71bd454d4441873a1bd46238597086e235c6c7850d003210521cec74301be36bc1ce83f993be0f9e0088975128e3dc44cd8d5f13550e7621b890f0b2e2c7c193430989ca2a7206cc0d90f550bf675280a0854b01d42cd80c68307324449d82f912a1037e0c1867301be1d1474487c5008a08547dc826380da32b463b86171f55086e32887b10ca9085615087c50ce608640d28c2320ee3dca0c1c67301be0a8485587451d1236bc18b8c891836060a06fc0df0b262f8206fc0df0e8601143978673042a073481f4215863606ac23841cd862e277c0e689ab0bbe27020e6c7cf026b24b44448dee81bf1e1c0228daf0e8a037c742878718363f0c09a8e11030720140bfc3ff04c60fe209accef02331e6403640df8f32011418b80c599de01b67c389c080a717b429140459b5601b402280530e8603146d7872f01be277c4d589dd13a226244dc905f0ae6046484e89751e2a0c0c1848291125a266c4a388c9158a20f40ae87a10d6a156c2cf80851485046617d895f05ee0bf44cd8135128d037e036804500a61d0c0628daf01e21cbc4ef89ab13ba27444c489b91be215cc6a1891718e22a7c1b187cf076a179c4148cd7180620d2036c74711da1f0c6d785152262189403685d3093e1c1206dd0f705521fcc685406d808a014c3a388ed018a1f0c6d787450e8619cc28a91310c4a43247a587190ba600cc36d810b020e3d4c403806d0f0e036c06f8119034a427208cc1852132401c7f48adc81bf067c5d140db9ea6201c5458589213a0c7c636406d8a2a18942e983e71596298c2c485650ca211947bf831f2139014e0228747018a1f0c6d787450ce6) (ReplayFast.packedGroup 6 0x2a7c1b08e1a80cb0a44566836100ca26ac126844080cb2a7c5008b3d096a22441d48aed01f20a441138361159a3a44304882d108220c442f8829006e01542ed851f17da01941808a5702ce00fc0b589fd1371182615d8301088105ae345816a8aeb1794421455d90062cb2291c02500421842275c82b095e12cc273cdfd0a6911e664d800e88d70d6c42144639fb61f1c8418d130bad11763e380e7145d113e2cc8b62881f2f345328141013d0f761de83dd092e45c21b3c6a922f61d5a1a8c055102d0d0646484370c1e1524482807915562aec3f842c58cc60a7614e883a8437204c41688531022100c6fe42158f8e17c4073911282270034340811283eb1efc2fd87ee83a3090c08a802682971efc7ed80e90bae24ac519406d82de01b40a587970dde099420789c91336277c1318f71018626241b3834101ae0a5c32d8901110d060e4268941190626ca0a5c16f18ee01b44d5816f1336012c4af89c9088227044ef89d10dc627cc32e830b0c3a186c2ef818315aa20d44148f710295060e39d8aaf21c5052e0a5836f114105be036859d1b8e20140f88dc500961e0407989b9131205465d680d18c2e2702036c6f500da2fd4036811900da201435280d100b634044ef812f12da31a44b5412f888226ac4e0846b1371034603680d1023307c402540d180da034433986f5062e2f5409781190d561aa40d68435085636347088479004d04be37a831717aa10647878d47089611742738bba81a303440f8806c81a31bd408c812f0f8a4272036c06d00221bd44ba8327060a262406180d10f8a04bc2318797207d04be33987d50d55035e4a3899b16b226e2036c06d01a3016c81e406d8dea05bc20c87970ce6085403681a50d563d3c6d78523219e05440688cfd19b5034637a8673034a1ab44c48797207e116c6e4821a80db1bd4352821519de262400880190b3a262c0b78797207e01b420c86730c12351c2258451089e3d7416282c905a607440d680d1004e035c019876f025e2f0c5a481b90e5e07d40c189c31b7a267a0c1c18306a21ed42754351830615d43e742c98ce60b247f08daf0d55074600c898b083215743c590c1014600b40e88cfd1bd90b1633982c506a21ab4355845b1b5e0444544821a8abb19cc16981ad1fc6009c32b86490c9a046a10ac6f5002200642ce898b02de1e5c33987c50aba3a2410a8d470896014447a498b89ea10d424048f58f8a10647449147069e07441d28a831bd9231e63089a082df1a9433981190dea1aac35481ad034a231c21a8027085639d40b787c51d1203745ce416f8d4a05ba463c04b153a21843e2816f9312012c4ef899b06b637bc4d589c102de221a430c8f50e451f5648386a90ee3391c395474992be251c3a489b88d4b1bd43ff8d0700d918fe33987bd0ec21d0c7f186a9153a10d421580311caa044a304c04b0f863f6c52445c18f8a43922d3c6ef0a1a170220cc4192031129603b84a48b0f19e47d644e78e8a36bc70884799fc20f82130c26107e903ce2ce8acf0f0e0c5c6448ee506f603cc78683e11a7e0fdc0af8b991cce00cc2f88b8a88b304ec28d42c785422fcc10c8a23182109b63de8b7682271c9439584e7094101b62ce87b30f021e1c3c287831c8601b408984f309ea1eec136804b0516348c21482c700224082163ce61058e0b2400780270876347c5cf86cb200e30ca21dccb90eed09b62ce87b3039b1e64131417d8db205f4640418b869a30547b9826d0da901b6008806c81bf18fc025406d8e5e044c27a859d0f76037c72187b320421e0c3c387810f322ebc09a863b0232012c3ab81cd00da08ec1238a16826b1cbc3a8875b0042091411d824705a604d41a68c151ee60d4c83b890b005a010c79e80ec826b26244ef899b026a3b1a06fc8a50032044c27984f50b3a390c3d990210f061e1c3c0879901be11f422c8413031645ec08c8fe722cd062e00688a50bb61cbc7288ae3004e0b4c11d8e8f0c0a1d444858c151312277c4cd81350fa9037e3c38e43114a13d423c818b0ee2037c73e843b0d4a1c6a23cc8a5001a10ac2148e5115c63a3c169418b8f02390c2c3818b08f22ca22c3c4f309ea161c31d8119009642ec30845878f021e0c3a8871b1e36128448541138b3a004400c85a7022600bc2c345a78b3a330c2c3c59d1c861ecc3cc8d4887cf00c40168632831718143ff8781031637d430484c71b090b9e00782ce85972b4c5328bcd0d4618e40f2405b80b60b2c4ef405b80b626ac22082e712ea275c40e83e70b0e030c4e085df1686292c4dc458788820bbc147805f0f962624515908d17260ecc43e85a687cf016c1f382e780b6275c40e87970eba0b9c3388bc30372161c4cd8f7110c2030c6ba806c90c3110417a8f7113120aa414b87b506b622242d34587903a1e5c2c38a988aeb24b414b83b311120b7a173c44105ce26e4047805b135615d44e487cb20f220743cb85870682030c4e08e2f118e3ab21a0c9d70cbe004454c836685cf0044207881c82df2a7c70d405b8b0e20743cb805b13b6266a02dc011103a016c4ba816f0583264c4dc416f87923dc4220808f02de071e55c89c082df20743cb85870b261ee402d89751a460b040b7817b8c322ce20b7c81d0b0e164c691828b00b625d44eb8989173e0d6c1738a2917c2272202dc59308820c041b583c913ae)) (q (ReplayFast.packedGroup 6 0x2944c4803d227e0cd206fc18902be16341578163062a228406f43ff8b1a18dc32080de814b16345be80a4819338440af858d02c60c5436f8f9917aa0324215867522f62984110864116f90e7602682af03120ce4708858d062a43dc309852716fa148c1104339809a057c2c684f5067243f43284339889e01340c4815f09ea277c012879f0b1a15340b18315014e176c262833910860d5c530863916fa029437e907300790ce62c686df1f322f5423b844901910cc637289d085ab277c83c891884bf04e42b542219842009a109c04d0b1a15342278163062a029c3cf843d08a21124027901901922f5401e845d042503260348529019100f67cc87a3122e2454504803d052e280c5d683b30076380426c80018002111201ec98513063cbc4a7403b91220a5c5018bad07660cd46e88e0109b21114015803d007621c44688c0f067208946a542138f8e0a841bd8449089a00cc1de91471d26084c07441e7806241746ac41718c860fd20a8c39116de29841ff878d1c39049e75e89b8809b113c0b1815f0b3e049c0c48171004a13d40f385270c260f9c1428151115601320a8c315115a05441bd8abd07e9079e0c4817109ea12a4093859f02be113c18a82ad07921e7c2ed8603098a22b448b815114ee2a7c197822108ee10f40f387d30f9e26e44d5857310cd088619788ad122e232c54f83c90dbe277c4d888430f9e088446389a31f2a03dc2d84221908626e42b988848313200c31941718b3e38443b9812702be113c18a88ad02a242944dc88ad122a245c53b89b1135627042b98c0515f6185c7178189010a27341ce80c882a3245448b8a77137205c404280c900aa05447618ab9134505462b98151130238644c6417195f6282419a89811bbe25f2093c59f02be23342138b45089e22b448a8a0902e2049c6028f271c0105c60af88cd0b3e05c40b1844f168a109c7088e35044200cc27986510bb622b448b8a9f14ee0c543e390a505aa015412f89bd1bb626ba16ac2a105aa0324786872906a5097e3e388ed0bb600cc3e7872f1942127463d82ef22c603a42ec42219c22047409382a108b9049e4568915122e262450488910b4a0c5414b83351ba20ecc6708127140505c6466844f02be167c2138b45062a384412f824b115a24545048917112216944c48297066a33841d98a031c02049e0428abf1c120324417802b0aaa01cc42988711076009c0b882211a960cc419c80f7024d233618a86270c5200cc0af8613175a23341bd8988919b097c4c448ad937237c44d5425f877a3a4c12f83f4910b1e9448b8a7710ea219e6eb8f948ee722ac82846338722058c18a815f110a1e34319444f85f6219a213c4f50be61942052c59f02be0c5416682cf035a06940348a8b0a3219d4213844909ea106c25d8650809b057c157807720a2113c1c681410ee63fc4052804c8b5740643c985990b5518ce3f483ff87fe09045304143828618ca455d0190f2616ae03b85aa9143148c53040df82be0c5432980df1fde18ac27a80331c22412a449c7830f121e3c166913d192a06c2442c15f02c60c544018b6e90cf058c4af485f8d462492363c6c70db1213622886f313da27fa3ebc6f308a2163404c4417882e0c9a3eac3ad1ad5037e31690048097012c2c987ff01bd032e03b8f030c12005c18c815520321dcc06541758dd619c43cd845115a61b6423b8b2b02ea138428c85628f6b0a6486c44eb880622ac45b84250e62122a16dc61b0c3a1e8c48b8a9f1d5a386c11985df09f6232c53b883913ee22b445b82db003a040407b85350b66100c2458be308490b6e42784fb119629dc275418995f60624048857b0ff23acc16d88de83cf27844de89af03ce01fa3b8c97d131a386c4c047578dbe1aa44f146e3892a009a1f6cf5d126506d61f681fd03fe072c0da46a58bce333a00acd9f00291a2e28c865788a22c2a326c78f0a3205d435541a38b2a068a2c5c60f0a9210e42188d850b1519267af89e687fb005c18f815f1e623a7c0a0813f15ae0a0c1fe463f8df2324a308c7810f0e200c1c084bf1ede1faa304c6091e320674038460980ee3c640d38ff0879718b41e545ad860e2332203c7610c7e37dc20345ab8852151a292ca6511ca2f321b0c6290ba50cde3398c18864b046418385ac860340642674045808a28fc108835285df19fc24f8bd71d0e23b215dc31315dd0ade2c88785158d09f60138f6b113d089e37d83251126005c035827d004d05ae24f8f568233046403289dc82332a7c1b08227159a0a44156803f02d60aec76c8119056e2aca15dc2ad153e3c541b087d3096a089c1188acd052217ac0818ab282330a441138a9f06c21f4c78a84b5023223441188acd057614942f5816b844e2a7c78a823106c21f4c25a816b10cd0936024856e844f0d845668be700ca0bc44ee416b953e0d843e985e51e2a12d4448829102d6046446842018bbe26920b5c5ab0a12059c19b411984623fe40b54065959a2a7c1b082910232164c11382bb00aa01943c2888480cb01944028201055a2a9c895420180ca201408c859304021edc1908304840304642c98acd06c20a4411382bb00aa20fc4488a9f0f061e143c085450a8e176c1d987d71d221cbc65082010ee1089e17784408233019408c822680cb01944cd422793820194156832f044e263c47f90c6844f) (ReplayFast.packedGroup 6 0x1d4084893706a600fc49c43ef85ba01543c7878b0a761abc3f7818706ae3bcc3d143e38f1e15120acc31f02b10f76418887687730db47788c7083132e5c0c4415382a63d5a1d0c2a11bc503463be88f115f603421cfc84b10510e764618bb28673165c3c587890dea3d82191c01f115d0c8621b847d0902137475c84151ec10bee2cd831d05f50c6e2868d96862f19cc325430985462c0a182c00f0a890be633c82f885f701dc2528c0900e10be63b6872c85db200419342e58fbe38b450342e39c0e45e216ec54b0a8e2ffc633807085b719ec51042d5872201f41d187f10f1a183426742d180ee0c640d582d0818f14a406342af80f224146f9802685571e3c7e38070851b06ac37c8d52850b050459b42618b32152a11bc0e908c507de33a867700d1063e0c783711801066e0cd828303ed08d60ce82ba8457250c2bb89b4844f25042bb89b2844304142f540bb817602d42a342139f3224620f6cca10f9d079e28787c70862119481341cd85e22a120dec7390e6e20a20c1ccc91d5625820b7c7c70a1e28ca09ac77b122a282417d81bd0b46313441c40d185ba156a022c0450f321e5c3c080d1136204d40e68845164e23fc0b781e71356060c22041e7839a034409a88ff02de211402d80450f320a3c79d896b12da2a543084183814e2fac454877f12ea22ec45f8183170e064c4aa895719050736008821303ce07b40e081cd008a1e64176808312ea26e44a3808f1b76320a109c0d1135507b60e6813501a201143cc88ff129a04bc4b141e7839a011406887990f2e25c409789d4839b04d40688188837f235449685b10b5e2eb458b418991fe01b20bfc2eb045a222435c4135808a0732079c9bd078e25aa068c0450f32098c62380d10642257c06883170f2e25d42c982e90f3226e41918947011e2744147878503820b8c44383b9139103463cb8799008a020c82680d10b2620143dd8903008a1e643c08783188e0adc0bf8189126627043cc80451206020c0ec89b9100a0f242c987810a02277c4e484410cba04d417c8bad0e7a262411b80f312e906260418af082ff1e5c4e841358f0a120c44085db0a860c2487c40d192be164c4029022810703444dc404b811e0be417240458f321e5c04187810f0e1e143c1817f1a460a2c2c98045204e2e7c073804b1cae091c122823b069a04d44b78ea31b26010c8168184826b0a2c09590070d9610a4074404b8f321e5c0418781051605fc02290270b26348c2338d93008a1e043cc87970106348c1458b9f02fe08ac0c48974808b1e643cb80831a4601543c18045026a25d4147804b03ce262447f899b05d607b41ac8d90809706fc3cb879902fe1e1486480830b260a2c02587810f0e131c3ad824704261ddc38982711dd621a2109c797009606fc3cc80830516131c3ad8241048e011409a8d230b2605fc3c087870f0a2cc41138d6f14fe28cc87e41358f321e5c041859305161e1c3c28e61063604d42638f851d0904d618d87990f2e020c2c987851cc205fc8648d2300961e043c3878308ce171c29b8e9d001e125c0ce83e31d1610ec1d04045837e1e5c3cc817f0f0a432404185930516348c02587810f0e1e0c0228e61026a171c29b800f092e009c0d0843b1a3d04d63cb87810f0e1e0c2638027048e09142348317026901160df87970f3205fc3c290c901060a2c691804b0f021e1c3c18975060a262410a8033042e39640f384c7004e091c0228eeb1e7a09c449941e78f2e1e640bf87852192020c10a8033042e348c02587810f0e1e0c2e3853720de24bc1ee8725092e2e340e8843b008506fe3cb8799188e020a0c4c7990f2e020c2cb8781055600943c285430a8a409c2148b9f00863a2410681a10f021e1c3c18f7320ee3a4a0bfc5f1010505c61bd83f681bf1f1474684bb022503267b58f0115e902ce7b585911e3d02967b581e480a71cb42728f76809f3e2c17f404d8de619e4029403d809a163401e845111820c540c482af089e058c02783571c220dec27a80a51aca0fbc04285db098a11dc36f87a3108624544c68a0906690296498879b08a218ac5908033016640d4052879110bd02963cd85630dbe1e8c48b8915153e28245888770809f01342c6803d0f361144460844f02c6013c309862b006602cc81a8085014a1e4414684190dbe1e8c3fa89150eba282461586dc814b00f4026858d08a240d418a816302be1e6c16786a3014902ce309879b20d61462052c7f50eba1b7465b900904c1013e22888c10b1a24c418a815f02c62df48778f9b014a1e2c28c82cd1422068428d8f0d1dce0d4c72581e71bc23fec0b8403d862a01340af858d055e058c3cf803d0c4a1454027842716fa384405282130ace159416782cd0f0202cc0bf847d0c8e0e7c898403d862a01340c4815f055e163422781630f3e00f41bd82a101be03242ed85230c72029444986fd0e3606fc3e2892f050a0fd41d283bf0fee00cc3ae848f073e1c8a0dfcf9905a90326026803d06f60a840af858d037e13d40648650837f06240268315007a0cbc0af82af089e058c8528f9913561e8c48e88f70442277c7cc895f138227444e481bf05b50886150837b062a41343fc87c5074a088411a834c8193184c316862b209a1fe401987c5042e285a01ec04d0b1a15342278163014e0ce4708839d01921e8c48a8a0907fe))) (q (q (ReplayFast.packedGroup 6 0x194210ac7c5008a0a8464d8d7705fe2f244bb90c1027e0854709826904220cec72742698f8a34fc3938f791d1108563e287211a7e3a2425d84b90a91048e3e280450a1e08546bb8527078a048c1348d3f1d12125c6b145278a1e1f141819109093a17e47c685d91f6a084452283530f22310a091c7c5008a143c6bb812313be17c42eb849f0b8219e4291c0b912e9034e57080d287c7165c1f141b7818244540db80210a9d030634080c08a233a2461b44e397fe0c121f3c92f1ee50f362a4858b08721a9c8aa42238d023c2206acd8b052a0f9a01dc3a91cda0f34427882b04460352000cabf052e000401d44dd8afe3542268c7790d1a2c22031c82d1b72210403144a580ee421a247c295102112263cd86d2890b144429441b186f60a8416982cf062606c2126c6810cfe1c8427284e3049a34fa240c739045e31c223ec13307f511de28c82191f01119e61187ab027a042c28d446584222ff2055c149011602aa1fac57d1cf50c1603886b5060906a637c81a8829701c435a814a87cf141446843cb866a37ec0438a34871f0a3c6e843678e0e1c2433584ad09a21222195c4c31e6d0c9e27a88c286070ef41c7414f8e7620aa090c121029d0bb65e68a6507960792170c4f51fdd0b7e0388aad02950b7632e8a8710c50a9e0d582dd13b10a9677d829905bd0a8e18c86f916e509ce080889a83a31be433989f0835f19a440841838ae6179c18185530f4a12cc3ec8916821f024c170813102e5018e2998d1d00c503663d2891514ce21d450d40c1854e049205eca5d08a214642b7403fa03a10dc527803f0b223dac2a5403f8a721e147af84370dd62cac6ad89070a1a1e4c3c581870ce22b7c05e827f05da35bc0c1846506aa2c9c79d897500aa41c415e803f146e2bca05ec6eb1ab63d7c3388adf01b20a8c48780bd064e030405f80b5054a36ba06cc437149e3d7c3c286eb1656356c0d78ded1bc2015460380710f2619c456f872f0306119405e87451b5e09cc0e88075021e03641958f3b212a0fd460b8974817b14e43c28f5f086e293c3758b2b1ab606bc6f68c070a1a143c038867115be1dd485d836707ce3c844c580bd184d119629c853b1ebe10dc52786eb1656356c0d78ded180e1e2c3388adf0d0609c42328481003201d46d7877488cb04ec02a8183120e1cbc59a81d106a63cec1e08dd3211a4252231c6771eb50c1603885430a8a10cc888414b80e20c12091c5a10bf6048c7ab814a87f3178c1fc42ed92460bb441041238bf6048c3f08bd686231a74188432380060c8a1fcc8d5125a37321d5c921103e245450483ab02420f42175c30d0dca07043d18a0b1da90b760fb901284ff2aac03a82dc84df3ebc6b488cf0ec107c624285dd0b5d079e48a8a09122e33840dd803a81631b8475b8229016107562bf9036835306a46a940d38f8a086461188c5022502e64cd89d10172164c0f380d30be207520f3c593008a1434175828f075a034c54685db1c2907560418af683a7164c02285f105161f1c28781e71d463c94074412f8f8a463a069c3ad078e05fc02a84f70a89030e528888f106902e600889aa8017002c294406d8c2e229c53384450b62213c06940118f96167400882a30a3e01b41fc40118f96147c2ce806d12ea02e406189890022251c767899a81871f2c28f859d00da02e447f909c8173167428f87cb018602e403689750a3e04ba05cc7cb0a3e118c06189c10bbe02e447f897513362cf41b5892d10fa163c13f40eb83a60754803826f198102e63e5851f08c6030c4e085df09f6119465080b912ea2fac49340b98b3a0114377845103e203ac53a8081088e0c9c79680b909e111963e5851f08c6011423286ef08a207c433c8a7515a61b64193876d11823a5a232c7cb0a3e118c4ba80c3138213ec14789d10022251c4e4895f032619745588b8688c71674036c045151e01b2212cb9918210c8e191842488bb3a84297444f80be0aca226ca7d0d3d01ee008807b13bd09b6408886e80f701142ce8bc10df601ec13683a50fca4432136c07b108a016c3fb407b8ffe01142ce87b717821bec193807b04da262402d8b671335038e071834e888b294475989f68877381441444279b861a5a0fcc045179a2e2437781f8882b39d47bb435986b22622151c6f5008a3702133c4a10e4d098e1338bb483eb172445641c585463b220b7c86d13ed016602c8a1282d701143d64159838a362a0a1c2f71335048e3de850f0bf6153c0708d4f02d605ba062c07502b10286050860503ea1fbc3f887c110060312050c6050ae2050c40180a111d2150c5ab8fc48143050c3ed88030c0a15c42148123140e01d40378109021e1a0460883c10142329441b86130eba194453f814509e63f047bb41238852131c0a187db100600fc6068f550eaa048c5cf826287ff005c74d412380d61f2c3368f57024630ea0a1c72f007e18142b8879f16d639f43f587890f161e043e08543083a131c3aa82411eaa0ffc0a1846d09e6116c22389e317d61e8c48b88e70d263b7481c43ff8ae243f432741439fde1c0c5ae84df028500fe01f81151b022aac2b8878f119214f435486df07df0fbc4ba403f8c0a15c401f8d810f163f143f78577155601d43248934807f00fc6c0878f0a7a1abc55580751ea900fe3028d810f161e4c7e2807111921fbc2bb81771556) (ReplayFast.packedGroup 6 0x104023809701be25ac4b9897112d2164c61286130c2e270441f8d6f15a1037e03d87cb008a062206ec1770439034e0b78204817702ec0208047099902ee05d87cb00f502ee4ef8011135601144ed86df0176011c83c89df00822fac4eb89d1047e272205dc06f008a02ec00686750862034c17d88db0dea33c2069c0bb086219d428680450b0231fc2a38ef506723e7a05dc50d008a02ec19c8f248177143405d911709b902ee2868ac90c7610dc801405b92ea275c4dc89c908fe257a020c05b00de02ec069878f0082248c525841680b701bc2d380418dde0104023806f00b601144ed8472808301bc02281dd008e1f1c28785f10516074c2959083046e1d44313867b0816010422340d380de0a842c980d3138205ec41f40d3808a01bc5cb8c7700de099430b82c0817701bc4a586f100de02ec67b85a7179a2994351863917d902ee023805b08e601bc02381d301c901be4d5801100f5014e023805b1609011e03d80111356011c02980710f56143c611810b0a3604cc06f8467008a164c0ee86510ca620140378e89098612dc746406f8f56308c08580d280a7014c02387c5008a35dc03780bb1eae170402186790e3a0d3406e81dd1ed60df4712833a81bb1f140228d7700de02ec08385c0817701bc02387c5008a326c33f834901761cac20680dd1cbe35b206ec06f0f8a011464d83490cfe02ec395840d0542164c0a98546817701bc3e2804519360cfc1a480bb00a61d7402380dd1cbe13240138241021a04e4691880508fa03b209ccd2308e50436023806f0f8a011464d834901ba397c1508a070176014c3ae80551dea1504163828b027103763e2804519360a8403784290a92150c084896480df1f140228053008e043464d82a100de1c541a58247114a289406e842d08621d6a06ec5490a8604544b2406f8f8a01140238053021a326c06e821500de10b40f98026842b01143e2804700a6043406e8c9b0542054e02a8ef50f8a011464d82a10176014c3ae81dd05de081c09cc0f318d22702091c4ed09c2194206ec597008a011c0298123021902ee02980470f8a01142868d77017604e406e810c827314342c08122821b1f1412f40bb82a61f14022850d1aee014c02380bb004e0854086813904bf3d5c5c885c0827301143e280bb004e326c2168495027104363e28043193619fc24a913a8177054c3e280450a1a35dc2c08047042202ec2a18bed021a07ce3c88f57081a3a1a05dc045008e14342c08153036e1f140f98d210f223d5c7438689082615ac2b28517017618e43db41f3808a011c286858102a606dc1be838907061f1419f8c9b0b0e0cea0dbc2110f8a0d341a587911eae3a1c50a841304bd054e3e280450a1a35dc029870f0e2617142e08429027311240a94123885231fa089c4c91ced03ce079899080a7011c66080530422044c2cb83048227014c1088f6a820f010c1f14053808e33043e2804500a6041c3c8907b1ead041e3e28c9b01d22c7a029c04719821f140228053020e043664d804306a9041e0838053008e330403887c50f220a847ab872d081a150c2cd8ef51ade23ca083c05300aa011c3e280450bb6397c0868027020e091c5038daf069a0d2c4ef8791054204e46b783ed040e2a5c1e2875f07ad041e66087c515d61c947448faf1f6a1e4433f80431719014e0838053021b132425d872680a7011c3e281071cbe330403880531f9e3ed41a685931eae2cc42a34107808e33040388d0c80a7011c66080710f8a011402985c111de2cc4037c5930a8d014e02387c5004e38943c886791fae0cea023c7c5008a011c1a283470276326c02980e90086171406e806f1c260f8c0838a070c1a39d4133410780de39d403787c5008e0d1c02283451936014c03880e90086037409d8e130b8a19e419e81070e4e3de4013824505a60cea083c4a1153a12ec2a4406f8f8a0114023834500a6326c07489c100920e941818f870b0213c2029ced30f8a01146bb806f0a1e011c22c834506060434083868119360d1c526805309b609a2037c047068e1f140228d770a1e0d1464d86810276384c20a40478f8a0114091804700de35dc34082191822037c1a181131d1a088c8378f81004a12e425b8303118a389c3bb86e903e606dc368847a83e7011446981cb0de20fcc060859703e50d0e091806f1822037c10c86810f8a0d0c1bf83db1f6a0f6451184c3148a19521a1c06f02460864340800d0f8a39d47698f7681bf086445280de80df011c3e2804500e201bc1df8c9b0cfe0d0c1f085810786384c396840d082639e463f8547177215ac0778639016a3b2a1f0c04503ba1f1402283bf19360d0c33f83a51476277c3e28045077e326c0378071008e048c1d2840d0b262dfc2a385db00aa0f5e4e089bf078b23744cd43bf877e01140ee43bf80de011403885c10cf2011c19dc52313bd01be022833b00de0f6c1eb8a1886770c0c3e28045193619fc24d83430e5a29142708593100a42ca037c123077e0c0c03880470f8a01147ab85c106a6196c10887170e4201bc86082c7014a028a163c045040d08562c08d7080df27041d2806f222e01ac013821509be3dac02284cb0a7e20148294215959225d44a38ba11371011e3e280450542326c10a837b07c230440238976842b1f1402283a5042a1e3c0388c11070a2a0c16342698b26)) (q (ReplayFast.packedGroup 6 0x1f140af826d0a460c747da8067004d148e3e291031d1a00cc185834307ad13863e2832d025e3a34270405d9b9e19e416582150e460cb4190831d060600cc7da805c89db19e43b684ec8a3706d439145179006372c3f8828317f906d618e8026827f3a7c0a0813f047e009c16081b516a5143e40186050b2a2adc21c839c89e3200c19c87f0898715ec60289f688af13c400542918d261a6c331822f21e9097e315845704be43bc0e58518819f00cc7e0821c8137057c3a888030a1e1d54261829080cf0384608811b0616019c19083d88017163400b85150136033c019800b022a329a04dc09b0a2b1634521450f8506091c6e544f1802e1be4279859f18da330c62242d985b2038a276c32d0e4513ae01380e107991386136830b09bb0cb419f83d6899339ec03a80a488c70df41bf8e7a872b0c741eb40cd819a16d43294307872a075a005cf0500150a464018bfd0cb10a3619982fb1cb9074e156830703a506a66c0878b164d010e7af8d811ebe397437c8f5f0b223d840718f5f0b22354402a84630f121e4433a804309923dac0d4823b048e1cbc1a9828d13be25d4148908c899300fc264828d008a297a146c6f91ebe10dc14689e90f2224142a48adb22cd011637c803f002e0112148c291131113267af857f0c7e118c10386f904ca19d488b8b150ad1126e19c82f50935129e2ed8ddd0671120e17780e907990a7614e901a869f003433d84550a32106a136c3370676009a129c2ef01ce0d0c1a78793079905b627b877909fe13f41eb84830e1a094c0b6826c89430ce44114413882635ea24fc2cf05a606ac083449d883a2eea24dc30b07ad125e0e0880e84ab19dc5f840d384aa034a249c0e92181122616782cd17320372242cfaf1c1d11fe28c8569154a121223ec6710dd61e6c3458d7508a21b1a23dc30503d111e617a844c88e745d40e244678cea1e5206ecd3f228e037222cc02d01ba09a2194c345065200ca1a3c2f50fd21f9c1a388c2889b0f5c88283d88893344c5f488330799110633e867b00d5105e2cc889e882b19f4873440d8dd619c42288f231f110ff61b6882a87ef1aa435786f9120d0bce048880c81e70bdc17980f287e7056c19d865080f71de403d43ed8526334a068c77b01a1011e2bf80468513232414443e98f0e30f212fc79b04bd04be010812e87cf16943e440098b4a00221f1c5a50a3503b62d280ec87c3169425043db8b4a129a1ecc5d713810f5e2e789c0879b174c4e040e981d227021e2c70513810f0e2fc89c0877f17f44e0438f8b8627021b0c5cb1381038607089c081cf039c4e0434b8b9a27021a4c49313810d1e2ff89c0868b18c44e043438c52270219fc62713810cf631289c0867717dc4e043398bea270219bc5f313810cce2f889c0865b12744e043298c5e2702190c49f13810c7624b89c086173f6c4e043058a2a270217dc50f13810bd63df89c085df1f1c4e042cb8f86270203dc77b00f500a62ef802882ff0eb40bf42c78f8a0f9a161c2f1071d0b062cc83fc836b0fa40da4139813a04e2153cab301c5011e2d58046851715e443f427d8b2209f2144c60f079907c627d81f081570bd405540cb8b3e032a142c4b309d509a61fb833284cf009448641d58a9a0752062c599018905c6150817084cb1434322425f8cf2296a120c78b1ef508fe2c88c26846f0c4c63a422b8b223262113c6771521088e3e28d76843b19e42db42158f8a088a103c50d09b9081618c82a68153089c05441f98286038a0f9c60d112902e611580b883df1d1c19b41eb8cfa297208fc671023d077661780e481bf3e5c06f41d3999203ca0e3c5d1138106ce2ec89c0831314a450f417b8cf21222008c011208905be0088ae482d700443ab415380222f2a0a4c0111ce104e60088b7882670044824412b802226b2086c0110651041e008832c81ff004440340f380222582072c0111339038e00889dc81bf00444f040bb80221e7205cc01113a502a600889ca813b00444f14097833a2e8a041c01113c226344e6888312c501ee3308663123501be0088fd512922672032c41d1ded01767ab80e280a715e4297853100ba36e2022c5990641010614b8d66802301bc0088597008a01047f64045802201147e44047a0322df4224828514b100ee1618478802301ec00889ab0076011c0b58593008201140298e0d15521bc467782e90f663f14032845105961d74226406580f6010489c87cb131226444b5893f01e601945aa80a91755011e01d80450f5a00ec020804700a633bc0e38aa90b260114287883f0be204ac6b787c306c20132023c04119de36ac0e3403b8076266c220830b12bd00ee04b80470b2601044c480450076248c3dc899b07521fdc81c87f90eba184c04e80830a1a1a7c5648b7d051211240d98e790d023dac30181a1041e3a145a4403b8082262404b829719de39fc18e859300f60114220895f13360d6c01d850d03f223ec54689d107a209dc54f8b0502923b1c89a8767096a07ba01dc041131201ec4cd835b19de26e406b888711122a7c44888a31d8e44d448983d1107a2ae425a80ff0075025e020909c80a7148c03d40478b2601ec5f0803f0a45010604b8053055a011c037859300821f1c0f5883e8083010405d80470106413204bc05300f6004402080b9008a081c4d5405380a6266c03d80110176) (q (ReplayFast.packedGroup 6 0xe1c15087c1030e037412284591632009c4458153098e0b941a783e300a20622114c38705421f040048e1f059a090c05a907f1ac906460c8800901c626e44eb89ab13922e9c4ba419798d226e20c8c19103c212820c8c0e313360eb40c8402d870e0a843e08bfd06722b6c2d1802d00d2090a0c8c72f0012275c4d589c91372417c32f8573032e05bc4af8f830ff22c641868917124218840c888e714ee207c39987f71bb210ea0cbc009135615cc32f82ad03b207e46f88de701260a6414d8917122a24844738a67103e1fdc3b28e0513ee216c406841f0d3208a40cb42ff85420e1c4118465058d09c63de8339060a0b9423a833d079a154c19083890422039c01980e91eae0d341388e22809f1e6c33c87bd05420e1c17f804f0a32086460a42418cf21ef419c841504820d0c19f8d7f07fe00cc1c580e1042e451c39683211ead11d65fe87bd067a0c1417283cd063a038401342418ede1db41208449868600ca20bc6730e861ef429b83ff06160f141e64415867219e41208d7f07dd09063b7876d0066039c0e3831d0e261212027c2ff009e146473a82190481024e310809302e50ffe3de8a070a350fbe19c83ef063a0c847d780270476038460843ef949a126a1edc6730e86138419c83970a460c747d743998f7a294419e8339060a0b941e6831d01c23ebc2a7410f821e31343b5439785ea0ce43f743598bc221ea179c4c3131207e414b9141082235cc17942e5867a0ce413fc30507ad09a63e087ef17fa182c2d14261922a266c41e89751412245c3a9828f058610440488d7313f1003600684a0848745d45cc8d1a84770c2c24141998526123a0b5c18d1d6904de19082da81ab2cec06a40038006101409441158f3643bc2b48455082a14a2079c67f092a1c8a03ac1cb0dad01ae4ba89471eaa2d02018c6a104fd00360708aaa801303cc00680090c0a0c6c6cd842900d601d40f980270a1a16543de823b140e1a04107872b0e4a3df41f0833d179a0f341f8907c801303cc302800d0636366c214806b00ea07cc2868595006204dc00482608063009c3e08f571f5e08342d1834d067a39d425183d6801b038c0798595001a0b643028115006205ac1348f3b19de161c2ca8605001a3b4420b854300aa01d401384290a9e090c035835717de066436f809d07fe05ba134c23b05f601c41cb8fc4847716843de841705ca3ec20b5c00d12e904562ca800d05b2360401f843708ea2aac3c7816a806303cc2ca86050062163c09b40318062078417d40318f8203cc2ca86051da2105c2a180751f5e156c2148e0f048a08ec7ab806b04d23dcc2d1803114822fa42cb40f381c61644006860501e62c940ea80551ade098408a8f3b05b232943098bcd013a25d44cd8359033109860ea8d9b085207cc286826119de31dc4f2903884c31f047d78f570ab634b43f7416b82d60fba079c00d051224540798a0904c2164430280d7022a15145518071072f185c83241159ade0e5c08a83891e42138a1cbc54f1822008427140f384c21ef42c88605001a0bec2a18db3085235bc1ec83cd065a184c1a18033194a03cc7ab914684c3164400681e104c10a267aa897884c3181417a82fb0a8636cc6b7859c81e70bec17a86051f5e12e451e8d3b1b420f62006c0f31b0a1834130800c847f0ea44c44161939226244eb894713720a5c32f873e801b0034079838719de0e641cb816104fa2ae47e241618f7a3614306838705f60c742268288826f0bec2248544801b03cc6c2860d07320e5c219859104fa13d416f82fb026e00343f084cb07b613940178161047d0a2617d82f50c1a15242b584c71fa503ce30285810b5601dc1698187094a162c3de82890b32038c07987ef0a961cbc20e816f0b37166c4e445818c0a162c2a780790b2216046d9459b96361a6a2c5c59b00ee162a2cdc59b0b1516063c980710b023eda2cec3d91a260f322c5c6050b22162c0a585450a961e2c7dd843316c9166e03c859b03e6009c2bf86051b36052c21490190b3a168c30282ed2161168e3e0820d0cda09a41f1459d8c0a366c0f980270afe143417a833d089219b41eb8a6309822fa22cdc6050b22166c2c7844985ea0bec22684490a85166e3e086050b22052c03c859b04fa0bec5398fc48b37003480c80250342083433682691ee60f8c01882fb094629042cbc7fb07ad164e3be85b28b1f266c4dc861701db2e0c4c4402d801a346c076802d18a209a206bc0d71311163616f80268b1723246c045879f8a2ae417d4581859e0674083456f993625dc169426180ee10cc13040f380de03947a680ca81cb03cc2e480e4826304c476f44b985f615ac6b783d9079a12e4801456b85f615142a4863d09720f5a2adc7550ab5159e3d18917123a239c47b86930d7627122adc02717fe151408a87ee85b710a416d4553865a0f5a2a0d0191f9a003a173c7910d0219fc173453d8f263f34038453b85960c74395453985de0dec2768dcf060600cc0738b9c8a6f0b2c190867f0e45074633e8bce827f074402140c58b3203143eb86f3002e057c09f8f308a630c7443045158f2219fc0748352864f163400b8f330a2904f6401851707260c9c7f740cf89da0c747b383d907ae04f4067438f84223a1c181838f0f5d14ae1968302833f067c0e580c08a4f19cc0af84e10606149c1be8b528a4f) (ReplayFast.packedGroup 6 0x27244eb905f01c9068e0048845006200f40d18339005a095a0d1c009007a21144018c8b1f7e3d8c17a807d04a900b63058009108a200c01681fe80631814018850d0afa150c59280091006322c2ae8f350afa14340d1852484b30a9c3978ce48347057c220865908b611b47a041618c0a0bb2059c16f1392275c4af865f0d2628e43d44031848e00244018605191600c40d18247001215744018605191602745f580b305b23cec3d3891711a214044dc40b38012157412388030c0a322c7df83910f1a41440b082e9197a426c0594257946205820d1c2470012200c3028c8b04ae00c61a082d91e7600c44c489b9128e0ecc76b403180122c9c3c5850f0b2a00c40d14257848e002440186051916157412b8f3b05b227244eb8989137225d432f83b30c2e14045b48b71198e1ff421e891503721d745ed87a684af091c004855d100618146458fbf07220b543c6905104ab32f40b0c98907660582123c00910061814645855d05ea0bec1a38b271bea091c44588c308f23ce20d7c667035e2342122c059057a1a1c26842398542041c24440d18cca034210fc9d70cbe23aa04ac84701290446504811082b3380470440d1922e234448e88f7122a0344710841102b107fe3e083870fd105f610882c682ef0154253414589f617847a441119ba23e92072c65f144d035617482d91eea0392063c9a90cbe2692040c0e706860f3200dcbfd019900364da8cb31309002607180d50102427404080d51e76006c00681450ce61d0c3de858500121be412a817d0ec22c1c354835717f61f8c143842b13f6044406389ab12ea095c4a340c7802e031a040c01b001a03540a28081080e1b7c37c80e50f4624545048dee810319cc3a187bd0b0a35d437584510f3605d43b68761010202c421a83e11fc5051600d800d013e0354858409f8b0a35d437584510ce21e6c36c8f41088e1464326802f0982027c3a78aab17fa056c09140d5801a006c0bb87430ce6035417f824507e2384c0a283db0e8616140ff8d6918462ff430585191fae1e1c0db41ff8ce63ebc1c5843516460f8c3d5418b9ee2257c10f89d082fb1fbc46786aa82ef13343e0800d0b0a006c3758175010210d47ab8faf0dd61144338879b009205f40c541458ce61d0c37c8c1304dd042e4d08e4112f9003600d800d05b201bc10280e4801b038c0ff83c119de006c0068837194a1d743098f870f7a19cc3a187250e460ce41cb831d065a08e46c28027082e0fdc088810b1c4605dc1e681450ec21e1417e846d08de0fca122c6730e861ef46bf872517fa0fdc1f28d6883ff003400d81e107b5035600d86730e860bfc3758bbb0ec210d42158faf04de3d5c48382c6801b266c006800900eb26ac4eb89b920be26246f88297122e24545048dd105e50036892801b0ce21bac3e0800913ae26ac4dc905f1ee237c448a857b0fee3e1c57b82610eba0ce400684a10c260a841c38fd1038e13bc1a9874d082601d41318d888037006c07140b1860a0cf42b2405188a2393200dc1f91392266c02880d502f6006c11f8abf016105ee2c286df013a05bc228867904be27b42b140b1931200244d587a3122e245450480b113a2197407ec98905520a5c70081fe8163114433c879b1621006e06a80510162006c30d8c76809f0274024816e803740f406a80510eba013c00d40b188ea1d2c138404f8dbe0274228817a80373dc44e48009135603542c280510f7a1f2c3d1891d122a248447b8a09103e0e6402789d10ed200ac41a887710aa03f44af80b10af209040a6801b04b109061e98eef07a103f617581c1010a2b6463b843d0c2615b2027c0d500a21bfc359804f0ed60b0c4ba40b18f46248440f89151412245c7b8832f03b201244e887690cba02c44fb802b113221dc13c83cf01fa0de4732828f03ff3e4c46841fd913a07f40ff81a71a71035607180d5106e27244cd80d500a2091404e89b9001226ac7c18917122a1bfc41e90f70c2e187c27c85731312274416287690cba27dc46888b7053e362c406841f081209044f5424581aa26e402886b30dfe002441e89ab0ae607e44c4823f0f4a3e9448a829714123742120c4af0919035607180d5133508a625984b516e904ce6de89b281ab014400489ab139226e482f8573045225d400887a5122e04cc6348a0f048202744e8865d14da2b5406a4133939226e42b987a5122a2bec2ab883d0266274432e8b9a845326e4028824518d20e1c3de8339094208a42a7871501c234fa122c9b900a21d745398229870e0a843de83390942153c3a580e107de451c1bb833f006504ce37f86b304821dac1d78f8680a30144099804101c5064618289fe831311444888c57109901064e4899b13122d9c4eb865f103a2624587861313fe359442684f7010a257c18680408267038c02889d71392197c0fc89891372002485c89aa80a300243e0819100a21334024816f0266038c4cd89ab12ea425c6658917159a239c0b789d71392257c39a865f03261bdc38c86971b72018471d404988a2161442681eb0de618b462b8081156a24447ab804904d6384c1aa40518322266c028872f03124492028c99b224a0e1c0c885850f8211440c480510dbe05bc3eb81eb156a298c68d4189870e0a8441184a1097e18e4134851913fd01460c88009181a08a4606879b08a227244eb865f01c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c041891712420cbc4738acd1196207c07a80390012267c24c8eb681eb007425984b5095e1a5c74c87790cc619846fe85b310a200dc40840398f462944490881f122e232c56688e7022606541b48e6916f60ae434b803901ea03ec3be82930b260f442d88403075e186c4fc419594a21d0441481779c0a1fb443541138206044a0b9c9750d660f240b787a3122a28240b682c312be05ae39e87a3122e2a7c56e873b106221dc13d882d10561cc448a8a09123a206c0c981df180229a40dd87cd13ee142430d84d28207040c08282be822719bc2f740ef820a1a54699822f0bd5028607189ab014225d416c89c9013a05b43d18917153e3b6466889151412247447b8a6905ba2742050c2d9139225d4089816b02da0284077895e82d7049c089c9750f4a245c54f816b032205b408985df02f607b20b5c7a5122e2b3454f8a7702da33440b58b9b137105b600489de82271e9448b8a77159a2a7c668811302d71dec0b5411382261e920b5c7790cc61984352824480c30dcc2f4806114f105862bb83ed16b5057659d8f65153e33446ff81191196185c56e8ab91052218c094880b080a3cfa0a8c5030a0a007c41488af1016108c0b540d18dc2034209bc65d150e29a44314113922e1bdc3d08917153e33444738a6f21c620a467f8e5b052a36e415a8eb4817b02f43d040ef8dce064c2d6891711ce2a7c56686f719a23b6468a8719105236e421340e58f4a245457d8a9b01b102f6159891681630f5c190823a813f38fc41e857b10c9026e690826c8013002407140318cf200c437984510f360d14229409190721424311407d8002280a02dc305065200b202cc50d0c32318a026ca310f4900c618281eb0cf21e6c05e804d14c63d1c19081b2805b154c1e680e70065006e17d813680171e1c7ab844b168d0026016800910063aa4005801b02be42740588008803700c4016805902a5002e0188571005a01640048b270f1a200c048805b02be0c7c00d807d0cb2194c26f86f9001501f600483930fba145a00dc009063e057c2b8880307d6005c00d405b805a002459380310ae201643c48bdf100604ac04f83eb0df240e40eb8307074a057459783fb0502315a02cc1a9001100b6004884500b2016c04d802d1392275c4e8895f13562d344ba402d8136016c02c802d00f902c618a8150813700c402d8571001203940a9405b80b2002440186051916016c03ec07d1311016e018857100b614340b687810c0a150c20e8b2500b220745f5809d001202c416c81f311860e7404d872f181a03bc21e8566816305b43c6860500123d8c08984ce80b7002442280310012200c02d817305823d5202cc009108a0164018805b02c205dc16c879b02de15c44e489d712be26ac4ba865f03260a3c22880b109f614b20bbc0091006054c18a815f02a1058602c805b006215c4302850d164a150c02a841d02c20b640b789c913ae257c4ba865f03261a5c5388ae682c318142c1816080b705bc01885710012200c02d812b02be00f467d8917032a0ce40bb90fd0ca5065612a89ab12ea15cc1478d2911a105de004838102be200c19c84f105c23fbc3aa84f3060630b202dc605048e05bc01885710012200c7aa815f0cb213d401e839d0e5e016a02cc009108a0164018409b8012026c28b41738ae20024072812a82db181400488031a4d016602c8145824e02863eb815280b327244eb865f00b20b642b88009100618146458989028a1e243c585431b66107402a80a1027a05b44438c3119c105b64ba828f11ce2b3412c8692814315c400488031eaa02840af90291185051630285710012200c6fa87e71186026c089850d1ea90166004880307220b540d181528063002402c8bdf0062200c7548f34812300241c88f1280fb275c4e8851d12bd00c6018800900b22f7c04f4031801200c402c8bdf164e0bd44d582550f021e244018ea91372275c4c4807d0766185c17880910f4e1b7c3fe875d0da61b5421e81b918922234154409185e2185c1d9828f122e245453b8891119610446b98a0915f605140f887fd08e2024448d876306ba18d203ec009164e0bd43c688031d5226e44ba89890c2e0e4403e8f63023e2ff43a481ad21a501f6004874f0e9a01f4545874880b3097c02c40d1851e396a02cc177103a2fac04e80d1006200244d589c913a2275c0b982d912ea36d41478917123a34140cb88e7159a23e471086f711ee065427d84fd0e66202c4f7805910520bd419c833d02da0d7c1534173806226ac0048173005a13ec4c4821f122e10bc6da4191867a06420d1c07d0a2d05de0688031001226ac4e489d702ee0b644ba828f032e13dc27d833d13fd065e0ff89c882ef197c01889ab0012200c1c8817309f600b44c48297152620ec4af88bd074601f41898e5302ee3d8a09ec6df0bd900b60048803005a322a068c009108a0342072c09b027903460d1809d0062034416c87a7122e03944ba40d1834620745f5809d006200240b9825501a2396c16b87f681a3027406887a682e7002417a83391f7d034648a8afb1356417c4dc89d113ae00f44a38e4901a101fe4dc86171356065c55c807f02e6097426b812d0ed5097e422800884ab13ec62c41a383460b6401880091356272482f8975051e07fc42289d683ff0e9c32f895f0d22015402f8c73128d02460488e2e81cb) (ReplayFast.packedGroup 6 0x25d403381d304ba011401089b9006a26ac82f81a2806b26e44e8897503a6124448a8afb122e02044af80350c2a14041478a0d11a204c409a403585f60ccc17785d501763c92010c0a713a225d403381d309222454504891d11ee245c566895f0dca020412e80450a9a162414781c1031e283452a8eff074a021409680211356087c19e856d22961b0421e882f13ee1afc423882b0ef200d42f388168043162428684c908c627bc01082110e8e06dc3e2896680cf0b640ec804513a20f240338119135625d43d28917153e251c0408685051e07343d28917159a2e1c48a8a0914d2452c1478a9f1db2017c48f8849123a23dc05788970ece1354090877909fe13f436181c3101104863d28917153e3b6402f8a77170a14cc46885e706463212057c82f107221644138121015d04fe2c8813e8233019c4a380450f4a245457d8081023226e457f828c83530ccc72e4119810215f409f406792ea01143d289170232262404089d1035226ac10f828f00ce275c484905f010206a4131406785de0c7c0af85270e8e36bc136837f00cd06a60408595027d01164ba89d10ae201140e9849112be0974040891d11ee06a40a98f550a1a279c6a883330c06181c7b58ef50e0213041f086bd025e275a0d4c0a713a225d402281d309222454504891d11ee206c4af86e5079207040d4404585b20112134c62119f10116040826904c201140934269810215c409f826104c70c7c0af86f908ae0c9a130c571027e054a0e6c3710fa208c40e6425f860a0e5212ec9d11312257c372832484b30f0c21c831d0656132a129c5df1709091e259836d1cd5091639789188483030c4fb84b3095e213c273421f94ee113c70c41ff851e125a0f9ca031c02313470441f187520eac1da8e0883d72ba470441e3936a2d2c4db41df837a3abc41441a9a29629a40c786c10351075e35e8934835320d436481e283471e9448a8afb1536245c54f8ed9159a452c5cd8b8f01b1065e3e2867905f60ccc02e81991ff600cc1819199032d066616584dc832f085c10e83210b8106567028c6f1069002600483e6832700248b4418d801231f20c4c0090b7505de00490ba82e7002483c416b801243ea0b0c009166503fe00480fe82bb00244ea4151801226f20a7c0090eb504f600489cc826f00243a841338012258a089c009131903b639e814e810302044e440d185f60ccc16583d6814314ac1ec40818016028404081d902da25d44e880fb1336274428f809d0f46245c158811913122454504891d11ee275c3e280ed05f60ccc068833d00b60f5c10b83bd06420c747ab892881a302743d18917159a26e452a87a3122e37fc32e8a9f19a2245457d891d11ee2b3416e8829105a03440b088d11e7e10fc0cc40ed813a2a7c66880ec81f71b843d1891d11ee3be448b8dff0cba239c54f80d31242207c07d8e2907623b8c1ee824081f71b8432e8a871df20b74015836f10ee0f5442140d38e7a1f44117869481071b843d1891d11ee245c04183650ae9020e54f8be50dc219745438dff10c6335c71b408182da25d40058b13122e2a7c6688f99123a23dc56680a10a3e274477c8dff12be064c040899b167a030c04140818142002c7cc816d010225d4589891711ce27444af819311b2107408c89890f8a245457d8a09123a23dc06989b91f8a15f407d8333067a016c5bf83d7042e0ef418e892881f72a7c6688f9901db2b7409b40d3832637fc32e8a87153e3344473851f01a60bec19980ed0ae2314c06840ed832621e2068c65d02a20342069c65d0a02234414a815c8187030c41480c586de15d2040c16d0016028428f897519422fac7cc8b1316da245c158895c80730bbc01c406b8596017401cc4ed21b5002e00480a100720ccc005899b13be0bec4ba898715e90176177808080172724076803912ea0644004816d01420ccc17d851f137201ac48b891511ce2a7c47c8119141233444c482ef01f61f3c3e8828f14d20d5c11084a9095a12c40628947145a0e9412980d313ae19e402e8ffb001633a43ad40d38cbe291c34c870b0ec60634069410386421cb2035c0c500d503b607689c881f71cbc02e8ca081db0024050803906660bec4ba851f02de277c84e895f0f46064c48b88e7153e2b341588cd11a2a275c02e872f0f9e020e08185ea80bb0bbc02e8dcf1ff60d0c016404f8266265201cc9c90072020c3d180a11336078409e8bcd009e184c0764039810600e405080c500d6062458e8bcc818b0314050408382da25d4562808301eb266c7b8822c810705b44ba8039122e2a7c6688add122a282447c80f5051e0b0c534808302f606244eb875d090e291a041c915122e26e4041850119a903d648b8a9f19a22b7448a8a090232028428f82b11312275c1618a6901061434565857d01ea1f3c2f1882b13ee186c3fa875d031103d63cd872f0e76373c415803318ae27dc2b285690c3611548328f4681071acc05089b901063d54062c31f0189020e57d85010c2e31a45338a9b1d661daa01cc9c912ea00e40b6816f0105037e52881768107257c48c85e50f46245c2f18a9f19a220a441589151412247440d88cb159a064c5b6824f0ef2370c5348ae713ee00dc30d8e02807325d40b9803902de1acc3d18ac514a61e8c48a8a0912a20b0c0b54039801205cc4ba80a10a3e037c4b18b95133e)) (q (ReplayFast.packedGroup 6 0x9c0d68d17059619cc01e842b203242643ca9175061502a6190844c805f19cc16580f9063a00bc6d78860805f00bc19f8ee1038d01f600581ab0d61018600589890002018436f807d007a02a448a8a091406338435b89d08153054c3d240878662257a03ec00b04ca241410340618a9a26243d18917122a2824054811100c243dc30d82970766280c6e8833500fa40e44d58839010e1bfc27d81af0ed504463d189150a9a05644c440fd807a002a07cc0250ce60b2c6d7831d1ecd01f648a8a09122e0ecc03e40a980160004286857d1cc239ec041c025001b002c21b81d5001a081a040c00b086e0754103813f001b0abc2ed8244800305b4005800d000202044e28995130626cc76e80b91f32020c3d28df1015226942d5860881073b744c18995122e248407c8a9f103e020c85e40b98f4611ac48b892101f22a7c40f80839d8e238475b84b51cd502060068001010226144cb9101136a0d6c0688f990106269c2b98df1158631c449080f901da207c73683ce8107002c1ad89b50a3e032c4a180b91d2a2ae440c8c7101f21cf404140d18f4611ac099891701f22a7c5f28ec71572020e39d85ea81030034000865d0dc21e8c48b891d1242239c54f88f7103e034c7b280d101fa020c040826905ba369c07c898e81fb25fc4bd905912fa3b6c41e857301b103e61d48ee2810326441ad83a903d50036000800d02ba044c09e81510cba1b8414b87a3122e24542aa88d0801b002c000800d130626cc048818e801b000407c800d01f20204000865d0dc21e8c48b891d11ce29dc54f88f701a63d9404180fc81f3020400080f9130a05ac4da89a701260a5c1d987a51bce245432f811081f30204000865d0dc21e8c48b891d122a239c53b8a9f112223dc0698f65150e03f40ac826910c60d9407c87d281fb25fc0c19059024225f2040c00101020034068c08101062622040c00b00020bec19989bb010226144da894301233a5450590408103002c17d8333000202ec37087a3122e37fc4c480d119420b2c64f8053801616440a54001939202440008cef010226240298997134e0274099405381fa0242000c0810a9a014c4e28983134a068c48b8915141200040ac41a380161e942bc818f807a25020acc3b3052e28240f940538102153407e8985134e05ac3d28917122a29dc54f815917ca014c159416b8016269c2bc803d128505664c283b3052e28248758dd1157e05aa07ec0810a9a197437087a3122e247448a88f714123d945438989010605641d980fc82b33b0c14b81588317004470d82731c31060e005897d0af200f449c416b9c02188a099c35b0f4611ac48b89211dc6179c54f881f17ca2e0c5b38ae9073e0f3a029c57909f6177c70c82c500ae014a068c6e10f46245c473865d153e034c48a89190fa23e3c1b28221083e20a4210829c81030204068815d022604cc0b58e3281a302047cc87a3122e2454504854d01a22624030800112b643ac0f382971406338419a861b1ba21dac0dd808713ee33cc40640d18016245c4738f990afa14342a68333067a2a8c2a1841d13120344165825f079a03240a58b7d20fa068410786811aa90206040809182ba04f432e86e1022615343d18917123a245447b8a09076a2a1c14b8bad19c2380446881c3012105fe00581a7033a3dac2c64081813a1e8c48b891514122624040854d13a200060308083111e43fc14b83b319c2000433383ca8103262404e87a3122e2484473881f0a1a15f41998543083a1534068808106b62e0c5748b6707520f3c26c82510c4503466508beb0d2643c2040c00b06660cf4068808106420c044cd413f8786225207cc0f9181d03d616583c30652097a040c2cb04bd0046156800b81c625d40b6800b027e060a005c0f502fe002c00887d50101060e0bf836b001600444d589b9024e37c40c189f518e2245c48a8921158a17a4566857b103e08b4574915b075e063a0bfc00b133504fe0058011010200fc07ac0e3027e002c008816d12ea27444cd89ab01ea05fc1e38ac50a421e9209fc00b002225d4040813f0315063e1dc8231106a144c75d40f5801603d20afc37d18a9002e00580e2826b01c42ea4131866e19cc3a2831d09c2148a097d14700bd019e19e8673025a0094097874706420cb41818066825b1f14182833d04da097c275400b82da0b640054061876e38da022cafb02450086200823a801725d4010800b008a00fc14789b9024e417c45689ab00c2245c48a8b9b01262a7c5668a09171e374406c412393722bfc4a34121a26e0392022c2d9008904663cd884d08a22c32057ce291df900a6697802881171624338879b015d0116010800b12ea022c08c8045128d0466010800b0ce21e6c0af8589015f23043758d7508a2195c0ba847d1ff60f7c21a817702c2048a045c19100410116022803f13550086010816c80cf0bbc1be838f184608ea022c4fb04a500864e8897500ce074c248895f122a28240108947008a07fc4dc405f80ba066401940458042251c4e8897500ce074c24889151412247447b8917159a257c37280451356017c6b0828f038237ec8a58eff0d8227dc0438d3d14f501162a68021128e27444ba806703a6124448a8a09123a23dc4af86e5122e020401a828f0382199c77f808b010e223c8a58a7b10721de445890ec806b14340d4402193a2) (q (ReplayFast.packedGroup 6 0xb744128cab12b63e94009825b0fed030e008823300020cbc4c78997113613ec8a5888f037e040407b861d0a6a16cc14289f6813f3e6407e80a70192030c05e87a10b7a027c4c789a5134e245c48e836d07620dbc47b82dc818703247cc80cb03ba3b14589891910860dbc48b891d046623dc5288ad505ba030c4d28875136503267cc85df031a178c4a989a50192269c4f98ad5018504f64cc81358022197c3e7810500020cbc6518d3301a6007c418889b117221c41d68af7160a12ac1528b3e8267037c0ef4121934a031c0774111867a09fa085c7a5154207b206bca77153e062a064c0c9131d000600080d7028503e6165853081cb1db4165832d1215035e06b800101fa32f206dc50d07e9035e005800102c628c2068cc5d0f41002600582cb03320cb419d8337001206ca065cfa70ae60774064c30d12a502e64c78579127502a619f8448813f1fe405e861713410266165872c8123002c18981fa800300040b64075801601dc0e281348083002c3768bb705a206ac18b8431029201e480c8de4807b13e407240238e6e275a00cc72f004500265cc82368003000400c803f0012010401e8074810b002c39781890d5610d421581ad034a0f1401340418002006400480a8807b000400c803f001200f40208255115a245c54f80b913561f3c3978bbb083a04440ee855902150106005800100321bac33880090f3611446ba86d90ede3fec02084191a063da446081068083002c6ba84510f361bac338811f176e27b4388842b202d00f6005800100321bac0f7803f001200f46778041115a106448b8915153e2824042872f16a10216005800100321bac3388bbb0d5610d421581a5004e0c2c7f083c521822d7c4c44041801600240008019023e0814397814901321e9201ec00b05961bac23d805907d1006600480191942010404288ad122e2a7c89a9067007a027a042c00b0012006402080850b56032c0b789c90f46018448b835717ee239c7888f06810b0a2448a8a0901ad010600c80090081014683f8bcc803300240288085115a245c54f91350172014404288ad019202440b78018819301440428009115a026648b8a9f16a102464c4872f0596021400480ff0002245c48a8a9f226a176c048800b0de619e42cf8017063207f4066872502aa3fea042c051000219e43cd845102661e943d1857102a61b7c04c816e80b30b2c3eb803080a3016402880090b1d01460008679001233bc228857f179a14345328f41010a050436f899b1ff61e8c02889150372282476a40598016000433c800905f60b2c00d90190f2a1e6c02c816f0f46245c48a8a9f141244d42ed89bb01ad0166005800105960bec33c801b20321e543cd800901960a2448b8a9f226a176c41b875d0de603e402940198032262201ec1dd1d8e042a00cc0091392266c4dc823f01a10026005800100121cbc00c8059007e00f40a480c880b3002c00c80090e5e00f402c815301931e9448b8a9f0f9e02ce2ef89aa80b3002c01e801900121cbc000818102de1e8c48c89150bb62bec1768122808f11cc00540198016006401e81208033002c004872f000200fc0c082fb032604dc0b786790036246480c85db00a609f410781a1030a06e40b787a3122a282406d4009800203f400c800902a61e9448b8a77153e011c4d584fb0bbe07b424e852e808f002407e81208013006407e8001007e3284059800904ae002c01f854d0f3615fc023850d00b22a8c2a385db098a2464267816e8167002c00c8001007e328407e82fb019216441998e6100a6150c13e813d083a3d54059413d80160c4c37981cb03350326005803f0f3615fc023840f027e052c26785db00ff05bc48c401981fa000435986ff0cf2032400c81530f4a01fc000879b08a204ce48a8a0900022c444c44019819203f4000803f026600640b787a3122a2bec091800b0b221e6c2288bcd0a1a299457c822b18ae18b4730827d1e160f843b7820a8267002c00086f30b2204cc3c987872032398413e844b05b6325c0bf838d05061c7c12441338016164437983130cf2133c65f82b70c0610cc27a82df02fe132c0e58c8f03a1032607e80c90243054c3d28915131202460ac8091128d033e005830b033a1d62064c00b0596000433c82fb003640643ca80cf0b220324199814b041e068439286cf0309033e17d82cb0cf200941e180ce82270b2c27641118f4a245c53b8a9f0a5e435a085c8d712f903e600586792032072c0e8819d0f0a0adc0c2820f0191027e05c8bf718e204143d28917122a23e454f809f1d8e0d8c4c8898f04d213e406c8eb30eca080c1b3409f92f625f44bf809f130502e60c685df021502a667e8d7480c31e8c5509066805f002c21b80770b3235442a58071055622940e2402389f61172000c16d13a2002c030802300021a144cd898906b600bc64686e51356257c2ef820502a62062030c9d10016008c677899b00021a144c480b906b60a5c64686e51356257c1518947170202440f8402f875202e2011c02302d90036005850d0afa3984017800c80472624030802307663e1a017c00b087200943a282ab04f9008e00080a91e6a0cdc011802e8153002c4c4806100020a3408883130356384479a82cb01f20cec78990a91fd61d640549018822322b448a8a0913a235e44af40f98002018405d828d0016) (ReplayFast.packedGroup 6 0x301455f88651cd5018e009809501fa005c0fa891714ee248440f891515f6282454f85c9014e266c4d5895f1ee226e482f8127139200dc43a8a9b1d6e3b6c7d1807b1c42018a01bc017012a004c07e80a7133626ac4af85c91372049c7c1891910ea034448b8915124217a41b68a9f0af6207c01e881322b220f413a8036802f00bc000816b019207ec034801701fa03fc009859f012a07e44568917153e1b7c0d3830b00d61f3c2ed80cd028e26ac2f487d11242207c4cd8f71137205141b683d30fee094401e406b85de05ac3978173007201ac0738bf9013501a6034802f000205ac06481fb03b20254359801301fa266c4d58f7103f226e40a289c91f06024c3fc8ee310ea034448b89150c3e0db44738a9f141220b400888650fee382c0874069800200bc0b580c903f600e408e80951356004c07e80a713363dc40fc89b920be05144e48f831dc61cf4076892101b2215c40f814d0f6100be01780bf014900be05f8069005e03f400080770b2a01fc2e489190bb601d42a58439034101fe2ca8077017e01a401780fd000205ac03f85c90bb62c4c2a58917083a2a7c3e88357047e061c2cd411582d2074a05fc00102d6082c034802f002603f44cd89ab13a226e40938f8301a2245c48e835706da0dbc47b823d107a0b744e4406980d20272017c02f017e029600980fd03ea245c490881f153e17244cd89ab12be27447b889b920be049c76d883d15aa09dc06c402f805e029205fc205014b029405ac01301fa0782052c01301fa02544dc89ab1f06266c48b891d122a2a7c47b857b1db6027e41e808b9392274439e8862806f21645ee401381fa00040b585890026027c3cd8671006e1b7c32b88c11aea05d42f684510d16022c2068ffb1972411c21a80ff088e056c0b08b4e813f004c01b8069840a021a01bc001002600dc04f80fd014a172448c87a30bb6245c54f87d106ae02cc2c4816b05de0cf4182806902220f3407f8653097a03841078027017e05540c24037806e097c0094037814a021c00080fd00261cbc034809f014a17244d580010026027c3428036814b081400940698b1205ac177833d01fe029419b826d0342083c0aa82e303523dcc05a81f7041a15b4357840b00d10296182833d05de16240b58111079a0174329864f01c212dc26d81a1041e009c01980bf02aa08240e882488027029408a81b7002602cc03f40138fae004a0dbc01300021cbc0b98dcf18ae23044ff84770065004e08a80a50026027407e89ab0bbe0732009c115014a004c08a80a51356177c00081730f8a1cbc04e80fd13360eb417b884306ae31dc3fb86130eba085406481730b1206ec23f8783036e07c4795806902961b8a08ac58900020bbc19e8305022a000407e813b013a070c0e6c1431231070e07e80ff060a0cf400082ef0b1205ac2ed811100ba194c327815b096e136c0d08027006608241a6902d099a02c4060c151018104ee177816b0e5e05cc096821102c608e416340a581fa00040b580770416025418d8d570a1a02942ed860302c607340d48f0d00fe05cc3e281c3035a04ec70984290e4a1c9c3c1823707c1097e397847c80ff03f42e4807e80731cbc01c817284bb05ac17782fb0f2902c617780b084731a0428a400b8472002a008c0110521090e121800a84b714f400540dd81ba002a12bc539001509562b7800a84a70b9c005424d8a82002a122c49f0015025e04b800a84832fcc005423f9e0e002a01dc03b001508f65d8800a80c700440314237849a002a11ac2df00150816102800a836306c4005423193d2002a116cbc9001507ee0fd800a845708d400541f783ee002a110c3090015087e1d0800a838b0714005420fa14a002a105c6090015081e15d800a82e305c400541ef83de002a101c2c9001507fe18b800a801f003c005406980d2002a0fec39b001507ce730800a83e311a400541818302002a08fc11f001505260a4800a83d7133c00541e788be002a0eec5b900150756288800a83a7004487a41d1847a002a0e6cadb0015070e133800a837f42dc00541bb8aa2002a0dcc011113506de300800a835f3ba400541ad9c4a002a0d5d0cf001506a6853800a821b043400541a79e86002a0abc1570015069662d800a834700447ca41a19d12002a0cece8b0015066e65f800a833330740054193973a002a0c7cbb70015062e577800a80f301e4005407780ee002a039c07300150626502800a830b0b4c0054183859e002a0b5c2a10015058e1c1800a82bb0e14005415986f6002a0aac1ad001505460d0800a8297069c00541418356002a09fc19d0015032e189800a81930c64005409f8016162403b900d0a1a132421c8872806f00443d1891711962a7c53b8ac501fa029c000832f09f6177c7568e1b0466027c5288edb01862afc4328e6b07f212cc25785351bfa00dc5e940c38f46245c54f8edb14a23ab470d823309f6177c53b88cb00020cbc1d78cab111e090204fc011122e2a7c7568e1b046613ec2ef8a7711962b14000832f132e030c0df914b111e007430e89f711320dd204ac00b06660bec4dd401381fa17240538f991626032404f8917123a245456282130a9a206c47b8a0919421bfc009899512b227140e08a512296223c1d68b611daa20bc14d8094802703f42e488430466232c53b80a70e76030c528836f01da)))) (q (q (ReplayFast.packedGroup 6 0x7b408288e70bce0db4416885d1052247c4248915141223e400983ad157e005c4a089c7015e065200bc013026a238c6db40058cf21e6c28682210481000e0028001065e000c6508beb1392007403082131626041448b891d11ce2a7c47c88f701a61a4c69981b9105222d440e904d002e12ac52389d6803b004c65e4017803e037c4e7400380261bfc4a38029000626ac2bc8008800700a400989470dfe0014017831113362c4c48b89151196005c4dc8afb0aee02342808001065e3e1c71786171892299c1d78089088a000c09488b7091600742f1806c802f001401780010a1a15f40f980eb002e176c02980c104f900be0148013128e001465e8b13122a2bec0178aff137100be0148005002632f4589891700b615f4286854d11962744017888f2296272440a88b313ee1974032895f01da07042f28a6b1032110c07b8507080a16ca02dc50d0002056400987c502d615c40f9827d02be0844181835314c61302014c013000a00a44dc805b1356018c188899b0026251c4e885770f42245c53b8a9f226e2b544e48e3f0079018e02d8013128e00a44dc8577000201d40ac807b0bb6017c1858c2318220e941a580b680b727440028013128e00a44dc85770f42000402d899b107a0bec48b8a9f06220ccc02f821704961f146a18835139237fc71f806310520dbc40c406385f6147c48b8a9f000205ac6ff8e3f0bd603c477183a5069a058c13e405b85f61f140b581590176097412a8f0d047100a600980010f8a00140b5830500520c44096833d0276058c10882130472176c163805b0222287405840298026251c03189ab0af21e8448b8a9f00021f140b5815900ea016c2ed87cf0e5e00a40964063860a004c000806301fe0ccc2be833d03ca194c02e8f5080c700043e2816b02b201d403b80f500b61cbc1df80270053057c108830304723df200fca5105b9005e0028013020e0c4400087c502d6084c421872f06ae094c4978f731e1a0432008cca103da005c100400989f6177c000832f0f4201cc2de8bbf122e0dbc1b68a77153e232c70c87cf0966007c40988b910a637f42018028800b00145f58ca1001200440ec801300de41a448c891711ce29dc54f87d11fbe01ac031810508421a940698b19022a396a002c00900220764009800502561e8448b891d122a239c53b8a9f11ee282457d894713723f544d584f9226e01ec2f3808f027235144cd809f01a20db4416882910ba339c3da88e3087e271203dc9ab0f42245c54f8a77226e13e448a891d11ee000419787cf0b7a08a40d1883d14ce022a002c6ff001200440098001065e251c7ea89ab0f4615e448b8a77153e232c03d85df09f638640398e1b0f9e3674145805706da12cc00f88130186086c45c8853157e00142458dfc80f700240098fd50f46245c54f8947002226ac2bc80010f8a05ac182807b01a21f3c1ab85db00b6085c19e8239012e02c203dc13b000101ae0318013017215e44a080fb1285018e009893d131e269403189a68013004400983c9135601ac095800917d63284000832f0f42034448b88e7153e23e40f685e90bce01ea004c00100ea1f14009801100d604ac4d580cb079205ac03980cf00be02a413680090606057a039c7a1122e2a7c2ef80730f9d01ae1e48011135601ac03f8013146101fe5f58ca100020cbc3d18919122e17a42f388e7153e23e43e8807b8372034c11289c5138e37542af406b802226ac009806b00ee177c518891880ef000403a87c50026016c51885db123101d63e283bd042e087a035c01113560f24009806b00e615e44a3407389f6177c000832f0f4216f45df8917046612cc06b406b80021cbc096815902960a0c87040178bca178c34a80d303a605a40b3883b0a0216a438589b6802300ec008801703b201ac5f5851f002601bc8348919122e247448a88e7153e23dc3e881051fbe34cc069869503a605940b4883b01de14040f1406b8076004400b8013128e26e47ea857712321e8c06885db122a0d5c57d8aff00021f140b582fb0176326c11180e9025d00ee00081590196096c0b5819b03ce09f2008c011099a005c009800102d608ac0f58a3100d500464e48001002e004c51889190bb61e8c48b8a9f0fa20d5c01d810511ce143428f81d900e6178c0084073953e1f441ab85db00021f142a681d902d6016c0399147042e196c60a8099012e0d84058403b8f8a14340b580cb045607ac103803704a6003c11a803b0a7e12542b0841a80cb24643d185db122e01942a14073953e1f4408288e70d2a034c69981d31026142c0b488d08023004420e8d9880d724642ed80698afa08d201bc1e70361005e009801713a2272401b8f550f420116022891480c70c3c07d403780260764000816b146203ec4cd80cb040e066c2be817e805f18741dd87f8802f328439781d9002600044e889c9002e3f5407d899a802f0bec3e2816b02b2032c11581eb03ce06c412983c3049a03e4497802d085a32c2009c16d016a005c01b816f00021b7c017867100d203f404a801302d607d448b8a9f0e5e1f3c2ed87d106ae018c6d7810501aa26e44cd89ab1ee2049c4eb836d0fee1d9401e40698d521aac21a8155034209b4013806381c201cc0ad811a806f018c3428013012a03f400b81f5122e248440f8a9f0b92266c4d58f71137200dc43a8eb71db6) (ReplayFast.packedGroup 6 0x3dc44d58ee300d1008e009800102d6263c4cc893b132215ec89b8093032a06f442a87d115020d5c02f8e448043003400082ef000605ac23d809102b20f2400a8013029200b400987a3123e212448a8afb123a206c48b8a9f14ee000c00089d71372257c4d5905f128e3654602857b226e320c2088195037a20a430988551232120454085db049e391441c805500ae07140108810802b000c3d1800d002a00740118013008900760098001005e00740838157004a0c2c098826d0342009c0708008803b1f140b58141023e067c3a28daf0616068407081ab045a451c00e402f80021f14338801302d609740178107004a00cc01ac15d00f20912019c6711b5e07fc01386c504b100be020872f023d0056001800d0046004c3d1891515f6048c00a402d801a00fc001401580021f14001801504ae1cbc3a28daf123201ac07085db0141008e00087c5002605ac7c4800503d2067c0ab81bf0432073c0838171006605642748c1102120712006c003002600040b5800d2072413401183a51ee2184c05d89b902b2185c177818901c200b4023830b08ce03a2016c33300b9008e00687a3122e2a7c0018001065e40e41d28f710792066401a802f00a626ac70d8ead005a008c0d140538006020c029403580020bbc00981590312038401a8b99008e06b4074826d004e0d24088400d8f46245457d8003002600040b5800d01762f1c09180318f8a05ac18581bf043203ac0e4806d033206847b9400d8dfe1e8c48b80030d0a00c4032800d153e29dc009899b1356054c76d85df1c363ab41238d9c80cb00c41e4800d00a326ac009815300a100360068002806315343d18921103e247c42480030062147c033801313a2251c4cd81531ee22b540328e08806300c44d5406d8ce61d1429d40678002019c001406b83421f140b58193069a03848a84069906a27dc0de891918e2179c1fe4065802600040b58ae901560d5c02fc0550489017617782fb04ba3c9433a823a80a714342be81f301b500960128155033901463d18917153e29dc000832f0bbe13ec70d80bd1232367414580398966068a018c081000500be48e88f70026250c0eb8944805b13ec2bc8358802f19e403a87c502d6005412b805f1ede09b407283028007000c0b640118026000417d833300ba44b42a24003802600bc0a987a1122e2a7c00181ed0166004c01781530f42245c54f800320ce0d5c008800105de002c01783c91356004c01781530f42245c0018a9f03da419c0828001065e179c0dc805313910026177816b228e02a41e64003802600bc0a986ff001200440098003005e054c3d08917153e00040b58017020e00c406887cf06ae00b41858425030500b62ed80010f8a05ac016805f042e451c1b0821c805b00043e28013079a00b41eb8b991b9e0c740d2814e8063004400b8013020e0c44001867900021f140b5872f0072373c08980e70062210c1ab8f7306ee3044108830b0162060c0d98117036900c639785db0062148c185831d0342304200bc0010026000c01781530f42245c54f807504ae1cbc3e785db00be00560ac87c5061608646088c2306960be41814011802600bc0a987a1122e23e454f88e7122a076400b806503da005400885df018d0056009802f02a61e8448b8a9f00ca419c0f68051002e272465081d911ce04843d08917153e239c0f68ca10bce419c082801300de245450488f900a6005409e4065802600bc0a987a1002e245457d81230002000c03186790f8a00bc00981530f42245c54f816b0616019406887cf06ae176c05883771ff6017c10b914706c20262032c0010006018c18587c500a2004c037816b0e5e00e46e7803110860d5c7b98377042209b405840638cf205ac09f81cb024901460098003005e054c3d0891711ce2a7c000832f079226ac0658073019e00dc83381ed020a179c0dc822f00a22722029c7a1122e2a7c833822f11ce014675889d6806f000403a82570e5e1f3c018c5db00bd005e009802f02a61e8448b8a9f006207b405980168063004c01781530dfe00c4004c009135500c600180010f8a004c018402f806e01440328051005e32840018013197a24642ed82ec80a300dc028803b03c10146001800100a6014400140538a1a05ac0ac80cb045607ac0fe8183001e10b422a841b097601a201bc02f002600040b58037197a1e8c48b8053020e27240d789d680a700bc0098037197a328448c8003026e176c17d800105de164402981f30cfa09f40a88d4119ea062c0548dea806f000c0178001006e03fc0098ca100de24642ed82fb00020bbc63b8613079a43542c88652806f0bec0b58159019608ac0f58037049a0d2416d402f800600040b587c5000a00bc0318065802632f402287a280c700bc000816b00061f14002801300b60186022828880b719e43e2816b02b2032c11581eb030200dc12d82410c0608d4126853f092a03cc366841a805f000400186790026007c0178cbd0f46245c54f87d106ae065c00087c5002605ac083810d1e1a3054163872d063a0752017c2fb000600040b587c5000a19e4009833300ba017c7fd80a3042e025c081800f092500a60c08256803f19e412e82fb02d61cbc01c82571b9e039c00e83c3077e06840be8026803b1f1401683d915820c740ee40178322000a00ac015194203443d08917153e)) (q (ReplayFast.packedGroup 5 0x26e400b801510ea004c002800f001232f40a48c710792000419780110f4a245c54f8a77226e06e411280130012003c0a48005197a1e9448a801109f22bec54d857b122e2a7c53b91370006247c4248a0911f20f24359894712be275c0478c83082206546fc885515023914056805703b6001c02587f30e11005600082ef0006002400786710dbe05ac397808501ba1aaa008c9ab001b0034007c00502de000a002c005001a00040a08009023e063c26381a900aa004c0a4819912f22454504891714ee06840ec842b001e05dc12182ef1c32046400a400f80020504004811f031e131c0d4816b03f6000c36f819f0405003601f8008800b002400980051942003c0a989ab001a07e4638810b004204144eb899b06da23f40c8803d1371003600789ab0026054c00280010196013448b8a9f03da177c177800c801f004c01d800f00c2002400186df000214342bf84511e821e24024400f807603fc63b86130b220042002c0030012004c0008063000a054c4d5804d122e29dc54f800f003e3ab42ef8d9d0d1e05ec027401f922a2bec48b8a9f0026002400080630f8a05ac02c830b003e184c05885db066e09b43e781a100d608440a5872f1c0e3dca00fcaf70b7d003e009815300020cbc1e4800f003738642ef8e1b0f9e36740808038801f00241858036800b002400087c5002605ac002800f00c2000402d8008801f00040b580090f8a001403180710026007c014801b051203a4007891721822a7c65787cf0bb602c2010cca10026054c0378979021631c448b85df031a17941b68a9f026626a200ac01300de0024359893d131e26a44d0846111fa20f46548179157e00ac14c86da801b00040ac801302d6062c0c18b9901b900260b6800d0006008400a808713560504012800909f6177c26680030dbe004c0008c5f1faa0d440d44009804200940068003010e05044d580150026000417780270012176c19b833b034206a4121805500fa25e420e8b0080130004177814100061b7c009816b005a06840d48b99228e064c00480a91cea1e3c0e38be90d5900b600082ef00061b7c21a8231044e01f43c7867501d212f41ec4027801a000c36f800103de04b401880bb045900960018087001a004c1304021801a000c00a80210086021a010c00d00061b7c009800102d600d40ff4015801a000c0008199010d003604e800382da003400181430002004c0cc8cbc801b0054006802d00a203143d18917153e275c06f81df037a38f2006c021001a000c000816b05de11ec00a80130f46247c4248149122a245c54f8a77007e31dc01189b9107a187c4eb88fd00261e8c001800d0292) (q (ReplayFast.packedGroup 2 0x42ef80190f9d00060098005000e0c44004800f02921e9448f8849122a2bec48b8a9f14ee0044006800102d60bbc23d89b90af6007427c8a9b0046275c005886506ae368a003c013000a003c0048cbd079200440a48001065e1e9448b8a77153e006c0098005001e002465e800102b200440b582ef08f6) (ReplayFast.packedGroup 1 0x1c605b400480030dbe004c002800f029219c4008800706221e9448b8a77153e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h27 h56 h58 h59 h61 h63 h64 h91 h100 h112 h120 h122 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3303,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1004,Z1640,Z2365⟩,⟨⟨(R Z472 u66 66),Z3569,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1194,(R u100 Z1851 100),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z650 6),Z3823,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1387,(R u57 Z2076 57),Z2704⟩,⟨⟨(R u65 Z834 65),Z4081,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1511,Z2252,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3341,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1057,Z1710,(R u63 Z2401 63)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3615,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u121 Z1249 121),(R Z1900 u69 69),Z2579⟩,⟨⟨(R u7 Z691 7),Z3864,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1419,Z2121,Z2745⟩,⟨⟨Z876,Z4113,Z876,Z876⟩,Z1531,(R u112 Z2268 112),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3415,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1099 70),Z1763,(R u112 Z2469 112)⟩,⟨⟨Z567,Z3710,Z567,Z567⟩,Z1298,(R u70 Z1946 70),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z730 71),Z4025,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,Z2161,(R Z2777 u56 56)⟩,⟨⟨(R u27 Z907 27),(R (R Z4136 u56 56) u120 120),(R u27 Z907 27),(R u27 Z907 27)⟩,(R (R Z1582 u91 91) u127 127),Z2309,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z440,Z3501,Z440,Z440⟩,(R u71 Z1142 71),(R u100 Z1830 100),(R u57 Z2496 57)⟩,⟨⟨Z616,Z3763,Z616,Z616⟩,(R (R u27 Z1345 27) u59 59),(R u71 Z1994 71),Z2649⟩,⟨⟨(R Z786 u72 72),Z4045,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1488,Z2204,Z2819⟩,⟨⟨Z975,Z4165,Z975,Z975⟩,Z1620,Z2336,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,Z1661,(R u112 Z2369 112)⟩,⟨⟨Z478,Z3575,Z478,Z478⟩,(R (R Z1214 u72 72) u120 120),(R Z1874 u5 5),Z2547⟩,⟨⟨(R u70 Z664 70),Z3835,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1391,(R u57 Z2083 57),(R Z2724 u61 61)⟩,⟨⟨Z847,(R (R Z4086 u56 56) u120 120),Z847,Z847⟩,Z1516,(R u112 Z2256 112),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3372,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1069 6),(R u100 Z1721 100),(R u112 Z2412 112)⟩,⟨⟨Z528,Z3623,Z528,Z528⟩,(R u121 Z1261 121),Z1905,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3874,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1423 u91 91),Z2128,Z2750⟩,⟨⟨Z884,Z4118,Z884,Z884⟩,(R u63 Z1538 63),Z2281,(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3437,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1105,(R u100 Z1774 100),(R u112 Z2475 112)⟩,⟨⟨Z576,Z3719,Z576,Z576⟩,Z1309,(R u70 Z1951 70),Z2629⟩,⟨⟨Z745,Z4029,Z745,Z745⟩,Z1471,(R Z2168 u122 122),Z2787⟩,⟨⟨Z925,(R (R Z4149 u56 56) u120 120),Z925,Z925⟩,Z1587,Z2316,(R Z3155 u127 127)⟩⟩,⟨⟨⟨Z450,Z3515,Z450,Z450⟩,(R u71 Z1150 71),(R u100 Z1834 100),(R u57 Z2503 57)⟩,⟨⟨Z625,Z3778,Z625,Z625⟩,Z1375,(R u71 Z2002 71),Z2675⟩,⟨⟨(R u1 Z800 1),Z4052,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1493,Z2219,(R u63 Z2824 63)⟩,⟨Z981,Z1626,Z2348,(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3321,Z141,Z141⟩,Z1039,(R u65 Z1676 65),Z2380⟩,⟨⟨(R u27 Z490 27),Z3591,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 Z1223 57),Z1880,Z2557⟩,⟨⟨(R u70 Z673 70),Z3841,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1395,(R u121 Z2098 121),Z2728⟩,⟨⟨Z858,Z4092,Z858,Z858⟩,Z1520,(R u112 (R u100 Z2260 100) 112),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3378,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1076 6),Z1727,Z2421⟩,⟨⟨Z554,Z3645,Z554,Z554⟩,Z1274,(R u6 Z1923 6),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3879,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1450 u61 61),(R Z2140 u58 58),Z2758⟩,⟨⟨(R Z894 u66 66),Z4123,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u63 Z1544 63),(R Z2299 u61 61),Z3097⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3445,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1120 7),(R u100 Z1780 100),(R u112 Z2483 112)⟩,⟨⟨Z580,Z3733,Z580,Z580⟩,(R Z1319 u122 122),(R u7 Z1973 7),Z2639⟩,⟨⟨(R u112 Z769 112),Z4035,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1478,Z2175,(R Z2800 u120 120)⟩,⟨⟨(R (R Z945 u67 67) u91 91),(R (R Z4154 u56 56) u120 120),(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1610 u64 64),Z2324,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z457,Z3524,Z457,Z457⟩,(R u71 Z1156 71),(R u100 Z1840 100),(R u121 Z2516 121)⟩,⟨⟨Z633,Z3784,Z633,Z633⟩,(R u27 Z1379 27),(R u100 Z2038 100),Z2682⟩,⟨⟨(R u1 Z808 1),Z4057,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,Z2223,(R (R Z2853 u120 120) u127 127)⟩,⟨Z991,Z1632,(R u112 Z2356 112),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3333,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1048,(R u65 Z1684 65),Z2395⟩,⟨⟨Z504,Z3599,Z504,Z504⟩,(R u57 (R u27 Z1231 27) 57),Z1889,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3860,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,(R u121 Z2106 121),Z2736⟩,⟨⟨(R Z868 u2 2),Z4097,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1526,(R u100 Z2264 100),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3385,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1091 70),Z1736,(R u112 Z2464 112)⟩,⟨⟨Z561,Z3670,Z561,Z561⟩,(R Z1291 u58 58),(R u70 Z1938 70),Z2607⟩,⟨⟨(R u71 Z723 71),Z4018,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1454 u61 61),Z2147,Z2762⟩,⟨⟨Z898,(R (R Z4128 u56 56) u120 120),Z898,Z898⟩,(R u63 (R u27 Z1552 27) 63),Z2304,(R Z3102 u122 122)⟩⟩,⟨⟨⟨Z431,Z3472,Z431,Z431⟩,(R u7 Z1127 7),(R Z1798 u67 67),(R u112 Z2487 112)⟩,⟨⟨Z609,Z3746,Z609,Z609⟩,(R u27 Z1325 27),(R u7 Z1978 7),Z2644⟩,⟨⟨Z777,Z4041,Z777,Z777⟩,Z1482,(R Z2193 u59 59),Z2804⟩,⟨⟨Z951,Z4159,Z951,Z951⟩,Z1616,Z2328,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z466,Z3563,Z466,Z466⟩,(R (R Z1186 u8 8) u56 56),(R u100 Z1847 100),(R u121 Z2525 121)⟩,⟨⟨(R u6 Z642 6),Z3803,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1383 27),(R u57 Z2067 57),(R u100 Z2689 100)⟩,⟨⟨(R u65 Z826 65),Z4061,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1506,Z2239,(R u57 Z2926 57)⟩,⟨Z1000,Z1636,Z2360,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u112 Z3306 112),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1019,(R u1 Z1647 1),(R u112 Z2366 112)⟩,⟨⟨(R Z473 u66 66),Z3570,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1200,Z1852,Z2537⟩,⟨⟨(R u6 Z651 6),Z3824,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1388,(R u57 Z2078 57),Z2713⟩,⟨⟨(R u65 Z837 65),Z4083,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1512,Z2253,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3351,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1060 6),(R (R Z1715 u2 2) u36 36),(R Z2404 u48 48)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3616,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u121 Z1251 121),(R Z1901 u69 69),Z2580⟩,⟨⟨(R u7 Z694 7),Z3866,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1420,Z2122,Z2747⟩,⟨⟨Z878,Z4114,Z878,Z878⟩,Z1533,(R u100 Z2269 100),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3417,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),(R (R Z1768 u3 3) u36 36),(R u112 Z2470 112)⟩,⟨⟨Z569,Z3713,Z569,Z569⟩,Z1303,(R u70 Z1947 70),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z732 71),Z4026,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1465,(R Z2164 u122 122),Z2784⟩,⟨⟨(R u27 Z913 27),Z4138,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1583 u91 91) u127 127),Z2311,(R u121 Z3148 121)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3505,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1144 71),(R u100 Z1831 100),(R u57 Z2497 57)⟩,⟨⟨Z618,Z3771,Z618,Z618⟩,(R (R u27 Z1346 27) u59 59),(R u71 Z1997 71),Z2651⟩,⟨⟨Z792,Z4046,Z792,Z792⟩,Z1490,Z2214,(R u63 Z2820 63)⟩,⟨Z976,Z1621,Z2337,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3318,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,(R u65 Z1670 65),(R u112 Z2371 112)⟩,⟨⟨(R u27 Z480 27),Z3577,(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1215 u72 72) u120 120),(R Z1875 u5 5),Z2548⟩,⟨⟨(R u70 Z667 70),Z3837,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1392,Z2086,(R Z2725 u61 61)⟩,⟨⟨Z849,Z4087,Z849,Z849⟩,Z1517,(R u100 Z2257 100),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3373,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1071 6),(R u100 Z1722 100),(R u112 Z2413 112)⟩,⟨⟨Z550,Z3633,Z550,Z550⟩,(R Z1263 u91 91),(R u6 Z1912 6),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3875,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1425 u91 91),Z2130,Z2751⟩,⟨⟨Z886,(R (R Z4119 u56 56) u120 120),Z886,Z886⟩,(R u27 Z1540 27),Z2283,Z3083⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3439,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1110,(R u100 Z1775 100),(R u112 Z2477 112)⟩,⟨⟨Z577,Z3722,Z577,Z577⟩,Z1312,Z1952,Z2630⟩,⟨⟨Z751,Z4030,Z751,Z751⟩,Z1475,(R Z2169 u122 122),Z2788⟩,⟨⟨Z928,Z4150,Z928,Z928⟩,Z1589,Z2317,Z3158⟩⟩,⟨⟨⟨Z451,Z3517,Z451,Z451⟩,(R u71 Z1152 71),(R u100 Z1836 100),(R u57 Z2505 57)⟩,⟨⟨(R Z627 u69 69),Z3780,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1376 27),(R u71 Z2003 71),(R u100 Z2676 100)⟩,⟨⟨(R u1 Z802 1),Z4053,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1494,Z2220,(R Z2829 u56 56)⟩,⟨Z985,Z1627,(R Z2351 u48 48),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3327,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,Z1041,(R u65 Z1679 65),Z2382⟩,⟨⟨(R u27 Z493 27),Z3593,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 Z1225 57),Z1883,(R Z2562 u58 58)⟩,⟨⟨(R u70 Z674 70),Z3854,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1412,(R u121 Z2100 121),Z2729⟩,⟨⟨Z860,Z4093,Z860,Z860⟩,Z1522,(R u112 Z2261 112),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3380,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1077 6),(R u100 Z1730 100),(R Z2434 u127 127)⟩,⟨⟨Z555,Z3651,Z555,Z555⟩,Z1275,(R u6 Z1924 6),Z2594⟩,⟨⟨(R u71 Z714 71),Z3881,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1451 u61 61),(R Z2141 u58 58),Z2759⟩,⟨⟨(R Z895 u66 66),Z4125,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u63 (R u27 Z1547 27) 63),(R Z2301 u61 61),(R Z3099 u122 122)⟩⟩,⟨⟨⟨Z417,Z3446,Z417,Z417⟩,(R u7 Z1122 7),Z1784,(R u112 Z2484 112)⟩,⟨⟨(R Z601 u5 5),Z3735,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R u7 Z1974 7),Z2641⟩,⟨⟨Z771,Z4037,Z771,Z771⟩,Z1479,Z2177,(R Z2801 u120 120)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4155,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1612 u64 64),Z2325,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z459,Z3545,Z459,Z459⟩,Z1158,(R u100 Z1841 100),(R u121 Z2519 121)⟩,⟨⟨(R u6 Z635 6),Z3786,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1380 27),(R u112 (R u100 Z2042 100) 112),(R u100 Z2683 100)⟩,⟨⟨(R u1 Z811 1),Z4058,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,Z2226,(R (R Z2854 u120 120) u127 127)⟩,⟨Z992,Z1633,(R u112 Z2357 112),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3335,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1051 u69 69),Z1687,(R u63 Z2396 63)⟩,⟨⟨Z507,Z3602,Z507,Z507⟩,(R u57 (R u27 Z1232 27) 57),Z1890,(R Z2567 u58 58)⟩,⟨⟨Z682,Z3861,Z682,Z682⟩,Z1416,(R u121 Z2107 121),Z2738⟩,⟨⟨Z872,(R (R Z4098 u56 56) u120 120),Z872,Z872⟩,Z1528,Z2265,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3386,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1093 70),(R Z1744 u66 66),(R u112 Z2466 112)⟩,⟨⟨Z563,Z3703,Z563,Z563⟩,(R Z1292 u58 58),(R u70 Z1940 70),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z726 71),Z4019,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,Z2150,Z2770⟩,⟨⟨(R u27 Z900 27),Z4129,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u63 (R u27 Z1553 27) 63),Z2305,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z433,Z3488,Z433,Z433⟩,(R u7 Z1129 7),(R u100 Z1826 100),Z2488⟩,⟨⟨Z610,Z3749,Z610,Z610⟩,(R u27 Z1334 27),(R u71 Z1988 71),Z2645⟩,⟨⟨(R u112 Z778 112),Z4042,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1485,(R Z2194 u59 59),(R Z2805 u120 120)⟩,⟨⟨Z961,Z4160,Z961,Z961⟩,Z1617,Z2329,Z3186⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3564,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1187 u8 8) u56 56),(R u100 Z1848 100),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z644 6),Z3805,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1384 27),(R u57 Z2070 57),(R u100 Z2693 100)⟩,⟨⟨(R u65 Z828 65),Z4077,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1508,(R (R Z2248 u36 36) u48 48),(R u57 Z2927 57)⟩,⟨Z1001,Z1637,Z2361,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u112 Z3309 112),(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1025 u5 5),(R u1 Z1653 1),(R u112 Z2367 112)⟩,⟨⟨Z474,Z3572,Z474,Z474⟩,(R (R Z1212 u72 72) u120 120),Z1860,Z2541⟩,⟨⟨(R u6 Z653 6),Z3830,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1389,(R u57 Z2080 57),(R Z2721 u61 61)⟩,⟨⟨Z840,Z4084,Z840,Z840⟩,Z1513,(R u112 (R u100 Z2254 100) 112),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3352,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1065 6),(R (R Z1716 u2 2) u36 36),(R u112 Z2409 112)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3619,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u121 Z1252 121),(R Z1902 u69 69),Z2583⟩,⟨⟨(R u7 Z695 7),Z3868,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1421,Z2124,Z2748⟩,⟨⟨Z880,Z4116,Z880,Z880⟩,Z1534,Z2276,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3425,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1102 70),(R (R Z1769 u3 3) u36 36),(R u112 Z2471 112)⟩,⟨⟨Z570,Z3716,Z570,Z570⟩,Z1306,(R u70 Z1949 70),Z2625⟩,⟨⟨Z735,Z4027,Z735,Z735⟩,Z1466,(R Z2166 u122 122),Z2785⟩,⟨⟨(R u27 Z916 27),Z4147,(R u27 Z916 27),(R u27 Z916 27)⟩,(R (R Z1585 u91 91) u127 127),Z2313,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3509,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1146 71),(R u100 Z1832 100),(R u57 Z2499 57)⟩,⟨⟨Z619,Z3775,Z619,Z619⟩,(R (R u27 Z1347 27) u59 59),(R u71 Z1999 71),Z2656⟩,⟨⟨(R u1 Z795 1),Z4049,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,Z2217,(R u63 Z2821 63)⟩,⟨Z977,Z1623,Z2339,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3319,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1035,(R u65 Z1673 65),Z2372⟩,⟨⟨Z481,Z3578,Z481,Z481⟩,Z1216,(R Z1876 u5 5),Z2551⟩,⟨⟨(R u70 Z668 70),Z3839,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1393,(R u121 Z2093 121),(R Z2726 u61 61)⟩,⟨⟨Z854,Z4088,Z854,Z854⟩,Z1518,(R u100 Z2258 100),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3375,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1073 6),Z1724,(R u112 Z2415 112)⟩,⟨⟨Z552,Z3635,Z552,Z552⟩,Z1269,(R u6 Z1914 6),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3876,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1426 u91 91),Z2132,Z2752⟩,⟨⟨Z889,Z4120,Z889,Z889⟩,(R u63 (R u27 Z1541 27) 63),Z2289,Z3087⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3441,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1116 7),(R u100 Z1777 100),(R u112 Z2481 112)⟩,⟨⟨Z578,Z3724,Z578,Z578⟩,(R Z1317 u122 122),Z1958,Z2637⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4032,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1476,Z2170,Z2796⟩,⟨⟨Z931,Z4151,Z931,Z931⟩,Z1601,Z2320,Z3178⟩⟩,⟨⟨⟨Z453,Z3519,Z453,Z453⟩,(R u71 Z1153 71),(R u100 Z1837 100),(R u57 Z2506 57)⟩,⟨⟨(R Z628 u69 69),Z3782,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1377 27),(R u71 Z2004 71),Z2677⟩,⟨⟨(R u1 Z804 1),Z4054,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,Z2221,Z2844⟩,⟨Z986,Z1628,(R Z2353 u48 48),Z3208⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3328,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,Z1043,(R u65 Z1681 65),Z2393⟩,⟨⟨(R Z496 u3 3),Z3596,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1226 57),Z1884,(R Z2563 u58 58)⟩,⟨⟨(R u70 Z676 70),Z3858,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,(R u121 Z2102 121),Z2730⟩,⟨⟨Z863,Z4095,Z863,Z863⟩,Z1523,(R u112 Z2262 112),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3382,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1086 70),(R u100 Z1731 100),(R u112 Z2462 112)⟩,⟨⟨Z556,Z3661,Z556,Z556⟩,Z1277,(R u6 Z1925 6),Z2597⟩,⟨⟨(R u71 Z720 71),Z4015,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1452 u61 61),(R Z2142 u58 58),Z2760⟩,⟨⟨(R Z896 u66 66),Z4126,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u63 Z1549 63),(R Z2302 u61 61),(R Z3100 u122 122)⟩⟩,⟨⟨⟨Z421,Z3469,Z421,Z421⟩,(R u7 Z1124 7),Z1786,(R u112 Z2485 112)⟩,⟨⟨(R Z602 u5 5),Z3737,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R u7 Z1976 7),Z2642⟩,⟨⟨(R u112 Z772 112),Z4038,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1480,Z2183,(R Z2802 u120 120)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4156,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1613 u64 64),Z2326,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z460,Z3546,Z460,Z460⟩,Z1168,(R u100 Z1842 100),(R u121 Z2522 121)⟩,⟨⟨(R u6 Z638 6),Z3787,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1381 27),(R u112 (R u100 Z2048 100) 112),(R u100 Z2687 100)⟩,⟨⟨(R u65 Z821 65),(R (R Z4059 u56 56) u120 120),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1502,Z2227,(R (R Z2856 u120 120) u127 127)⟩,⟨Z998,Z1634,(R u112 Z2358 112),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3337,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1053 u69 69),Z1693,(R u63 Z2398 63)⟩,⟨⟨Z513,Z3613,Z513,Z513⟩,(R u57 Z1234 57),Z1892,Z2568⟩,⟨⟨Z686,Z3862,Z686,Z686⟩,Z1417,(R u121 Z2109 121),Z2739⟩,⟨⟨Z873,Z4099,Z873,Z873⟩,Z1529,(R u112 (R u100 Z2266 100) 112),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3388,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1095 70),Z1746,(R u112 Z2467 112)⟩,⟨⟨Z564,Z3707,Z564,Z564⟩,(R Z1293 u58 58),(R u70 Z1941 70),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z727 71),Z4021,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,Z2152,Z2771⟩,⟨⟨Z902,Z4130,Z902,Z902⟩,Z1562,Z2306,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z434,Z3491,Z434,Z434⟩,(R u7 Z1130 7),(R u100 Z1827 100),(R u57 Z2490 57)⟩,⟨⟨Z612,Z3756,Z612,Z612⟩,(R u27 Z1336 27),(R u71 Z1991 71),Z2646⟩,⟨⟨(R u112 Z781 112),Z4043,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1486,(R Z2196 u59 59),Z2806⟩,⟨⟨Z964,(R (R Z4162 u56 56) u120 120),Z964,Z964⟩,Z1618,Z2334,Z3192⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3566,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1190,(R u100 Z1849 100),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z647 6),Z3816,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1385 27),(R u57 Z2072 57),(R Z2695 u120 120)⟩,⟨⟨(R u65 Z830 65),Z4079,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,(R u112 Z2250 112),(R u57 Z2928 57)⟩,⟨Z1002,Z1638,Z2362,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3312 u120 120) u127 127),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1027 u5 5),(R u1 Z1659 1),(R u112 Z2368 112)⟩,⟨⟨(R u27 Z477 27),Z3574,(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R Z1213 u72 72) u120 120),Z1866,Z2545⟩,⟨⟨(R u70 Z661 70),Z3833,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1390,(R u57 Z2081 57),(R Z2722 u61 61)⟩,⟨⟨Z845,Z4085,Z845,Z845⟩,Z1514,(R u112 Z2255 112),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3353,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1067 6),(R u100 Z1720 100),(R u112 Z2410 112)⟩,⟨⟨Z527,Z3620,Z527,Z527⟩,(R u121 Z1260 121),(R Z1904 u69 69),Z2586⟩,⟨⟨(R u7 Z697 7),Z3873,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1422 u91 91),Z2126,Z2749⟩,⟨⟨Z882,Z4117,Z882,Z882⟩,(R u27 Z1535 27),Z2280,(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3427,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1103 70),(R u100 Z1773 100),(R u112 Z2473 112)⟩,⟨⟨Z575,Z3718,Z575,Z575⟩,Z1307,(R u70 Z1950 70),Z2627⟩,⟨⟨Z739,(R (R Z4028 u56 56) u120 120),Z739,Z739⟩,Z1468,(R Z2167 u122 122),Z2786⟩,⟨⟨(R Z921 u3 3),Z4148,(R Z921 u3 3),(R Z921 u3 3)⟩,(R (R Z1586 u91 91) u127 127),Z2315,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z448,Z3512,Z448,Z448⟩,(R u71 Z1148 71),(R u100 Z1833 100),(R u57 Z2502 57)⟩,⟨⟨Z622,Z3776,Z622,Z622⟩,(R (R u27 Z1348 27) u59 59),(R u71 Z2000 71),Z2662⟩,⟨⟨(R u1 Z798 1),Z4050,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1492,Z2218,(R u63 Z2823 63)⟩,⟨Z978,Z1625,Z2346,(R Z3205 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3320,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1037,(R u65 Z1675 65),Z2374⟩,⟨⟨(R u27 Z484 27),Z3589,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 (R u27 Z1220 27) 57),Z1879,Z2553⟩,⟨⟨(R u70 Z670 70),Z3840,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1394,(R u121 Z2096 121),Z2727⟩,⟨⟨Z856,Z4091,Z856,Z856⟩,Z1519,Z2259,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3376,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1074 6),Z1725,Z2419⟩,⟨⟨Z553,Z3641,Z553,Z553⟩,Z1270,(R u6 Z1915 6),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3877,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,(R Z2138 u58 58),Z2753⟩,⟨⟨(R Z892 u66 66),Z4121,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u63 Z1543 63),(R Z2297 u61 61),Z3096⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3443,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1118 7),(R u100 Z1778 100),(R u112 Z2482 112)⟩,⟨⟨Z579,Z3725,Z579,Z579⟩,(R Z1318 u122 122),(R u7 Z1971 7),Z2638⟩,⟨⟨(R (R Z763 u8 8) u48 48),Z4034,(R (R Z763 u8 8) u48 48),(R (R Z763 u8 8) u48 48)⟩,Z1477,Z2171,Z2797⟩,⟨⟨Z937,Z4153,Z937,Z937⟩,(R Z1609 u64 64),Z2323,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z454,Z3521,Z454,Z454⟩,(R u71 Z1155 71),(R u100 Z1839 100),Z2511⟩,⟨⟨(R Z631 u69 69),Z3783,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1378 27),Z2005,(R u100 Z2681 100)⟩,⟨⟨(R u1 Z806 1),Z4056,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1497,Z2222,Z2845⟩,⟨Z990,Z1629,(R Z2355 u48 48),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3331,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1045,(R u65 Z1682 65),(R u63 Z2394 63)⟩,⟨⟨Z501,Z3598,Z501,Z501⟩,(R u57 (R u27 Z1229 27) 57),Z1886,(R Z2565 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3859,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1414,(R u121 Z2104 121),Z2733⟩,⟨⟨(R Z866 u2 2),Z4096,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1525,(R u100 Z2263 100),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3384,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1089 70),(R u100 Z1733 100),(R u112 Z2463 112)⟩,⟨⟨Z559,Z3663,Z559,Z559⟩,Z1283,(R u70 Z1935 70),Z2601⟩,⟨⟨(R u71 Z721 71),Z4016,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1453 u61 61),(R Z2143 u58 58),Z2761⟩,⟨⟨(R Z897 u66 66),Z4127,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u63 Z1550 63),Z2303,(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z425,Z3470,Z425,Z425⟩,(R u7 Z1126 7),Z1789,(R u112 Z2486 112)⟩,⟨⟨Z607,Z3742,Z607,Z607⟩,(R u27 Z1323 27),(R u7 Z1977 7),Z2643⟩,⟨⟨(R u112 Z775 112),Z4039,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1481,(R Z2191 u59 59),(R Z2803 u120 120)⟩,⟨⟨(R (R Z950 u67 67) u91 91),(R (R Z4158 u56 56) u120 120),(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1614,Z2327,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z463,Z3550,Z463,Z463⟩,Z1174,(R u100 Z1846 100),(R u121 Z2523 121)⟩,⟨⟨(R u6 Z641 6),Z3789,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1382 27),Z2064,Z2688⟩,⟨⟨(R u65 Z824 65),Z4060,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1505,Z2233,(R (R Z2857 u120 120) u127 127)⟩,⟨Z999,Z1635,(R u112 Z2359 112),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3339,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1055 u69 69),Z1701,(R u63 Z2399 63)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3614,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u57 Z1235 57),Z1895,Z2570⟩,⟨⟨(R u7 Z688 7),Z3863,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1418,Z2117,Z2742⟩,⟨⟨Z875,Z4100,Z875,Z875⟩,Z1530,(R u112 (R u100 Z2267 100) 112),Z3052⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3390,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1097 70),Z1760,(R u112 Z2468 112)⟩,⟨⟨Z565,Z3708,Z565,Z565⟩,(R Z1295 u58 58),(R u70 Z1944 70),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z729 71),Z4022,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1460,Z2158,(R Z2776 u56 56)⟩,⟨⟨Z905,Z4133,Z905,Z905⟩,Z1563,Z2307,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z437,Z3495,Z437,Z437⟩,(R u71 Z1139 71),(R u100 Z1828 100),(R u57 Z2493 57)⟩,⟨⟨Z613,Z3757,Z613,Z613⟩,(R (R u27 Z1344 27) u59 59),(R u71 Z1993 71),Z2647⟩,⟨⟨(R u112 Z784 112),(R (R Z4044 u56 56) u120 120),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1487,Z2202,(R u63 Z2817 63)⟩,⟨⟨Z973,(R (R Z4163 u56 56) u120 120),Z973,Z973⟩,Z1619,Z2335,Z3198⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3568,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1191,(R u100 Z1850 100),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z648 6),Z3817,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1386,(R u57 Z2074 57),Z2700⟩,⟨⟨(R u65 Z832 65),Z4080,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1510,(R u100 Z2251 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z1003,Z1639,Z2363,(R u112 Z3302 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
