import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 25233924152) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 15033171973) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341791) (lf 122610379350171)) (node (node (lf 647199) (lf 3260687) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 14362484822) (lf 58827831861283) (lf 58827831861283)) (lf 117111747322053) (lf 140202699579599)) (node (node (lf 118207768879251) (lf 3309887) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783081) (lf 123157785346106) (lf 106114751783081) (lf 106114751783081)) (lf 129206509478091) (lf 1612349146651181094)) (node (node (lf 14832607389) (lf 3457387) (lf 14832607389) (lf 14832607389)) (node (lf 106115288703129) (lf 136354877866086) (lf 106115288703129) (lf 106115288703129)) (lf 15101206729) (lf 15906726117))) (node (node (node (lf 172037) (lf 1711436585126035516) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 1187975) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019871287689374) (lf 68725718556701)) (node (node (lf 401425) (lf 3162395) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 17046839422) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 1585320401323032608)) (node (node (lf 88520954929301) (lf 3424585) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959840787) (lf 16913006716) (lf 3959840787) (lf 3959840787)) (lf 7315529805) (lf 128108608659657)) (node (node (lf 14966595743) (lf 3539315) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051498) (lf 186922681532436) (lf 9298226494919463764140))) (node (node (node (lf 1122313) (lf 17114710206) (lf 1122313) (lf 1122313)) (node (lf 1035920284480454790) (lf 14362402902) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 869299194305052832) (lf 139103322218653)) (node (node (lf 1237139) (lf 3424553) (lf 1237139) (lf 1237139)) (node (lf 12685025453) (lf 98967321215016) (lf 12685025453) (lf 12685025453)) (lf 1646665) (lf 6778806339)) (node (node (lf 102815008792731) (lf 3359063) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 126458065109076) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 15638012073)) (node (node (lf 123705863954585) (lf 3506557) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 14967054551) (lf 16040911055))) (node (node (node (lf 9887797121271134814212) (lf 3482023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222823) (lf 17046757502) (lf 101716705222823) (lf 101716705222823)) (lf 46734143692867) (lf 12913153249393488019486)) (node (node (lf 117108525703317) (lf 3473717) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 109963242962996) (lf 7449600047) (lf 7449600047)) (lf 119310502125705) (lf 13134568224772871192612)) (node (node (lf 6241361947) (lf 3309923) (lf 6241361947) (lf 6241361947)) (node (lf 1396149973103820822) (lf 15705260138) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 14966972615) (lf 130857723322570)) (node (node (lf 3422871587) (lf 11274616837) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 136904298930389) (lf 16040927409)))) (node (node (node (node (lf 1204357) (lf 136904835801273) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 15435874309) (lf 99517145063587) (lf 99517145063587)) (lf 8523341871) (lf 14967070923)) (node (node (lf 1433745) (lf 3522835) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 15033573472) (lf 102816082665643) (lf 102816082665643)) (lf 7822338331541218279556) (lf 9371954918371161194654)) (node (node (lf 963853893275631750) (lf 3391811) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11879686313) (lf 136351925076026) (lf 11879686313) (lf 11879686313)) (lf 129206509461699) (lf 13208364209366475784230)) (node (node (lf 2214846487) (lf 3342701) (lf 2214846487) (lf 2214846487)) (node (lf 136901614280857) (lf 138554169589866) (lf 136901614280857) (lf 136901614280857)) (lf 1745091) (lf 139104127639781))) (node (node (node (lf 1220741) (lf 16980345020) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 11275395112) (lf 56627600613411) (lf 56627600613411)) (lf 106115691421873) (lf 123709890977997)) (node (node (lf 1450129) (lf 3178785) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 12886147096) (lf 7315234859) (lf 7315234859)) (lf 118210990497987) (lf 123709890961617)) (node (node (lf 119309428007061) (lf 3195211) (lf 119309428007061) (lf 119309428007061)) (node (lf 29140480991253) (lf 14631370824) (lf 29140480991253) (lf 29140480991253)) (lf 14027432139) (lf 15638257833)) (node (node (lf 12819095703) (lf 3424633) (lf 12819095703) (lf 12819095703)) (lf 11584834533905444192282) (lf 14564368581) (lf 61030076833839))) (node (node (node (lf 79791760605864921497911300) (lf 3162371) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 15033491552) (lf 31338833174565) (lf 31338833174565)) (lf 5033730115) (lf 8265136760400524181660)) (node (node (lf 46731190509587) (lf 3162411) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906349229) (lf 116559507521576) (lf 15906349229) (lf 15906349229)) (lf 1477224663142154308) (lf 6913024035)) (node (node (lf 120409073885339) (lf 3490135) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366241058964) (lf 139652204838996) (lf 103366241058964) (lf 103366241058964)) (lf 6375989323) (lf 61030211084387)) (node (node (lf 123708011454621) (lf 3408255) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 14430036119) (lf 140203773485287))) (node (node (node (lf 1286277) (lf 3178761) (lf 1286277) (lf 1286277)) (node (lf 128104447385737) (lf 11275477032) (lf 128104447385737) (lf 128104447385737)) (lf 55531042021443) (lf 140202833862875)) (node (node (lf 7822230218758660702340) (lf 3408183) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 123157382692916) (lf 16040468655) (lf 16040468655)) (lf 128107668971721) (lf 128108474179749)) (node (node (lf 4093878293) (lf 3457381) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 125359358771296) (lf 1515577) (lf 1515577)) (lf 1712209) (lf 129758144315562)) (node (node (lf 11208532131) (lf 12482723845) (lf 11208532131) (lf 11208532131)) (lf 139101174472877) (lf 136903762026649) (lf 15906513073)))) (node (node (node (node (lf 1335431) (lf 136904768684216) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 16643981317) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405471) (lf 999920078253801626)) (node (node (lf 1695879) (lf 3277077) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 15436226662) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172896167501956) (lf 1843297)) (node (node (lf 13745439023113) (lf 3227973) (lf 13745439023113) (lf 13745439023113)) (node (lf 434227) (lf 14228652116) (lf 434227) (lf 434227)) (lf 1053955576194228418) (lf 130857454854342)) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (node (lf 136901614182553) (lf 139654889193596) (lf 136901614182553) (lf 136901614182553)) (lf 1761427) (lf 139104127639725))) (node (node (node (lf 73735) (lf 69826438225983) (lf 73735) (lf 73735)) (node (lf 6912532515) (lf 12483354682) (lf 6912532515) (lf 6912532515)) (lf 106115691323553) (lf 139103053766869)) (node (node (lf 1812111379) (lf 3359011) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 14630977560) (lf 4094009381) (lf 4094009381)) (lf 127008023060679) (lf 1013431976714764496)) (node (node (lf 7969822186296669536392) (lf 3244369) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464596172608782372) (lf 128656283091016) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027432133) (lf 16712016101)) (node (node (lf 1318945) (lf 3539321) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 990910679573102740) (lf 69826438291503))) (node (node (node (lf 7379454313395251101828) (lf 3227907) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89462576903014139050622984) (lf 15436144742) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11880144576919061954627) (lf 1826911)) (node (node (lf 46732801155093) (lf 3309867) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 125355600674856) (lf 3288719399) (lf 3288719399)) (lf 1477224663142137864) (lf 1876069)) (node (node (lf 120409073868947) (lf 3277151) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228325415) (lf 126458199326806) (lf 4228325415) (lf 4228325415)) (lf 7449862223) (lf 13355938164705535475786)) (node (node (lf 8265006124671624741008) (lf 1105925) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557187765) (lf 119311441764505) (lf 140203773485231))) (node (node (node (lf 1679517) (lf 3195149) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 12483436602) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042086981) (lf 123710025162911)) (node (node (lf 47830433718291) (lf 3522871) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 136351522422836) (lf 12819226791) (lf 12819226791)) (lf 8560226109437932765320) (lf 127558718357668)) (node (node (lf 10537361557) (lf 3408231) (lf 10537361557) (lf 10537361557)) (node (lf 3825541145) (lf 138553498501216) (lf 3825541145) (lf 3825541145)) (lf 12396644407632502292496) (lf 59930565189709)) (node (node (lf 1351717) (lf 13422362629) (lf 1351717) (lf 1351717)) (lf 7084401006900703232156) (lf 136903761928345) (lf 1071986469257216176)))) (node (node (node (node (lf 1597603) (lf 68726792364093) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 17046683653) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866543) (lf 53332555767837)) (node (node (lf 927837191354318982) (lf 3408153) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 16644186232) (lf 129205167022243) (lf 129205167022243)) (lf 47834058006599) (lf 1585320401457348688)) (node (node (lf 10330428900450345598996) (lf 3227975) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 483379) (lf 15302393956) (lf 483379) (lf 483379)) (lf 6241755211) (lf 1071984270166769830)) (node (node (lf 6375858207) (lf 3391859) (lf 6375858207) (lf 6375858207)) (lf 1116994424494424216) (lf 1744981) (lf 16980484301))) (node (node (node (lf 1122439) (lf 1720444884026638398) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 13422878792) (lf 127004935774371) (lf 127004935774371)) (lf 106115288670369) (lf 123709890928845)) (node (node (lf 10109040946669330530323) (lf 3211559) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 11611234469) (lf 128653061865496) (lf 11611234469) (lf 11611234469)) (lf 7896134315035445444742) (lf 1013431976446263456)) (node (node (lf 10404224882845128286226) (lf 3424597) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608667668) (lf 117661971955796) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480325) (lf 136904835899561)) (node (node (lf 10625756950164884652048) (lf 3391869) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 103366643761306) (lf 188022797295638) (lf 17114718443))) (node (node (node (lf 630789) (lf 3326211) (lf 630789) (lf 630789)) (node (lf 10920724719606218145800) (lf 16644104312) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 13624729795) (lf 69825498701903)) (node (node (lf 99516071190675) (lf 3309873) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 138549740404776) (lf 4228243499) (lf 4228243499)) (lf 110514274869385) (lf 59930162274341)) (node (node (lf 1286173) (lf 3408225) (lf 1286173) (lf 1286173)) (node (lf 4228276247) (lf 139652339056726) (lf 4228276247) (lf 4228276247)) (lf 16040730831) (lf 13355938164155175485482)) (node (node (lf 2885984291) (lf 1089553) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 136903762043081) (lf 16040960233))) (node (node (node (lf 385041) (lf 3326221) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 13422960712) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 112713432342723) (lf 140202699612375)) (node (node (lf 5838659603) (lf 3522875) (lf 5838659603) (lf 5838659603)) (node (lf 1450033) (lf 109963645616186) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 61029808365639)) (node (node (lf 12684894365) (lf 3539303) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119913) (lf 136354743648356) (lf 66524279119913) (lf 66524279119913)) (lf 15101206735) (lf 68726792429645)) (node (node (lf 29140078370853) (lf 14362001413) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 9150562459341049888920) (lf 811059))))) (node (node (node (node (node (lf 286739) (lf 25233924152) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 15033475168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341883) (lf 14832853195)) (node (node (lf 647215) (lf 3293455) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 1785873) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 140202699579551)) (node (node (lf 118208171548823) (lf 3350935) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702697) (lf 125356808634426) (lf 11879702697) (lf 11879702697)) (lf 120410282221763) (lf 13208364209366475784230)) (node (node (lf 8117414157133615939732) (lf 3178861) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184565) (lf 138553901154406) (lf 136902151184565) (lf 136902151184565)) (lf 8265082710607389065360) (lf 16980484331))) (node (node (node (lf 303109) (lf 139104127525053) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 10200743943) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1144019871287591070) (lf 12839366271999003951132)) (node (node (lf 663569) (lf 3195163) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 92369177608216) (lf 3288703019) (lf 3288703019)) (lf 98530627489893313900199942) (lf 123710025179345)) (node (node (lf 119307280507029) (lf 3457353) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482805) (lf 17047224446) (lf 1482805) (lf 1482805)) (lf 6241755205) (lf 128108608659625)) (node (node (lf 10671579287) (lf 3252619) (lf 10671579287) (lf 10671579287)) (lf 11584834534455804051482) (lf 1531274456545656852) (lf 1957999))) (node (node (node (lf 40134926082057) (lf 17114579134) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583082487942) (lf 1785863) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 869299194036617376) (lf 139103053717709)) (node (node (lf 1220629) (lf 3457321) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 102265856147496) (lf 15906250925) (lf 15906250925)) (lf 44535120453701) (lf 6778806307)) (node (node (lf 120407194837147) (lf 3408215) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366442524836) (lf 128657088397396) (lf 103366442524836) (lf 103366442524836)) (lf 6376005711) (lf 136904835670185)) (node (node (lf 123708011454623) (lf 3539325) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860085) (lf 122610110881991) (lf 16040911023))) (node (node (node (lf 1286289) (lf 3514795) (lf 1286289) (lf 1286289)) (node (lf 101716705222821) (lf 10200743953) (lf 101716705222821) (lf 101716705222821)) (lf 55530236715075) (lf 12913288357932668928030)) (node (node (lf 117110136316053) (lf 3506485) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 116560312827956) (lf 11879702699) (lf 11879702699)) (lf 119311039013061) (lf 1603340847750348836)) (node (node (lf 2214830101) (lf 3375461) (lf 2214830101) (lf 2214830101)) (node (lf 1396146674166186006) (lf 16644784248) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 16040714439) (lf 130857723322538)) (node (node (lf 3422904355) (lf 11275378728) (lf 3422904355) (lf 3422904355)) (lf 106115557138605) (lf 123709622493337) (lf 16040730801)))) (node (node (node (node (lf 1335429) (lf 16712007896) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 15436128358) (lf 125905424130211) (lf 125905424130211)) (lf 8523341855) (lf 14967070875)) (node (node (lf 1695889) (lf 3178773) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 15301640209) (lf 129204361732267) (lf 129204361732267)) (lf 8412634141899923931268) (lf 9371954918371161129118)) (node (node (lf 963857191810515078) (lf 3490115) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953460909) (lf 138550948364346) (lf 12953460909) (lf 12953460909)) (lf 129207314800843) (lf 131407277777063)) (node (node (lf 4228128799) (lf 3162479) (lf 4228128799) (lf 4228128799)) (node (lf 106115288604825) (lf 139653681234026) (lf 106115288604825) (lf 106115288604825)) (lf 1745043) (lf 130307900350669))) (node (node (node (lf 1351813) (lf 139104060407996) (lf 1351813) (lf 1351813)) (node (lf 3154452519) (lf 12080021511) (lf 3154452519) (lf 3154452519)) (lf 106115691421857) (lf 139103322218715)) (node (node (lf 1712273) (lf 3211553) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 109961363914776) (lf 3288703013) (lf 3288703013)) (lf 127007083520195) (lf 123709890961569)) (node (node (lf 6789122479188201341064) (lf 3342667) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538930286629) (lf 123158724870216) (lf 33538930286629) (lf 33538930286629)) (lf 13758980293) (lf 136904835915977)) (node (node (lf 14966579351) (lf 3449251) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 14564368533) (lf 69826438324303))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 15301640199) (lf 22542605918217) (lf 22542605918217)) (lf 6644342851) (lf 9298167940976811344028)) (node (node (lf 46732801122323) (lf 3195179) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 117659019165736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12101424440460528091144) (lf 7181459523)) (node (node (lf 102815008776339) (lf 3539287) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163456660) (lf 14631485526) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731147) (lf 61030211084331)) (node (node (lf 123708011454617) (lf 3441023) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 999917878962077846) (lf 131407411994831))) (node (node (node (lf 1417349) (lf 3211529) (lf 1417349) (lf 1417349)) (node (lf 101716705222793) (lf 12080021521) (lf 101716705222793) (lf 101716705222793)) (lf 46734412161093) (lf 123710025195679)) (node (node (lf 7822230220957683957892) (lf 3424567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 125356405981236) (lf 11745452199) (lf 11745452199)) (lf 119311039013001) (lf 130307497435301)) (node (node (lf 6241361941) (lf 3506533) (lf 6241361941) (lf 6241361941)) (node (lf 3825639465) (lf 126458870415456) (lf 3825639465) (lf 3825639465)) (lf 53331750412361) (lf 130857655943338)) (node (node (lf 11476967587) (lf 12483338298) (lf 11476967587) (lf 11476967587)) (lf 139101174472861) (lf 136904298930377) (lf 15638077617)))) (node (node (node (node (lf 1597575) (lf 136904768684216) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 16644087928) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117051) (lf 1810525)) (node (node (lf 1433759) (lf 3211543) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 15704342545) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 53332690051153)) (node (node (lf 18143619768329) (lf 3342661) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959857203) (lf 14362869846) (lf 3959857203) (lf 3959857203)) (lf 1053962173263995074) (lf 130857454854310)) (node (node (lf 6375596059) (lf 3309935) (lf 6375596059) (lf 6375596059)) (lf 864792845361676440) (lf 1794243) (lf 16980484325))) (node (node (node (lf 188423) (lf 210015244632158) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 1572871) (lf 6912598055) (lf 6912598055)) (lf 106115557171377) (lf 121510733455517)) (node (node (lf 3422724115) (lf 3195173) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 123155503644696) (lf 7315234853) (lf 7315234853)) (lf 127007486173379) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576584) (lf 3342673) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608782356) (lf 136352864600136) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832771277) (lf 15638241481)) (node (node (lf 53328528793625) (lf 3187075) (lf 53328528793625) (lf 53328528793625)) (lf 104466222637226) (lf 1761367) (lf 13503516619794991923246))) (node (node (node (lf 237585) (lf 3260675) (lf 237585) (lf 237585)) (node (lf 10920724719606218145828) (lf 15704342535) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 13356277955) (lf 53332690001999)) (node (node (lf 46732801187861) (lf 3326251) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 126455112319016) (lf 4228259887) (lf 4228259887)) (lf 114912455614661) (lf 59930162520133)) (node (node (lf 837756402579759250) (lf 3318163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228325399) (lf 128657222615126) (lf 4228325399) (lf 4228325399)) (lf 14027448523) (lf 13355938164705535475754)) (node (node (lf 8265006124671490523280) (lf 1089543) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557187757) (lf 123709622509769) (lf 140203773452495))) (node (node (node (lf 1679533) (lf 3244301) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 1572881) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926090784102505085681668) (lf 140202833862863)) (node (node (lf 2080579607) (lf 3359035) (lf 2080579607) (lf 2080579607)) (node (lf 16040452263) (lf 138550545711156) (lf 16040452263) (lf 16040452263)) (lf 8560262138234951729288) (lf 129757741613220)) (node (node (lf 12684861595) (lf 3424615) (lf 12684861595) (lf 12684861595)) (node (lf 8120639529) (lf 139653010145376) (lf 8120639529) (lf 8120639529)) (lf 114912858317001) (lf 59930565189677)) (node (node (lf 29139809902627) (lf 13422862408) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697964) (lf 9150593986187843240136) (lf 130857723101360)))) (node (node (node (node (lf 873787397950718084) (lf 208915598770268) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 17046741118) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866527) (lf 68725987057741)) (node (node (lf 1187857) (lf 3424537) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 16912449553) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151028807) (lf 1585320401457348640)) (node (node (lf 10330428896601853558792) (lf 3342663) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 417827) (lf 15436611686) (lf 417827) (lf 417827)) (lf 7315497035) (lf 130857387475110)) (node (node (lf 10805829787) (lf 3424627) (lf 10805829787) (lf 10805829787)) (lf 1116998273120665752) (lf 51132995510293) (lf 16980484269))) (node (node (node (lf 1237127) (lf 1720444884026638398) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 14227767303) (lf 127005338443943) (lf 127005338443943)) (lf 7121298999747529801888) (lf 139103322218709)) (node (node (lf 10134659219) (lf 3227943) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 136349643374616) (lf 12684992683) (lf 12684992683)) (lf 8486430125394151096454) (lf 1013430876934635680)) (node (node (lf 1270031589472165906) (lf 3473749) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 103916265447589) (lf 14631469140) (lf 103916265447589) (lf 103916265447589)) (lf 15906611405) (lf 128108474212521)) (node (node (lf 106113677910173) (lf 3416479) (lf 106113677910173) (lf 106113677910173)) (lf 104466155389082) (lf 188022327394326) (lf 16040943823))) (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (node (lf 10920724719606218129416) (lf 16912449543) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1630403) (lf 69825498701855)) (node (node (lf 99516339626131) (lf 3375413) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 139649252048936) (lf 7449468971) (lf 7449468971)) (lf 119311039013063) (lf 1603340847750594628)) (node (node (lf 2214830107) (lf 3440993) (lf 2214830107) (lf 2214830107)) (node (lf 3422871575) (lf 15034171488) (lf 3422871575) (lf 3422871575)) (lf 13893198023) (lf 131407546245323)) (node (node (lf 3422855203) (lf 1187973) (lf 3422855203) (lf 3422855203)) (lf 103916399665309) (lf 119311441666201) (lf 16040960209))) (node (node (node (lf 647185) (lf 3162383) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 14227767313) (lf 1400875) (lf 1400875)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 5838725143) (lf 3178813) (lf 5838725143) (lf 5838725143)) (node (lf 1369121227842879504) (lf 116560715481146) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1486230763086635074) (lf 61029808365607)) (node (node (lf 14832378013) (lf 3359083) (lf 14832378013) (lf 14832378013)) (node (lf 66524279119897) (lf 138553766936676) (lf 66524279119897) (lf 66524279119897)) (lf 123709085556937) (lf 68726792429613)) (node (node (lf 55528357437477) (lf 14362386518) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808193998979228) (lf 9150593986187843141784) (lf 24831082546))))) (node (node (node (node (node (lf 548899) (lf 25233924152) (lf 548899) (lf 548899)) (node (lf 88255274414894044026257412) (lf 15301640197) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216705583) (lf 14832853147)) (node (node (lf 9961593105864873607174) (lf 3326223) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 1786001) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377215173) (lf 9371954918371161194702)) (node (node (lf 118208171532435) (lf 3547567) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953460911) (lf 126456320278586) (lf 12953460911) (lf 12953460911)) (lf 129206375243971) (lf 1612345298024710182)) (node (node (lf 1302559) (lf 3195245) (lf 1302559) (lf 1302559)) (node (lf 101716973658265) (lf 139653412798566) (lf 101716973658265) (lf 101716973658265)) (lf 1761493) (lf 15906726093))) (node (node (node (lf 565253) (lf 16980476124) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 10201653272) (lf 1368103) (lf 1368103)) (lf 1144019321196232862) (lf 12839492374438441746460)) (node (node (lf 1187977) (lf 3244315) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 98966247473176) (lf 3020251173) (lf 3020251173)) (lf 98531217785703672605851654) (lf 123710025179297)) (node (node (lf 119307817394327) (lf 3490121) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538661834789) (lf 116561655005256) (lf 33538661834789) (lf 33538661834789)) (lf 7315497029) (lf 16712016103)) (node (node (lf 12819095707) (lf 3375481) (lf 12819095707) (lf 12819095707)) (lf 11584834534455803985946) (lf 1531274456545656852) (lf 69826438324327))) (node (node (node (lf 79790579942186610048679940) (lf 140203706269886) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 1785991) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 869298094524989600) (lf 139103053717661)) (node (node (lf 29138736029715) (lf 3506473) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 12886278184) (lf 12684992677) (lf 12684992677)) (lf 40136939708425) (lf 7181492323)) (node (node (lf 102814874558611) (lf 3424599) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366442524820) (lf 136353669906516) (lf 103366442524820) (lf 103366442524820)) (lf 7449747535) (lf 9150634525732254580904)) (node (node (lf 106113677893785) (lf 3359103) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860077) (lf 119311441649815) (lf 17114718415))) (node (node (node (lf 1417361) (lf 3547567) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 10201735192) (lf 128104984289445) (lf 128104984289445)) (lf 46734412128323) (lf 123710025195735)) (node (node (lf 117110136348821) (lf 3522869) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 117659824472116) (lf 11879702695) (lf 11879702695)) (lf 128107132035269) (lf 130307766132933)) (node (node (lf 4093911069) (lf 3391845) (lf 4093911069) (lf 4093911069)) (node (lf 1396149973103722518) (lf 16913219708) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 16040845519) (lf 1071986469458493610)) (node (node (lf 6644129827) (lf 12080021509) (lf 6644129827) (lf 6644129827)) (lf 106115557138589) (lf 136903762026697) (lf 15906709713)))) (node (node (node (node (lf 1597573) (lf 16712007864) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 15704342533) (lf 99517413499043) (lf 99517413499043)) (lf 11732696719070832476190) (lf 122610245001371)) (node (node (lf 1302663) (lf 3195157) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 15302008932) (lf 102815948431523) (lf 102815948431523)) (lf 8412670170696942895236) (lf 9371954918370892693662)) (node (node (lf 1253401) (lf 3178821) (lf 1253401) (lf 1253401)) (node (lf 12953460905) (lf 139650460008506) (lf 12953460905) (lf 12953460905)) (lf 129207314768067) (lf 128108608413863)) (node (node (lf 6375612447) (lf 3211631) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184553) (lf 138555109113976) (lf 136902151184553) (lf 136902151184553)) (lf 1794263) (lf 130307900350637))) (node (node (node (lf 1613957) (lf 139104060407996) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 12080701492) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389105) (lf 123709890977949)) (node (node (lf 1204243) (lf 3244321) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 116558433779736) (lf 4094042157) (lf 4094042157)) (lf 118211393167559) (lf 123709890896033)) (node (node (lf 7969714099905612644488) (lf 3178833) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538930286613) (lf 125357748158536) (lf 33538930286613) (lf 33538930286613)) (lf 14832738507) (lf 136904835915945)) (node (node (lf 14966841503) (lf 3473785) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 121510599237781) (lf 69826438324271))) (node (node (node (lf 6198790635083801870468) (lf 3195139) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174537) (lf 15301927012) (lf 31338833174537) (lf 31338833174537)) (lf 5033746499) (lf 9298154428528259072156)) (node (node (lf 29139004497941) (lf 3244331) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 14631108648) (lf 1433647) (lf 1433647)) (lf 1477220814650114056) (lf 7181459491)) (node (node (lf 120407194820755) (lf 3277149) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228325427) (lf 123159664394326) (lf 4228325427) (lf 4228325427)) (lf 6375989319) (lf 59930565173291)) (node (node (lf 7084274890716363292816) (lf 3473791) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11658617006051033448476) (lf 123709622509781) (lf 131407411994799))) (node (node (node (lf 1679493) (lf 3227913) (lf 1679493) (lf 1679493)) (node (lf 128105521225897) (lf 12080783412) (lf 128105521225897) (lf 128105521225897)) (lf 55530505183301) (lf 123710025162959)) (node (node (lf 1237015) (lf 3473719) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 126455917625396) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769540) (lf 129757943210180)) (node (node (lf 6241624093) (lf 3539301) (lf 6241624093) (lf 6241624093)) (node (lf 3825639449) (lf 128657893703776) (lf 3825639449) (lf 3825639449)) (lf 53331750395977) (lf 1941613)) (node (node (lf 11476983971) (lf 1572869) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 123709622395033) (lf 130857723298000)))) (node (node (node (node (lf 1335443) (lf 136904768684216) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 16912449541) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117039) (lf 53332555767885)) (node (node (lf 1695903) (lf 3227927) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 15704662122) (lf 129204361715875) (lf 129204361715875)) (lf 47833655337027) (lf 53332690051105)) (node (node (lf 18143619751945) (lf 3162439) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187619) (lf 1786048) (lf 3557187619) (lf 3557187619)) (lf 1679437) (lf 1071984270166769830)) (node (node (lf 4228112407) (lf 3482023) (lf 4228112407) (lf 4228112407)) (lf 1116998273120764072) (lf 1794195) (lf 15906676941))) (node (node (node (lf 319495) (lf 210015244632126) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 1572999) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557171361) (lf 139103053766861)) (node (node (lf 1812127763) (lf 3227941) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 125354526933016) (lf 7315365933) (lf 7315365933)) (lf 127008023044291) (lf 1013431976714764448)) (node (node (lf 7969822190145161560200) (lf 3375445) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363446580124630417428) (lf 138551887888456) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906513101) (lf 15638241449)) (node (node (lf 53328528777241) (lf 3219847) (lf 53328528777241) (lf 53328528777241)) (lf 104466222637210) (lf 52232641372183) (lf 13503584176538449985582))) (node (node (node (lf 368657) (lf 3285391) (lf 368657) (lf 368657)) (node (lf 10920688686960707141640) (lf 15704580202) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 13624713411) (lf 69825498701911)) (node (node (lf 83417800140907063963435012) (lf 3178801) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 128654135607336) (lf 7449485359) (lf 7449485359)) (lf 119310502125765) (lf 59930162520101)) (node (node (lf 981871590655615122) (lf 3342687) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825524759) (lf 136353804124246) (lf 3825524759) (lf 3825524759)) (lf 14027448519) (lf 13355938164705535279146)) (node (node (lf 1335331) (lf 1106053) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 136904298930391) (lf 140203773452463))) (node (node (node (lf 918828892453732484) (lf 3260685) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 1573009) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97926681079912863791333380) (lf 140202833862815)) (node (node (lf 47830836387863) (lf 3391803) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 139650057355316) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443769480) (lf 1062977070777794724)) (node (node (lf 14832345243) (lf 3457383) (lf 14832345243) (lf 14832345243)) (node (lf 8120639513) (lf 126459138850916) (lf 8120639513) (lf 8120639513)) (lf 14027448525) (lf 68726792478797)) (node (node (lf 55528088969251) (lf 14227767301) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401697948) (lf 8265118743802991411352) (lf 130857454665904)))) (node (node (node (node (lf 1089541) (lf 208915598770236) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 1187847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 864796144299262110) (lf 68725987057693)) (node (node (lf 139273) (lf 3490073) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 16912621692) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687899719) (lf 12986944728738600452128)) (node (node (lf 10330428900450345598984) (lf 3375433) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 417811) (lf 15705047146) (lf 417811) (lf 417811)) (lf 5436448837) (lf 15638257893)) (node (node (lf 10805829783) (lf 3473779) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 186923151433796) (lf 139104127590605))) (node (node (node (lf 1368199) (lf 140203773386943) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 14228185172) (lf 127005338427555) (lf 127005338427555)) (lf 869299194305118384) (lf 123709890928797)) (node (node (lf 10403094675) (lf 3375401) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 138548666662936) (lf 15906218155) (lf 15906218155)) (lf 8486466154191170060422) (lf 6913040483)) (node (node (lf 1270046982769180699) (lf 3490133) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 103916265447573) (lf 123159530176596) (lf 103916265447573) (lf 103916265447573)) (lf 8707854109071898132676) (lf 16712016073)) (node (node (lf 123705863954589) (lf 3441021) (lf 123705863954589) (lf 123705863954589)) (lf 1548349) (lf 1540282755446259734) (lf 16040943791))) (node (node (node (lf 630813) (lf 3416479) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 16912539772) (lf 97318121824421) (lf 97318121824421)) (lf 1663171) (lf 69825364418639)) (node (node (lf 117110136283283) (lf 3391797) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (lf 128107132035271) (lf 1603340847750594596)) (node (node (lf 1946378261) (lf 3490145) (lf 1946378261) (lf 1946378261)) (node (lf 4228177943) (lf 15302606948) (lf 4228177943) (lf 4228177943)) (lf 14966972619) (lf 131407546245291)) (node (node (lf 6644080675) (lf 10200743941) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 136903762043033) (lf 16040960177))) (node (node (node (lf 253959) (lf 3211535) (lf 253959) (lf 253959)) (node (lf 58827831877675) (lf 14228267092) (lf 58827831877675) (lf 58827831877675)) (lf 125907840311491) (lf 140202699612367)) (node (node (lf 84023517438318590189256710) (lf 3277117) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 117660227125306) (lf 106114751783085) (lf 106114751783085)) (lf 1486246156383649867) (lf 61029808136231)) (node (node (lf 12684861589) (lf 3391851) (lf 12684861589) (lf 12684861589)) (node (lf 66524279021593) (lf 139653278580836) (lf 66524279021593) (lf 66524279021593)) (lf 14027432137) (lf 13429720636300764741676)) (node (node (lf 55528894308389) (lf 1785861) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 14967087323) (lf 2039929))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 25233924152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 15301910628) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 121510733373595)) (node (node (lf 1302673) (lf 3391763) (lf 1302673) (lf 1302673)) (node (lf 10994736881380318609451) (lf 15033171985) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125908377247941) (lf 8265145767599913156766)) (node (node (lf 711652314142883974) (lf 3359043) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751766697) (lf 128655343566906) (lf 106114751766697) (lf 106114751766697)) (lf 129207314784459) (lf 1612349146650951718)) (node (node (lf 2214846491) (lf 3309933) (lf 2214846491) (lf 2214846491)) (node (lf 136901614280873) (lf 136355146301546) (lf 136901614280873) (lf 136901614280873)) (lf 1794261) (lf 15906726061))) (node (node (node (lf 1122437) (lf 16980476092) (lf 1122437) (lf 1122437)) (node (lf 2751782947) (lf 11274616839) (lf 2751782947) (lf 2751782947)) (lf 106115691421881) (lf 123709890978005)) (node (node (lf 1319057) (lf 3277083) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 102264782405656) (lf 4094009387) (lf 4094009387)) (lf 113812943986883) (lf 123710025113761)) (node (node (lf 119307817394325) (lf 3162443) (lf 119307817394325) (lf 119307817394325)) (node (lf 33538661834773) (lf 117661166649416) (lf 33538661834773) (lf 33538661834773)) (lf 7315628109) (lf 15638257865)) (node (node (lf 14966579355) (lf 3408249) (lf 14966579355) (lf 14966579355)) (lf 11584825526706189451290) (lf 14832836821) (lf 61030076833871))) (node (node (node (lf 79791760533807327459983364) (lf 140203706269886) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 15033171975) (lf 1384489) (lf 1384489)) (lf 4765294659) (lf 9298167940976811344076)) (node (node (lf 46730922074131) (lf 3522857) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 109962437656616) (lf 15906218149) (lf 15906218149)) (lf 44535120453641) (lf 6913024067)) (node (node (lf 120407060603027) (lf 3473751) (lf 120407060603027) (lf 120407060603027)) (node (lf 101167217803412) (lf 138552693194836) (lf 101167217803412) (lf 101167217803412)) (lf 5302214727) (lf 1925227)) (node (node (lf 123705863938201) (lf 3383707) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860061) (lf 14967038151) (lf 17114718383))) (node (node (node (lf 1679505) (lf 3383707) (lf 1679505) (lf 1679505)) (node (lf 128105521160357) (lf 11274616849) (lf 128105521160357) (lf 128105521160357)) (lf 55530505150531) (lf 123710025195727)) (node (node (lf 7822122132367603810436) (lf 3359031) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 14631206964) (lf 12819243183) (lf 12819243183)) (lf 128107668906181) (lf 130307766132901)) (node (node (lf 6241394717) (lf 3424613) (lf 6241394717) (lf 6241394717)) (node (lf 1396149972701069334) (lf 17047437438) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 87650737709102135901454371) (lf 12080685108) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472885) (lf 119311307448473) (lf 15906709681)))) (node (node (node (node (lf 1204359) (lf 16711876792) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 15704563818) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405487) (lf 14698504347)) (node (node (lf 1433735) (lf 3227925) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 15435874321) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172895966150788) (lf 9371950412022486253726)) (node (node (lf 18143619768341) (lf 3195205) (lf 18143619768341) (lf 18143619768341)) (node (lf 7084346957107568115856) (lf 13423345736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 981897982156300482) (lf 131407143297191)) (node (node (lf 2080595991) (lf 3244399) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184537) (lf 139654620758136) (lf 136902151184537) (lf 136902151184537)) (lf 1761475) (lf 139104127639757))) (node (node (node (lf 1105927) (lf 2089087) (lf 1105927) (lf 1105927)) (node (lf 6912548903) (lf 12482723847) (lf 6912548903) (lf 6912548903)) (lf 106115691389089) (lf 121510733455565)) (node (node (lf 1543675923) (lf 3277089) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 117657945423896) (lf 7315267629) (lf 7315267629)) (lf 127007486189767) (lf 123709622460577)) (node (node (lf 7969822190145161576596) (lf 3211601) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661720085) (lf 126457259802696) (lf 33538661720085) (lf 33538661720085)) (lf 15906480331) (lf 128108608430249)) (node (node (lf 8191210140627843104918) (lf 3506553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 119311307415701) (lf 69826438291535))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 15435874311) (lf 31338833158153) (lf 31338833158153)) (lf 6644359235) (lf 9298167940976408625308)) (node (node (lf 46731190542357) (lf 3260715) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 123156577386536) (lf 3288719403) (lf 3288719403)) (lf 1477224663142154248) (lf 106993846205060452603936802)) (node (node (lf 120409073901723) (lf 3342685) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825623063) (lf 125358687682646) (lf 3825623063) (lf 3825623063)) (lf 7449731143) (lf 61030076801067)) (node (node (lf 8264866511433774596240) (lf 3506559) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11658900734477227884572) (lf 136903762043093) (lf 140203773485263))) (node (node (node (lf 1417373) (lf 3178765) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 12482723857) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042054213) (lf 140202833862871)) (node (node (lf 1677910035) (lf 3506487) (lf 1677910035) (lf 1677910035)) (node (lf 16040452267) (lf 128654940913716) (lf 16040452267) (lf 16040452267)) (lf 7969930299079227113608) (lf 129757943210148)) (node (node (lf 10805813403) (lf 3359079) (lf 10805813403) (lf 10805813403)) (node (lf 8120639541) (lf 136354475212896) (lf 8120639541) (lf 8120639541)) (lf 12396576851988690042896) (lf 68726792478821)) (node (node (lf 93469629776035) (lf 1572997) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971869) (lf 136904298930329) (lf 130857723297968)))) (node (node (node (node (lf 1597587) (lf 2072701) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 16912523388) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117023) (lf 68725987057749)) (node (node (lf 1695919) (lf 3375385) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 16643981329) (lf 129205167055019) (lf 129205167055019)) (lf 56629748359235) (lf 53332555735073)) (node (node (lf 10330320810210796666888) (lf 3211591) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3557187603) (lf 15033958496) (lf 3557187603) (lf 3557187603)) (lf 5167996997) (lf 127558852591782)) (node (node (lf 6375596055) (lf 3359091) (lf 6375596055) (lf 6375596055)) (lf 1116998273120764056) (lf 981902380739608722) (lf 15906676909))) (node (node (node (lf 581639) (lf 210015244501054) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 13422362631) (lf 96218610196643) (lf 96218610196643)) (lf 106115557105825) (lf 139103053766813)) (node (node (lf 3422740499) (lf 3309861) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 126454038577176) (lf 11879686315) (lf 11879686315)) (lf 127008023109831) (lf 1013431976714698912)) (node (node (lf 1269787) (lf 3391829) (lf 1269787) (lf 1269787)) (node (lf 11363464594523139899412) (lf 139651399532616) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832738501) (lf 136904835899593)) (node (node (lf 10625473221738958618640) (lf 3375485) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844155546) (lf 188022797295686) (lf 16040943847))) (node (node (node (lf 630801) (lf 3293443) (lf 630801) (lf 630801)) (node (lf 10920724715757726105608) (lf 16643981319) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1614019) (lf 53332690001951)) (node (node (lf 83418980732527781374738436) (lf 3211569) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 136350717116456) (lf 3154468903) (lf 3154468903)) (lf 128106595147973) (lf 55531981545509)) (node (node (lf 981886983818403986) (lf 3375457) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228276263) (lf 138552827412566) (lf 4228276263) (lf 4228276263)) (lf 14966989007) (lf 13355929156955920744490)) (node (node (lf 2617548835) (lf 1187845) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 123709622509721) (lf 9372022478413690945710))) (node (node (node (lf 253969) (lf 3293453) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 13422362641) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926681115943859833552900) (lf 122610245099727)) (node (node (lf 5838675991) (lf 3440955) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959783715651750) (lf 12886425658) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443753096) (lf 1892455)) (node (node (lf 10805813397) (lf 3506535) (lf 10805813397) (lf 10805813397)) (node (lf 31339638497305) (lf 128658162139236) (lf 31339638497305) (lf 31339638497305)) (lf 14027448521) (lf 68726792478765)) (node (node (lf 55528894275619) (lf 14228168788) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401632412) (lf 9150593986187843240088) (lf 129757943038128)))) (node (node (node (node (lf 73733) (lf 208915598639164) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 1105937) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019871287689390) (lf 68725718556749)) (node (node (lf 270353) (lf 3522841) (lf 270353) (lf 270353)) (node (lf 1053944579064430763) (lf 17046683665) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687883331) (lf 1585320401457250336)) (node (node (lf 10330428900450345582600) (lf 3408201) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959840803) (lf 16644571256) (lf 3959840803) (lf 3959840803)) (lf 6241787981) (lf 136904835916005)) (node (node (lf 12819112095) (lf 3506547) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 186923151433748) (lf 139104127590573))) (node (node (node (lf 1630343) (lf 17114710238) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 14362001415) (lf 783718705347707014) (lf 783718705347707014)) (lf 869299194305118368) (lf 139103322218701)) (node (node (lf 1220755) (lf 3408169) (lf 1220755) (lf 1220755)) (node (lf 11879686309) (lf 139648178307096) (lf 11879686309) (lf 11879686309)) (lf 8486466157489704943750) (lf 7181475939)) (node (node (lf 87421711769747) (lf 3539285) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973625493) (lf 125358553464916) (lf 101716973625493) (lf 101716973625493)) (lf 1695823) (lf 16712016041)) (node (node (lf 106113677910169) (lf 3473789) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 1540282755446259734) (lf 17114718439))) (node (node (node (lf 630829) (lf 3449251) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 17046683655) (lf 101716168335525) (lf 101716168335525)) (lf 1613893) (lf 69825364418591)) (node (node (lf 99516339658901) (lf 3424565) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 12886376500) (lf 7449468967) (lf 7449468967)) (lf 128107668906183) (lf 1603336999258325028)) (node (node (lf 4093878299) (lf 3514795) (lf 4093878299) (lf 4093878299)) (node (lf 1396149973103820838) (lf 15436824678) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 16040714443) (lf 130307900137643)) (node (node (lf 2886000675) (lf 10201636888) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 123709622493385) (lf 16040927441))) (node (node (node (lf 385055) (lf 3244303) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 14362001425) (lf 58827831894059) (lf 58827831894059)) (lf 125908377182403) (lf 140202699612319)) (node (node (lf 87421443301523) (lf 3277119) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702701) (lf 14631256122) (lf 11879702701) (lf 11879702701)) (lf 120410416455883) (lf 1612349146651181126)) (node (node (lf 14832345237) (lf 3441003) (lf 14832345237) (lf 14832345237)) (node (lf 106115288703145) (lf 128658296356966) (lf 106115288703145) (lf 106115288703145)) (lf 15101206733) (lf 13429788191944845393964)) (node (node (lf 55528894341157) (lf 1785989) (lf 55528894341157) (lf 55528894341157)) (lf 4228341807) (lf 122610379350219) (lf 3080313))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xddc6e0c043023d36fe0ce81a908812f3e31b8bce9b7b157c2a987f49b770e2c0e581329b7317b435c4db787ce0d126dac4af0e2130463e18c109b671c9c3894db1842e0d1a67ac17b0a7633d26d7c30d087936b65fc87fe9aab0dbc6aa4dab8fee36a617487ec9b4f08246d2c23704e9368e2d089371b4321746cfc9a70ffd367641b8d9b9396366667387fe9b2f26544914d9598e61ffa6c9c7c10e2136463b686ec9b1f1e8c67d4d8d880634626c5ca0d0ede28126c4c80319a6361e63e89a69b0b0b1403a4d83844a1c4a6c0c389101d35fe1c4880c9afb31f42d24d7b90ce25042db4d79903635de63789b69aeb17744084d6d9422317c4ee8d6d101a203c6ba893b10c225a46b04d758bd2346a6b9c7b9107d35c643389c51a3135be4e389629adb0e3c4f64d6b8caa34646b4cc390b6d25164d589449acf2f6c2db4d65938e25026b1cc2312c5358639287311a85357e4b4883510c227326aec2171ab71cd43774d4b87de0fb46a54d598d8a355e24e86fe9aab008c01083111921354e10b87351aa31e043774d058a8634126a7c37f19a935361bf8ca69a971e6403a4cc3804a00846614d49877a0d0a6a3c3d1068525461bf830d08752216042885b11092156440885512a219826a2c3c30745350e5048d2d1409350649b89bb12b134fe34b84d09a7b0c4419a4d3b87ba20aa69cc79500e9231e1f3882890cb21944634d378f021fc269ac7af106523064d588c09a6731bc4b14d319a4a207a697cc87183d34b6012802318b534ae24286ec9a531e543fb4d278f3233d2692cb9f11bd348e5cf89389a431af437f4d1f893a347635e87049a37334c4fa4d198caa20da68bccf7117d34562b187f49a271a04688c7d3107d343e25887109937210464d88429a1b0bc404c4d0b90be256a5e8cbd113893426392880a9a0f196434f8d058a8a20ca681c8fb079d34061c1880e99ff26ec46e4cfd8ca233ee62a883299f3247c67bc9bb12c933d63cd807499e7047c678c9af19df257c44e4c37986e20d2676c66f108533ae39e880a99d31e943844ce790be26a2450c9b31141339642f89a91001338e41b85511069338630983bd1051337e3408098914726d44514c5f81ee317a66ec80319b731c441b4cd98b6e153c4194cd790ce271441b4cd5861a110a669c02500421682668c7c50af21fca667cbed0e0133364708257118721844614ccb8ff6236c4e3899699931e7c03a4cc78e5a33161c6880c9987185c2d24cc18f7e210265fc643104932f64d38cbb937626e265cc85d1372207a65bcc6f11b532d62e7881089bb175433786b90b96163c2aa880b09ba12ea659c71f102132c647388bd90ce22f2657c5d9101532b62098baa995721744b84ca99886095a62bcc57118522f645e825698a331444734ca7861a1112652cc2b0661239643288e499470e34650c30d04ed327e2ea880a993b0f844154c9b8d061f1c04c4c97992e24da64cc867138a20d264bc85d192b269c4014c9387d201d2648c805134e26ec46e8334991f218c49e4c8d8dbe322e4b18c8990ce265c3fd4c878b4232164b489951275320e2d08c81866a24f463fc95f11c531f64dd893698f70e1c4084c7997c6238263bc37f042e09c263ac80718e720d4638c9a518df271c4e24c6d86fe0f446354c638d7a318a635c2170685317e62f89f898d3201c633c6ff18cb308c4d24c63804a008c36f8c6197f2201262fc58d13f9317624d86fe98b71af436f4c599246315e4ca89ac98ab31444e248bb934622ea629c3a111e7219c4794c439886230a628c867189f26944024c4d8626312e01180210669312624284f6909f0214427887c988f1c7c405492590c62492622c92318872184620c9ad100d30fe3c48826987b17944054c3b894216dc2a886fe909f213c451813a9873251461bc9ab139530d61c1880c986712c438b4c3190fe30be4d18918985b1efc3fa4c2b900a2fde5fb88dc98530f9c22248cf9322233a613c31307860cc2612c8db1847271c4b74c218a6e01d260fc46f0dbd307635e86dc983717bc4074c018a5a300260cc6f10dde14e43cb8074982f1bc437785390911302e2b18c0a982b0a643b54c1384721cb438b4c118f820262607c7b70ed5303635f876f0ea125ee4db89c712f5302e17a809898131afc3ac4c078a5e0af403a4c0585260eea601c5b901ee2aca600c52f10492ffe14483b697fb106c20c809897f71f1441f4bf992ca2fde4dd89a697eb20045b74bf381f603e45f54bf186be1c045f7c8ed17db26544ba4beb846208cc5d2cba5000d2fa6061859e97cf07c43794be588220ed25f1c86112d12f8607b836097bf11bc2ce4bdd845e0d7a5edcbd112812f6624e8b2a97af19fc33e809897ab217446e833297a716745e8c86712692eee00381ff17752f3e31a8074979b1d8c3b582c90a5e01d25e5c87d179301845e3c84f10e12f1611d82f69787212c06588499092001a5e0c50d0ed12efe0698bbd800e2eee0308849136621ba5dcc80506be2ede4d28bb5938e239a5d6cbad10f52ece4a08bb190ce2ebe4d287fe975b26cc496478f8f221e3c03a4bab87a20ed25d4c40310692e9e2378b2a974b021442689b510f92e8e43e80849743206c5cfc85f13792e764cb89c713492e6e22a87609733163c2c8801a972f08e438b4b95842e1bc25c9c36f15bd) (ReplayFast.packedGroup 6 0x3a7e3d188329d3b258c74dc86712823a6607b85b89d2f02ac054808b01121db471e87250fae1fca74ac49d152a1afc4a0896f0b6e1bfc3288e938f4620fa748cdad183d3a3e3b688249d1b1e8c3f94e8b870e2032744c1b30d3d3a1e03380650da21e8454a86bf015602a46e687f30e4a1e8c6ab8a909d0b1afc741cdad0db93a064038bf90db92e763fd8b9d100939d63928e75152139fe31588289cfb1afc36e4e7b98560ce273cc9630db939de1178a689ceb1274739c7a50dfd39c632a88329cdf185c737859e872f0e5c53a4e6f9a462082724c867132e391a6d0cb9f1c990e5e6d08a99072e0e341c18a6903fa29b21cbcda1153220340f88da11532392453481fd14da1b4405480a700ce019422283e70f421c941cb4e6d81ee29921cbca69072e21744b88a950d7e02ac0548a910fe639a63d18e4f845e1c02724c0a9014a1cfc13c4b9f973e259a6d0cda1072d386624e87049a930ff4201844107ae29c2431c7a50e010e5e54a86bf13320e5c53481fd14da218c53a83d11c91218e1cb8a691c9e07f453688631cd22992431c39714d207f453681f10692352454c8e63072e29a47278369100a26bc431889d134a219c47380c301ee3862735c46d0db538661b4811b049629d41b283fd1c31393e1cb8a6903fa29b40f88e4f068539467288a6c9c9f0ef41cb8a6903fa29b44dc8e511c9e2a52734c38114e9399e5448e658c2e206a731ca811cc316345424e5f8b0a2a0272ec76d1055396e11787049ca703bc08d4e5187ce29d2720c6bf0ee211c436d4d49872e29a40fe8a6d12ca24dc0f88d491c8239447298a7c9cb31c944064e57823a395647389c7112d394e54a86bf0db61db43b78a9d1c662092728c5a101860d1a720ca950d7e20247204e4f953a39363b7881c9c9728744eb809b018e033c5de4d49872e29a436c81fd14da26e44cc81f1152a1afc42d8d4906862a741ee8e4994e2391e18c87fa9a93352440e4e45904a2a7242dc38314e90e5e0f880a9014a0e5c548885b15321cb413c838d14e9390e1af8c3711d5216e1cb8a9110b62a544b287290d7e390636d8e3d815602a43b687f6898b16ec262811a909b26d44264e3786d238da5e5cbcb0109216e0f883971522117c05580a9014a1ca41398279044a0da440389a510ce239c4a089c510b62a2471e846f14f217b42e984f114ca2a0471fc49311a703dc2dd485b952a30b455086d912fa1afc05580a910b61e8c3fa485b8ea61d44419883517520a940ec82d90506112428b865911a613ec42d892a9c7b29f41b485e30b9a299454080f71c6f0d8c1888e369c7703dc1b14e3986220d8271ac7590ea6146c27d4703870e09e21cbca95072e1db43b786d9153a209449b87031c6718c45424e2f819a0cca381c6130b3a29f22d6c0d10b410e5e4b281f1152a1afc36880a9014a1b6c22f8e2f14f211bc53e870315320e5c1b4826f044a16b43808bb1976225ba2d6c369015602a4053806700ca1e8c3f987a106de29d46148a6c872f2a5435f81f108be38bc53c846f14fa1c0c54c84630152029440289a510ce239c4b7839704de089438087050f461e943d487a7093a16b45504397952a1afc0f8845f1c5e29e42378a7d0e062a6440289af10c622744d2886712de239c23186d1015602a403380651c661e8c3d287a90f4e1fcc55087a1072e1c1424e85ad95021744532884107fa28744eb809b06be0d940ed831d01e62e921cbc7a703e216b41fe839706fe0e2c5368a65062238d41b045ad8f4a38ac55043978112021c1fe841d072e29b41ee88290b5a0d221cbca1d13ae026c1918311072e0d842e88bf3150138ce37f8701093a131424d8a810ba2299471a8e331c6f29b41bf8a749c6b28744eb809b01de03cc5f54e33862228744eb809b06c2047408d818b1c6303145f54703815602a405285cf0bd21cfc5408a650fea09cc13c849d0f4608941b483870e0629b44ba831101ee218447683629c5f1bdc05580a9014a022c0448a210e821fd413984f104f21e8c112849306d21c0c4b78867134a201454c85d9048a006425f4e2d8c562a12715c7a3108130b605580a9185938a643780609c4f0da44024e258ca21ada711c1fd183d38861b788029c3f384c53c4e1d928616ea70dcdfd103d386605480a708812e865d089a89c2f104c2204e1581a2167a709c46f0db538462378dad0db5383e1bd88029c1b0c5c424484b990e1b6a424c84b1091382e1fe83bd0881382624e85b69c0f2e8449c4e0586d20ef42228a749c071ffc0688dff9bfe26ba700c9c11bff323c2cf4dfd99ca26f26fdc0d1066537e636d8df79742259a6facda1137137ce23786db1be332142ce4def810a1ecc44189531325249e4d9892687eb1154295848e87e70fd403783f2997f37b46498799197d37b641488270c8a349a6f5c6bd0d7e2e043db8b869bd3207c6f3c9b71bcb219c4e28ba89a5315fc6944c9387d6324a6f1c5350a621bb26f0c7c3047a1c4a6eecddd1bbf18fc3ce88249bbb332441288270c82324a6edcc010a1d376641f8843082e302a6c9c4b71b25375e29d80750c821e826eac5370911374e00c84b50e221c5c3e1823e9ba314dc2474dcf8f861fd26e6c06500ce02ac3d087f69b9337143ce879f1b91372e6e2879b0f3237265e780751b8f0fac4144dc5904a209c1f48bce9b87)) (q (ReplayFast.packedGroup 6 0x1ffc79588ad134a117c2378a650bee271c53c84ef128238fa456ca911cc62a143188a7d0b4e18ac5448a990c261ffc79589a7135226942378469137626ac4e3893712b625042cf88ad0caa24667a78aa0915b043450e809b0b6e16e434c869b0a8206240b184a51232268c45681b69e9f17f479e4e9594ea2a1431885a71cc6184c54c8e950dee3d3c54686bd15323b0440289a71376259446e8e3d072e1b743b68827077a0f9c1eb8a6d14e23c3e18983309d87167464286de9d2b2a3453e86bd143a026c4eb87ff1e5626b44d2845f08d226544e38f1112ea250461d8f0e97a73ce42db49c597de0d7a4b7c10f0b3d169e4b78e631e522a342d38e3d138a2f4a2d3ca8512de18c453e8f29151a398c3158a890b4e2a443098aa11d86195439e8eb714f12f4e542896f0c6229f47948a8d1cc6169c548861310161cf453c846f17a63a527b2c76f10353d8e3b6881a9e2302ac0528493093a3c427b0c22f0e0d25be4b78f5d8b0e2a124b7ca9d1cc6169c2fe80ab014e018c033861314fa193c35c85ef0bd629944b78a789ddf0344700496f952212744b78a8d015602a439887f70fea1db43c087a3152a1b1477789bb12e21bfa777c937137225f44cc859d0b3e20843a987fb08d611840f182a71c9525be05580a90d7a11bc2ce8935126e271c4dd896f123e1bfc26687a3008629a439f87f49dbf0d7441a45a78b4e3bbc3928ede9ddf3d74542806300ce3bba69bc0ab01521edc69b4f5d8bfa02ac0538f5d14f217ac35c4939935624e42ce4f5d9cc6169c54287250b66288404584c10f6e3d72691cd230b393d7e4d589389ebb1c442c984b89eb7381c2ce4eef8b0e193a430c7c9107d169e39285a690b7161c53e45a79016398c2d3886110b5259e4d5896690b7203454e8a85015602a43098f570fea1efc5508eef1512189c2f78a7d14ca206c4de89ab1272167c068885a9ddf398c54e86130caa3bba430ce630b4e3ca461688611519169e38f85a715193d662c68a80913726ac44d4f4d9e9a2732490c9ab12413d5e05580a90eda1fcc3fb87b70e3a2a543b78a8c9dfb0ff477e4f5582ca1a6a7a9c6c50f4a393a7a8c34914d93d3e5508d4915222a8476e8d9491e324144784f4d97da1bfa7a5ce0b10693d263d187629e8f11bc2d24f45871610ea7a1c8011e830da41ba8eb09e7f0ff441a4f3d8f7e20fa79dc5b70dfe3ce65f6894698e331c44194edd815602a43d187a50fe61e0c54a4ec3815602a4044808b1dba3b0c3fb4f37815602a43d187f31db61e0c54887a51529352605480a71a913cd676488329e6702ac054876d0ede1fc43db8a949e6308e43894f2f9d4e201a624c0ab014a3122796c13514c93cae3ff8d879b0e1672794c7931e4f02ac05487310fed31fe10b87230de124f649e8c7f06653c9624e8d209e473afc1b04c298152029c1c18c289e43005400c85969e3f2ed449a4f1d8e661fda78dc35d0e0d3c661b08bf306bd3b061b78ec114d921fe43f80849e2f03dc78ac49d0b75319e63387fe9e271c74376495d92be2572788c4ef14f125ee4bd87529e1f1c145f985ba9dfb03b41b0485d90ba1db477e4f0d8c26386a785c0a7014a0e242f48ef29e1307c436e4d319a620cc2433c94110ce26dc40f4f0786d20e3c73683609e0b1db43774f038c26207a780c6511d313bfe1e1881e9dfb26e440d4efb952a1ee43f94ef98f7e1ee454886c515293bde393873315221af45464eef815602a47774ef58d7a396a779c0e302693bc66bb881e9ddf1fdc3fa876d0f463bb640d8eeb9aee20ca774cba110013b9e6cd88329dcb32ec4ac4e2b91ce25bc1af870107fa38aa771c1fd183935be6b788e69dc317746c04edf8f0602ac05487f69dbb02ac05487f49db702ac05487250fe93b663b686da986330c40424d0b9a161ffa76bc0ab014a12c439585d909e93b5606883349da71af47274ed1845e1fec767c701195732ac4cc4ecd86be3b2e4e588eb935623aa764c9cb1d8f26ac4b94ec583fa0cc463c8c1e9d871e0c3eb4ec18152029c1b48c2914e93afe4a4895f11dd3af6723835f133226ec4744ebb934a0c446444eb9928626ec4cc4e779cee1c1275bc49d08de3ad62db8bdb0b393ace74c8a649d6304cc5324e9b9d3626926ffcdff1005342e68589a89d5f0ef440f4d679ace167a756c1fd18b5216e42d8a6c9d430344750859e9d570e3c53a4ea986fa2012753cd65134917f62fe8a849d4b018c4ed80bf01d53a8674d89349d2f219c4a085b89d0f3a841994e7587ba107271ec0ab01521ee43c187f2938b2a5435f83970b4e38f436e896310ce25bc43086d1015602a4052806713b630b43fa8a910f461bfc249849d14f217942788457091d21861cb8a950d7e02ac05389c5151217bc2f585e114ca29e453e846f183e258c4b4886710c2250449d859d0c26389474c49c595422a542d383970d7e02ac0548e3d0dba258c43389c50fea1e8c7384e678f461fc22d3c397152a1afc2d38aa10e7a3a5c53c86dd12c6219c4b78e7490bf184c35b45a7872e2a5435f85a7153a1dbc36e896710be26f47438a790bca17ac7338a7c9d0f169c7434ea38cd21ada743ca950d7e0e5c54e876f0dba258c433896f1d0d169e1cb8a950d7e3a8c36e876d104a1cf453c8c1f0b4e29f2751c96310ce1cf43928a791d2a2a42750cd6511b5) (ReplayFast.packedGroup 6 0x30dc4b94f7b897215542b187f09ecf0bbc14e4e758c8a190c03a4e2b8c7e190403a4df380e201cc1f84ded900231943824c9b868e0d0c0be80e6982f1b143fd4bfd982e00b4378498b8a6a160a4b4c6bd1be513762c68a4509b922f61f38e748e331cfc74544dd9f16398464d8f8b17ae398426e87c705ce20fc3378f810e7e163438c8b5f1cc22f5c7c5871912d216345fe84dd0f8e0b9c41f866f1f0222f47be87f30f06262c4f58add1a4e0fbc4148ded0c263d9c57d498b9cc22f5c7c5858d09ba1f1c173883f0cde3e0445e831913162b3267cc9990ff5262e26e841513160da41b8880f0bba2aa24c5c22f0e32137417387c71cc220fc3378f8b17ae3e047be87f30f063dbc3b6865107fa16344b485b306be38ac47689c7132a258c4ab89750e0a33e44c5858513ee1db4693818117ae20a46f6861302fe2b8c5928b3d1d9e1b8c0f883489d9f130c34c4cf99f121b6a45ec73116b913767308f8b17fa1c645eb80990d06105c0cf81a9107e13747bd858f0976172c2ee8cf9117a2fc63988b1897331b145f848bd8e3225a476782431f16398404c86831ae62f5c406836907263dfc3c9879b140e2dd45968b7716062ad4568829f17320c6411780430d8a07bc71581f111793b3e39f880d070e279c5758b990f26391e10586ee99f316344b48cf90e7e20341c38ae699f33e2c73080990d061c640d48bd70b1e12ec2e585dd0b0a067c26e841717fa33e45884ddb845e2fc267cce6117ae1c642c68f8b01321a0c41f8d7319f2376c1218f6f1ef61e8c7c787d9104e0604324806d00e62e6414f81ef03e23b0c2378b2f15f22b1c1178ecf1c8d3e3e40683931ece3dfe41387f707da0c3a7b3cf6f0eda208c3cc864902fe0d240f88ec30dba11bc4b18e4915f1376e3098cf9904a20a43ec880d07260fbc4ff8d26932f33e426649698b1a0c8c38c8bd71bb625a47b380110026275452687310f2620344058825104e173c2ea81811baa265c1ef86491f0614cc10d82630fed3d9e7c58e6119361c646ed89691f162f5c7308bfd132e209c3c98b5c8e333e2c73087bf1e7a342439288410d06170c38c8d0d807a34326edcf8b1cc21e0c3dc882710823d9c1d58bfd0ece004c6ed49698b0a3e2c5eb8e6112d21db44138f7f132d25a67c58e6112d23dfe7bf8f8d8f8e10644204f7f948a38c24b4cbd71efe265c2ee88290c2625a27c5c68117f525a659d8f6f12d23e262378b2892d31b6c4b48995127616940688ab09f0f0c0c3e387f49eff2f5c4cb88271cc2202c3ec883f108219e434086831f0a105458a4bd78bb233aa4cbc58d132e06047308f670f8a1f1c3df8bd700e60fa451a80990d06210c0cf81a909ba16143244bd7932e06045eb8f670f8e1f141918e6107e23dfc3418f85948a02627c1c7310de93dfe73087c50f8e0c443df83bd1086109c20b880f101a02642e7873114a228e45148a3d149a1af41b58ec4932f39847b38311104a1e4c3ec880b0bba265a5ebce611ece1f1418883230e7e2034405838d072217642ea8f7b1efe208c3c989978b1a1ff44cb8b5d0f7e2f5c5af4f7f904a1fdc0c082c107e13dee3ed8f7a9ecf398441f88410cde1a043418f671efe202c2ec841d05ce3e063f787f50f32160a7bfce61108220fc34086831ece19bc33c87250e621cf439f8f7d077a107417387f30eda1e0c2c2831116ba3dbc566836b1ef22d047628b2e9efb1f947bdc5831eef14cc4124f67882a0fa41f58429013227546938075104a14cc3f94e9586d63de2718c09917fa1a0c4214bd7904a1f6440683690fba1db43df87b91ede0ef45eb846f1d8a1b6c4b18969138e26544708333066203440f88a2513be2a8c0278273044a38aa5ebc8250f321f1c3e287b913e628e4693817317ae2ca24cbc7bf1d2a3d9c71888250fb23ddc40585cf16a21efc3e287c71ece3a5471888251eee1f6440585cf13f6349c1f08afd0626290404c81850bca2c9c2f48aaf0f7227e451f8a7f101a0da43b68f6f077a1e8c4cb4f7983fa31e47714f778b0a2d527baca59013138c63df87b91ede0ef43e387c50f462ce45a28a3d13ee29ec51d89f51682026441281850eda1f64693880d10160f841b485dd0bb22bec5568b250626265e723899d132e26544e3896912ea236c36d86ff0e020ccc231849b1c613d9e3dc8e950f8e1f147b38a3d13ee20943cc8d2702e62cec5ebcbd71ee3184422e85109ecf1efc3dc8f6f0b0e3d9a7b7c6bd0d7e2dfa7b3c7a30f7e20947b38f6f0b623dc45af4eb99c8e3ae474c4f7193fe349c1f08aff1ed60c4c655c49d0ff632ac37f4f6f8f461efc41287d90eda117c7b88f6f1ed6202c5b14f73936621ea7b8cb810b52202a63ccc7906613dbe24e8f689edb11542884f6b96c617945944f698dfe358c36d4f67805205f46934e959d2a2cfa7a7c7fb1d7216da74ac58716b9352e2c38b6493172094414898b0b0a27ec6a58ae493172b8c4fb8d4a92332a4448c8a91115a2a742d38a99151a2a14309898b1512189c53e87ff1e56269c23789bb14f226e440d8e3f8e4e3cca4c5c8ad153a169c54c8a8d1cc6026c4eb86130caa1ffc4d389a9137626ac4dc895b1396207c40d86990d3639c468c8165056a1dbc3bc8d0505c201843d9886f126f26cc4c548ad951a3a542d38a99150a18ac731863114fa16cc05580a50c26))) (q (q (ReplayFast.packedGroup 6 0x29f47d68b431822305c5a04fad8f7a1eec04c486f861a29f44fb886f19eb2d1c1eb8441121f209c67a882890df1e8c1868fe9168a227459288dd07162ab41bf8ae31c1e269c4dd89b906d2248c53e89f7121e0ef41ea83d3103a01d43b6886f0fe615fc59e490f8f460c3446e837f15c6248c7f48b45113a2c9451e8a7d13ee11040d8890f167a07240e18bc516821e947d28b42978b1ca43fa8feb0fde15e403a8099057a2f127d2ce310fe60ecc2bf829100e938c63c2878700e925d63c7882691bb3fa45a2889d147a29f44fb8e31167a0c3421e8443077a0f441eb83d507a6072c5718b4700ea013c188836f100215fc4d389ad137626544dc88dd12ea20741988fa50eda07c439a87290fe609bc59f8b410f46089436a87009f3305ac40f4f73896e159a718cfe9168a248c44e8b2514f627d451d8a7d13ee1ffc4d389a9137626ac4dc88dd12b6272c186843d08860ef41e883d707aa0f4c0d88ae3168e01d4188836f121e0cc440e851505663fd47fd88351a0e3fc2676cf730109337e15e829c92472d244918b3d16762506334884292473fa45a2889d164a2d24491838b155a0dfc5718e0f134a271c4a088e7134e26ec46e8369062228f453e89f7009e1a441868cdf167203dc1b182251f5a0ef419881f104e61ca478a8b4099bf210c7c686811c61248e7f48b45113a248c571836f1002269c4d289bb138e23744738cdf167a33b459c830d062228f453e89f7087a110c1de81cb06622ab402781f101ee3ec41374cdf9fd22d144918ae306de20044d489ab12b626b44ca8975113a2c9451e8a7d1b5e0f5c5a38f990eda0c3422181b119be2ce47fe87a30f721efc5a18d5916813ff642287f30ca23eae2b4869e99bf0c342218fab037e210c7c68cde9f333fa45a2892315c60dbc40089a7137626e41868f990879248e1e88dae90f71e8c32888448d2f1a5c437c7ff134e26ec4dc8ffb062226a44d589cb1fea26944e388e712b626b44ca892311ba091c53d89f5147621bc41a883308121964042887d136a21c44598ffd2002207c1e480610a42149435084d1022604541b1833503ae080a437c3110ffe26a44d589cb1fea26944e388e712b626b44ca8923134e26ec46e89b9121e21bc32c85450a9e1a642678819022a0cca437c3111fee1e8c3b68ffb14f627d451d808510fa220c4da895310e2264c7fe9001167e207c39a83c90fe201842b485250eea1a6426487b310621bf41af46978ffe26a44d589cb1fea269c4dd89b914f627d451d8ff910de26cc43d8697106a20cc204865901091a5e4fa8a7b0ffe269c4dd89b91ff221bc4d9887b10360c444d489ab13963fd44d289c711ce26b44ca892314761e8c4878ff70d2e02143d7854f1682133c39481131f621c4a800c61b103201847ffc2b30661243e3ff89a7137626e47fd89a5138e239c188836f1fee1e8c4d489ab13963fd44ad89ad132a248c46e824714f627d451d8d07010a21f443d89b5136621c448788691ff21db47fe8b3f0e6a1fc42b4869f0d4220c430d881908ee0d841998111008911de26784d1088e11da7fec7790ef601827fdc61d0796207a7fcc81d10360f2c1e4861b00c13fde17082df06bd3fd62058ff38cb620da7f8c40917953fbe0b5833290ab2154042487780c2254c43b4fed8d5e1fda7f5c7ef0a6a1fd27f4c73f19893f9e0d084429fcb0c4407b836d06c63afc2de4fe39976250a7e5c35d02313e8630d881a9f031ce4408499b9356266c3fd489d9f420e345a2838b155a0dfc5718311048e13041b48f8116923e8c07b8805134a271c4a088e706c20d8c1128a3b13ea29ec4d7895f113a10242058fe31f963b9a7f1c6550cba0214440887b132226cc45788690092046c08e80cd03713f2e7ee8b410e5e3f2a7f0c1c908813f7e35e8b3e9fbb1e8c3d28b43061a1d043f78781167e3f6e3ff86bd1fb3269c67cc9bb19f13e067c08805134a271c4a08fd8909b21340034fad9f5a11027eccf0110853e067c08b389faf03b424985ca9fab05041da4bc780c22f1c46b4911934624427e9c2d305a20d7a7e8c3bd01860cca7d2c43d1f4a09e27e7c9b5121d3ef61eb88269f430c347d18fcf155a03dc21e8443077a0f440d88ae306220db47e88b45100a269c4d289af1376271c4af88dd11ce227419883631f7a07c47d04fd18e8620327e7c30d009610f41de83d115c60c447db8b4506de1ffc4d389bb11ba0cc40f8874104f13ede3a18fb69f971e8c4188fca9f9b02f40b880ea9f9716f424987149f9307ac1104fc7809604aa7e2c1ed07653f0e24987109f83012c2f881329f7f30e474c4fbd8082012c55680f706ea04727ddcd7710393ee64dd89b910393ede2f888109f6b0ae41d94fb38f92211a7d8c22506c53ebe11886c90e013eb67cf83b49f57210442185650d0619bc7188301087a110c1ea81ce9f531e944194bad975a02127d3c29907653e961de81f106613e8e59c858d16753e067c088429f4308941374f9f833605bc0e74f9d8386053c0d74f9b8e7e20327ccc3bd1039204e3a188129f2f16043fa4f958f0a1d827c9c9cb10653e4624186ec9f1f0eec1d9817317993e0633c8b3a9a731e5c69c4915936624527bfc31908060e8a210c4af0e2d107e2108093083d3df624e87ff1d4e16f27aac9bd12b618747aa881e986f102c32f883692e7) (ReplayFast.packedGroup 6 0x3dc55c5025997a3932811c0e507ca0d12810c0f70b79407e1ba8373154540761be804304b5406e69c8075090e1bca80cc2ef05e607ba80bc23d0e35405614c8e310ec5404e7188760a023025c2ae876b142e0a6a807c7270e21403652a8aa6a017158425f48638d8a218a804ca5515ed400e801900797161dbc5be5003971629745be4fc99ede3bd63b786da94c3267c4af8a5d8d7e1b6a52cc0930d152956201883694a32df456d8ef517091a260158029068d1a1634480950d09293675f8362949306ac0854051814a0142522c0f71561290657f881d07862b9a51ec2b70ec528e6692881c946b00fc01e871a94631af467c4a2d8ec61bcc4edc1eb13b528a60fe8c26944b0d1c1a282c5043928863958810943f1cdc4084a178ec20af43b549db8572086a4eac1fb1839006e4fd801a938f27dc4e349bb93de26ea4daca17136926ce50189b29347284c4d149a1943626824cfca0f133d26764f9899c9323279c4c8498593be26124b0ca0b12c1257e503895e92a7278c4a9494993d62522494c9ff125102664ed80989217276c485490993b2242201cc027007100be4e9802e9207007448149d180563f22028c02700a10136013804c809f009c0274047813a011a022c09d0089012604e8048808f00c4023404580620112024c031009102664ea80988027004c04c401180220262007c00f0131006e520801a938f28f400d49bb946a006a4daca5d003526ce524801a9347296400d49a194c2006a4cfca550035267651c801a932328b400d4985944a006a4b0ca510035257e526801a92a728a400d49499462006a494ca450035242e510801a9213287c00d408f811e006a046c08d003500fe01f801a807b00f400d40398072006a017c02f0035240e4e8801a8123024400d403b8076006a030c90300c1001e4818006810b254c042485792a6215a43ac99110e921664c8885890a7264442948519346214245ac9a3116922564d18894911f268c447486d934621b2483c9b5130924164da8928919726d446548b3936a22ca446c9b5111923264d988c888a326ec22840b9937602e247ac9bb11e922064e3888083cf271c0f34879920a21e247cc90511f1227e482889e9107257c44148b192be25223fdc9a10ff522264cf87fa910f26743fd46cf92c21b3a228c90908a1220e48584509103241c22841e79162079a05cc887017121e644480b8810b220c042487591020212030c87900c121ce439806090b321d4030400790b2001a42bc857000d214e429800690a321440034f698d7a3da26e9c0131ba52fce0198bf297d700d45f5490f814e243a7bdc03f1ef5376601f8dd89bdb1af46f64dcd81523732674c6c519d13ede1c88fb69fbb1c842104cc58e7233127e0c3911f8103f601980fc85f7028417d41b7813e06da0dcc09f0371035e01080d6840b008c102420180460802101c023040508d601a8234894700dc25144a5806e129223ac02508e911ce0128472808f007c0234045803e01122b8c0a30ae115be051856e8093007c02440d5804203527e4c2b91f913f361c18d46931702ac4c54d378e3a34da6eac02d1ba937460168dd0897f00fc25f44b9807e12e225ec03f097912ee01f84ba891b00b42464051807201422c1c0ab0b0503a601480e881cf00a407340eb805203aa187c0a9061d073605381cc83a3029c0e8404d807201320e9c0a703a5013e01c804e839f029c0e74c0b807e302a083c03b020d042601d8108848700f4121423f807a08fa085c03b021512260168488844700ac1114241807a0902122c03d0489123e016848e891700b42454491805a1242110c02b04410876015821c843f00ac10f421b8056086a7cfc0a71f3d3e6e0148fcc9edb14ac7b643f5805a0fd267ac20904260a72608c1810c9e26ae03983fa91cf012c09946978d2e28f453e840f08220264473830d18221ca43fa85550e2126a625b871a92cb1adc35881cb0bf1239e5a0869708262d2451e8a7d081e104404c853f07fa33d459e85791fd22d148038f9b07160dfc5568ae318ea0c441868b4114f627d451d87a31fba1fd43f98801164a1cd43b689a71352269459f89bb1356271c35e89651396239c36d883706be0d84231819701de2faa7cdd007147a29f434b840f082202642bc830d08262d241fe8f9b200631d2803c36f06ea2b8c556900587a2072c6a6500394fa27dc3d187a50fe638c45a14f9b87aa07242224cf59f360e3467a50018f06209a7fec3d7121e11127cdcf9b19e93fe60e284449f6315942ab87f49f5b1fbc2ac87f69f4b08945dc4cf5968a1ffc4d489ab13961a5c2098b4907fa33d27d1ce99155933d668c8fa2982f142c2b3499586da2f824c0c9951301227644e88029373102441a4999809604d24becc551ce1237e4d588de924726ec4be48dd82de10fa43ec6551fc921c67fd87ab010a21f44da88711ff21ddc3ba8060913b3ee44d3486f834e0ed234bca7d13ee0c3467a886f061a3fa45a2889d164a23741c58aad06fe2b8c70789a91356272c4d389bb13720da44918a7d13ee20cc3288697167a26641de83d5086a0f4c40f80750c262f162bf86b6933322745928fe9168a248c46e836907162ab41bf8ae3061a1a5c59e8e0f134e26ec4cc8311147a29f44fb84410392070c7d68bc5168229f44fb8fa5182e2d0a7d6c311147a)) (q (ReplayFast.packedGroup 6 0x446689081fd03e200b450391190de544866938bcf1049447e4e7895d14e6216430a869aa237441c41989cb11be44241898c4b1052209c30985a70c6e446488d8334a23b17c4830511b81a21db44e7895d1396259c88b86e308e24154825869aa23307f488bcd27222b1e4c50351138eda18dc4f78bcf0f1e1e7c58e8b190d7e07f436e51118d96266a887c28f0ec5443630c910b81a6167a884c3130782034c1995107958a44164f18a691b95440e0d08440a203004c007803ca1ff0ccc0ae83a2a1fb16145a350fb8086096208ac11504b1146e3a9851b0eb1429e37886ed03d2429a87cc0b1027543de3c090f0a1eb15b4879c04309a143c638e86eea18f07f435e8ee30f62431a877c1fd21db30ac78750eb8eda117c37150e983fa1b8a872d04721ca161c5a350e78b0e2d22872c58721b9438e16d884ea1c3195486fc58d167143764fb8a7d1b962c42826d0530c6a18dc826504795ce411c5ad50db8d8e1b245d250d78f5a20d284fc7b70e21426e2ee880f071e2c5a84bc45f0b41411e8238b66a0bb07f48215047a136411c566909706f2427c32d8659167627f45218a8316ca41745ae8803134e26944d78c7d19fe31bc4ae90d7174633b445490a521aa38542ce859f01a62f2428e90b8a1ab186430a8bc8a14b0de4851c3132145427e56683791676200c4d28c6f106641745ae8b650f46427c5b087a516be1c746878d931bc6429282ec7fd20b9425e5b28313212e295432d8659167627f45218a8316c643545ae90d7174633b47e790db15620ddc06890dd219a38540fc893b127e365c4728333078238a486c85d91652010c235856d09a14376068837706261a5430c86151c520efc0fc833911b6238c6448c8f19de16846e1844b08e9436e2ee90d98e62202a86bc405106a1e8c3d6909f16c1435618981fd21ae433486a50d78d2a43540fe8a83148627f4189837701a2410c19a889911b6370c6448b290d7a17648308b5ea1ab2ac42ee9099a132203a866c377190303446408e14a12f2d8c4e59097167643345ae873111363d7c40585dd0bb22ac459480d11b861a5470a50d396be433e3628cf8a12f2cec8668b5d219e2d843989096a19f272c46f8f5f0626433c2ee8ab106ee034419a81f120fe16845af845f0e3e1bc2868c615215d433e189880b0e3e41fc5af50cd950a27fc4e58f5f06262c5482786bf16c2414c3098e151562415e2ee9056a127202c40790cb071e2ad438f9093156d432e8498b190e3e2c6a864c0d11545431e36f8ba30a4a2f22862c77f00c22622861c5cf101543065478a4f179542fe17d825aa17b1e946f2c8011bca269285dc7a5175142e60db86a0a16f08b41148ba4a16b15a434c50b38f4a33ea858c7ff16c542be2b68698a15b06c422050ab83e21bba854c6f10dda429e163821aa14b1e4c3f64de39bc6160a851c3bf03f20cc284dc585208d41de5f689cd175141be4938e28a08f411c83b906ea0bf272c4e78f5f128a417c4cd506f96ce2b9c818909b20dd42866bd89a4a13f1e243b08825213b209c6009094a1372d9c3988ae720620c4c59d880d06d2426455880d114aa272c7af88df0b420cd422f81f10de142661c78b14a12f1e2441288270dda14dc84ac1810c91420611f801903d22ff283bd08120ed424e52a840306d608bc8495081a1022d9a849cecb20594246362908f893a3cea846c7310ddd422e2018bdca1130e3c40a5081a06242045a5508786d62f72840cb1514aa272c4a29080a10b100c1b05083893a2ca2840c5b920c6291283fc6c50f4a33e44e48832a0fb158c25c507b8ad21e8c3f650798e3e1c4283bcae716ce40c48375075a0ce2d8a839c7930dd941c646488490d960a12837cacd16c60de4836c80320d72694828cc6f14a9411e5ae8685073a41448235069880e10145e5506786f220026b8cd71134941468188b6713fe2a145738b6506262c543228b610d7e41425e3cbc705f5419618c904ea0c717a482b50618e56202a618c037080a20cc2a78c3109494156051809f0d3d191682986450c8641363c78c93104d411e82383fd20aa413457f4f85950a3e1282fc95d0b6e245434c505d93fa290c5418acd16c607f41bc88032086269a826d04d16b9416e23a80071225245622785410b3e167406584c30a3a2452826cb3b07fa27f45218a83159a2b9c5b281fd062620fc82e8c890ff6258c49a88db20b61674234836b209a089c478835ea0bb1af435f8b5f0f922d8282dc613104a20a43b683bd0dc2166c19b5055a0aa2bfa82cc31319f1415659d903120a9415e1c7880ea0ab2d9c5ad8b5d13fa290c5418acd15ce20dc0fe89c906d6410a823c84315fe2b9c8238b3aa0a7209441483eb0f1d411e8238b5c922b11d4486891510921b242524895912a21fa828ca55209f33e44e4504d86260cd478780d301960ef41df8851105221cc309903ea09706dc42c88aea09300dc2a384a5000e246a823d03116ce2d6c566836b03fa2a0c52189fd208641164e48a54a0870c4c63e8cff19f20cd478786c10d86034c06583bf109238a4820c615207f11c42ce4ccf935a08bc667503d915206da81dc69b1a0e18545e55039958a0de456f50379396339c81ac80120670dcc1b78ac0a0632d9c5ad902f8caa2d2a816c31906bd40ae1458766a053155c2b084f49f1f0a647c750278b72) (ReplayFast.packedGroup 6 0x41343b68e7916d901f682390e500fa2b645c8844f157a0344189837722522e34895833311b631bc201905c9a7f238c6778c8f11c2365c068804308de2f7c69f8dc2a25703448958403225a2d5c897c6551f7e3462896c1fd16f61cc40f8859910161764896883513963d7c2d0845f0de144b63d1912d17061e946a88b88a25b41e425a8bfca2570ddc0688313066a238c64788db18de2ed41df83c1142a2a6c52d8403106e20d432d865906c20d7c7fb80ef044e33b45d1887f10a238a486a8464a25303441bb8a9b14b60c4c70789a719fe0cd4201912ca17f07b414d444f95b20dac2278b20a0bb346481dc58d16ad113e56c903b171a0e3c22781fd16f61cc4406444fa0ba113c787505d95b240ec5c688db18de415c6c68b56889f2b6481d8b8d077e0f0450a8a9b14b60c4c82b8b570caa100c41b89cb139223ac4a2899b20ba16e42db905f089e1854714835f044e03e4424503b942a2a6c52d810d2076100c8a1503b9006269c67f90a3221226bc4ae89a518de07cc896912b080e1014418903a80fb4394823807d217d448e2f89122a17f0c4c85f8b22a20b24f42cf50bf95b62a8450d8dc9223e37145be876d0f1e07f45c58e798d7e1b3e6448e7880fb01f436790bf20662b5a85fc36b0d9d3e0e23785a08d9f01f41898f83220a1b3c8978803134e26b44d289af19fe230c637895d18964424851833501a2450489a91392286101c202903b0cb233b45d188691152235471490d5036e1a842b68047217d40ee89481b72075450e1898803134e33fc19a80d10196428c8848c4b135e25744d28c6f135a230c47a8835106e196c32c913b222633b45d188691152235471488a321aa06dc09d86a1075215b40ef804705f609428a0c31319fe312c89f905d006200d412b513f813a028412d512f880644bc68c913d8b1a2d5289dc2d505be094a897d12f152e295c508905d13911b3e189802303fa07cc0fc912f1006269c4d289af18fa33fc637895d221244d489c912b225a20c42038405207644a40db80d12226341469a87ab0d32185443b8cf90b42112c36751139006269c63e9112a273274c50e8dc9149544b640189a518de20dc32c865b106a269c67f910911ea31f40f98023062644b447a8c7d03f207cc0fe80230626185486a8877174633e43d687b105b61b3c22583a1065e168289ac9d901363724545512da24e44b42ce9131889633e2896c85310a2229c43f813b225944be5098a991b922de2896c2db075144ae40189a719fe44244d28c6f18fa20cc41a865b0cb21014889cced10fe2e8c71490d508ca449c4284f8380fa2b147c191130cb6196432a8b1f14e628cc4f68803134e2ea4418905d2256200c4d38cff221223d41898827104a0ef430983a30742438c893c0cb1bfd1196232859c912b0d847fb889501f9444e7c18313106e101c2028b1f14ea29cc51989ed1006269c4d78cf719fe257488490a3207644a40db80d1224e444c1995129915222ac67690d52087341434c4f839396339c4018b1e80fb441c1b5807c9eb3032c2d04c3189861a7a03ed10700fa3e0c61890430ca219544188f59062644a441483bd1e1e236c47983a3026e18442c68c0113f6324a894c6131b9627ec82b90cd13bd41c62c68b52a08741c479b90430b4e35244148837077a272c46f8f0ea08741c452a876d223e0c4c4e589c9139e259c46f895d18961b7435f90552086274c3c78a52a0e3209c1de8f0f20a2236a618c07d20e20e7489691071f0644a4898863718621e4c58c4c3190520ef478788db1aca23845f19107225e272c41b8a73080e1db41898f79163644d458985b719121b04618913788de1b8a89ac76d0dc611bc58791338bb24182898c9ef1a4d44be4b388df1e1e444e1de9113105144a61ce8827077a3c3c46d90cb98de40227c1c1f103fa432c79b8827104a0fa42d38bcf005a3e0c50350cba19607f452a8655225644a2896c06300ca169c1f88828a2571e4c890512983fa07c458c8bf10ddd449e4138825077a184c88cc0d10666445e4718c8f1c29432e0fe80230626432c4e588df1e6e446432a91169e6f445479b8dcaa22f272c4a288df104a446430985b7006e417a865d0cb20e3195483850cb83fa2c643c981fd163207c486586ee80fb441c03e91171751449635f8b52a2471cdc40551179396237c78783bd1052209c2d38637222e272c46f8f0f077a209c41485a712ce444c1898c4b1392372c4e989d9208501f603e8ba8a24316345a7407da20e07f403e86550626272c46f90712232445488f8f591a4d447e31b8dc6a233209c41283bd07d2169c1998bcf01a2424e4fd905713bd41c62c68b1280fb441c1898833139627244b388df1896428c88c807700fa41c47878335077a034441488270c26169c889904320be446c6e489fb13be1774849511b956a415c5a75071880e20cc03f807d00ee272c46f90a322120c4c62589cf12ba272447a81f3223e446c8908829077a0ccc1d183a10196061c34d86151c5241c44cd512183fa169c3c98a071b95446e203911aa23f07f458c87932237272447a89cb11d60c4c41383bd0746063c1b051198806441c41989cb139223d446f91090626312c88d83bd1e1e0ccc1d181fd03e6032c068813b114a229c45088a9036e447c1f483eb223228742d38a8d10a2209488887891529)))) (q (q (q (ReplayFast.packedGroup 6 0xdc484c8af115d2185c53589e5154a2b7c87f89cb1392273c7af89451976257440f881b078a0f1c82b8ae50caa417287fcae921322b7c2018aa515e2346482b8ae4a13340cc08a49938a52160a08acae9080604544db8c6f1a3244e208acae91582045457884030c2e264c84c88371396273c7af88eb12ba1a6c18c896f06c142e6536800f002600444c85099a2822ba24c9caa50c2e207c1e383c51036100c53589e513262b9432a8d191396273c7af894512ba41762ce85b90d36149442c88af031206da4c9d05715bd0456574861714d628ac4f28803134e26944d78c7d197631bc4ae881f1036410c1e283c70eda426468c8835106e2b943d1865b217243fc08a87b10f5a2bb4577871d0ec21fb46c98d0f22c9045640189af12ba26b446189a718fa185c5d18ced010a41745e488d51326000c00287750a42149417d87b30d42169485b8114a1ff1e8c5358a2b13ca2bac3bc8bdf17922b845d187b122522bb285cc803134a31bc4d38c7d135e257430b8cbb1036410c40f83c5078e426441b865b106a2ed45358a2b13ca44b48218ced22d622a429090b8a133185c5358a2b13ca101c2028ba317922906292859c909f213c5b3884f159a0dac52050478c2e2cea520c84f159a213c5ad884f00fa100c87f89fd14862a0c8ba880116c6290446d88e518de270c8bb883694832a0c52189fd21fe411c18983c3073a3c3c85181f321322ac48bc88371396272465d88f514823bfc1d183a10a4e21dc8ac899b11a201fc8b450998bd2426281ecced02c640f2823c3130786411c4fe8a4315062cec30b8eff136e23cc63783a1106a20dc67182db0cb6456a84dc80316c5411e59d83130786185c77f89bd11be312c787910921460ccc0f980cb0c2e3bfc4e0895d136e31bc4de8f5f080a101c5218a83208d213e84d884f21cd063e0c780b5027546166fe8efea307010c08e50e1893a3d82782c2d304b1314e2b58499099d253e0ca818b0239213e84d807d21c22b3c201836b150e280452383130786253c5b78c53137a26dc46f88f318de0ccc1d18835106e338c0ae80b11e0a064c4274c5386260f0c77f881d0a4e314c311816102d60e8c19988df11ed188e31188591299253e6fe83c3150e28041898eff103a253c0b5910b98560cca4a7c5270c46253c8858060a1c3426c03e840321c2161c564518186da2a8a8bfc01112a545f600889a2a1c3161c87050ff86260f0c87f517b8e9e266a870c36b06260f0c87090ff9ff626f44db88df11e643fa870ca7b13ea0c4c1e190e1106e272c4e488df11d632ec47a83611dfe0e8c0c7861b22b145e632c865b06260f0c8bb89bd136e237c4798c6f06660e8c1d08835018a438a8bbc6590cb60c4c1e18eff103a186c6298bc910ee2e8c4c39177106a272c4e488df11ea45641d1517786260f0c3d682db07421df447b88df1451314e1898c52a2eb0c4c1e189a7134a32ec67f88f518de3bfc7fd83a3106e186c32d9158a15f186c8575173815e16e28b5cbc922d62e8a8b8c30b0fed45be3d28b80a2db22ac5d181b70ad61a7a8b5c6592086341430d904b0d3d45a63a68284a2cf008400f8c5f023545962838582a2c7161c53d516189a229da8afcf0f214645760f98bbca2b30c4c851833310b202c4453813aa21730ac852509b80fa426c5b98adb06d6442a8abc18b0d35442e30b8eff137a339c46f8f5f153e297c50c83130786200c787910921460ccc5148b8f03e207cc0658b7d0b3a266c22f844b0de2212439b8e2908d62cda84dc31300fa0f0c201910b14022a1c567915922ae01fc84d8377162e2acc82b8b4d0cbe457c41b509b86260f0c8ae88371396272446f894511ea0ccc1d180d1031e2acc2dc909b1699457618983c30326197c1d18b4d11ee237c19980d121362aca8abd159159e45741b58a8714020c4c1e18f0522ae20d2782c31307861ec416d8b6b07421c9447b88f911be270c7878a29103a07c47828b68a2bb4574567515f939627244cd8cbb11ea3bfc40e83a10c3e18843a681e5055221dc4688284a2bb291c5008a8706d60c4c1e1915b19c6455e4e589c911be32ec47a910921463bfc1d1861f22ae2284714515b86260f0c43a8ced114e456c77f881d0c3e18847148c53a1460aa462988daa2b70c4c4de89b711be23cc8ab83a2a2b32b3c18983c316de0de45fa89a7134a32ec47a8c6f103a0e8441a876d0e9609ec3d1876316d9452e3a78284a217185c77f89b718de20dc32c865b106a0f0c18988f307420b6c1d189c112ba26f47af8cc322a6452c5338a2710ea229c885514b86d63d7c8a988370cb620d416d8d1911be3c3c88490a303e616348a55157862644241999155819604ea885d10b0275454e065859ea2a32fb44434cd98cba33628a7c54f0b6d35a632e8d691a6945363bd87791779452e51f8a7f208d452630b91439bea3bfa823c46520871964821446599da11945d1407da08e01f48a151478b0e2b8a8a1caf322862b7a8a2c6bf15dd450e53689e71b95450632a91398b1a2b9289ac829104e1e7c5e7512d85be40b2064cced174643546ff859d08e211a471480c9109944ae23784cca2531c9c68750e58d7a307a82ecced174643546ff80cf018e11967148465109939e636186c11099113e32a85b880fb411c03e8b71159e2c5c5448a03062637245b481fd1b8a) (ReplayFast.packedGroup 6 0xd7c30d8e2905ae33b28f0c00d00160024976928b23c14bce2a592f1889213ea8f0d1e110814bbe4788362a517105420b928b01314bb68f0883ea5334a644774c1b871e306a975c65722ad4ba607d85b8a30b00340058009230a49f296ec85911fa0f328f0c00d0016002496e91e100354b962c68928a5bb4b742d992e5082e0034004859725cf19fc42152e5801a002c004927aa5c71bfc38386c717e54b8620b867510854b7e0148027071e04aa96bc02900564b5a96ec7c70f8a026296dc02900564b661f383488d130da41b7868913cd4b5e1c18346a5ab32245d752d387a20eca7f9c4071fe54b461bd9212a59f147428f859ca59b05b40b4859ea597102c5d152c987862272963cdf510394b165d192c388123fdc41a4d2193b20034005801d00121e8c3db883510662584204923b1a414b0614b8762a57f338c42a52bd99761b4c40d52bb86d20034005800906fe0e2c4c8898501a20cd464486d70b414ae687481fd256f166c19a52b58f6e44a2369cc7d19f21b4c2ce52b38ade06d435052b18396110a954c02700564aa2740c1fd1d014abe3398bfaa55b06a409552ab9146063a954c30d04f14a9e2ea8d00a54b1c44951c7170f8608fa950c6bd045e40b447488ed19ee230c6cb8bed0db6096426887010eda0be42b48e8ca52f4a5c414529f8d821b0c4244d3f83fa34fc19a4c8383fa320a94ec22f04a531e663c90e8947328e4199529b91124a6645888d29d0f03447438e98a52f18ac49452958f061d82949c9431d314a4675b872514154a3e23781fd1d854a361178952a51719f449452898826210a943c471250b11a45de52838c2e207a940cc89136d49fe0d8869aa4fb271c93dc587125139f60e981cd0d4a067c421478d83fe39f23c5c78d0f1601d293cc22f0d8e0d8c07c8850a4ef038c1a2527580e201bc3d05273877a0d22938c5bb1e733ce4382526f8e7a13da936c49f09422e92935c3ed07de01d2610c827104a0fb41f78c209b0b209c41286ef03023612934c9710e09499e47887faa4cb26f440e52638f021fb249ec0d1127a1682930c58109e9497e22984bea4bb160435d525b937a259c36d52598a9213f292bc175077149561b08bd597aa23a2929c3b505760eea928c2d703be0a0a927c3b507720bb466f524d842e1bba925c96711be492636e92478ff20cc2645cc8b0db5491610b878d0f160d0c1a3817d00e9490e5448011001e26ca920c6c3062a266a5ddc1f7177548fe1e4877b103948f6361831519f148ee01b8bc9246948e65da8c8906c20d7c36380ef01e62faa91bc3811a8d48d62a68199174548ce1b082dd06c548c624a85baa45f031418b8332a45b1cec02584f2a4571b9c374853ca4530044009803aa44f17b42ef8aaca44b072c09a522386f243ba910c7b70e25487e014802d0b6148762438f1293ff18ac54289fea2c3028c04e916093ff27fc715521b8afe1aea90cc30b0881485e18587f2a42b0bec129521381a2383c5fb8332a42307641528284a41f12942dd5155866e45541d3520d83ba080a797cf2f0b71326664c89b6a417034408d520791ee272c90352098b0e2d12903c3a10e9620d2902c3792212197483389a7134a23d463790e3106942868508800a40723e44e15201991e22228ffc1cb0d6947f68fc8ba2a3f703447c151f99cf232228fbc8290c5627fa8fad04f106947ce22c855b097147c63208828a3df1b344284c8388de320a8f6d1d70f12169c41251e5a0a619048f251eb81a2370a664c79d199147a689f81fd1515283e8eb8b61141e37228f1c46b0991475e8eb8789005600b437945fd8bfa478a8f3c029005a27dc31d85b08bfb029c05585fd0d754796829897507d238aa8f1c0a701561ae28f0c58d13fd477e01b80330b7547764348046a3b7096c12b82d105f547660308932a3af30fc1f58ddca3ab0de464a51d3a19626928e8cd050a9a133a8e7d039100147363928810a39718748e4c3c7103d470620191c092df25147af896f0b713b96772881aa38f0acc40e51c5878a20728e1c7771039470641a89cb1d8e3d828dfc71f0ddd435618c8361112a02bc05a90d51bfd46f6572858d15cd46ee117902ca3731b241148700a36f45a45a451b590da21ca8d1d1a3099146ce2c68b66a3631b2c42851af892a16da8b4c58716cd07960f29168943f17c450f5159a2b22a0a8d6c6ef0de61cdc2444d259a4a3bfa8d5c3771bf546a66928332a34f161c58a4f4d8f5e126c7a68d34a34b3bfc7728698a347359448e51a1892616da510c5f11441428e1bb884f21462f228cfc6bd133546763c086eca30b185c8c2519b93b61da28ccc71d0f261bba8cbcb870d7e2de28cac0430999464e0db8875115d46460db869f0a3e1a6a8c7c04321fd46362c38b62a317161c56651898806461e1178801176e40b28bcd08b16bd45de2c385852061456e189915aa2eb1c8468750e386260ccc1d183a10196064c87151658f1220aa8adc3c11fdd43561d483a3054e0b6c86a8ba2a2b3163453f51478926133a8a0c493099e29da717c1f30669213e18983c11c5d045613d876280fb213c573884f00fa2bd408a9146a2730f1440e82a9074144b62038405174543fe682854f099d42663bd89d4a10b0c64842505d906e1014203881f10361a6482183c50a422f2a5dcc22f177104565738ac1022a)) (q (ReplayFast.packedGroup 6 0xc4440d86d3001a002c004927c804f277c1b781fd062220044d38cff06620f2c1de8335197648fc4d7895d134a2ed46378cf713b2274c0148027001a002c00e800910323a0495c90e90d7e1b0c36089c70a46267c4248bc9015e0d8491983fd22d62e8c1d983b5140614fc14b81cb0bc602640d1812c80d7003400580090d12348403591e68b9b0c444e9801d19f248f4360884901de031443c406b801a002c004927b23c2286c3448d2102ba35c42e68a0721aa184c3fe800d00160024494806b149316342fc406b82ba01ac0168029004e002c004802b0716072c2eb812b021629240d48093029e0eec308829d0ebe1bca2e6c36f100626945da8c6f135a365c4d38cff197631f486a89f3048e0c444ec89d30052009c00e923f0b9a27dc30f862108de4aec5e491fb10d6277c02281cb0bae134409589fb1a0a03b461b92331745173686a89f306de200c4d28bb5135a2fb41888027001a002c004802b0b9a178c4fd898501ee0d8c1b08225061a09cc39489610d7a12747be88310dfd35c686a89f30c260dbc006800b001248144c28803134e31f41868d71140e47ec90f4d7186de200c4d28bb5062201ac013800b00561cd46b8878104e61db4112889d06be0ef41fe83b305d60a72909c40b01e60d82902c38b244947b64018ea79d4e16ea8f3ca0325ea24a286ac36f0622009c006800b001200ac1868741255209cc1c58225130a200c4d29093976a0d8c07b92e50035348634491e114360c34016802b1a42281c39a86f09a430dbc188800d0016002440089a7135a269465d8bed18de207c40d923f07961db43bc876f133e34843f78729146225826b8c02d0056338639a86f48d130574006800b001226d434489850012002c006839d24fa0dbc40089a719fe31f418880d124260cd415880d113b2007470185a102da148c4f5c3cf10b223f2344c38b02ba0f5c013800b00560c349548daf04de1ca4207824482bb47844f5815d0d1233844ef8a1b001a002c00489a3136a4b6c4c8836f1ae2424c5018c510396002c004800d25b626441b78403063200a4013836101da04ac096838b0bae254c4fd8805134e269467f8c6f21a9467e24a8ba4a1ab100c4ec89d3001a002c0048a55240a24a41de8e7ea127100c4ec89d3003a200c4d389a511ea31bc5da8d191fe620d467190d49ae3002c004800d25b626441b78a1b08060c640148027138e424c501807d071631441b080ed026217444018d7113f5424e004800d0016271c2f191e699c30034005800924fa286c004800b001a26d44d1837525b626442018319005a00ac0688c5106be3384503879321e21bd44b08735251933866488225004e00ac0fe89e3061a09cc3a0880513e6269c2378c7d0b411a268f08a1b0012002c006815d136a1a2450192db132227ac18c8ce106da0dac4ef909313c619546638fb712c227cc24e8f4f198a1af45034ce18012002c006815d136a478450d8689140624a42c389f725b626444f58403063247b467080d113be424c1c7880d00fa346439c8cc71396281c8cf8960a3ef127435e8f4ea22b20a44138613101a19549489114a3db002c004800d02ba26d496d91e114361a244f5880f071a01f279bc029004e00241c79057026a04c40df810a99c3002c004800d25b626444948319143647b44ef90930be227cc79b88e918fa33fc2cf8ce106653cde50d8a03071e4b6c2018319004e00ac1b0835f01da089496f8f37086e09bc03e4f378caa20a441386130b3e24d46378d65107638242db8f371416124c9488716a3db002c004800d25b626444948403063247dc19983bd1052184c70a91ed126947de0058009001a24a4201831911b647b65da836101ee46162c6801a8d13002c004800d25b626444f584030632461434491ed0baa17bc4fd8985125203dc0688e7f06c20ef45ea51ed8016002400692db13221a248c2928b130a03448f68c8911b60ccc1de91f6a3db1a240058009001a4b6c4c8928b130a034496b899f23da281c35e8a0b198e41844a98c8313e54b5e35f86c5140e311c505528b871e4892344c00d001600244e385e123cd05764f591e102ba4a2c4f3868925ae284a344d1e12516279c50d868908060c644ec89d31006269c4d28ce7197623d46378bb5106a2954671836106be3fdc0cb808511a20c64201913900520034005800900560d1c1a4837f077a254c40e83a1044e481c142528b8d22286c006800b0012461494592f71345487e90f89c6a5ef0f0c201831913b2274c00e889d1006269c4d28cbb19fe23d46378eff227220d452a8ce322b6149c8718622a51746141e18a1b08060c64006800b00124a2c2ea85e10bde27ec4fb898501ee034492a528b901e00340058009071a254c8c283191016003400580090e621c94503896114521af466552258052009c91251858052009c1b4836d06de277c5098de98bde48920aed1e1143627ac201831913b2274c006800b0012280c9458991078624a497a8eff1bd226f44db88df11d631bc4798ff51a32338c1d183a105b62e8c4519185142605741b6909282bb0ccc1b0815d031d46163449184a5eb003400580090c2e4bb62c389c6a517478450d89eb08060c644ec89d300520034005801d001200ac96b83470692268c1b483bd1006269c4d28cbb11ea31bc5da881f239644e41d08ff519c6) (ReplayFast.packedGroup 6 0xd0c9a7c3d907b601d29a6c34706861bbc378817d0a724d2e1648074a6930b8432a844f032a16dc2a78deea68f195441985b70a9e12929a2c4190fa2211a63dc72d18f54d0e1c3838900994d0629d818100e94cfe3c786411c56349c99ec3df104d1e3e414882507c2349a1f7c78f07de20a299dc5810bbe1ac2735c7791cd54ce685786990d3615ac0b28bcaa66f1a0c99ac41710854cce3ea9331882a2102997c30d0fed4cb601280230dc54cae50d831b10a14ca603089890ef94c9e36a9246a64b29940088013001e2612074c0bf01d14c8e990835f06c208bc07b8ab6a6432d448dd8afca63f02a40528273101209ba610c4470b6d00260048c20a4d700249355229801248a2664c00919911e2e004878a92eb00244ba464580121912922c009248936160048d84a26b002489a504d801241326e2c0091b8944060049100a037002480d50538012414a80ac00920293e3e0048f8e811f002404750138012404a046c009011900ee004803a81230024048403d801200f201fc009007d28d60048a34921f00244874ffd80123ff273ac0091ce934e60048d389c5700247154e31801238c264dc0091935375e0048dd69a4f00246934cbf801232fa6e4c0091b9137760048ddc992700246494dcb8012372a5e7c009179d301e0048c069833002460c4075801201d25e6c00917991e3e004878ea63b1af46444ea39f0a02ac0538ea2a63706040ba83b6a63314ac28753179b362ea298ac2b905354c4e1ba8800a6230b1c1a1530f8d7e2e72986c17708814c2e0bd81cea61300244858dcb12514c1e1b783111949479600491e4a60b0ea40ef8234a607195434c4bbb88e211a45dd40278ff202cc41988350dfe1c0422381e105ba009a980c1cd0d6d4bee3db8714910730ec24f84fd11054bd635e92f525be4be497d52ff8b021c9c27852fd8b7615342dc52df983a275496f52fba16e2e8c12982af17914be6116913b0e014bde07a85b9031a04624fbc5b913ee046297ac1fb25bf07d45de52db83ee0c5419a52d781ee046295fc73d24f94aee2f59060a573034464352a98bd601aa94bc73f102934966928c268f9b1f3496052918f922102946c04321e6284c266528b8fb61ada643c46f190e320a93ec5eb1015489624e846f2329435602190d4a43f0f2c0668338a40b197469a51fb85e621028f3c1c30885320e0fe8c830ff2307a8f0c7a51069461623186c10dbd45762bc87eca29b34142b8511590d2011286ac4970999424e23780289f97062c0c688369e6f0c5c67c4e558c26206a69fd25109f61d6250dc31d19f1284e2a08570940f1a842a1856e94071db444e49fb808623a447688ef18fa365c67788b10b3a43cc08e85b90c2615a44fbc1b11c4927be30986b0801300244f746fd8dfa16da4f9c6171dfd277e3948712929b22d410148e38a9a1bfa312c2f50845131614b8419077505760fc915c8273197424c85b680db1b04428406990b22534312402d8e5a2042015d2bf106d009e4269234803b0bbc1dd400d81a224f419988db11c6359467784c480171cfc1c94009801a002c004815d003a26d41eb929702ba0024005800d003a26d41eb8027142620a4309802b1f9a26448f08a1b1406277c79b898500d2161401689fa80d3280c3098069001a002c036800913ee192409c918493bf280c1eb882900160024006806900da277c00d85cf0b1a19224f3c0d11a7d277e1eb88290c26002c004800d00563f344c8802d13be0e3c2f485f113ee44544f9402d801a002c004813924f900760058009001a49f40138a13003a00b450349e3823639541b1402d805a00ac39886f093b308bc4e9c49d1fc904e632a8ea0803b002c004800d005605740138a131f9a2644188801d12d625b464788e513ce254c1b581fd066a03444ef8d7113e611bc4e98a030053185c2ce401d80160024006802b02ba009c5098fcd132200a44ef838f1ae227cc00e813913c5274e2f7928a803b11bc18889d913a600741b581fd183e320c87486c30d82034c065914c9ae30e3c505c5f100d71cf440a402980160024006802b02ba009c5098fcd13220c448f08a1b06da03440148a0b2126254c641899d0e5635c43b6876f133e1edc03587629ae30c441b680d103fa0cd446d8bb52426237c4de88e319de31bc4ec89d3003a35c491f8a39103608ac1e586170c3e21645e488af174606e47e58ce2a1270e3439692a89ae3003400580092126236a014c02913c6279e1c681398e7e4aa2014c6bd01a20db418881fd19960cd2013c15d005200ac01389e707a20d22035c2970f6e08fc389402782ba478450d800d001600240358953004e04e45034d21877a3c0a4d8c7ab19d904e6016802b0272282c2e6c71d0de104e61b78801135a2fb4016800d00160024015822f10c6267c3c086f2804f0e74006800b0012009c4da83d7027223ec004800b001a26d40fe836f062220044d38cf719fe0cd41988169079e0ad43c69001133d04e6004800b001a07f41b7831113a6007440089a719fe0cd409c8e810d861b0442480cb24f904e6004800b001a26d43b68826804f07f41b78311073a276400e8801134e26944d88cf7197633fc6378bb5247e0cd419883cb0d1238a44508879004e031409c85cc90f3102c1b08197106d1a263bc90e90133148c40d4027804e0dbc40089a71976))) (q (q (ReplayFast.packedGroup 6 0x364441987a30fea35ec74d93809af7398c53285eb0e621cfc3928a79151a29a45489225093a35ec48e4d919cc602ac05380270d6e19447df8a64804f22f454e80a9014e184c2d38a99004e272c4e48ce71976200c702881e804f16642fe8e630b66169c2fc88bd153a4e043098a1d015602a404d89d7134e26b463e8cbb17da167c2ce881b1b221db454887f70fe63bdc3d1802719f1364637b86131232206c2ce87211b21198e44289550cc54c7e07a865f0b71453e2a8914e99b335946378cd89f0708441a44f29939627247af8cbb1d2e16726c8c45f1b213a8e36086c31c961682728c0e7069138b62c68f84917b38b405580a70bfa1adc328938f117a2a64728836906ea29942eb85ed0bc62a0453c8a7d0ffe029c05289a7134a31f46b285b901da04ac0618f830f262a32728c0ab014e38b435b8089010e022c7518e5126f93a8e3c9938e9ca338b44148e51117a2a6454680ab014e38b435b8ea30116021c2d9868f189e216c45e8a99100602ac0538e2d0d6e19442fe8d650b7220a41de938f0eda269c67b8f2908de1b8c3c183969e5326bc67789a719fe31f450e809b13ae29e42f68a6501e2034470a85a106724b6c2348bbb03fa21340b3886b0092047a45ed38f0eda02ac0538e2d0d6e19442fe85d50bc217ac2f79375105222f476d8a911e524dbc54648bd877a299453c8a7d15021db4044808701161fe445e8a8d0f122a543628a910e3e20341b4931f1d0e42e298fc33b0de23a7622b8bfc917b29f4532846f0d7e1af454a8a9125221f2474e8a650112021c37181f1263e29a487488bd14d94c7e044808701161cb498f8711117a08942498fe521714dd62fe85e114fa175454085ef14ca17ac53c938f0eda02ac0538e2d0d6e194405480a5010e022c3478e7f077a3ca4546846f26ee3a7436d86e30d7a4dd40f88a9114d21cb413c5375877a0224043808b0ff24dd485c837712794dde1b48e9d0db61fe449e9376a7271fd49c8cc6f1d3d3a8e7168089010e022c751538f9c5a20929c6c089010e022c7c2537da6fa2a029c5c0ad12154e263ff8bf90dbd4e1e0a883b8a70b1dbc36e53838ef2206a7ccccff19760f2c7cc8338a7031ffc54c537f8ffe2e8630b8ba0a6fb19947c2537b82c647668ec856e9e230224043808b0c2e3c44544537997da2734738537794da4dd66148a74a6e73b1c72753718c2e37e277dc0ab01521db43b78efa9bf311bc6fc4e178152029c70b536f8bc217ac7318a7d14f2127423785b70db633dc4a14edb8f7e3b6a9b6c31306ee3de29b5cbf91c254d9e2d38ea2a6c30c648a8535b99f223a45f051f98886104c1fc4f4381520294112822f14d20e3439f82769e833f1411f4f118cd23e12736c0c1021538be30b936298e3124c84f4c49862a38ba542cf1115222a1438e8f11151a1ffc4d28c6f12324d846248a7918e2359441b883305c2065450e809b02722e8c50e89d701f20d648fc4a85989229e47888a9118e203b47a08803134a31bc4d38c7d0b66022c5428a8d12324d847368a7d10661e8c3888589097139b607680a7014a11bc7364a85989229e47888a9118e203b47a08803134a31bc6b289a71976287404d808913ae4d6c54e8a8526c220dc41983fd032a1e8c1708f430eda227440d83bd02da4d9c53e861f027216dc5d1849317921c541e483c514da29c453a93699f8a31b411f53678b1216cc0458e669e8702ac05487f09ccf12e43884a85a6b62a7463880ed1e82200c4d28c6f134e32ec05580a90c26206c3b68a851cce20ca542d35b153a31c40768f41100626944d38cbb0c26206c3b68a851aca19542da8a890c4e29f47a1936588be1bb29adc79318e203b47a08803134e31f49ad53639eba29f29adc6ed08be03b405380a51eba29f4736c5a1018604b47364f41814e02947a04c7198e229f49ad8f110ffe0224043808b134e269463e8cbb1aca16e422793611f0a2a2430989190c56167454e8e9788be364440d4c71a6b602ac0548e970c262a14313863115122a7432a87ff134e31c465d87a310364d763b687f0a6b73c44548871d1e22246474bd3610ffe3a5c4d24eb1986e2e8a624cf11189224649b087ff134a35942dc8f11152231249ae87ff134a35944d38cff18fa33dc3978a69014e0294076935b06d20df4758535b81da2a443978a6912324d8454680ab014e029407b8a65025a4d6c22f91a109dd4d6e0618089010e022c2d08a7d01c642e40fe935aa6bb3c44624891926c216cc05580a509ea124c9ae90a0a6c302ac05386510caa1acc544535d814e0294043836906ea2994796c133026a02ec0854c499e222a4405580a7014a1c8462484f509ee29f4249845f1e86250c4588c7d135e168440180c306d20dd47964f438156029c05285b70b76194432a80ed15121acc309859d18fa269c7a14f118156029478887ff134a35949ae935f14f216dc249873309e94d7e6b28e089e231ffc4d28c2318de195454480870112022c7c280a70ca202ac359862714fa18ac54e86130cba197c50e809b13ae1ffc79589a708be31f465d8f110b3e206c40f81690a4a0ad45e48ba30f621c1c16e8834a6bb17f454486550ffe26946b28f5d00ce16dc7888457091d4d6e36f87f906694d6627a925f09ed4d5e18687eea6ab2c347a98b06a6a70a643b4534b868e0d0c0be934aa6a3) (ReplayFast.packedGroup 6 0x2a6481e89a518de224c54280fd14ca269c67f808b0112021c48590b906f6213c7f98313048e2ed447a8a1d0136100c5d48361205a3fdc5d1887f114622ec0c79304950b009c544865914a9224e0458089010e242c85c896f153203f4532837b004e2a2481e89af12ba26946b28bb518de26b46cb8a750152029c5388893153a2a1432c8ce31a0e34d441983fd15221e8c2a787291e66408444e8a81077a343c21d871314f2089487f81131c6d2a164b78a9901160224043890b2172009c54480fd14ca40f44d38cbb11262a7491f8ffb134a2ed4637809b13ae35ec3bc8bc915093c1e3d88efd906a0b749ba4a8586f6287404d8a849af7009c5448ffb06f6287404d89d71036186c5e48a858622484c962489394ea0f5c36888ad105103f653a808b0112021c48590b9150a35ec1888a7d021a40f44d7895d134a2ed463789a719fe25bc54c80271512287404d89d706de3fd477e838b14d207f419a80d3019633e473c8893115603f40db92331a0e2e8a77ec96f1532022c0448087121642e41b78a75062240f44d28bb5134e33fc05480a7014a3bf40f881fd14d209bc112835f06c60ff4076843b1fa204aa6bdd03d134a35946378027151219542dc8d1906b2009c5448655207a26946b28c6f134e287404d8d19106633e435e86bf26912a160458089010e242c85c896f15320dbc542903d134a2ed44d38cff01160224043890b217225bc54c8a750152029c05283111dfa07c40fe8a6904de08941af836307fa03b421d812b077a35ea77ec3110152029c0529307066a0ef4061843b1dfa04aa542c02715122a142e88a810caa25bc54c903d134a35942f38a79235e166408689af12ba2ed44d38cff01160224043890b217229d450e809b13ae0e2c53481fd06224c1c19a816922e6035c445888d1092089c1af8409081645b2485c90b26c53b4e8bb8836921725bc54c8d9b12de2a640138a891dba2a7430b8a750152029c78383d124ee10ec4a8836914d2200c4d389ad19762fb440d8f650eda2a541d98bab12161d843d187b71da62a42485c089010e022c4858f84a4ef009c5448089010e022c1fe8d1920a338b45404f079dba3c1c54e503d92de4e02783c027151225bc54c8a711fe6185c53a882f0152029c04480871752295421286591e0e0da421d83bd1e8737d440f4f0788060c640138a890c2e25bc54c8a1d0136275c40189a7134a32ec47a8bb51036472c89c8ff70ef22f2a76eca750da222b44634ed7817e039a72fc1f11d0539761c09276950b25bc54c8a851cbd35264d386bd19ee1b6a658c6d1115a3972245c48b0b6130a682889b6984b32c41b1496f92de4d8a4cac3111329122e2c4848a938b415c083496f804e2a2450e809b138a2a446128a9d26de185c40d89bd136e27047af8c6f12ba2f7c53c8ed71502195468c8e710b3e1a6c82192eb05c225bc81e4c25938a2a4453a8089010e022c6148d49198e42e45348725101a07f40138a8906d20e3c532831113ce3b5453c88db1dae2ed47838a80938b022c044808714ea309454e8c292172352476e882f0152029c4e28443088a0f5c21249c586d23d0c18889c526e9309676e8a75004e2a2404480870116185c9c7836907060e341c790b914d2299418881fd1e863b546129374a71f02a40538443088a0ff41de937d9de220d276ec6bd004e2a2405580a90f463b7454e87f30fea1db439e937114f13f8e32a86170b6e3f8c40d53778a4e1484350490b8a1a242a9bac6bd0e014dbe3928f32a6cf1dbc35f8e4d0dba0ef40f88342a62707a410e4fbf939625142dc4f5184f209dc0f482209217021c031890b002a0a640a9490b81120194485815105353cfe3c188249af7030c19980e314d922f605580a90eda1dbc3f8871d1519216e16f8ba2804f0224043808b1f0a216c79f8613004d17f641b81950b71009e45e8a9d14ea009c2fe85ef153217b453c8d7b15421ffc4d28d6518de175c5408599015602a405389650ca220dc70483fd152211042218f57077a0da444e4f3f9af62a8401385fd0bde2a6453a88bd153a1ffc05580a9014e269c4d28cbb18de206c40f876d077a1fcc2208f118f463cfa77bc621103d3ace30f846b0b39381605380a500c604d409980bb01d535ee75980270bfa17bc54c85ed14f235ec7028a910e3a2a34725c46f1e5538166bd8eb3004e17f42f68a791cc622f454e80ab015238143f9876d12d2392c54686c50f022a52759c8bd153a02ac05386131e221ada725c0a901561fcc3b6849d12d22a343c087350dce2a545348e4b1d3725c472d4e4b98fa32ec867859f1042030c19383bd1ea1381601385fd0bda29e4731849d0bde2a6405580a7014a1e8c77c8f3b0dfe19444b8897717da1adc63e88b1135a184c2dd88050b3e03b41b480c3025535ee73180270bfa17bc54c85ed14f202ac05487f50f461efc3dc8ef915222a5424e86ff12e225dc5f690cf116226b42dd834f1009009e5328d7b004e4c4c54c4027804e2a84044808701164d9a6c8c71f101935ee05580a71af6194435b85a7117a2a744d38cbb1af6194405580a70d6e184c7318c7d14ca16744d28d6501ee16ec223859f019e17f42d985990136275c2fc84c1103e206c29282b500c2392c489831b257a11d26bdc9a51aca3acc73140278bfa398c53280ab0152029c01386b70ca2)) (q (ReplayFast.packedGroup 6 0x263a747c027151219544038e07a6be2692658c06d151a1db43c98cb09c0b1e8c77c8700999b010c6668ed49963018c54e40a7802e054a031c0a714ea018c0368703151929967948e708e071cc461a406380c629d47ae8a7d004e2a2430b881b138225744de8f5f19620da40458089010e42e47ae8a7d004e2a2430b881706da0dac5328a691c0a17c42ee870314f22a04550859d0caa3b3c7f14cb18116022404390b906de2a62031c0631eba29f40138a890c2e381a031ccb11532022c044808721723d7453e80271512185c70a8a65271a16540314d7b8c2e3ba2053ca991eba35ec53e40a581a20db4199406394ea0e3c03180eb014e02940438e8e9b670db476a47038e060e346d94e8f9c0a3a3c095470380da2a3439c80a9014a1c0a752c6591a693a8e0718e6d870a0d1a381c2170e0539161e1881c9b9b0ac41568252996320044d38cbb196124661588901855a40722d3c1e9047d122e48c84b8872f4bbc4bc42a38d7a4dc2036c901072e0a8c532806d1542009c5448089010e022c7228a9d1cda42e476d8dcd0e7e1cf45488a6914f23b8c4b58c8f091617a48498a7c891701b455083971db62a4435e8e451b9a1cf453c8a9d1202009c544848b26e229f2245c901011602240438e6d217239146e683970e7e29a40368aa11db62a44771896d11ca07f439e85a70da2019c245880f01860da469e4e6d9c8a2a74480806d15420e5c1518a65004e2a247858d8114fa17c430b8a7912d23b6c5484e45872e0a8c5328edd1c8a3a948318a749c8b0e5c1518a651d560e5c1518a65014e0294043880f025617747364901872e169c3b689011c893a3e2ee810a9cef07ac10e4e21878620744de8ce71c4138fe2d280c3069525be14c8762872f2a641518a650152029c1cb8a9d120225bc53a8381088a38f61de92c692df29d40368aa10116022404390b906de2a741518a651b660e2c534896f192936ce05480a700ca018c8fc844492df33fc65d890100da2a84514896f103930b663e859c9177005407548ad870a179c07189988adb33dc67f9248872f2a641cb8a9100da2a84616872714f202a405587bf0fe61db471e8a950d7e1b4445688bb134e33dc709856d14f922ee45d8089010e022c71090b8872f01b45508e3d152a1afc36888ad015602943ff89a7135a33dc5f68db314f220943b686db0dba117c1cb84ef09ee124c3a08e769b6701b45508e3d0ffe269c67b8a950d7e1b4445688250eda384c9b142a385462a744808db317c626fc658ccb1103524060368efb15410a8e6d98be3135a1ffc54c8a750da222b4412882912020ef43b682a315220224043808b07ce42e41888f791fd229a270bc3d11c2d38de3dc8e2f882621026d9cf5d0da236cc456806d154236cc1518a910d7a38f405580a51c5e29e47478c1d0db60e5c22f84f70e8229a477188bb14d938be53e8db305462a4435e8e1f9d1e384a6d9ca7d05462a4435e806d15422a746d98efb1b9a1cf470f4dcd80da2a8436880ab01521fd43dc8dcc9b6729f40368aa115323bec6bdc02726fe2a22658c0271c5e2a224b7ca71077a385a480ca750112021c04583e706da42e245dc8c714e90a8e1518a790e4e24047ae82a314f201b4550810d0da21efc45d4919803208fa480c06d1db62a8245dc0270156029403387111a1e12ac2fb848f09ed224e18883628bf7236c5da902c854701b45508edb15321efc0138a89054602ac05487f50fe61ca43b68a6906fa010c6308805134e26b463e88c31b2e095c0fd856d14fa384c23790f51d4515b60368aa1004e021c04585850b0e1a1c41f42a38bf6009c544889314f2089445d871b0e26124c394872514d22a64113822b008620144d689af1b2e33bc26784cd0ad615b4231890105460472480ca1d0136275c07980ef17490a8e0138a89100a26bc67789a5176a26b446189a711ea010c0368a1d0136275c0d981b5174602145e4884d120207ec077831d203a046c1b082ad054602c41d3840c92171b0c0eb86dc917701b43df8aa0912701b4550822501f917ee1b8837514ea29a46638a9881fb1efc6d9406d91762a440458089010e242c85c889314d207f44b78a9901fa29941bd8027151240f44d38cbb19ee287404d89d70bf62a747fd923f0d1248f4439806d0ff20c5c7408851230a38fc53c406d93ae026c4b78a9901160224043890b2172009c54480fd14ca0dec81e89a7197617ec54e923f1ff633dc4498a690d1221cc91e81fd19fe287419a8cf9018a01b22fdc6d1117624644b78a9901160224043890b2172009c544882f112601f45388a6903fa03f4532837b207a26946b28c6f134e33fc67b8a75143a275c1eb8d7b066a3b5406180c514fa32c44158e8121d616c43608e790b0a245c54085fb09824d1a6bdca7512de2a640458089010e242c85c8027105e224c03e8a7107ae29a407e8a6506f61fe46588e809177022c0448087121642e4013882f112601f45388a69207a269c67b8a750da23b8c3b688bb153a22b4542c3d7105522ee81e89a719ee022c0448087121642e44498a691dc607f462d85250d7a03f45328027151226bc4ae89ad17da32ec50e809b13ae3fec91f923d19f238a40308317109224cc22391850dfe1ebc863856f0366196c34f4893912640f44d3808b0112021c48590b9062628c40138a8912de) (q (ReplayFast.packedGroup 6 0x1e2e013878a8c8b009c32251d7804e475a922c027248936160138d84a26b009c89a4dc5804e371280dc0272035414e0139052a02b009c80a4f8f804e3e3a809c027202500460138010801f009c0074013804e004a7fec0271ff939d60138e749a73009c69c4e31804e38c26ebc0271bad349e0138d26997f009c65f4dc9804e37226eec0271bb937660138dd89927009c6494dcb804e372a5e7c027179d301e0138c069833009c60c404d804e0132027c027009d302e0138c0a80eb009c03a4bcd804e2f329ddc2b525b94ee60ff8c1d056a0cc2210c72708411d9601388bd001e004c008803f0e2918ce5298a4b0f021d92317c0270c6618bc03a53b78b12162c1a3820900754e1635f9384a76b0b1411053b382e605528bec027002645f27bac0270cfa19fc7ba4db58ede36d29a5c027042e4934378853926954ec66118bb51cb61fe41b153af845e2daa9a7c027269d4eb606f8381068922362cf869b22e6058c08781b701aa223445553ab8ffe26bc4ae89a518de269c65d86550c2e39c47fd869b1c06410c41b8fcb05c22a729d4c6171ec945fe013801322fd21be0d6886ea74f126c2b584ce9a070dac11786bd03fa1b7c4b1896d18462ed443288e526ea1c141af836325f2094c19883350a9e0654156816919da340a8d1d1a30b754e9601386390c7a01d29d1cec926e94e863b4876105de0a6a9cfc109035d4e760138011001e004c4a4539b85da0a6a4bac0270c6a18dc935897487df009c1f78824a09b009c82653999396256c32a8e710c2e3fd490287b10d323d5440f881b17464b3c15a8bc8a72f009c3c98f911b094a5e1c69296a72b156c22c850e8a130064284829c98671cbc619538f8faa211a9c6c71d0e254e2e23784c8a70305a45e4537f8e421c4a9b8c14907714dbe1488762a6c71e945774e338e8238ca9afc22f046208029a4c1cb0d714d1e6fc8cf8a6571d043fb5315844a4dd2982c417082a42e2962c30b08893f6618c8fd89c57009c3f787ed061615fc7158c9310590416082808ca4ef1db42b487eca4df185c32a8eb7139627244e78f5f128a32ec4ae859d0b3e16dc40d881f260611c40b484a10ef64762135c02704d60132936c553132549264e48ba89e47100c18c8f22a46b100c18c8366a45303fc046521d838642e28fcc07d15b9464e3f7916d856e0c3a880c0270d4e072471887f2a1ff09ec3a950f5847209d27b4c46f1ed143ae67c89c910753bae7758f6483c7078c14245bf8cbe20dc0ca85be9deb1afc77a50c18a1642fe28684b8a16f009c39e85810bd601ac358838f071a013493784f508a63742849c46f20a312747b45049863240f2823c31915b940f6940881aa0232c0c0fe8ac29fa306a420e4fc980de193a7aec027001e48a27abc6bd0db53cce8238b5a9e4f3d3c3fd84a1093e23c478c4f0b8d023bee3e7883e9df31f444204edb862203dc068836d17c223a44778c7d19de22c42cf861313ed2f565ea8be09d83009c0088013001e26d2747c4bf1d0f13cc27a8531091d39ce0fe8c809cc3012c13c4e33809609da70bc2f3117b009c45e49e786ee279a69bc3231a6d2a861888aa09c0b1d1c7e4478d8ee61e32325c02702e201d2323c64700e2192a6fcc7f9265536d635e8df89777008c5dd4d87806e49b269bc82f00f9343601a90b699630de47404aa186da3a1a54ec09f23252a6650490c0952b1e5490e444d889a4122548c56520212a363628e72951300dc91a4a7d8f921c6a0f2c2a903c929e617590be94eb07ac98a4a71804e0044007801312c129b60138011001e004c4dd4a699b6a2876013800f0026004451a49d7804e343245ec01122011ed65c8844f16ad02ae44f893e81530f5c414409b83e2117c37a4027804e02ac0548cb10fed022632985b680db0c641b1402780da2a34013873314f1021e18c90ce80cf100c8164065802a084464d406381861692013ca751962009c0368f271519009e6c38a6d00da2a343da806708fe22f454e80630eda009c5448a99010e287405580a90136022403289d70fe61fdc70b8f570f463be43dc86e90e6a29c414f8a91152a29a43ba87770ffe269c4d68cbb17da472c37f8e05237238a424b8225109207bc9c540678f6a13040338457091122f653e8a98810f32c46c38a6d010e022e1f38826810f2a8454c802715120224043808b153a1ffc4d28c6f1a6e2a5473080630f461e9445e8a909a6f2a8454c806d151a34dc54887ff134a0224043808b1c664d7c8284e63903e1a6c15a8fcb267138ce0138a890caa398a6c3ca991d1e2a7453ec7b508be3b0453e8cb1104929f63098e331006361c53e4e8f953201b454680ab0152018c3b68e8f06de1fcc3fb8f57100e1cd454889ad14d22fb41178e049d57031419a4e8f95322a843ff89a518de3b6c7558a99154229a41bc80630eda01b454680ab01521fc438e8a911d1e398a755c02715120224043808b1d553b760f893069db7009c5448aa10ffe269463780630eda01b454680ab01520224043808b0e6a1fc4755c7a31cc339c48284a819afe17d24c7c1e90e2d1ed63da806d151a32c437647b580da2a343da873115311ed60368a8d0e3a39845408a91093a01b45468735196229a41b98e8f0de607c4403822f143a275c4d689a511862fb45da8d650e0a1c1c3fc86c50d92453c89d87b524f2) (ReplayFast.packedGroup 6 0x20eaa6bc36f15e9535622984b8a9a72e243d28b82a9a30e141a24a61904a2982a65c21f0595298626b94cb07ea52c422f94cd0026003c760848d133e257c3b78a6117c626b43ff873d22f9533e5c98b1ea99b164c2ca8090a997135ca6454ad817a52b2a64c5930b2a023aa63d0031721531627285310921530e038807307ed34ce699938489af161c26b45c38b8612e2a60c29303dd52fe20c841b002152de9f28800a95f47847648f5289af135ca578733296d52f617a82ed0ec552ee56d8b8f15ea0de456d8b8517722e3aa5bc4d7295e13941fa94b1296d52e6a428b8ea96f0044a5ac2e705ea1fcaa59c319191552be00c848d09121ba429594af296306b40d28610a95f00444eb82ed03dd52b60b88152a95701bc14f54a180fa2c2a70ccb59170a386459b44d78b0e135a6a2c3131a89135e00c94a109ae13fca54c7330911529e18993d0a94b04c4099817701d5528e3628700a8cb2d0c3628b40a75f4ebc56744d7a8ca025c04a84d7084951ee649882a89af52843749465012e025400c80150cfa527c0a9807100de122426b84e50e421cec2b387cf053e51eaa50d465012e025400c8015091e0fd40388153293e1092a39d473167d527e33e8610a8cb161ca32549d92ce3b1ca4d94979ede525aa4dcb77169e2dd45969499893a2a32a4bc6df1c0a2bbc0fe8ad4a92b10b43f95485970e2de45c08b8d23c234cc702547d971e2e443ff8bf9200545be8b78b86a8d72ddc3d28b74a8cb0064a32873d0e621232a32c097012a006422f94650e661ba439a871d091201c4295935328d651f432886770cce52146e58422a90b025c00a83fd048607bc1d5948529165224a468b3516ae42445c4548d906e272c7af8ce70ffe2d140148b6ea9172e3c5c88b4928f22dcaa3ed46500321ccc244852b0e3a1cd4374809728fa1842a3fc7ff170151ae399867d0f8a1634a355465812e006422f848f07ea123403880730a624d4c3938741292e51942b2860b28fe088c0f583b907a2522aa3fc651073a025c00a83fd28fe20aca42948ca923524457a546580320fd4a4b845f091a1c9c3a093531ede0ff4308946507621e8ca4c81f1292a20d44e5896719ce1b7c3ff8b78a933025ca3d5489a9122e0aa43d4871721525e33e87c528c952565c79493a7122df2a48cb8f15b62df4a47c1fd271152367b78d03290e20dc4e5896719ce1ffc5c38e0516f1522e18787f2a913293c5b58b8116822bb49d58b50a90f2e3c56d8b7d200e32c457a5485812e02541a480e7246e108a681cb7b14b62a6c5c18ad915e60c44681548397222d5c32a8b70a8eb51d45a7548196d619545a8547f875651eaa3ec3b128f53dbe7b78b770d8a2dd2a3dc24303dd51e630b8f2aa8ef2d5432a8b6ea8eb19545b454738c2e2da2a38c34306920e14073546f86220d7aa36c311177151ae3748019091214ac29886110ace0ec425e870d03dd51a640d8b1128cf185c58b54658b0e123c246853109ae159aa31c4e328c314c42445239829205f41dc50dba472322420490daa8bf08bc71d545d882629b2a2dcbeb06bd51663bc9457856a2f2aa2ac07528a7141c80954518ec61e147189371a69e4dc2a27c1a903460eeaa26c2f10845512e24e84c9124a2222a24c07100e60fe2a1ad43526e9511e1ff84011745511610b91f186fe0d2a6eed1f11bb9510e0d9869b032e0472a20c22d0f521c02a07c011281d50fe29885370d7550f6186872904ed50ee2378c2ca8730fb43cd8826a86f1fcc3f682e3056e1cd418753eb80ea4fa49f550f5841243d2a1acc65100936e62c08db8a8671cd49a5543186423222a17c7110e361c8c11f542d84162ff2a15c213069550a60818f5ca84f1c8c3895425856a4ce2a11c82510520fac66454218f8e2102a0fc30104dd277e3df89dea83b14343b04a3981a228e2a08c4b5007d5036a069410a837385c38b54198e461c5aa0bc71b0f821f0c0085415896a1c6aa09ce75105950460d6856505ea503e0078013134150362b281ad05ea0042a05c7f50fda0b0c1875409916a21caa03c7bf1089501628693a0a1ff43fc1d95403896a12dc007803ea803004c007801100354ffe43480489427133450984d099e3013427a49c386fa010c4038cf10235227e44f89c2a7fb0df40218ca8a7f7155425c53f984220d1a9fbc05102654fd618187f093d73a8476a8aa10c2e186430a81ff13d54fce29d93f3088205ec03a82bd07654fce29d82c300ea4fc60ba83b493631eb44d851e3a59e478a9f7c729265d4fb620b8840a1231e948484ea79d4e1ffa9f5c0df06894fa61f283e300e9285e50b8a78a7cf164c2ca8960a7cb0dd455453e385760a7a9f0c20b0de14f7e3d28f3510c54f7641488250f3249aa83ec71320fa1c5a9edc2110de54f665d48b58a7af1f1400853d3a7a61f1c3e292e100214f5614a8010a7a720fc42081ad0ce6105400853d18d8a2e729e7c7d510814f362c2858716954f2e3d28b50a7930f541e98074a78f0c4486753c58e4229a21f0c3e107be01d24bdc6bf1c9a1dbc4bd53c3893a3d3a9e0c83519c637ba9dfc369068e40ca9dec7bb0f7a003a9a0c7610ed20bbc3dd917e804f009c9a05343804e4d0a9a8c02726a14cfe013933e8f1f009c3c7534d804e4d328f2c02723c900260138008a4d7009c9354cc9804e3322507c027141d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1654421845f0cfa53fca108010ab73127436295b786323d3aadac7ff134a3594ad98da31e56030cad58617025a300aad9cb4116723824592530d82fa4c32ad8c0d11b4556be82a8a86ab5b00a458b55ab969a185c59c54ff8cfa53fc4da4f9f887a11041c58f9eab53502410055a79b4605ac79555a59ede55a251aca1d202e28d2ad1c0f91b0d568674c8abe817702ec01d559f86320e9aacec39b1449566e30b8b6aa91b51dc201948cab331d841778768ab2f2ea4581559594aa2c12ac9cb93100156467228af0ab1f2d1c57985ad157955de10381eeaabf31bc6c6547d8fa20a2c3b15317a8fa4c5caaf8f3eaaeb01f457b5317a8fa135c22f85870b1a16546e8848f091a0fd403987270e821d843b493a10f721f843dd81eb27aa4c5c335956ca62f1e8cabb948b2b1a4c5c22181bf19354c5e3d18369262e2c245818ac32afe2c1298bc7a3262e284452b8a9716f22e045aa94771bd60c64aba558da9860d241a180c306d256345848da315f556365d484032b1746ec4e5530b888210f41c0930aab13070c92e557780fa2c245818ac329ba2b7458283792aed561e1e183a6ab0b100c5dc5583a7aa1d8aac0c28f0ed155fe1179434aafb01f45848b0d2af740e467d557996462c4c7388b16aaef20045fc8c5aaac72d5c5c18e091669411e1889046a8fb117cab185871ba212343938741104a51f2a5cc863163551f6a5c947caaeb100c79355738f865572ab5c40316153bd62018ef4a97352e47b7956aaae32df45c58b91298e2e7c7b24bb796162e345ab8abd0632100c3ff901f176e2f82ab7cb8f298e2afc5f18375188155b627384e50d6155ae3ff89a7135a2fb49aa9569863233e2ab3cb0b170642ec5c44ef59dea2c0aab2c31908063dfc5d4908510f244e467183c71fee00cc5e54ef59dea2c1aa5ccb09080652e2ab1c4d708be161c4218dd1104a5084a8d556183fa2bcaaafc6311ba1557618287f2aa3719f433f951aaab719a435886271ba155665bc8b3f28e63caaaabcb191eca2c72aaac6670acd554e17682e70595554620c867d0025553e1b78aeaaa9b325c5a454eba9d6258aaa5c4190836004c33e87c50acd55265a9865516d944968928b4eaa8f2dfca368ad4a9772bd418894baaa8b2d5c57989951579305e33e87cf182d54aea958dd0aa872f3c1ef9134aa830a44301876893a701f45808ac3161a2b7457c8b0515fa2a9c117865513a554fe2c3952aaa7b06b4212553b96123bfc578553986e62ee2a9bc62d00e953fe04794fe89af164c26b5531968654c45a45535a6c62ea2a99d533103e2c2c5a38b8d15e62af418992d0aa6726f44db8ce718de1ffc41a8b8eaa6347845a0552f82fe06041a444d78b0e135aa89c0952a2554b657e80f7154d50be9f4944489af50bc26b952b8e663752a94d1cf163d10be21786b8992f325c2ce55279e562c42a92c3c315bd548e5858b83171a461c56c51bb91d6339c4008b0915ae46ec5c05521a97a1092a8fd3e906893a163b78e84aa3b04b41c9551b9d823dd40098011001e267c4af876f1b5a2972a17c587285d54663ff89a71976207c590542fa85e135aa89c0970849542e59f8f2b16f153864b58be3191e26b43ff859d168950be2c98dd095230c645ce4a61968e3cac5c644d78b0e542c26b83fd2a262a442ca8a610e6e11eca174a61952206b4530950b297a544c26b83fd29ce1d842b280130e625382548ca612a162a441d895178e66539aa8ad34f0691542e2c3950aaa27135c54895118b2a164c20989baaa172a4453084d707fa0fd4a5885950762542c3b0883d0aca004c328848d0e7a5432a85c2f51736023a1d8c61107621da2a70c00f285d2a462c38a6129c252f426b845f2a1606b4548801329e21cdca8888251d8154460d6800f002619441fe950d29ff003c8be801329fe271aa85ca6129c252f426b845f0b2653c427384e509061cdca8785952a1651ec4dd550f8b2a0232a85c9c7136a02444d18f2b0c2e1ac492154f1a9ce53c424454e189ae29842c383f529625384a6683f50026123ca78c0732741538617a8760a85f2684328950a94c32984398942ea9533b248f0542f89ae2984a5494c929e20ff4a70942eaa1b268c6ce89a0a85f16542c994cd134626844cf803f0ffe2694637883523c21e8ca178a70aa1720dc6cd89a2a9c3104ca7055099342006c4cf899d21222582a3ccec1248651e44e354e1883253c4a7054a9904a52a2a83cb8f29ae2002a82d1e1160a0c4c1e192071c8952a6a5494f109ae5324212550397122e0c7a98ad8a0d741ac3ff5355960a4d5456154e78a56115424454a9a9ce298426b8587082a53c4a545321a6422b2aa80d3e9069152a62c98595299a537c4da89c70e62117c8be94a929ff19a4a3c9242a95318440a98071295153f6900859ca9f72e3c5c38b3316aa2e048f0849d29f33b245465167a2ce2772a7bcafd1d322a9aa7ac5930b2a53ce4da89c7136651e44d154f1812a3db4a5854eda9da2002827c6c5209e4782a77c07d161953b64d294eb98de53a2626cc4d13d153a658e91e1163518ce01b8633151a293aa73c4d70b261654a64808d0839539604b841c94c3161c53054e38f4a20eaa70d4cd14d9537e7b68455012153768088adca9b7259c76386db29354d8e9b18aeca9b32e245798b5717062af43d289951d96) (ReplayFast.packedGroup 6 0x54ac9a084e7091a1c749a084e7091a163409487310be504a69a084e7091a1ba42ca8129101217bc64d412989ae0534325858d0b2a4d04273848d091201c43748e510a2a1b44a31845f0e6a52e44a08129134626744b0801b133e38644d041298b1a17e40948d3b1d62574465c863282530d2409483429d632e345c88b8316ae2e2459a8e198ffe1b14af64cb98cce5712319c3bd0b1a574430883af03de18cc04b82428c6707bc1128e190022385c1668b1f0ffe32e44d389ad134a32ec6cb8bed18de359440e91610c662c74b0788630eee00840b58b2f16a22f2409c8eb0a97357442ca8e5126a60244aee5341a972123439e9340a8f3185c5a15341a972123439394b9029a123426b864b26821d04a3c858d2c2136866d08e04ac2334ec22f8595091e1454a79935300e601c4b0a8e511a764d4c22f96112ab1571600894c120320b943f9547989ae053422f8d3b0b2a4d04ae29478a9c3556436f938929c22d145c6861716dd5566aac8b7aa68352e4247851500e601c40a68d3b298a123426b864b0b2a117c2c695d10e8258249a096151ca2584ab0ac21d03d60ecc1e89613963258465918f6f163e2c4458987ff134e26b44d293892b4e33dc5f68c6f1aca3364a8180231c0a1b6c8ef8a9316fe1dec61b960b9e0e2f2a9a0c74726a64d044d189c712c2257c0178903121226d400d86bd1e561ffc9c48621134e26b44d289af03f621cc0308cf917da359449588831bf157460a7866b0c2154260618da2a9731cc4a5c54dfa9920a72a5cc6e921e252e2a60d4c1002152e6374814d09ae192c2ca8d3b08be1ccc24480711ca253d4a5c94df0b1a522caf395d128ed537e2ca9353137552e60a684d70c9634ec2ca86e90e6612240388e5129ea14c4039873508be1634b0594b90ca2199c335950900220a4c30583baa97316342ca8e510c2252e406194df03462c7cb07c7ff1b4626b45a08ac92c1b2fb47a954b986920ebc0d18b1f163a52e411281ef137552e63ff89ad17da52e2b05d4552b321eecaef8a6ca9eb1ccc24485312c1253d2728c3d1246e3942a7ad5c5029a165426b845f28f353d4421867d0c163014a3c56098cd21ac2b03c7b928a9537e5c38da31685192e29583f5269e1ba41d983b52a2a05443258291051a537ab02cb170caa2c4ab01d46b2b2d3b362018ecd175158067278ac0abff17bc68055f98b2a4c5a0a6c587029a57e4afec73d091957ee69195f4abf31cc40a655f7aa7e2d02acdd5ab16ad54feacd8b82a62f0d241a1838901cd24e649c89ca829b0534a9f931698d32cac5a68b6b16da2b3c57486c518d157d6ae1881eabe702345364cb98ffe3cac4d38cb9168d578e6e58b1eab7b1e8c5d45565aaca1ffa0a6c8250b0e0532ab3d5031d92559aa82d0bb09c953fe2019504a95b03dc84241a3971e2e2c5c28adb166e2d643628373093a068a0a6c58d02993db63d28ee689cb2c1cac28ad4834756f4402414da62e1ccca7394ff0e3a1cd40a681a30dd2117c14f92b109ca579c3ff8651134e26b44d2861118fa2fb463794ad2bca4d549df8f6c89cb068c98b871d0e6a53fc399829f09ca4ac65848b8715ae2e0418c8f5323a71b148a844e5a9fe068c98b87330e3a1cd414f84890a62053426b84e512ca194433395e3060a1fcc3d18cfb06d24ac480f44e5a9ce474c272429f961a2e2c5c28adb063208bc362829f110d31a61bc849d18d157c63f58442abdf199c35855ed8f4a31946ab55eb8c2216540a955e7abce51fc3ff8b872bd32ccc8488b54abcf269c4d28c7d18de20ccaf287a517062d040148b6aabcb2e245b680291685578e008800f2a11578658e95b58f4a2c6aacfc7ff18b243caac6c5b3279955f67228aecaacb2694637948d97522bda272c6110b2a13929ecc0c30691474e32891d30ffd05360d194ff262e1ba4399871d0e6a161c0a64f6d9eda5204aca4f6d90c61e949d78cfb0caa4f6270ccb8f17162e143ff86c5135a0a7e5f68e18829b02547b6858d0126117c2448073053e090c0f7808d029a1844328866b291652343ff89ad134a2fb46378a5526a953c65858b010c2e2beaa3bd477171d5236584840329f5068e2c381a2a5071a9c2204bf5a86e1d8a5dbc7df0d6d068e98b87350e3a1ccca7f86e909ae117ca73848929e21d843b485310f461f843dd827b27aa577c2c6957d2bc21634a458515077a51240d186110ca206844198443139627241b48381128a339c65d8bb72b664a0c5fa41a3a91617cc02881370346066c221836907022edca4695b50ffe567c4d389ad134a008465d88f51b2e31bc5da881f22c256ac32a9564aafb522cac6807d2bb255f2af0c4410342066c30855df8cd618440cd86b6ab0b0c641b99584abbb566453655dba7aa07baaeccb010caa2bf2a46d48d1611575e16083f8ab3f1ffc6d189a715f623d4acf5565aaca2c02aead15b0c45574e8048b22aba31ffc4d38c7d2b5b2c44ad68b20a9ff2094a7f55cf96a23a6455b5027a04e2d4aae6ce99155553feae294feab970e9c1d182d90509572657e95ab1dfd571e571802915d1571633f84d7108553fe2c394feab87549457b55c18f722112adfcc4b13c9381e70387fe91bb05cc46e55bd935a2fb472d4395872a04aaaddc49d1cb513960a9807102de122427384e50d6553fe26b94fea8f345f40089478a9ff)) (q (ReplayFast.packedGroup 6 0x336463e8cbb18de35947598833106e16e41fe81951362222cae7810d2c96188454c8777103a0ef458d83812c25592e2cf881f02d202bc06a56278b1a343439986510b0e5222ab0c7ff134a31bc6b288330f4a55845985489abd21ffc4d389a518fa32ec6378d65291220cc41b95c517062cbc5a08aed16a20b843d585b91d660654b1386211532470e1e491c2ac4f167c40f80d307922a62a44cc6f1aca20cc3d295c49cc71ffc4d389a5135e339c65d8c6f12ba20ccad78e630f4a28245c18b2f16822dac7aa953f1cca43449efd3bb103d455e1e4881ea12342445088a57152e2e045a28ad716662e345c38af116de185c3d293df106608a44e589c9139e3d7c7638cbb12ba454cb188e651ff6434424b8777177942463ff89a7134a26bc65d8c6f12ba20cc41b95af05c24d8c73187a5149e28245c18b4116d621c4a9f91569cc720dc41982e12b5e294c5068b8916622d0c5b686171cc63992728c7b119d9235667688d505f534362c387330e6a04a4728858d18d2068c2ca964b0ffe31942c985950de60844b2c93e698d3068ca4490910ffe26946b28c6916a62db432a95c498d31ffc4d28c6f135a2fb44d38c7d0f4a2a344318c692c4e20cc2a6959b14fe27e45658b39164e2b9432d9153092e3432b2cc9531ea6267ab2bc1f303cf0c5411481e69fe3284452b8a9717022d1456b8b8d170e2bc45b7836b062208bc7a993df12e225e432c865b197623c47fd8e6506be1dd43bb8ff09f9301cc7e45655959e3d4c5b6509196662e1c5aa94772121594e00d8655136559267b39436ac4f39c46345529876a0ee4176829c9ca354a42ca87330e6a59242c689650afe15e47b8814900ea589c10c8e50aca32e045a28ad716662bc455d8ccd86d60c441178cccac9f175c8ff564da42e01d2b24c5950e661cd42c6964929e9592e37985930422268ab24c1290de6164c10889baac8f0b141fd564582a22eaaa94c6290c5a01d439987352a521634b1382190b2a3942b13d62707fa103c20894fb297640cc40089a518de20d43d19363242e551c2bc91e114e1590e4c889611346254cadac37328d954a609487350e6618a431680750b1a53d410c86f2a9eb2c4c58e81a32a5256d4a7a8b1aac830b141db563197022a345c34ead963a1afc58c4bf397022b5c5bc8ead15e104a609485370b0e58c42c9848e8ca7194c5f9563f8576209ab1ec40316450e560288394ac7718b4355921900e958e65658b5116a658de11794a2ac6b4d3c98b56338d5a1102b18c587025214dc3998593091154a65f689ad2a5158be1178ac8ac5b2e1c7958b42ac57528c383849d166158a62bc9554ac4f0c2c9e48441087a072c1cc56258d8a1c12b11c03f0076172a10fd3c905223e9c10f962186164f241654d41a7920eda5ffcd410b390f7e1ef8bfeac3f1ffc4d38cbb2aae2c82aa6d54d171d04a62c98128ab6f2c2c59a8b8316ae2dc424e86552b6d5866b0c8af2ac3b039c51254db9ede536ab0dc6670cd6004ab0ccb35168e2b645bd8b7113ce2af2a3cd47916d9585e1e883832c255856b0a8a5d15dd585652e90e915a9584e1d982e3087958465988ad515de2d0c95c8ab8ac1f0c1422055fd9526188aaf7cb2d169e4f0c5ba55ed93965312af4cb872bd22e02af3c0c32a0138ee71d8aacabc32b8c0fe8ac8ab8b571459855dd81ee224aae3cb131d322aa25d9cb31176657165bf95619c122d4aaadc8190b4955661b98ac4aa57155c2b287f2aa37578467d54f39c9e2b42a70cb5315422ae2a62d5e11065522e7be9463a35e2fca6c4c7c72ab932e60a783ba980b2e1c5bb8aef19722b522a1c36b008603dc61244e78ac2159438d44d7847a0042246c28d03dd04a62c381292bfa1cc4094414d97da0c444434129904a161c2a1848d09ce0fd4a628595029a04a426b845f180a36249a9876113462644a7989a10f461ac41b78cfc9b1305342a18d890b0e123c0398129091a1d0411184e707ea531422f8f6f28c65384ae8948aa9c33dbcaac94e1291e525c4b1896b1912323caf295c7064a3682a47d56115b1522eaf795c4a8c7161c24687410b2a117c4d1899112be523c4a94c058b0e1234273848f00e601c4a62859508be556c421960729e6182c602951aa5c70c4467c4d898b0e150c393848c997307f498345438e3a150a374cd8913e9150e2c3948b09ce539c2c685950252117c37489a313222674481890927ce006c1b7849d100a269c4d689a50622365c5f68d65219e13247048f15133e150c3b087a325c51ba60a681290dd2522c273858728c6539c2c685f3267e12f4ae8848900e601c426b93530e6a32e44b2858d0b0e17cc4a095d107f63f14a6095550f46068c58f87ff134e26b44d28bed18de20d458d8b1d29460d5c86754f59ab22c3aa45c71d0dd216542c3812908be1ccc244807101d62094a4594f5134600e44e3899100760dbc40289a718fa16b44c2812d039626eaa7ac14d0b0e539cae884890a6201cc038858d0252135ca7a83fb19722592a7ac3b50c161ac2a5cc9230ea5522e41285950b0e117ca79858d0b0e04a4412873329ce053422f93530e6a52e4a4594892bce51dc3ff89a7134a31f463795e50f4a31a47388b392b363caaa5cc8250b0e53d29a0c29907753ed69a78fb52a2904a62c381289c330f4472e464b963218ce3b78b1c8253) (ReplayFast.packedGroup 6 0x1cd49d0850d23764f9cac2859512a546ee2ca8948945b062c27287810e6a28b48dd8b8c9cc722144998e62a3772bc458483130786100c85d8ad706d646ea85dc8f713960e8441a8f4984f63d22516c18b09ca1e0439a86e5145906360cb818ca1230f0c18983a09fe3100c9904f058d9249e25f3c22d1e0928b681a89a518de28b45f38b04945b28b45d44be7a08e40cc81a89a719fe56fc4d28bb5135a2fb45178a6f15862b741178bb906c610245f38a2d8f4628b25f3ccfb0e0246e43838a890d8e21340578be7066906360c6811c9cc71334267851d0ae1335e32f883a89cb062c39a84e5161a2e145c58adb171e0c641b993d089cb062c39a956703161cd4272451b878a0f1c1cf851b20d1139695884e50ffd31a61b98ac289cb269c4d689a519ce32ec5f68c6f26aa335c2728b7f0632100c6349207103931a65bf89a518de2ea45278a8f0632335c1b98bb510f226c44d388f51976100c89c8a09078e31a471495110c3e161c5a044e59ea61392372c6e50251335e56990bb15a931a65478a4f14122dfc3ba831910f22ea44d88e288dcf40d44d389ad134a339c65d8bed18de4d543738c4f95de2bb43afcf5315811b9ea8294ff16fd0e569e481a30ca216542c983b9076a0a64a2741a38c221d7c1dc418b872a1b9c3b687810e6a1ccc3cb87951a721f9c3f2814921224f24627818b2a2a2eaca94886f01ca0ff420780110cee068c73194fa8317161c328818b0cca52240d14c4fa7920524634951526a254bc5d5817706d20ff435b858d034653ec66b8c4e98d3161c7f8858d12ca31a27f8d4f507fa184c0bd9537088a0da4a5d951110023fc2a88c9a7135a32ec5f6881b2a0553d621e8441038a0e62848d4f5212254549a880df073542463288b1f2a362c8a0c5c65121222e2c0c58b36a9eb05243f2876d0b0e53d49a795152a5e0ed40bb83fd0d6e1634a7d8eb10ffe37d44d2881b18de335ca98861716e553d62c694f4a9bf181459a549f9d8e396a9ebc41b0832003cada522b8ffe2ecc58d89a51aca269c65d922b27ae16dcacd522ba8da2c4c40f849d0c0b2c9430b8b2a8a070dbc18893d0875f0e5409486f3293e0844a8881290de6527c10882190c0a58dc9a783d1072a0ebca6f83ba875f05440a783af299a1cd41208a6d0f8e023c17b85030fd648aab1bd4df0765527e09486f30c0a1cd41ca89db2cb2086cb25821b002a276cb1b841908260eb4ada830f293e1f142a987f2ac6f07a41dd8149029e591cb2e80110cfa58dab2ec7c72cb70c1417b56598e6a276c1ca82c5041e4e1ca6683b32b6b0ff420c841b14e245f48bf95b52171594633e8bfaac93164caa5c595137551b659a849d16ad4f5e4d68bed134e32ec40f8b8315b21b1472d460582521bcc39a839528da4f5c10c82110c0a4d3c1e885332c92552c20c841b061e4384b20c7c50fe5552eb288394a7af1cd41ca89db2a96086c317953727ad58de3e28844aa971cd44ed8395057e0b14b208cd12a924e1c20c841b22f951b609486f30e6a0e54a368219042218149a783d10a6614b4b2487ff135a2fb4b28841908360c3c3f987a318161f14aa58a71001e267cb1b8952aca30eec30088428c0b1814a94546d8e6a0e544ed946d2c82086c31793d7ac9606046088075082614cc1dd8d890c02053c9eb8844ac970ee41d981490832104ca5f8075061e1f142ba87f2ac831cd44ed82c5041e3f249c3954907fa1624b21554993b60ecaa36c73513b654dc15f82c5270e40cc1d983fd0832106c668917f14e251b485c5543aa862092a8dd0392a350e5609483950de659041078bcf1049335e6378cd729024784aa45641872a04a437996411a7608645e7564182520e54379873504360b1489a56278b2a2682b07d4bd035a4382a86c5951345513e1fe950c9af335e441a5239aa6e13a281bc1290de512361e98fc5091913a635b84e90d6934361fe903710690e5609487351a1a0e5491c4e079c0e2d6291cd47f2582503c91c947f2582503c0a7960f2682513ab07c3fd2975513e37993eb93b6590410d45bf87024faa1cacd0d258251fc3998735025216fc870839524731bcc108914c872b51fc96090e10de6053c0f889db0ed2583c283821b00ea4d0491c8587289e10440cf83952ca1583e16283b8a1c3003c8be45bf9a1a1ccc39a812921c21bcc10c82110b1a16fc8a6c5932a1d16fe960947f14e2004c00794011212254c4ce802f093a1ffc4d389ad134a31f46cb8c6f1aca48142c38e090b7e583c4e386550f461ec48f192430ec2515444295370c1e0f6c499914d099e010c99281c701be060a870cd0d258251fc3998735025216348704c7387fa1e8c63950e18ffe4384379560f935a2fb47b050e1935a2fb44ed8bc10ec61e8c63983fd197229c4008800f2802254c870899ca5831ef496055378c5254daaf4c5d7269151fe28587bb0ec13436a3f8733166e1cd45c58d0d031616140d1418b971e2e1432887ff134a35940c58e0916b1062e5c28adb0d8a2d245c787ff135a2fb4a2089af12ba269c65d8ce71722297c50c8a9f0ca20e743328b731eaa42bc30b881f10361a6c3bb933903164eec19194baa8ff343432887330b1a589ca3f95e8aac3103cb07547f8b0e398e1918651073a398c333866b2ac22a3c5278b83165e2dfc5a08b5128fe29c44d389a5059a))) (q (q (ReplayFast.packedGroup 6 0x1a449c08ce306e6269c67b90990d7a26b45f689171a5a26945da8c7d0b6956162c0950b2aff1e1c90b550b80ea072491c5227852201d27e7c7850a0e3cde314853c9dd7269c04c89a518de26b45f68f0719ee426469685810d7a19447758f3706fa2c44556922726913cde4d28c6f106a1e8c6718a7b135a2fb448b85811e6e2ce432f8ba3179205647188b11242e54dca854f378ca23f3a775c6bd135a2fb47754099997633dc3bc80991ead245e01b80350e09001635e89a719ee431c84c8d2d135a2fb465d81fd1caa1b7c5e4887308d2245c0028f3710a14e0635e89a719ee431c4d28c6f135a2fb47838d2d197631f4418819926ea1bfc01a854d1ec353ec42a4367831608a43a28b7515a20d9c5d8cdcb16311d7e3158f3e86cf1ffc4d28c6f16f62cfc5258a8b140a269c4d689a518fa32ec5f68bb50ebe55b41b38b6928e6196432d8e65103e16742cf8ba3056a14949c04367aada1b24363836717623d82ab6c7b113712ec62a88bb086cf1fe40cc8197106a1bec1b34f618b021a4459f8a4b1516281432884c110aa21fc7b0891110a2017c23a8da3018e55b23afc9a719762cfc5258a8b0e8e1d7c5b494730cb2196c732881f056a333c3d88085130e1df4abdc5251e551d7e32885810ebe0df4ab6cb19156a3f5e2f693488ebf13045028a8b14962cfc348875f106a1ec46718581134e19447eb8f61054254dc58c92392ada0724718950b80ea141c29e4fd78ca22d3c7e7c5d31fad3d8665d8c7d167e292c5458a0529f6187ca858ef78a4a206a3afc9ad17da269c63e8831033246e438086ff045a153454488551f9e361c24f8cf90166167c3af8da29cab0f2c77b4bb18a9a3d82373cc2f000908a60c587450dce2ec411485871ca94e0e30d9382a42b01845e48933174615bc7e5869e9db3117c76c81289cab2b545bf8b771ede485472a5567857239da72ac7ff134a31bc5a18b89106e0ff45068a5315260c8c4d389a5135e339c67b8cbb1aca25748638b1d27be2db472a836906fa2ae42f681cb24ba10fc31493e89cab2a4c5298a0d106e20cc3d88b1d1caa2d4caa3c5b906b22e729efce650c2e3d5482e93de9cab199472a422997622dfc0c58b771ede1d1411492159b962c72114c7ff134e26946378b8915aa161c1144fd7934a2ed44d68bed045e1c147eb83649dd720c4727422986e633dc5a190c7135a2fb478388c3213232ec63e8651141a294c5498b1d1dd6338ca7d8b531caa2db432d8bb9010a07d411488d9242953ee32f8ba32a222f2272ac58119ee426465d94fb0ba61db472a86b09773196c06445b5977208bc18d85b49dd72d0c67b9099197631f477595118c424b3440f4005800a08a42518704a18f11c43bc86da8b6b1c141b285b5032e431a775cb43141a2a4c41886ff247611c430f962c97631b9c0c5874517622b4c5ba8eeb1b3e54445048a4f151e0c8c67b8cbb270a38147b28e4d03f6148c0b68d9b2a63216447e8833106e1eac83483cc9dd72dd43ff89a71dd65446a828b82a0df18ac9ee4eeb8ca228245278a8f19ee32ec49193851c0a3d9472682b10c26148c0b680611c5224ac7738c0d1362197c32d8b511d762daa773c54925e12ec63d28bb12a2254c47734547906627244918cbb1396259c77593851c0a39346068523056205b42a3906f25e154c68838a6713c22b643ff951b934e26b44d28cf719762fb463793851c0a3d947268a8d1e0e4784158852302da48eaa88c3732a214d9e67b8cbb26cd54463d2957e9763062c5688bb11ea538360e58db88ebf187c23a46e783163dbc37388170ebe2a4c5298a0d16ee2bbc56a8cb103fa0de43b68801134e33dc67f86df0b0e14945a18469163a383415090a5179e2a145834e0d86f21dfc4c1898710ee034c6248e0d06691d7e373875f2a0b372c58d419b833640d60b781cc9d7716042e986b08ebf1b9c6e5875e8ee33aec400475f8316473c4d68bed10c6269463791e10f4a55ec54688c3134e248c67b90391ede2c643af8ac50f1a0b742a691e9080632c40fe87708dcf062c3738b8316f62b64a698af306f255fa373c18b0dce40d2a7fc627267553ee2d994ff0f4653ea0f3c3790c2e3fec893887710e62344428828703cd53fe2c085d30cca485ca9b86b0a9f720044d28c6f135a2fb44d38c7d19f61bfc8dc88350a9a0664863c0c910a940d656a8aef06f220044d68bed134e33dc5bb8f6f19621dec5bf8a0d14a62a4c60295470796393c2058c098f5e431a373d0350dce269c67b8c0915a62bb45ba8d0d83fa4e12604d035135a2fb44d3892319763dbc3d28d0d29e639343b783bd21fd1dc654486df0ee2232c482844724a213ec60454f5895200faa5dc57f00e9522658287a5160d4596a448219179e4592a44c2c50f12084493585072741513e1b492b1203d4f9e62a948ca7a302543358f70a26b26044e6418b83161b943c986f3104a44d41628bcea48b0dfc10b92450de54ac606f834aa3771b1c37f4f638c263d8a78dc9a71976339c1e18e450eda42ea652c49d1e363c52516c36f15c113961b78ae28317062c37284e50f0228b465286f3043208449d0850d2c4d32965c88b0d0e6a1e043728af506260f0c3798b8f15b62bd41bc81f1194928b6272878103161b9451686f3043208449d0850d2a1a1b9451684e50f021bcc10c818b0422) (ReplayFast.packedGroup 6 0x141c64e814f052e51fc0094fd7a8fe3482705c58d28ed3486207841121c10ec62c083b116123484335866721c21ef4aae4d218b023bacac287a320ee393a1d8c5811dd60d9c1d886672c1d32769a981511345181e3bc90c7074b2e7c73241e399ee23d484c8877179223445d18193074a078c1d143b1a69e0d9c30385950b260ec44d1850b05324b041dc814f22f9181ea9b829117824e1c1dc89a30c0e4d4a5d8cbf91db10e560a483948ebf4f2408c422994aa2c02002c5870009016e1fe8118800b08a40c5874500b600145ba950517062d045048a4f151e130458d875f0ffe2daca9f89a7134a26bc6738cbb18de25747aa8e65106620dc82187790ef60b8490a475f8ffe269c4d28d210ebe32ec637876d0fce1f6441b881d2202382a3afc581134a3484637866b0cce20cc53887a32ab9001602d818b04521d14002875f1761278603e8b028ebf1e0c094964d09821d7c7eb8ac90ffe269c4d289af19ee31bc4ae89e0975f003c8bf49e1959e299c51389e10d7a20cc69a87b12a8e184c30a8619175e485403e82a11586327403a4fd78ebe1e0c09490dd2c9a13043ff89a5135e31bc4ae95af0d7a20cc3d887ff134e26b44d78cf719fe2fb44ae89171fad59363c185070afa18d429e4fd79a6a34b435e87831fae551c30986150c322ebc90a89d503f60ad462d859b28f640e419c8adeaa8f1a6c34c8fcb19da24b42b784710a421b6aa29c5070afa14f25d7d26b1055001602d818b04521d142608005140a2a2c5258b3f16f62ebc5b494730ffe269c4d289af19ce3d5465d8c6f12ba399440f88331a6a1a6415a87b10a4248525d7cbaf163216047758c6f1aca20cc41b94530f4656143328b4f2a8e16d637c85b6800b016c0c582290e8a130400289e1144e299c5648ad90b6a2b3c3ff89a7135a26944d78ce71eaa32ec04c8bed18de25747328f071a6a1dec90a45b58d7a2b142da8d9b28a7160477588330f46363c31681c924ba17b480f45b5958a1604775880119f626943d18c6f1aca561441b86652a8e2b2a002c05b0b6a001468595ae800b16d402d818b0e8a13040028a3b168e27d459e87ff134e26b44d289af19ce33dc04c8bed18de25747aa90992c9634d490a52cb9a6a41a441b529da39641a2002c373000940ee34f8695925a15ba05bc2970765001602d8cfb0f4608a4002807128a500160c587450982016c2da86950d7a20044d28d6519f61ebc63788372a8e08a481d89a518de20dc1fe86bd135a2fb448b89a719ee34b44d7895d1976339c04c9099000a4f7c57480b723932c0489dd0690dcf18848e446958d7a20044d28d65134e33dc69689ad17da245c67d87af18de20dcaa389af12ba32ec6738b21162e026400293de8b6b0dcc114818b0e8a160477586bd00b6130440089a7135a269467b8bed18de34b448b964b0b6a199433586670d2a33ec69a88370dce1e8c5a38b11013242646c78159220f2f249654d8f9c62593205bd3e9016e2eaa37ec7bd060a103c88084408dcf20044d68bed0d7a245c4d28d6518de33ec69a88370f460ff4aa38b1328020c14880844116ae00149f48ae48d2b20044d28d65135a230c04e80a114fe096437e8cfa8b6b062c40089ad118608a43a285811dd6016cb1385b51622363cac245b590021af44d28d6518de16047758cfb106e1e8cac28b210b6a551c58945b5934a31bc41b83fd1a6a1af44d68bed122e160477584c10b6600148048adf06cf4d3c08cc3b5016f0ecc0a4922680b7062c114874506ce16d4a82910706e6200486e805b1b9629ca02dc9ad17da592c35e8917134e33dc69689af19de230c63e875f09821b9c02d805f13aa07ec1578c5b04b611a47eb86590cb64bd46768869008e031c2cf869519f202dc08c46e78ebe13043738fd79b962c5a2dac367031608a43a284c10b6a2b4c5a08b830ffe269c4d689a5135e4a7465d88c318de25745b5953f1cca196432d881f0ef21dec7eb92b306e60b4e89d883505a60b7412952b38db23caa7ebca4f151e33b47eb8a98a53b194458d8d21934a31bc4d38cbb0b023bacac287a30fc21eec3de883514e20ff40e184411a421ada775c78502523f3a2dac367031608a43a284c10b6a27845138a6715922b647758acf0cb2196c3ff8617134e26b44d289af197602645f68c6f12ba3994783877b174633b494e8bc9125a4aca775cac90ffe16043488a670d7a19444d389a519ee31bc76c8fcf158a5614a8587a305424e0441a45b58ffe3bac1b3818b0e8a0dcc2da529d8cb2196c30b8ced22d6207c7ebc92d02ca2ee62b786a08b6b26b44d38cf7118613042da8a9b168e2dc437389d503f60abc94e45b5935e25747eb89a719ee426404c89ad17da592c35e89171a5a26bc4ae8cbb098216d459e86590cb62e8c6768bc9125a18742b7881f02ca1a822dac9a719ee42644d68bed2c961af448b8d2d134a2ed46378c7d098216d4373c9ad17da592c35e8917134e33dc6968c7d0caa196432d8bb90dce21fa7ebc0a3013e29ec54386170d4116d69c08ce30b693bae3ff818b0e8a16041b386bd0ca208a44d389ad19ee230c5f68ed91f9e3f5c7758b211cd25612b25c22d0f624dd2b1bcb4708e22984adac5270db53baeada8eea9faf1604b13837d14e63f5c5315627814202741178258ab6b269c4d28c6f135a2fb47838cf72132)) (q (ReplayFast.packedGroup 6 0x1af404c8f070cba4e247ab82b329f54c563de958293231a740c5800513222decaae87ff134e269465d8c6f0b0e062c5818b7b28e64c5477f8aeaaabb2c0c5458a0505421d1c2c38b3f0ffe269c65d955d15d63bfc7228e550c3e4ca2aaec5872a662c624c8c587132136e640f881b0ef23d8432c865b1b723bfc1e38aed14d62794515960a9b7327a46dc4f6196023bfc5744db995ba28bc5378db91609264634e8f6113221634a414991800a1ffc4d28c6f134e32ec2c993152aba16544c8555d8612443c10387a3077a207c5d494f0a62b164c00283090b2a4c54a7892392b7a443a98ac2131d5e081c0479314a8ab0c4c6444f619ec21a7400287ff28aa26942ca86510b260c24aae8991221e51fc3ef87bd0d6e070c0084991932225244b08313263955761f989bb040f081c14782caa8ab54cca2a87feaa67084c184806f00e60dfc9f4941d069616540735455935a2fb42c9859513760a3c88795770f4608949ba8b1a9ec31a7400287410c263d849d58df528a9542e02284d0a8ab1ffc4d38c7d0612184cafa881f077a50748238a3116822bb470a8ab6a77b070c35693bd0fe550761c59373839611127b0cdf5000a1d0415086912756084c1848eaf26e60b2c145947f1ec2004a9d5cb351c962d1a9b9c21306123abc165828f05164dc62ca93149ec306149b88b1b1ec21ffa9b8c1c31a993d865888b0f135a2fb435e8917134a31bc78389a719ee34b46cb8c7d10361de423791611ec24e046715315811a024401c803d04de0dfc536469d8ca2062c00287410d3a1db4718858702921ffc4d38cf719764c549b6d28516f54c563b6881b103a184c1de81a2a50b2e0c59a8b47248311bc7ab5215829254dc0d18c7382f21ada34ec18b0d3a04a43ff8c731f9d4376283935298e7269463785930762437403a8595029231cc4af50dd852248527e7c58d28e91a762c3869c9b733fecb05469d800a1d046dc87ff134e31f47e78db90ffe26b45f689a518de164c35e89170d3a437490a5239938e185c4d952158ec61da43d1860f106a0ff41dd50dd853216342ca9483003626444e393ab13651a7600287411b721ffc4d38c7d135a2fb434e85930b2a163486e82992ca545f60389454a1bb41dc2838768a0ef4dc403a469d8612164c2ca869d1f9f2cbc5a0953f17bd1a7614880730d7a1a744dd910f2aee1e8c98a4db9825200141d88db90ffe3f3c03a85930b2a052463989609f9f0ec41488bc10b2a25841039621163536e609483b1000a1d0435e826d1b7201d42c98595029216343ff89a7135a269467b8c7d19762fb46378d2d122e31cc4c88909136a271c00d923f01323c1c66c94fa98e70a649a08c730ec536e635e83b105220c245e0869d0b2a26ec103910f03de1e8c1128b9328692fce96080108d3b4f2434b82cb270e07c41038e91133909b609483b100b64d3c03a826d0c5f07246a643b18afe3f3a136c3b104ca09b49a8405b87b20c2402d43b186ce4d3c02d80750292164c1dc829905da0e56a87842280b70a4410982ca800b36e400283b1000a0e545848b8d0316016c3ec87e70eda2b5c5bc8b81152e28443a284c10f0e38c43c281590c5e2c7c83b8b6f00fa2fcc0d892090d7a399430b8607074a26dc4e08bc918de2574497869d1a6a15ba83bcb09163e2b5c5c09537039249742f68abb17e62bc41e1936c97e72c241f2844508820da41fe958b14a918be70586512b0a2c7a1cac0050762001402d87871c621e145f9862f07292fce0c5874517022de456b8b8d20ee05643b686bd152e295c50884c1168a43745b78e650c2e181c1d289bd136e27045e48ec718de2574497964b1a6a2fca86ed537072b0e5458f507782b21db435e8a9714ae28443288587168a41dc5b786590cb6399430383a5137a2f24763964b174541de0a49537247205e40d1405b80b636e66e58db880b7001402d83b18b0e0ec27ebcb81170e1e9454b8a110a8e20cc764963087632d140c58b79171a2b5c5088a57152e2e045c3876f0d7a3d4c4b88cf71976286c70290c71eca11a431092de80b7161c02d421f9f1e50744d1405b800a0ec45788b8d03162de45c086bd15ae2a5c52b8a110e8a13045a2821f00b62dbc30b8607074a3f5c7af89451d8e592c2c68b5524de113c2db9153248220dc0ca8d869faf256c4de89cb1ff634d4419806117921ec44998bf3974615bc7e5869c80b70ec40c58745000a2e0410f8db9168a2e345bc86bd15ae016c4e589672132431c5f9405b906e016c2018b0897e72bc45bc8b810d7a2a5c52b8a11139627244b39241133632ec5f983171caa4a1202dc5811dd64f2402d88369b73001458f421f843e382a690d3531f4e141c9e4421f8ca22bc45c685811dd62c7cac2950b0f461eec3de821f21c22c240e183c3080613a46dc86132a65087e690821e8763161c1d84c9d80c22f244998c9c9d131ebc25086fe993b2e8c2b78e88876300145c6818b16f22e0435e8ad70e8a2d1458f83b1193a2c247eb86bd098241dc3d78d3526e6272a83bcb6f074a1af43038617152e284486e89c9139e32ec4ae91cb00c224cc83b50dd8d7a2dbc3038617152e295c5088833106e1ec494e89bd1382259c4ae9546a0ef2dbc2b786989faf00145c0818b16f22b5c3a286bd163e0ec470543a5a1321dec1d24c9d87a23f5c1b38bab0766) (q (ReplayFast.packedGroup 6 0x9b449c8af1110248fc3bd925a91032c2418986bd25022c2418983c308de1af440f861f191a2a5c72a8a111c5223244508313078611bc3a386bd14ae22040fb8935133623dcae581931eb204ea49cc49104da2c245a28b8d000a1d04599818b16f22e0454b8a571422194449c8b6f13221244002818b1422295c54b8b8116f21d045998b8d168a09b4584893916de19445db81bda80a06f249cc46f0d7a181c30b82a30ef624e46918e3e927311bc49c41bd825254dc0de4bb78922382c00289a3aa662c7a136c491168a2e3400287411666062c5bc8b81152e295c508865104da2bc44d18b6f176e26463f28787132238c25dbcd3f0761268e23786bd0cb2196c30386171a4648fc72a8e2919da1ec4a1d897113923bf21d8c59302520ec4a9b80750b2a05244d1934105324c540cf8bb70ec534fe2c98005061234fc1e98b1e84db12445a28b8d000a1d04599818b16f22e04328805b04da1db43f28e31054648545b7426d800a1244136405b8f0e016a71fc6590cb6472c94e8e291ca220d269fc291270e081c4d141bd876201d40de950c910311bc35e8e5503ee38a44938c89062e212424b9259110109b61368e0a8d3b269c4d689a519ee248c5f68c6f10c62a348f082dd0a9a2a2424b88cb120a38d420192510ee60a9436e44918b0e124228dc77b23891246248818b1ede00143a0869d140a2a2c5258b7528d62cb45bb8b7b167e1ffc4d389ad134a32ec4918bed18de218c5468d5923c20b742a6849703322a2442a88cb120a185c732881f0eee1dd428d8d3e9b5b36b4942469d83161244002874120e21ffc4d389ad134a39b47b78247134e26b4a938cf718fa32ec6cb869d1ede269c67b9527218e269463789ad17da32ec63e83231c7e56f4a7d86590cb6472c9d48e6519862a4c5298b7f0ef6582a71fc323134e32ec67b95271ede091c3488e3f270a39347b282b1248138fe34889a719ee549c7b78b311d22384c0f882b31c7d41c6248818b1ede00143a082470ffe269c4d689a520e239b667b8bed18de285454d8b8317122cd45a3928510c62a348f0846f1c821dcc7365071934e26b467b8c7d1976365ca9390710d3b1a749c0861716622bbc709923f12c141c64d38cf72a4e431c65d8c7d073a0c8c83894fb2752185c7328cc315262cc440f846f2b0a556aa7dcb6b16da2804543951aa0e3269c67b907127031dbc9968e1314ee546c5975071934e33dc8638691134a31bc4d68bed197631f45498a53141a2dfc5988f071d22384c159938119c653ec838557786561dc271fc3231ede091c4d38e3f2482549e5a08b4314f627d4a8d5241934e33dc920932d1c2629dc597951b1661490631089a719ee431c4d28c6f135a2fb447a876f10322a4c5068b7f16622c1c714887327023c1c60f88c9116a4844100831f074138fe65d8c7d1eca3abcaab8b3116860dfc2378e3e9cdb0b74ad3923a9743084ca384a4983322152509ca7b0c4525863b78779152628345988b4308de18842d68bc910d624bc0228a128d3b33dc63e8cbb1eca207c5988b4315de307c237832f0b49124632880050e82062c4b0876d0fca1e1c71884910b0e2dec59f89910ffe2e845b4449192c21e1471887870fca1db434e818b000a1d042c381590ca212444c887ff134e33dc65d8a49250a36e640d8e4529e129263ff89a719ee4cb44d28c6f135a2fb465d8db92b7a207440d83c529be29245b592411679292632c865b0c2e186c5a08a3b14f6582a4c8d5370d621adc0e38a4892c3161c34e818b12c22c0c5bd87ff132255dc575499192c21a744c894050ca200140c58fcf02520ec4a9b8075037a16544af41bd8e82082498a81bd0d6a16347364961932204a400287410b0e25846dccb47166a2e0c35e8e910ffe269c67b9285056631f42378a9b142a1d1c6dc8b7120823c6ead390c49b732d1c59a8b830d7a3a441598a9b142a1d1c1d893ab00ea149c0ac90c492c31ffc34e8991280a00143a08247134e26b44d28cbb17da31bc4b095271b7253c42ca89a518de26b45f689a7197648e498a81851e3619648e586170c362d0451d8a7b13ea2b8c7838ced2abb48fc7144f1b934e32ec5b58b3d150e583c189923f27023c6a6dcc81f10360ad46dc5527a80a04a41d880750b2a056434889a518de26b45f689a72a4e1634aae95778626100c78d555d997631f467b8aed15c22b8c53589e5145655745725527934a31bc4d68bed134e32ec57d8add13d228bc5378b05129248fc04c8f07262a38a49c0818519c633b24b0c9910d3a0014abb85950e820c8cade89a7280a091cb0786550cb2196c4b0858d2b3525864d38cbb048e1d04a0283232c1e472c40f881b077a0ad43bc896104120d0c1bf9526a62b51fc98a8010ac1f33dc5b58b2b14022cf454389b30d7a026423781d51c26307c3bd8201116e569c43b55bd934e32ec57c8afb160253c458282a32b7a207a133c17f2a5e099c1a25405803250124b0c9a518de26b45f68961005e2424481960aab7b1de44d38c7d15f22bec4f48a6f08de1694ac2c169277555de2ca86512a6e164c09483b100ea1d042c695772b0a1f7c35886b72b17071c2fc5585a8fe08243a09583037a1ad4736c5f901be39b2a93d527161e11bc5885577934a31bc4d68bed134e32ec63e8cf7138e2584017899d1212240c00d955d88de) (ReplayFast.packedGroup 6 0x18b471882071a9a06f42c993bd00791a96220843d0d4a072c1b4804d100a2ec42774bb78ad2512a4d1c0132485241e71887bd20551a769e4840f088118c600a80e68947383c0688d7d134d06f61bf821304dd00160de80052bc50c965978fa91661001619280050e82062c25187ff135a2fb42c6949a894706f4a828325120e062c0028741037a3dbc31884a30f4a1a7465f95648d3b1ffc3d289ad134a365c637869d1f51128e3188325031600143a081bd0946161c7b78b430ffe269c67b8e1e8c630c94483818b000a1d040de8b311eda3dbc3188af920de26445704907837a062c0028741064a128c3c7469d8d3a29ec23791608c63163424844a39ede184c5e7862b0c620a843ff89a518de241cb0189a518de54142518fa91662392c5a149078ffe269463789ad17da269c4918f6f073a241c5458b7528d62cb45bb8b69106a528c37f8fa90cb20b7424b8a89126f232c48292511c69241e4d28c6f134e241c2518fa9166250ec5a14907965e50ec5a044a3934e33dc4d68bed134a31bc69689170946392c5a18a7b0f4a1a72435c86b2a15128e53b8b3116562c948f08a8d10c6195432c865b1c820b744428ced1c52246c25184692b4d1dfe1948da2864b06f43c183251049151e580831315d11246593865516550c963c18bcf0c0658fc3b4426d8146027c35041bd831609b40de832516f23f5c5c64325831600143a0826d037a1634758832528d63cd4a4d43259ede151c5478a4f14122cbc5bf876f0ffe3a0c4d389a519ee32ec6378e6b09223d94726816d2a620c9464445479ede151c7a684fd093a3df43ff89a7135a269467b8d9717da359469683b128c6347227ecb5313f229fc27e454793e229dc59884fd8f4a20cc2a394f889231dec7418451856220720dec58703790ec6051809d14fe127426741bd8e8e09b40c580050e8212445088a57152e2e045bc8b33171a2d1435e8f4d037a2bc410f894307622cca10fc46f0d7a33dc65d8c1f218e48fc72a81f71c5221cc49384fd19f20c5c428849708a106f65c68b45043e2c248228b450d7a2c243a08b331e9a11bc67b8c7d1976307c86386db0a3607c43b6877f139625147048b55037a2dbc30b881f0b4a2c7c1de80c323e106f633289a303791dfe54b8a57142220dc1fe929d163e2edc5b7421f971a1d04599821f12860ec6704913c843f016c1ce83230e822ccc35e846f152e284467b8cbb218e1b6c3b6821f1396273c4a2895d1c122d541d88b6f0c2e207c34d816527750ec633283b0843f20cc41b87a307fa087cb228b1e89231d1c136818b000a1d043bf8907092224dc8358b02926f1d1c48386bd126e2c2c579899186264b5249bc6bd0e8e24dc7a68991147629ec4fa8afb15c61ffc18983c3134e269465d8cff11ea02646378eff0a3620dc8969069119605ac0b0833703ee572a4c8c6bd1e9a11bc74887ff0046269c4d689a519ee31f465d80991b2e2fb46378e1322c2245c41b877b132244ec56e493793e228dc53b8af9164a2b843ff89a7134a32ec04c8c6f0a3639549654907951e28245978b7516822e0c57687ff134e26b44d28c7d1976365c637923f1caa20cc41b82e11d6638a449b87b30a9e15149c544918e82124459687ff134a3594704912089231d1c3a086bd0922285454d8b35168e36b4579846f1d2207fc9d585271e35124635e8741120e1ffc4d389ad134a26bc6738cf717da31bc4ae8d2d1e0e245c69a95af092222046378099197631f435e846f1d2226449ef8ae88923124459249078e8232343ff89a7135a26945f68c6f1e0e34d44198837120e1e8c44083fd19ee31f435e846f1d22384c3b6899115be0c349e487f3076611042bc829724392646644893986521682483cb2515c229dc51b89f11976026491f8e55220d1dfe3a3826d031600143a089391322296c54d8b8316f62cd45a38dad16161af47a68e910ffe0acc4d289af18de257441b83fd164244b45db890716e243443bf4991927209b40c580050e82382c4c88a8f149e28245978b41160a1ffc4d389a5135e32ec637895d0a3620cc41b83fd05c22c6c2038bb72a7e2dac99c881e9c170c8c3a08a051516292c5968b3f0ffe269c4d289af19ce32ec637895d106e0ff458c8bb716d243449ef4bb7991a34fa4c8c939064609b435e8bb71e9a26443ff89a7135a26944d78ce719ee32ec04c8bed18de25746968917106e56bc7058b3d15f638fe28d929c9c1720dc04c8cbb19ee1af4709877b27be47224c8cbb7127209b40028741191a264403a81591b361af47a6883707fa34fc58886bd08de3a443ff8023134e26b467b80991b2e2fb47099161122e1dec8348af69323366c15086bd1e9a20dc1fe899115ee2c445198a7313da1ffc4d38cbb013244ea4c8c30913212ede35e832304da00143a08bb7191a366c41b8b0f07fa34fe186837f27d210f2646c57f1dd52ede5928a77146e27c43ff8b2b134e26944d78ce70c0e32ec637895d27bd26461bf83e3087924e6002805b04da1ffc4d28c6f106620dc3d183fd22fa0d9a440c69716211246a6f9547165509b60c580050e821244599826d11024822464c78d173e48fa440cb81170e1e945bc8b8d0ede2a5c52b846f05463da4a428e0520a215340cc896310aa308c16e886284db161c2488b8d03162de45c086bd000a1d045998b4508de))))) (q (q (q (ReplayFast.packedGroup 6 0x9a40e881830c1a1daa134c38504d204c2868c0db0b2626ea2ffc7870f72210441f96510cfe17fc3b593d5273509a6134834aa0e31d043dc814906ce41dc26282990836099c41f96510ca25544007906fa80229c4304ce09133917de00289751fae1ee402d82670ffe269c65d87850f0e38c43f2876d0e8a592400c848f164220741de8609009a17dc277900b107d182606f83491cee1dac304883e84cf19e441f405b9fae00143dc805b1b1e4c541338741061a1fcc8378071299a160a6c7c4170cfe2112133c00500b6099c71b806f0f721d8c9cd907084cf016c09482670e8a514c9f480051c6e3f5c4ba87b91b1e01d42b487eb0aee443c3ff89af12ba43442c993ed108220fc80f83fd082a1944a91800f248648e434c50d18702111421e81b1037e10547608013001e48e4350924280b73f5c00289750f72016c868876321ba1d04880820916221ffc4d38c7d2206030c1a483bd2a32166cad651038b3e1684a6f846f28e62dea86ec0050f721d8c02d90d100de501473b910321ba00541cd8c9aa1bb43744dd5103a1a201bc00287b90ec639dc02d80df22024c5433f93bf108641461fe9050a20301bca64829aa1bb036cace50d1800a581c815c0050f7240aa838c841000941beb0387b9221e084c184876128fa14349b8502ba21e40ac3b05051a0a22c6a02dc0050f72016c038806f20ee1d8414c902b8b2a14344dd405b800a581c02d826702521d14a298075000a1ee4887829107b238e45e089ba84cf25d41334fc9883652fc009800f138d099e7eb80051f921d14815818104cd41ae080803a9f931d047eb8fc90009414657b918715893f267e487b9205605fc0c087631cee0d22815cfc92c0d3f5e0028f598f7219a441f49a1852238e45e089a09dd747841abc35719f13b664cd897e9cbf1af460e8bbb0db538e614893869c4f0bac0f682449c2318d44124e078d7a3a0a4e8c76d1cbd264e2f6838501be071c4cc497592ea0fba194c3290dbd223635e888386de1dc208cc51502311a9611b941e865f2744137420786de38e20f3c29903dd062e0bb8179068900160028dcb1dd500160c5800516fa2e1435e8b8f1722079c3a08b37040e2dcc3ff89a718fa32ec77590e70c2e11bc748881f0b4a07c41de80c3065e47c457a462f8fe6264c3b34207800a079c3a08b37040e19445c78b850cca381a0f3c0051722081c0c58b8f0e8a2b6c0f38b0d1dd61a942c38b73161a2e3c3178b488d4b2df433286670cd61604a078e1106e6161c5ac8b8514be286454f8b49100a1af44d389ad134a26bc67b8cbb19f22fb46b29099218e3d5c190888308d220841e392de83cf001456d8b911dd61a945b98587073a081c328818b000a2e145c78b490c2e1ffc4d7895d0d36223457a837903cd22363ff89af12ba26946b28bb5134e31f430583d110de0c8c32883b507fa103c1b9822f281e0d9433b8189111a2d62352ceeb000a062c3a28b91040e2e3c333866b0b02503c1828e1115b62df45c286a515ea0de46308ee29c230c143b690070f7a1fca352c6670cd6503c2078b7d170a1af41e896130d4a389c24989ad17da2942103ceeb1b96081a5dbc82d088a071469342078b0e00147088b0d1722062c5c78b49040e2dcc317c6171db1081e1038005169238445868b911dd6062c5be8b850d7a2e3c7ac8741166e11bc3178af506263f5cb278b59176e25927ebcb0d15ea0c4c1e18b4925a22afa317c0051692062c5be8eeb1722384458682071eb21d0459b846f171e18bc5f189ad100a3f5c9f48c8d0afe1adc0e5956e9faf3bac1868005171e50747b6c375157d18be5a48b7d0e822cdc23794c7191a54cc9f4862f00e93d665a48b7d170a1af45c78a5f14322a7c3a28adb09d216040e586b1157e174c1be8b59100a269c4d689a5135e33dc63e8cf917da35948639099063e220caa6859f08d2033c77eceb11c51220e35e8cf9063e0c8467b90c70c4238a44938efd109238144414207800a38445868b91171e184c103914315e93c6ea7e8b48840f184c0028e11161a2e440c58b8f040e3b663ff89a71976207c5b98b49171e1ffc4d38cbb23962df45c286bd19ee431c50c8a9f078a38a440d89a514be4acca4984691d620c7c95e4eb1a8622122103c00516923bac0c58b7d0c5254dc9f4830b1d621d04a0e8b37009e11bc103956e9d633baca9b830b0c524fa40028e11161a062c5be8b850d7a2e3c3a28adb0b023ac40e586ab157e01341be8805134e26b467b8bed1db213bc2498a509d6311147ec8e269c230014775818b16fa2e1435e8f1b1d6238448734eb18b2a3ac42c993c913423cd63c290dc9c232e445be8b8f200e3844a4341e796fa2e3c3ff89a719763d9435e8cf7218e26b45f688c3134a2bd452f8a19153e48fca1d8b370e822b6ca4881fd08d24be40f34f1b8b0e3c6a72fce5f06853c6e77583d106460e740028b9103162df45c286bd171e286454f8b491d62401c5c58d9f19ee32ec86386dd1eca3934158862125b93bf62348cf906420c7c4244eeb800a2c8a708c7411c222cda758c5950b26268414c8fa7077206940a48e31262939b617187f298e71f946398d269ca306b48814e1f86221af48a88f529c170bb41da4d7d87a64f24a9b8bc48a7b13fc6be853c9b5b0c143de91009afb1f642b34bb191e20d92103d537061a) (ReplayFast.packedGroup 6 0x16e44ea944118760dcc07d8a3106360322349d07108261d0434b8a612a7e537c704887b1ab117fe3ff89af12ba26946b289ad17da365c4d38c7d19ee3dbc5bf8a93141a2d0c5a98b8916da44ecaf28693218e167c237874118762b5484c85ff0ca21a6c9bd8698977f049c6e585870ffe269c4d2805b1ede2efc73e8e499c922c2a73ec7ff134e32ec7b28fd929e12efe65d8c7d19ee2a4c5298a0d16862e245b6913b2bca2c1c863881b08d2472c95e877b063e3bf22fbcb4f151628143ff89a7135a26945f68d6514262c0c20985f7165a1d045688e7d0ca251041178bbe9cfb21143d194f28bef1ffc4d28d65135a2fb45458a050bed284e7ec87fe8bff39a442245f79ab212743d187a70e0a2114328948a82a70de45144127963217fc0028127142617dc880805b22421d140a986131cfa1ffa890c5ff14261a4409385f72202161c191858d073a016c7b787410ffe269c65d8a61135a365c67b913d224228545a391cf1669448665d8cf71c9a1dbc9c28e05265a448289eca8f076229da890c523056205b496e5101a8722f3c3c7507196722d349d48b56977f1c1486785b912c30c6c18e80fb1b0d17fe02d8b1c8bef00142c6812700b6161c4b085f709821d042ff8b1897670044009895e8bff3dbc3348651163a2ecc2ff86130f1d17fe5898b1b20721ba43ff89af12ba56bc4d28d65135a2fb446189a718fa33dc48b8b111c8216e42cf8f2b187645cc23485ff15d248f43c68bbe8bff1a6c34c8163031215bc97a892f15821e345e445f7800a161c4b086690ffe26b45f6867f0cfa19442c6812700b61d142fb91010bfe1e3a4b0c005024e016c4b087412392284c0a9861322862c72509c127239241c24b0c5870b1a049c02d8f6f0e8a091c890869112c247c43ff8a13135a26945f6913ca3e318ac3c74a13961e1ffc4d38cbb14c233dc5098a1515362d1c8e7d36d2c6e11bc3b995a700d1284e7358b1b1c0a39349c28d2d08de05b41588a1292c33dbc5bb8b7f15de2a4c5068b4316622d4c3ff8e9108de12744d389ad03fe58b4ad38cf718fa365c70991e312c201a2890c127224247263c78bcf0f364cf2349cb7716fe2db45a18b3116a6571424e846f27161a4cb1651218b0e1ffc4d3858d00b64484a6f959b135a2fb40028b19163647167498f24a30f269c4d78cf71976248c4ae95af163a461c59049d58ee627528c3cb1922fb3d947028e4d0ede4e140128523077a05b415883b31c5209ec493875325e61d5a60bd10f16592ece59087ff134e32ec60b8b188bef1ffc4d28d65134e32ec5d9912129be566c8878c170bed450e8e789a7163232ec7b28b8315e60c44518513d9aca2dd45968b4f093a3c541adc70506b6322289dd479171129867b28b47166a11bc530512196322c7465d8f65168e50ec59a4e7d934e32ec7b28b20824f00140938e7d0cd24346315816e9cfb049c02d8e7d0e823dbc89093dd21a144867b78bcf2872434681c84e89cfb001409387ff135a2fb402d8f6f0e8a1634868867d0cfe44042ff93dd1cf9443e5ba8e09169d441ea2a8ae0a2072c1457e8e0915f117fe5e7879b0bfd44063d187c714e20044007801328022674792895ea1a30014093805b1ede05bc5e794391cfb2e4c274d047173907465a08b391e4a2c920b7c83f0fb22092093c05b000a41c409381d102a7160433484e92c1217b4b288e7d00e205bc7b841279642161c00290710b1a1ffc4d38cbb0e8a19a402d8f6f2aae184c86881530c22164c41f96510a221f7ca6196090d6e17e409394d082a7001402d90710b0e16343ff89a71976555c3098152a1bb0c641d141538cd2594441f88430fbe1f1c0d296090d6e003cac58152a1a3269c8238cf8a0e3016c2c387ff134e41be65d8e21164141462cd86de9c43555ca399479182f2c449d48b1683a3184cb0f405b800a1ee402d81d10f06305c71b8e20a05719a43168fd783921ada710c0051b1e1db441f867d266238847604f618716110a710d39d1c4242e260bc00503a2305c7188149098a1ee441f867d1cef19fc5364c1783a21e0c3b6805b0ffe2c844d38cbb15ee09a6a92881c83a300143dc81d10e8209a418687f312ea3d644ddcd730cfa160a4bac07100e6581a2ffcbcf0c6a0c24145c5830fe509a600287b903a21d047eb8d730cfa19fc98a85931376003c18187f30c5e160c14582688bef38245c142678832106c53641d180b600143a282670bee1ee46c793150bfe5014b28884107fa10540e8460d8d323d822ffc7b91b1e4c5490b857710820ff420a801303a117de71b800484cf016c1339039000a1ee4828884084cf016c81580050f72581c0a485ff04ce19f42fb45ffa62a106c9a045f7a7ae2102134c0712c0d099e0028843299a4f5a0e8c00f2c85016e2c380050f72016c3f38e310f0e1e1413387ff134a35940e88d8f07ca09a43a0837f1a9a10f40bb84150696082441f96510ca217ce007801320dd09a613487b91b1e17cc989821d1cee1dac2858011082a59722f9c3e51b1e2104b28944f07fa1054007917f273a461c538426988260d9a0e8c00512ea3f5c3dc805b04ce1ffc4d28d65134e32ec67b87850f0e38c43f2876d0bee1d042f990710bfe4db440e83bd03a2006410484bd182e210441f867f13ae576a0e8d0d104ce2c4c420883f2736194433f85b901da)) (q (ReplayFast.packedGroup 6 0x3fcc95092f39b1a2b2a950c6bd122e592c72d849d093629fc5e5511b88de3b0a887c05b0e621cfc39e8a0514962cb45458b0316d251cc88d9475221e250c4a28cbb12b6272c7aa905ca237016c2d98b1915a22c0c5458a4b2236010c2018319045e0dc481688e911da23bc4758cbb11ea230c6cb8cef12ba272c89c8259274e510c46a82d52b2d4a7658e87a52af14a168329594a4d3010c20183712541494632a8eb69deb11bca4b4c2d95f62d0c59f8ac915c61dbc2fb4973985a016c39f87310e7a16342c3897316a22c9c5ab8b5316722d3c92d846f253a38124b9d2511ede25cc14f9269250a55ac6ab897117da33dc77a92b308de49e444352b388062bea94ec963184658e24b9c5b31ede0a7c9348973250b2b1c5988af926c23d4a4b9c9731aad49e618c8b02a4d34954a4487a5093a48ac56a525b96b21e945a95259a6c62bd292acb310f4a2cda749d46b16f938465a187a5169130b62c38e1100b620fc3e388432ca2163439f87310e7a3a4c3d192552b3630b292ad2511ede3da418c8b0715f62c2c57c8b0329e236d2749c4170be64944008800f002648e44ce895f133e36d44e34e118b0e016c41f87c70f4659442c688430e621cf470887310f463dbc39f873d1d26184c61692511ed20c6457b52519ede2c145bf9251170530b63d18b2716722d3cb1c846f185a25c27b4c88717da355c5874e11882e17cc53894010022003c009899d12be267c4e3849d0ede3da23cec79d1c2149465ba8b41165e1dbc23794b2a48715fc9f4524186d62bc2915c319243b454472d479181ee0dc41b14603979e180c3c89580a41303e40659254a3e30c648be51d3937a0c644cd51cf882a105c870517d8c2e40f28a1d45515bd44862af85109e332d4c5f08ab89d2b2d0451d8a7b1e322ce271dc5232b69363e57586bd15d92fd604a94e497e7399458b4bbf85ea105c9ce8a7100260044007895f06324c724ddc617162121ee3ff887b1635254e0cf81a9026521ee4d38b190d7a55a457b485d8d7a55a2349c37f04120d2a306c37f2a3d17ce20a84171d810ebe183843a85172d1c70a8af280b7001402d87330be62e04599828b13f22e3430686510cf219a47ba858716aa2dbc2628b451c12185c1d7885d12851836002805b051627e42f9869313761ee43c0860c8d275944002460da68a164c3b190e10532543a145c5f300b61ccc002860d0cfa19a47ba87c70d261e4c4128827179e18d4160828a8d27016c39985f317020014306867916aa3dd416686690cfe19f43288b09171a25d45c386c50632161c349460d8be62c2402d873316661cd456b8b810dca00142c68b55093a183418c822f163e18248708d8f0f461ee4b1591d3170d183658487c5108a21ec5c38319045e1b1486792688c131f1c20a88448be7016c39a8733000a18344fc89530ca219f433f86790cd2161c3ff89a51aca17cc1d787951a7205243048419076a0ef49e4922a8be71ccc3c084c517e617ca4fcc7932a85254e02d860d000a1ccc39a895313770ebc3ec883e92a71ee43c093450b261d8ca3f82990b1a543ca00800f14e21ffc484802f133a254c481849d045e0dcc4d689a51d4e2fb45da8d651c12065c72d87070ff21b2493c8ff70aa221fa306c05b0e6600145df86510cfa19fc33c86690c1a1e4c4128827179e18d416085830ffe1fcc4d28d65228518360028bbf0cd2016c39986790cfe19f432887350b0e1ffc4d28d652ac61ffc4d28d6512ea571488189ad1b2e44f44d7895d176a269c65d91210c1a3a545fa82cd13f238ec4dd94de9c770c1440f881b077a1db4220843d1b120e042c18071039d27e65a689f9147e566c5938e3b103e206c20094249d2b10545face9514e118363ff89a51aca26bc4ae89a719761834a6f959b13773824afb49758f721e044ba89bb0ec6560c5fa92171b120a6a306c81f103618344ea876d0ad236228a1c7c70c1350040078a710022004c30451218ffe26946b29101961e2c4c7048b1a977f00145df8842a0572e0c5858b891dfb1ffc74ac6c51fb13a4e3ef87c70d6e067c20e4c0d8d8a2c725dfc0050b1a016c39986e50ffe26b45f6887b177e105c20a8c0c9cfb2becb17902c9c774c841b98aca981b594441f9401001e29c400880130f46267c6ac899c977f1b9443d858d0e662c3c58987ff135a2fb458d8b1d1d263562530cb412c5e38ea4ead0b907864e7243dc7b90f02049ea5e876314ea1bca02dc87b00b600140938f8d1ee913169608e3102921312093c87b000a4a24093487b90f6372c093487b80b62c245c08b790d7a00145c681270b1a2d542c385ff108619447ba82cd063219a4349cb4519f2250c4cd895b14ae2dbc30b8f4f1eaa128434d85b91d32062454e45ff882e1054b2890e08bef0c641e18e94824f016c58f40c98c2e207c4de8f5f17bd016e002805b1ede049c2c680c916ea17dc5bb40c9800a049c06486691b964a2400281270192161c2c6805b1ede17fc34987ff0b0219a44d38cbb1246210c43d8fd9161521ee20b902b0cd23d9430995eb09f23a4c60646938cd21ffc4d38cbb14c2184c4b287df107d17fe3ff8fd9160d03260938dcb024e00145df84130b0e1ffc4d7895d134a35944d68bed134e248c65d8c7d19ee163402d8f6f0bfe41c434988430ca256bc8be8a1514b62e0c5a38b7115b2) (ReplayFast.packedGroup 6 0x30eca029447158e428c570544395da2b4c55b9425165d4db62fd81e3193e2bdc58d936d16314a662f585ef165a2ad424e929917c14db69b681e3101550ee3fb87f50f0e1f5a9b6c5fb27ae437c0f18b130bd617bc9b686bd06d2510c82884032875510e1b4894107fa50ee18c94318d7a4d6a86fcb41167e2c4485b8383071a0e3c8238b250a86437aa12c3772571507e9128acaa77f03441e18313191224d44db88db0b5a391436c83369fdb0c3413b827903d24ed41108445058e3fb29c0c30d04ee09e40f4824505e60bc43fa86af08854db618c9280a6c31af49335051966e2d6455f849d20a14a0635e8aab155e45fe8a89404a2370db45545049a5023bfa5dfcb2f0be22ada2fdc5fb03c620fc42196510f8e20341b4904907060e342f98417260a2efc0078013273a004446d917f1452257a824cb210bf620fc0f1880d0f4635cc88d83871ede4d845828b752bee2dfc3b79048a6c33dbc71089bd136e3b1c64483191c9e2b0a88dc5fb1ae63dbc7109047250143462378da08bf743442fd8b16a1a317ec58d858d21a136d65878db5163943469c085fb83c64efc9eb8369071a0e3c92890d116e22da45808b7315d22b3c9d78a29080617ea868d04726c2202c86885d92c32185c88d5361a1a24d8430b936ca80b1af44438be308de3c94a2586db0f4649da9efc36d1e4d4f5e0f1880ca77f078c61a40bd817a05c407353bda10a2b6a5f4cbe906894eae56f831327362c829d3d04727374a04afa533d8d7a4cf29c0caf716222c8459184031626346458c89ed14e649ba248c49116054dee29d85330fed4dc61e18ec4a6db411c868807d15ba53746408aa6a6c32e445ab956b208e285452d8a9b16f62b64a418af30d7a0dac79350d180fa2bea7cdcf9b025524865b48b0116561af44904f3ba906558a0f1c58702df078c79d90d100b61cfc0b7533d88de53f27e8caed15c62bac4b48ae082df4cf40f1805b1e7620fc42182f50e7a13746e5805102de18dc20e8fd1033e16540759361101254729b0c80f025617d288fc17302f23dc430885530d6d3cee02d87311e7514d673f862b223e324c60085352bbe57aa79dc58d1e75279e57a8b3715b6279c55f4f3b80b61cfc02d873d03c63ceca82525180fa2c1288dc9e10d7a01f457d8af929ba446a79dc1e31e7639fc3158c7310493cee0f1933d13c21af4a77925100fa184c57e8af916023cfc24e865529123cea9a2caf5166e4a3c56d5251a9de01f457e8afb15f24944580533da662078a988cdc507060f9c4639311179d4cc6a1c8bcf27b94c7600a820919354c4e3628caaa53703dc006522b88de322a7f8c2f104890a2e1458abc9e372d2488c8abe9d37565c5be4bb3893a08bc10f4bb18422552a512c0bb144927ee2378b3692e7003c5d941e38b0e016c39881e316ea1cf45978b4108de25cc6b98b850e7e2b4c5828bb10b1a100c4fd9339163527ee582831916a22adc1b880f713f64c8a5d8c1e3170625cc2c68b4100b61cf45978b6b1ae62e143988b7508de5204014893518de56520f1c58700b61cc44b98d7303c62df435e8b0d0e7a2cdc39f8adb16922ec46468e9b263a2bd274dcb4916fa1af48838b229763016c4b98d7303c62d245c88b730c2e1cf459b873116fa11bc35e8b0d06323c6a0f1c58703c62d1c02d873116f61af439e8b35161625cc39f8bb1191a163474d922b16413a6e579948f06264c525d8c1e300b61cc45bd86bd0e7a1634adb41e38b0e016c7f8858d0e62078c5818731169e1cf4596849d0e7e2b44201822f043e2ad499c8b18843f234c07b83711762252a0f1c05b12e63fc42c6821f1d362bdc39e8b0f16221af43a3846f1626411c0f1899b289617bc4de856913de57d274dc9731fe2087c57b805b0e7e25cc7f8873d0b1a087c5878b130d7a12745888d811d362a8c828c31925353a6e2379269155136062f78d80843f1af402d873d0b1a32343a3873f20a227a45378afd15862bec5178af9093a35a48838add043e3a6a883c38327d234ba828c6bd00b61cf42c68c8d0e8e1cfc9159313158e2c948838ae112c626dc46d8313078607f477f9051066d4c4e39f904726724c4c0f1c6bd0e7e12742a1846f1ad24cc464481e3126a16b45604543959258bc57195e10a862ab299cc73d0e7e01441c781cb0bde04cc35c8f2d035257c2912c3771d89078e23786bd244a247c48e8cf718fa41646118d651ac239ac36d859d145629ac792964b1c12188440c883103c54cc65528aa3263b0c4c0fe93159912258c60f522b8d7a01441c193e9254248ac5558ac7164e03dc18c822f24ce48d2915d22b26272b2c59c8aaf25eb11bc93452a1839617bc0998f2d035210fa915c49d0d7a34bc9158ac89a5f11bc1a28343018607c4697510f83d200f26b5c49d1ad53fc602d873d221e1634064849195fa2bec57c8b0129e24942064c73d019227c453b8b2b164a2c9c248926f14a9032635e873f1242032498992a1137a23ac4a292f515960dc47f852a18e7e1af4490885d12864a82989c6bd26c124865678b4d093a48aa064c73d0d7a1cfc98989bd136e27044b38921128a3b1c637895d1ac239ac89e89171fe64bd45658b392c9642648b583c701914c4e39f885d128625c4950c9c92542566c97ac6551c114a868e5851b0d7a206c3bc92a1004a008c76189f4a543))) (q (q (ReplayFast.packedGroup 6 0x4e5e3629041277230ec7148ced266b1ea411994a2a24319547d4511f8f0251fa862d3b9218a397a7b4c0b12b953c6e5ce8b1e9cff1e248b286ee9be73dbc67c49e795d22a9407b844e8c0711bc587426b93ce2df2006c00d03c609ac275cf3f0c564cd427585538be2202a275cf3f0f06209c5e793310c564cd416087ef0f7a1fdc1628dcb101a202c1c984eb04e6180c122426b801a372c998826b0c5639fc4128df3223e349a135c00d1b964cc47b481e304d6154c99a8f1b15ed154e6e588251052349c3cc859302e620343088f710722448404b855328154cd631a8637179e349c41382c11b793c6e7db807c84d716341354dbd8fee3eb42c1426b801a4cc48238f691b96078c57b963d0f3a4cc41358f1b00f909ae41288291a4e1e642c98173101a202c24786111ee217d46de855b0aa609ac2784f1b9ede372c3098637179e349c18488270fde3eb41de82c50f461f5c179827106d22b7c8fa8f1a9ed3003441f884305ea372c20e8f69033e18ac9458824a5370ccca2a88da9ed300346e593311ae613740f1880b101a20fc42183fd0f461e7494d8369072217c47b4479d8f3a1e4c6c24f699ede411c3fd88f126423da458d529ba08e17d49cb8f6f16262aa456f9267132900362c6800c9d973b2c8424f1f87e6085c13c82750602091271ac2811c693bbe29786ec843f2d0459c8b49155a4acc5928ac92c5e127410f49d59f462ce21f9c211269900360f183f3186a00322f9d5f7156e3bbc77f400d87e600340f190471e3e1a4469689d51616285454d8b4716ae2bcc55e836d01ee17cc5c8956b210a2f5447483bf078231f470a958f0a4601a2828c403209d27be8288b4893ab078c696904713aa497c4f78b3915fa2b945ac8aaf08060f0c068836d0666236c5da8cc52641497e6968781176251fc37685eb0b02497ca438cf093df078c4ea8d2d208e27bc94d8a6f160a2bec5178add160e2a9c86780d106da03dc44c88e91286046c9099233112616ec97e8ced045e12749ff529b83c634b44ea89ef208e414494d8aed156e0f0c2018bd4a537078c69689d513de4144823929b15de2a9420190cf01ee23a44a183610b760da424e88150bd62b8294dc3c303c634b42018bd515721b1486788e912e24a6c2f58aab093a3314982ce5b15454a6e40a929706d2432e9918aa297ab03441b68bd4a0a3411c5a08ae325662d0c5568995219e23a24f7d047161a2d2457a9051157e0f0c2f5858106da27bc88c49d59a5a411c4a093351016182440696510022003c4ea80130bd60da49829401264a271c94d899c9e3f432c5ab8af307e600340f185f31722520cab594850f022ec4376947d08be2af4ac78f1f13295216ab58b8317125364362947d2b6d17ce42196510be5518ea428b48a197411c1f9800d0da2078c865948b28c62c145048a4f168257dc5b58b5115da2e1432a905f1b19522e82387810dda1bbc0f88bb128fa521c03e8aa715f653c456e836d1901521e94b830d09c61fdaa42cb3d15c64acc5568d8d1d962652a3ec5f12111518e0f183f3208e432ca318b0115fa2c3458394678caa41faa31c1e3001a0fcc82390cb26e1514e1c7880ca6e3331403e527d91d22652865c8430c122034b28841706d20e3c4ea8013260a00440079325247244644e343f387e62c825d8d371233517ee2f790ca87e700341f98bb10bf6078c93e90a315ee513e94e8b2308062ece58d8b1315522c3c5d98ac4a53b085c1c3934ca0a32e145c586c520a1428e2f790a28bf7250441f82f50bf6107281ac6b7206a18425d8cbb107e5466e3c086ed0dde539c8cd4bb183c649f45d88b12a1970e4440a4bb1a08e203440583690bde2bdc5888aa9161e2b7ca92929a87e72c8458d90cb07e62ec400681e328a6513c5808afd161a195494e8c392205513e0f1800d1762432c1f99453162242dc18c944ea8a71e0437686ef29ce086410893a0a1970fcc865544f96e64a745b690cf13914dc63c086ed0dde539c10a820b27410fce1f98af695032a0440543f3a6e2078c6bf83f2a6e32bdc5d8800d07e6549482381e31ae620fc3e387c51086203420e8391034a16542c98de3011a2ff4107830f0fee1db43ca8f710c264dc4410540584222ff29ebd59914ea1da29d5c39110192ec657b81e327562ec42f890a2a16f185c5898b231e5236325d8c1e3001a42dc9d58b1727ae1e0437686ef08f62ec29ebcaa916262c7459186c50caa3ae29d5d0b721974eac58094f115fa2c34afa8655219626da9d5c00d03c630365888b170c2e30343c086ed08be57ea606c617181a4eaa9b8c9bd26db30344cd517fa8ce57d250fc391143d42de0f1880b0be22bdc1f9c843001a078c406883f0f8e10740cf81a516220fcc2fdc1e3107e1f1c6b98719048616542c9808d04223064a5581ee87e70fcca9283930b2a164c074808d0416306437786f103061db422f86131a462082006c1e30bf6327c0068b7b168e2e0c58585fb03c62d5c9b690b7166a0c6486fc6bd22fd428e1c488109a5b17bc844493d86320f0c1b6893c801b17ec0f193d706d2437c9b690b707060e341c78c9f208e34b45818b4f15d62ad459680f707860032696d047288634b456e8ac3154e509457c4d2d8d7a34b45938ae526e22b2a696c6bd191233e4940896311b624744a189712862431c696913d23be) (ReplayFast.packedGroup 6 0x11c45578acb244a2c9a238c3131e9e4efc24e8aaa80d71b441e18313064611c4a008aaf00d62c9c0278c2d283d01ae2f585f3252e01ac3b68975159511c618990df191233e44db89c91dfe3954722923f0c26187c3b68471166e29dc4f88a37259511c62f5858124ba11c4035421fa7562d1c59c821f167e1cc492f8d2d13dd087e3688985043e34b40e5838f0bde3f0639f80511e59087e368804f043e36ae39f8c2d871a3fb494b4985860a1cf42f58f97252e1ef4616426984d22c4a4bac3691ef109a618983231642222464488b1136e38241348a6d0eda2c3c2f9c73d0b0236aa29ac3030a6913ae04d897509d617cc9ef8b1a8be713ac5a88b4116d62c1432883232a7e2e0c58d898524a217cc8d28eff1f8226f45978f5f128a00a426185b6930b2e0c5a0867d0cfe29c420a88410fa23dbc2f988678e62514a275c3230d7a1b144c284eb27be219c5818b070e62522a433c6bd130a13ac19188670e7a4e4a433cdcb0ca20c8c43387312727303403e486796f651cc60b83c310cd3f9e5c483c329c130361c6830d1f621a340d68fe689d72bdc4c286bd064630345ec8f6f13c21cfc2754c0d864601f439f83231632303459049858d8a1af433e867f27262614a3153df9b9241347b749858cfe19f43288dcb27fe3c0c007801328020044760816f27be2612a31d4651df24eaa9c9c67f0cfa4e4c36286bd14da2c7458c87890fa252f442053939622194457b8b1316421af458b83230c2e57d4afd91a5137a00947af8945122a16da8aac7f51317262c3f750498d7a2c620b7c00f002600444cf816f12bd37168aa942092eb026c3288975149e2dac5a08a09160a0c4c58d8dc5170a41644cd888912b227244de8c8f221a372ca9f905d1705371633e867f14e24ffc58d4975813625d46e24ef9882a3be24bacdcb0ca225d457e8afb29e23a845538d7122064b8c4a14f038cfa19fc9ff939c92eb0c8c6e5865106264124a3194931ae24e4c18989751e05524e1c786510cfa19fc9ff800f1eba004ca008011007252947a785f1093a2672a31c38f28c601f4186873f1f621a340d69492a8c719f433f93ff275541261918dcb0ca2525c8249462a7272d645a68b572b3657248d2807d136e15a4186873f272552ae70a8abea09341245ac8b5718525722824d04915662dc49efc3c3154141261899049142a2a6c52d8b91157a55ac9ef5463a8c62ce2a4bc6510cfa19fc9ff9401264a4eac55083c31b963b029ffc41528414eae007801327553f062f8804b0e8640a434681ab03423f024cec00f002600444ce53ab8022271a6e2cdc515ed45563c094bc9b8b026c6e285531626194418990bba7862c3a781d3c3166937163288b131d722aa25ecc7310f39283e39f93aa8aa71cf42a94975862641245ec8f4e8a6b1cfc3f7416fa24625d208bc49f1e9d026e006816f1702525c9ff809b022d11c621c87f681371af45bc86c5170e52cc5c787811612283c5c683c30626026c46f84032175026e35e8b790d8a2e1ca598b8f0f022c245078b8d07860c4c5aa8b45064611c404d8abb1c1a2ec2238c9351ebe23cc4de8534822f4ffca4b800d022e2de46ee800d08e22e3242dc307042a3982238c00d168a2c241898b550ff623e464488db136e266c08b8b79292e2e040b784710f0252cc29a8b8e813703442d6809b066d14d64e58b0907860c4c52b8a9714220c8c40e953b1caa481485d861f20d244b420382b30552228c8aa4471801a2d14584831316aa266c4e58c89136e2e0452b8a9714222e1c2388b8f0786207472a91e1240a1ddc3ba906888e3525c9ff800d168a2c24189888717da322446d89b707862e040528abb1e06072c5aa94ab0d6e2ccc41f85590fc612748e784431cb60e2c56b4117a7fe525c0068b0902de045c29a8dc4822f0c4c5c08b8d07862d145aa8cf91286221c5f68c89112e236c49a90df166638342c08abb01a246ac2d68e1506660cdc56b84710c2618841b481f110b60c3435b80f104f206c40208116a9671e043dc88450fda1d84093858129cd52ae2c085ed2c11525e0068b4516122e045aa94970d7a2de49ff8dc928fb2dbc52b8a9714222e3430b83c30d921b1c35e881f137a26dc4e08f5f128a23cc4ae8029221a454c4248851109a22a448688a528fa147448a84750b7615ac0c794471a89525e0068b45161250e49ff5493837e110aa1ccb6f2092372c5c648718f5a21c25eac31117a9208e4118fbca75b0f949d64ddfa87227fc9ee4ddd9bba377c649545b86c203ec07c945aa0bb415482e50e38aa2438a64ed055193927ae1b689eaa733330c9cc52dfa65a4b7a74ac9f51d2925d688f8974922b00dc48a521580de48526b4c4a11ad14ce699c8d2c98e7009c63948d581422352a48c40f2c254fce314963a9047208c9f953b1845e4ec2a42c40f2c2d3ed60398fb4a8831b14a20490780de241a0dec307037951fe3649656a81b1e6c90b4ee78626561a624c3791891145e28b8ee6a6330c8ca6745c38ac2170a284c0970a114bc628b92f0907b20f4a06445588aa4c62013c2c9004d4ba632b92e8a0930c4c30b904890b730ec54b8a57142207c40fb81fd03fe2b5c5e48e29061a2124730849f15761c1437f85bb01ea216a730c38b1cc151f670a86990d42195c0db53ff801a2c7a0c3c18702754ee641986f91739)) (q (ReplayFast.packedGroup 6 0x10647e444fd8ffa026c8e484fc9853142c3dd8593182a024227ecadf16422c4c58884fd16462c6458d8c29162d32de41b883307fa1e8c7c74c298c2e27b45198a73181b49bc68c86551d6e35a435e831113363224204895b12c6551a27ec7fd01363e34b288e771f1a210c20d90b909fa3b02540cb4916e62e4480389858c2e0c4481e49218a1a0a6404644fd9f1a210c6b994bf08363dbc00780130622257c4cf92390ede40f2275c0fb2b45087e006866b0cce19a41c18651043e29c45c2841d1ede248210fc00d0cce4c4433483830cd6194410f8b5916ae2d3ca0084fd083b0c143de8dad088a4fa46468fea843f0034333821f0cd21944275841d0d7a2cb47048c3914a916d671887f289d72df459b86bd150109d635e841c84d309d40648ae515da0034333866b0ca211c44c28269208e2bbc3628cb684eb0034064866b0ca2363c57284711d722a92064c0c915ed087e39e821e81932b7c064800d0cd2199c39890a3289e087e2f58581102a4d0c9ac40c996364124006866909d5026e04d80c9168a2d545c08af116de087c5c7800528ee303435e86c516f22e1c13a8b8d0c2e2fcc79489430b6a20ca606c0c9043e2e3c58494770839087e10f80c90bfd2fce30b8c7d19763a5c01449d586fe4d2a41ec73b269517fe2ff96511eea473ca1045ff8bfe210a248c21707e605ba13ac78922ca40dc73f421f81922c7a0b7c27904ea0b9412240c981360034328821f01921fe49ef816f16d62d04a9f8b8309222e1441e8c7d19764af40148e6516ea117c3b687310dd920f64e4959482df026c10f80c9107a1af40b78703160505be04d821f019220f40b786bd001a194438189d4949b2b6c55f95a1045e0dc407b8a4c93ab2d3c5be8b69080634646b589cb165a25146b88e99156905be36286bd1a02003433e867f070605bc4064127824e21020b7d3ff0e7a05bc2fa40c9801a19440648491170a24869428b04892319f433f93ff14e1032641e8bf3262200340648703161a2bf457d8b01161635a453789e9145e1944581849124de1cf46b88e71186e303455387b110fe2b0c07b8e99045e49c44a1849f268d03260068bf318521a342b2855713aa4c44328870312422d645a68b57169e295406489c90fda32ec3b68e6492434c440068bf30ca2380438189d517e600343288c350e7e1cf44908319111232247a7899b191e24944db8037093a44f49cc8b36985327545f993110706003432881ad0356068421f8443077a1c0c6da8b5916ae566c614881e9b6b00343288db51c032e44adb8eb91b8b35c455e4db5861a00343288db51ae2248402886170256207c0618e009b6b36d475c8ab29b6b185c40f89bd136e27047af894518de25742cf85b92b421a6c087900c93ab2fcc5a4800d0ca24acc41b89cb128a56cc6b889d497e70e0c5f9880c9b5717c455a4bf3801a19fc33e86511e064ffc39e9401133a2a0618c93c2907b003456e883d00fa1cfc606483d8cfa19fc9ff90b8843f2c6c57b821f013620f456f933116221af458c8731162e42dc590483d801a19f433f86c520922c746e28a6c843f2c6c57b809b043e2c422f9cc7d19763abc5f4421f801a087c275c651164610768328a54843f087c9988ade843f003433f867d0ca2087c38c84eb083a2fc4540441d801a1cf4590867d0cfe20bc20e942114d9107641e841d05ce17cc317c76d0fdd13ae2758b210da2248430b8db50f72210420e82e705da18bc3b691f089d71cf4406836909d61ee442083fd083a0b9c3f7876d0be62d5c50a8a9b14b60c6479345f3a3a62fca275cb210da238844de831926d9087e5748af30c2e4e9a04dc09b00d62d145c08b0909d619ac333866921c2001410f85f30d7a1b145bc8b8717630c143c087bd0fdd17ce334800506262d545c0899b12fe26f46e58669171e19ac33390e10ca22e341e190591286382459989c912e2295c54b8a11060a16047cb87f70f461ef43b6883b170e20843a9861f0c4209f4744906889d701ac5848b8116aa2d14275821f1b9651f2275c06b16122d14a1c821f963e01ae04d832309d601ac10f8b050d7a1b145818b0715ee09a6398925e843f19a4333866b0ca217cc9ef821f17060f0c5a88b410ca209a210fd3df0ff20c8c35e86c5043e261419184711b561cc45d88fe69b57013c1918b7b169e2cb455a83c31c12250c67f91ab1b562b42409c38d10253fb65508abe9f83072c2f78f2c8be72c6c19186bd0d8a17cc58c873117622c722f9c6670cd61b1419190490be61e0458e45f38bd61cf440a85810be61fdc3778011057e098c10d406b813613ac335865100d62c6c7e08dcb17053f065a08b51160a0f0c134c47115422ada035c09b09d6199c335865100d62bdc57e8323130a2be424e90471e9d01ae04d84eb0ca201ac6e5862b10520c8c41282c907e205e4189826921762c4a134c5eb24b901ae189809b09d6199c335865104d201ac5ab88891162382459a898588e21cf44c24cb791123d3c458849d2b9927be07b8aaa80d719ac33386690ca20f0c1918269043e0c4c238806b196e22244588e0913de1cc439e8b2c93df26144f74cb786262d645578a55196e02924f7c88919f23d3c45889c9093a305c59b925f064926162f58581252e25d6026935888e334b40e5838f0bde35c47e0406b87860c4c035873f0e7a) (q (ReplayFast.packedGroup 6 0x2d045b58b85170657dca40859f0c6631f41fe895924fe10fa4d0c44f015a0e0c3fe809b07a20d147e6832513421a5c59e8b3f15922d24ab386bd07720ecc05e83fd1ae2346459289cb093a527a4d0c44f015a0e0c3fe809b07a20d14a428fcd1b960c944d08b6916e62dc435e89e7149a2db41dc87a50ede02f48498d711655279e1928b690ffa026c056844f1f9a3cd47f48985043a2cac03991069343113c05683830ffa026c1e88345018652147e683251b96268452683b9076602f41fe8d7113ce185c2cf893518de30343178633166d30367498e7116f9293667a956693430e0c1e8834501863f346e58f35130a279c30b8fe90b3e559c10e893507661e1c4d08c6f13e30ff468c49e796f618bc59a49858e7a30d2317c6bd1a5d113e0568dcb064a1ff404d844f082635ac9ff9651108639fc73b8a711d8219444b989a30c2e3adc750899d1ae23f22227c325015a372c2278f6f0c5e2d045b58aed16ea2dfc5c1876f1309113e19280ad1b961d1c3178a4f151e2d045b58aed16ea2e145c195f706224af4474894312b2272422790431ce23fd468c83531fee37ba317c325015a372c3fe809b0c5e27d453d8a3b0d2e2cf45718b3f168e2b245a486bd06d6195418889e71ae2298447488ed11d633dc5f689cb1eaa42647278ff51811279e1888b3d0caa0dac35e8a3b14f627d45928117093a3d349b08e5b1d2a25c45f68ec7081633dc4e68f5521323024738462f864a02b46e5862f15d2291c5b48b7316e21af41888cf9191222fc474897112c63fa456793af03fa0dacb25909904a60d7c744840b11a918be19280ad1b961ff404d839d0c5e185c7f48e730d7a279c32a8af515b607f41b58311268a32046b88abe93cf185c75b86bd1fd227c46b889e7149a0c447508c891336298c5118935136e4e624f3ca6b14562bd44f38943128a31f465d9398949b0c4452649f18c2e28dc5708b3714ee27c46064e738c2e28145258a8b15d62df456883110caa0dac6b4905f1d4239c461b8ab50f6221fc6b88c172bde252c4788f048c5f2bcc5bd8a1529061af47398d71166a3cec23789431a06423c67b830d0e7e1e8c31786da9ce72a6c4d98abc97a3104c411c823015127ae56d8e73157d26ce1888e99128633fc4f54325815a1c0c19246338c2e195441b8bd10b3d0c960568dc90ffa026c3988325082635ac9ff8e7f101a59444218e77071e194476089a3264a185c7504325815a37243fe809b0c6630a41928b41167a2b8c5a18b490622519a192c32516d62ba45b98b6d0622433c4b89654864b1b444d98617064a28245278a8f15da2e145bf94810622417c7388c370f561eb4438887f137a3d7c4cd911122a647ba192c9b30e620c946b88eaf15ea2bbc55286551e1303dc0594eaf8622185c5f98f2911d2250c757865515b62afc1b5945e9d5f409c89095a09b8b202c690c38f0be90c9630b8bf31e52250c4b883250caa2e2c56d8b370d8a56ea192ce09064a2cda614ccc5015926ce5c18af329062e2418886c5111222c479d8e991b8918ce3988dc9223e3c0c3c0845f25821bbc1ca919b13b635c45f8847b27924e1c61489b31a424eac31989c69367268c31989b29a431e0437789db0ec61e8c0f88617005224d46378e7115ea2b6c55f8311219930a676089b50c67104469043958e620c34a438de30fed02ce7df8fa8815b2c4c58887fd01363abc81b8395015a4cc46148b1b16423dbc58b8f0907122c6430b863322fa206c4de89b712ce3d7c4a28c6f005241042cf91df08d202cc8a68a9f15b62afc06792dea29b448458e50378e3202b2784cf6f206e45345908617103626f44b38f5f0b3e030c7848346a29b40dc85dc633164140de5b48b7d16f63a4c81b4e6f96d239bc5bd50b7863a2142614c7fd013602b46148f35853241a4a2887bb0022053c1dc8f35269d30a62ca87fd1852026a834c7bd052e5142614c5931852023caf94f91aace08741629386872b1ff404d8eaf07292fc63ca8f90872b1ff404d80ad072a1cc48328bf10032084460c80712a5e0f6c0a49077076a0a4c21180950a2252c25f8d06517e24122832c06f04323062824d34f00ea0524a944bf18f2a2fc437650379ce2185c2f989c8872b1ff404d80ad0e623c0c3c092c10dde08445f883670b260e525f8c47d2a952f6639c929c8df34d3c9a883450432037c03a46538de604a437740ad815a2c4a27ecf8d2ca239dca0040ad96362c5c3fe809b09fa194c5ec8b1116422b7c7578a7313da1e8c3688b230caa1ec43d28bf1163a1e0488f8f0325821d843b18bf314da117c4a18185124200a42db80ad126a1be46c383151911194e3fe809b0ca6272c58b8e7116463abe7c6965104ce4b9c5364a1fa4a60a724fcc3931019194e58884fd0ffa026c7af88eb128a3b1c58b8a7313da2b7c3298b230caa113c70485b7092627e456291b906220dac07d822f01f20d7c2048d8693f32c3c07b8aa90be22f64916845f2b59194e58b8adf13f22c84ad6861708be38545548eaf201a29cc4f68a1f161e12747048f150ca61c1a806c49f23753f9e4348e29008e07e412d4fc99f1a594473b93249e071cc48ce4eaf8e62594437886ed2152276c69c94bf1d2f05241dd4e7f9f1a594485c8e778cfe106c4214e0183d209126b5cf8d2ca235ac97393aa9b6b053c9a0914c9ad7) (ReplayFast.packedGroup 6 0xadc211819f03520ff4028857f0fca248431695370d524dbc2ca8b0f16222c64075846f025a5274a2189cb185124860a785952ba24f444908762856f006c99f801d04c60d9c0d1839d056e1f7c29a81cd0c26340c53687bb161e2c4458c846f1be23bd215bc01b267e007413182b70c4a464a15bc263029e27e418782c1056e0eda8c9c01b232615a42bc8973280226749d58a7121721af423783112895464e00d83670fe628e493a80ad22ca0eca0e6c1cd0bde1ac28b2ccdf180e00640088fb5897a58a251cd2151c6127e6131801b06ce16540a78db513f20e4c08481af101e1abc35595df0fe614bc9e849f98036053c2f781c10d6a494ca9b43678cce19ac53641a384c6007400d933f13f20d9c2118095029e068c3eb85931e6a543a0d1d40b0afe4d3c1dc9193057a54dc0d187a086cf006c4fc90a304c6007499f85950c4a0d9c29a8a6d0af23eb43dd81cd24ea54dc0738fb486cf3fac3f7934f06ce1e8493a82c7262d27e61318a3913f1441e5a38b7b166a2bcc56c9425157937565888b1b16262c3c8498b189b534c945d78973133a4eaca1290b89473473c00d4625861e0adc16083b28a6b02546da87d684c7006c39f85fb009e098c333866b14da0c0c29a8387102a09dc35182f30fe914d600d873f0bf6098c333866b14da0c0c027801d0a6a18943fa856916222c4c6ea8b1b161e437c58c453586061cfc99f880b0d4628e43fa426380361cfc2fd804f04c60c0c29a838704ee08dca64453584c60c0c049801b0e7e17ec027801d0a6a0ff4312944d0fea09dc2b483691b52202a29ac26300364cfc75781490a6a02b481ad251076514d6181801b0e7e17ec02785349fdb401c8664eafa4a20eea29ac5351473024c04b82ef1c2e0eec1d982730292591a131c71900361cfc2fd933f04c6108c5368579039a18b4a9b83091f5a0af405683b284c71cfc00d8095029e28e40cf82630fae3abc78486b70fda1fd416195369e1315fc35493d09d5f1cfc4054263803628e40cf83fd0e7e17ec00e82630f0e38c4a9b92150d6a15a440683691b51098e00d8a390b26006c39f85fb003a202c40683691d5e0c2413182612a6e1654ae8950f124207ba757c01b07fa1fdc2b48da996222c4c6d48dd586222a945708aed15d603dc24e846f234536a658d929928624a0251cc14f012a1cfc2fd85951b6a04243eb81af10161aac35795df27a214bc3f6401d80361cc46ea86670cd6007451c8a6d23de36a431282e705da34a43f7879720ed36a67578149017a34e47da80750afe36a46944eaf876a0eec9a782e31a5128e68e9801a89fb0064854401d8036375433586670e6217ec0278a6d060634a481a814922ca006c99f8dd50cd6199c39885fb009e13f45368eaf060619447e4801d0c4a513429a82770eda28e200ec01b1baa1cc42fd804f0cd6199c53683031a5240d40a4801c94730da451c8311154a2bb45728f0915dd0076536830310161a8c00e87f49f932d245ac8fed15e928e65908b111f922b9451c8aae9f932aa45508ade9d5f1e049604dd58e62006c7e48dd5012e15e421185951d5e474c0e686290c5a54dc88389f89d5f15e439885fb039a18b4a9b8d3906123eb20e6c6b7033607340bc83b49bab006c7e48dd523a648045368eaf0c5218b4a9b8595220d3abe2ca92251d5e084491652518b2a0a4c916c593011d48969a783db0afe4c02900d1d323df1cc44fc51d38e62473e2f7880a9bab006c6ea87310bf6013c53683031a5240d431681491ee140d618187311a7201d429a82151c2e09ca6eacf0329ce164c6ea84890afe1ac42f790349f931cc400d80950126202c8e78fc90fae18b43548d390fd9473e78185931b6a539c6ea94b0a3773d4c5515151928a4542134c26915b90bf617e869c9e5b34b41c781cb0bde3cb439c80509f830e3c7e051a982ee11128d2c38f254145961de8e0aa2a32dfc7048b30a29b013c13c511f98de30da052c3110149441e10c9634a19b2e145ac8b3721262df284cc5ef176540de37882c70dd93f260a795d127a2539c7774e119c222d020a6c14d14a12f2e5068a5315262f2a7dfca0514962a2c5e54f91848a09da7a6cb8321ca2dea79dc73f149926ee65d89bb2be93abe98b81491c153a566a08b109c17382c1dc4e898fee1fb4174830e9cff59545b54d03968e2dec59a846f1a0539ce3b78aee9ad7207c40e913b0ede51ca6b1c30304ed350658e93a9163134be6b1886299eb034408f4c29a3c22c72526c3911ae913f639c83870921113ea548a8c872b2c6c56f8ac51c3e2c72192c04301a2278a00dc58d003502b616483fa80371ff404d832509fa0c945a68b51167202b43fe809b072a2d3c6e58b57089e2b947e683d1070652141a2801b16a629343b783b9054602f46b88b2680373f3479a8fe91f22006cab3821d0f0e2f02227c325169a2d640568dcb16ae2d441ca8b4f0d7a2ce451f83111fd22b2c0fe83a506d608bc67c88bf12e2272412993752c963fd43d788d4872b02b43818325015a1ff404d8ae5072a30a42274c0da352207a4d0d2011c29113e5a88b530d8a496c18891512c710e56398911f1e061e041ca92c10dde466ca0089db17e210440a78d40864b02b43fe809b064a113c7e683d11342104c38c89e7aace0eca4d0c44f015a0e0c3fe809b07a20d140618dcb1342))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x279c00c8de1097a00443db814f24a60ed41dd81eb03da1c5c25c81d300e206047b841d387f627e41c4810903a606ba4fcca0b1935279e2ca800d0e4a164c4bac03d007e1c5a4a0c0a515651d7ea418b57157a2a8457945fb96862db45a98fe31711150e89b8b308a7b2d2459b8af515b62afca128b7c8a6b506c51a452b96fa1afc9a244bd8e2608f40f68cb90ec911c65888b13162e2c8c56f8aa90caa2a8220ecb4f16fa51d42db43678e2e385c38842418e5a12e4609824084d312e41348bfc85ef157c2ad871085131c4c2b1871684d3443c38b42678c223dc42958eee848312e401e8716801b006c00e8669001a4a244a0965104cd087e92a8b2e83a31cfc2fd401d8b1a00720d1c0bd077105362f588131a5a25d2074c19f0d71007600d92bf00390326362875280d7272c4a295c6803b006c3fe801d00d6003406482690ca2199c33583830e06087c57e8b05161a2be49ce8b030d7a1074a44908e803b006c00e80e91f9a0f441c183450e06053402780bd0772559c39f81a2829b34b48d2873f00a103a600e801b267e0e7407483fd0822103c0e881cd00a2340c3af8da90482150c2bc814d0f7628e425e8262829b3dbc0a6828924b2279c5a98edb1571074600d87311e5a013c0d181d10af2199c13182b71f5a1e5c69c953703924a2a0e8c1d12755098e2bc86670fea0c2c21895370d6d07469929401133a29c485c8baf01ee03441b68043062208bc4f140e980364cfc00e81d1012611c407481cd220e150c13187a30f7a3dbc0a682899ede14f461694431dea258c6118d572c71098e00e81d101d2006c0e6809308e24cfc2a19107060a0d9c7b782630eda0534144843d06d230a44f38535191a089413d82f693cf51ac3d2944285131db41de82888a6b14f47b78535185a510c6978ef485133dbc144814d970a2d6459b8af5093a0532144c28924c914d65bf8b5321262dda131c3050fe615fc9e4903481d30c1400d873101d234a417789e683a3006c99f801d073a098c3d189f9039a0144681875f0a6a36a42bc855f0f7607443ec87e102523cdc9e4843d06d230a41d9827b0a8632347f6454395c60c442a14c8d9ede0a2429e897f0ea63dbc3b78c2d969e2dd45758c07862232aa0e8c01b267e098c00e89f9039a01443af82410a6a36a43dd8f6f0af20e7468187a3056e3eb43b68c07087a0da461481d112fe43fa0e8cf6f1d8e30b40e890cd05130a2429e4c2d969e2cb45ba95bb15a130a6b088b768a7b14f45704c079afa10d440649f980361cc4696804f0346466c3eb85790cce0adc6948fad27920bfe7f08d38856f0c2ca9b86b708722032131c01b267e007407481cd00a2098c17f875f048216540848f9d1b5212f493a9165056e279e9e483b28a872ce45a08b250a862cfa29ecb2f16622cb470f8ac6897b15e490b81292a6e164c35b84bd039214f403a475fa67219ac7e042ff991a1d7a131c01b01d2073499f8d2d0482165413181091f3a36a42bc87f50fda0c2c3d082b78b2613fc7da4263848236d46d4857914721fb2120c6670cd636a20e6c73f185a17ec02740e980361cc4696804f034603a42bf93c9039a552484641cd8afe4f243cb8d390fd254dc0e48149261a060a074c7f50fda0c2c3ca8d392a6e4f240e4814901d2060a0d1c38d27024a5a00ec01b267e00740d18093056e09043de82ef05ea3dbc1d983bd269e15fc31481cd0ca2279a120c01b003a098c15b81a3267e09041fe82e705da0bfc83489f90afe1f949a790772aa607c45918f6f16322c3c58894eb183d27e600d933f03460adc00e8263048241a4a5a876d24ea27e43288b2316322c3c588846f29b657b24fcc2ed075a4e1c7059317058e54dc35886b70bde066a1d6d34f075a009c297861085ff3fac3f7934f20ee4e1c0378c068483006c17f83bd269e15fc120865106ce3dbc4f3c9e713f22d2459b8b7d21a22e2a4fccb19161e2c442378b13298a36848a889ca93cf2d5c5c18b91166a534c84742ff876a0ecc0a481512ace4c5a15bc1a304c6006c99f801d073a0adc3d187bd1a062c3c5888b1916262c6c3259092856f0adc32882ff07fa2c8c41b89cb128a4402490cfbb106d0d9e14b87631d2e38c215bc1a304c6006c00e82b705fe0bb459183670fca1d8c4f34367964652d451c89e685ff068c131801d0b2a0d9c4f38b228513259c7638ef52935090604981cd2a6e0a2417f87f305ee009c12042b78346098c00e8b23056e0b9c17887ef13ce165449049e7872a2c62490c093012e164c3c3808f0446530215bc01b056e15fc99f92511d5e052403a82ff0fde0bdc05682419f8a09021b3cf8f24590ade04987f505ce0bfca9b81cc8347098c00e801b06ce068c15b89210fbe27e42118595039a18a4316934f13ce58d24fcc7df012a14d43eb819f1e6a32342c986b7269e023471c95369243006c00e8263056e0d9c0d189f90afe15e43f28a6d269e053c49083b90c5a559cafc49f993f2108c2ca8625039a1fcc314862d2a6e301e163963493f327e40cf86b70d7218a431695370bde20242ca9635041a58724fcc14f0c4a0ed492983bb0fe60f6ca9b8c072ba10ade00d836703460adc4fc87df0fb2108c04a819f0fae1adcaa0953693f30adc1fe801b04c60d9c211819f13f2426435c49f9873a098c00e801b267e0d9c0d18d031646) (ReplayFast.packedGroup 6 0x186454e4e49967a2d1c5d6c7ff0f3b269c4d78cbb12ba207434f83bd2159180699983df8cfa161c3e383df001a508439282f105ce342438a915509b6373a1efc6791626180433c858707be026c328879d16221ffc4d389a5135e339c3058d6512ba2c6c2dc8b1d094231f401b82cd0d8a2c5c72486170d363d542cf810f8312043c54e479d8c0219e42c383df01364cc45c98803163a180402d83df266226943ce86c522862bda3cec9a715da2c14189879d1be50f7e58f867916260f7c847860100b619445d68e6f0ffe10647b791869cdf19fc33e8bf120ca39bc8244badab26161c3288b11211e130416689a7134a26bc63e8d6512ba16dc2dc91df2b5e2c5c849861700521a6434d8f450a8215bc0c48baca1270f7c590508f8c02016c3e3867d22aa0b9ca1043df88320f7c3c7460b934a3594305508d8ffe41de4d389a5197638847968e48a0e332f48384601963e2c7433c8b130c0241a432887ff135e2574ad789a51aca269c63e82cd0cfe19f466985b70b72477c2498af7063203ec07c8cf90d7e1b2c3668367163221343908ba309322c3a834c58716213abe35f94548c1716dc58946018832182a1efcbcf0c020f7a305c60b1d5d40de5b58b2b1c122d3281ac2bf0fe13fb6393805a9f7729ac8f48a669f6b2d5c55e8af306f657727cdc73b27c13dee1b7837515493dc6390903691cf0e2c4734e0b9c162c12737d34f1cdd3d16291851d0d313cb65c486bf16f53c2602684f09a3f2cd45ab8d1f16f53bd65a68f2516d1045e36381169de3178c8ff4eef8612084c13c420f841e1bba74bc0e3069535266a487fe9d2b2dfc5a98b312b762b52737c011052652fc1d94e39870a4d2a70ecc5909a1382e57683c3170536d621f95d7088536a67228aea85970c1c21d825f059536867268b069a8319f433f8a1c9a5f0f2c3114d21837e3d12681d0bb163132e65c38b790ede2e3264dc4ab09d9323622c8710987b19f433f8012977b07545de4c2d801e004c01c4c298d7a3ae2608ccbb2525302e2f4839295571db4a5a4aa18cfa3442540c737187925ee4af86bd072f1274117837101ee0e5c72d467b8e4a19ea3b2c4b906cd1d7e25e8e77097a00343928f8d2ca219ee3df87648bf70e24510454388324e3a25ec0ad0ca200344f387252392212c61a85430cd619ec0a781ad086a3424406886f07764d0425e838f08660ef49e4827b03da1e8c2fa8fc90ebe2fc438b857d09261fdc3b685fb143e25eca39475f8ebe2d1a327c0930c9d29a6690880c8a87003405687251096279c2a1858d0d1928e66f080108a87212c51c80110a8528e63e183051b9e3fac353869c943f3bc441949e7815a194400687252392212c4f380191bc20044335867b029e06b443783bb268212f41de827b03d607b43d18717092612e451c934f17e2287c58c8b8b12f62e4251cca1f16922d645b98b9114162fcc4a185b6943f20cc4e48cbb164235ac40e876d21e126ae6a08b16909715842b287108a572d242958b8a8c9f287c1dd45438cd6586c0078974856f0ba4172871284831a8c405419b85d60bbc38940ad815a003412087250f8215e417b87f50fda0b0ca9b86b70d6218442f782b7033513665758b4f132a2ad21eccb5915ea265455f43ad88de385455543ab88de07f45634269a9562d22120c0ad001a1c9413489e7002a00646f08011029e1634406880b0bd617bc784824109721c5c0f683b90776109c0cf83930d6e18a49a742698e4a427c2c9858d04d10a3614887870ec509a640585eb0971099e9c28542815b003439280ad13ce005400c8de104ce02543e08d93051229a4388823903d207b49fd80510846042c7e687f5086210b4214881507723e6c2fa42679096003439289e71bc200648e480ad07fa0fec208814f0b1a09a426c8493097226ac133864f07564d3c1ec83ad0afa0c3c14689f98e1e1fc2146c3bd0e261e8c0f7833b051a28845a48b5916e62e4455f861701ee17cc70e464f802a0ee40f5931700e254bc7b8426797e2099c108864f02fe54524d5c015070e08244fc44d98e4a1c4438b87a303d207b41dc83bd07b63064591828d906a272465d8d6b164109a64f380ad2392003439283fb082216340a7884b1bc200641fe89ab077209ec14681eb03da1c5c38984b90f461364187826914162c5c41a89c919763a5459042698e4a09a226cc7250e261e8c26c8a0b163220d458e8b2113921dbc35f94b889b31c94389871717e21bc48d684d90fba09ca4d5cc111ee201c44d5484b93ce47240068725015a0ff43db8299202a212c3b1814907f61db41dc8411077a16345918b212c0a2482505caf517162df435f8a809097142c3e58c148c4b11bc35f884a89c30a341dc4269901a202c00c801504d2448c1c98c130472082c2708272886b164c2ca897487f70d9c4eb8c0b0e25074e3a89135106902b62c691c90b2a003439281d3012a025c3e0828914d21c4425985550122443c7c7823903da3f141dd8149015a1fd4219880c815b0ef424987250c4a3dec3b68d39015a0fec5a48b73166e2e445be861708de55c21fdcb211ad626f47af8945083a2c441fd80c3068e0e2421a8b4d11a62aca21ac6171fc616742378b2687f739bc2cf85a108de537a0e9c595001a1c940e989e71bc200440a783b5101a0e3c21a939e83a747242ca800d0e4a)) (q (ReplayFast.packedGroup 6 0x32509c2250e2927ee9748b58933f1b2c67c483d870a20f233dcb4913f62df22ffcd411689078e58c8aa9063217fa043c587010e078c509800c83c7078c7ac80868cd31e1c51e87ee8c171c8c92641e3810e19a43058aa10f8a21144cf81e304c62fd2305c60b0cf6438404392e1163d182e4cf80870cd22eb455081e30c161f1413188448c17267c5d68aa10c152eb633d8087175a25849708b1c975b267c5d6867b185931de55380a515b930b6043866903c6210c1fe8c7725c24e7445e801114e20c6461686c5173a54e41b48ca1175d31de57b8efd16352eb60438a138cd23cf24cfd651010e19a433d8e77133d277e3ba877710e5267ea2e884292c3004c0078011133d1ea66c1835e8cf7021c3348961010e19a43d4867b0c12182a3ead0cf1b3d1ea63ea883e8cf7021c334867a8cff06fc7b046019eb62c42043c0870b0e405c00645ff96262c745f086bf24cd15be45885ba810f163404345418e3a1c42250c23913bd026e18c8fda811307b411f4087810e026c6b94087810e17fc2b74087a02e15bc2c384a10a82026c7ba81e3010e2ce45a68b5716a62d4457e831922922b940448c7715960dcca9c880307fa26b44228bed0f4658e2044cb4f20e21ffa043d01701363dd40f184a10ade1504509902b0c0202245b68b7f160e45245778c7715aa0dcc0438802811302243ff44e99c023982044c9a7134a26bc63e8cbb124619fc6b2895d19a600a430b826d2092167c40d881f0eea1ddc0b48bc900c224bc4958bad0d8a433c04484e906224bc45d193bb04fe1ea43ac4bad8c2e2c147058f1b18ee2eb2300cf6f0ffe269c67c860106322c1a300ccbb0c0233e49d492789427161ca328a1298ef0c341bf8c7707e60912509c58714262bea043c087134d3dd62b784130136210a667c7a3199d3c6e18c8803173a269c4d286cb0d9a32ec5da8d65103e206c8e592e9078a1dd432b4e398e4638e261ec36f15c92e4e35f88828cf31c8c9a5465790e638a44288f7501f248ca2b7cb1f0b0e12842b7805b0cae2c74588908d16362c843628b1715ee185c61e83190eda3c6ca7e939b2ab2117c10b86f48caf12842b7805b20d2195c1ce8b1b162e2c8458e86c50c2e19e45c993e51c72556233cca7313da200c78d89a7062231f465d881f10364b3433c4657962e2c8458e8b191bea4ea22b7c587094215bc5888b210ffe269c83b871d17e62c5a2b7c4a1163a41a43ff89a718fa334c4d28bb51976026c3df884707fa0e7458b8b2114e6185c9d4881f0b3e206c58c81690eea4e349dd8225263251ba250cdcb094113a64d28d650cae4134704856e89432c7c58e901723922c6c25086c5266213a2250d3311725022625080888cff19fc5b542ed80260bb2826c9af12ba26946b286570b72062434f5049806e00cc2dd8a3ea02f026c79e4f7599da212407c92fc9e5700dc0198ea7147d3abe007801300224e744b990b91d5e267a737c239051139262378da29b931afc3b84d41966611bc5bc4ba7967a2e9c5b44c3da3e22c825d6c37315a525863048b1e8f3b1e049b244918096124233fd0cf06322c02043cbf31602021c5b6467d86324af233dc4190f8e211a33cc7752775182e58d8af71dfa2c72300d5691601150604d84c58f8e20fa1efc6bf1e9d026e2c3867d0cfe026c1ef867b00190d9e38f836687bf19fc33e809b002230f400789a30cf250042c386511eea0f7c2628ec1247229c42c393ab0022003c01f803900b615044b987ff120600bc4d389a5135e31f44ae80290b3e1a642b4860b1aca30848b9899f1c121802305c7b924c518064d389af18fa433c4ae802906363d1482d45418ffe3adc79589af133a117c4ae90b509e1131604d867d0cfe0f7c5388f751346205c2c3867d0cfe4eac33c9401002230f40078909120600bc328933121720dbc1888803134e26b44d28cf718fa33fc5f68d65221a16e407c80fb14da37244b99041272e43121efc09b0f7e3502176c011001e4c2204dc3df013650842c3800d0fa219fc33e867905e20bb41fd8a7d0ed61cac85f409b87be131433c85870c16026c300904d082a1f4432885410f3a2d322a0c96107be131433c85870c16026c300904d0ca239241668bad0ffe043e30b89a7134a26bc6738c7d1aca25747aa859f0b6e16e48ef86990d3615040874bad95362e0c50a8bad161539261ef84c50cf2161c305809b059a19445b58a01150e2c045d6c3190ffe13ae4d389a519f2359436485b709d616e24b0c58707be1314300904d168e182c59e8679013610543e88651060a016c3f787f50eda15a45d6460ba666180630085870ca20f7c262867901361ffc4d7895d2b5e26946b282cd15ee182c58989ed163616e418c80f901f6361c3648c888c17161c328867907be131404d860b0ffd180658f87ff0cf22c4c1ef89a51aca1f4432885b70926405ca6443df8b0e0f7c3009333001918061ef85ff0c0219e41ef84150ca225845a68dcb0f8e1e76182805b16ae3fac3f787f50eda39bc2b483690f3a200a4b0c6010b0e0f7c20a82cd0ca2372c3e3830500b63fac3f787f50eda15a47248e6f06d2200c4d7896112ba2db489d86989cdf10f422193c927d20b240bc83f892c3269c4d289af18fa35944ae8cd30b72477c2db95af1cde1e745b58961219d39be5c18b7109421a6434f8e9901f6) (ReplayFast.packedGroup 6 0xfdc4f3859686771c9419d80190422202c25385eb0bc22ff2253c5730a821efc392833b07e6006410890f10afa202c3c987810f461e540608c190eda0e24a9786f1186a129c27984e90b5e02f42e486510c2240ba2e4c06b106516bea8a8b11291a272465d8e65164115f68618bd717f913ce2d78d8306925454a4683bd09e515ce392833b04221bc45ec8de1003230d440584d517fa430c9fd84b90ab31f04a0544f3939232ec40e8b2089d3117c5c88b731692185c300433b86761c94745845b09e512feb1e902c86771c945ec84bf101613cc27485e50bd61354839833a89d34fec25c8511047e0a2219dc72512ea2f64279880d101635fc25f9065186a17d45f8807509aa12bc26d8f030de20cec288800f047e04fc07e85952a5240c47b084e88a230adc6e744f3a5461502274cb1116ce2c84794900889bf15043e08366897f1c942c88974894f1c9461a8b1688f31cfc86143af801a2d9a165c49709362e92088c31112c625b45da886511ca224c12b811106690ae694f86cb0ef9097691e83150efa084e3668cf882031cb440640ff961a2bf45808add10fa2a9a060c2f70a2102fe4d389c91072541a05dc4ab08f613c201ec04b071641c401d830d287a398445e81bf007a01bc16382b9058a0b2c4a981a90bce04ac05f80ea807b012c01d830d071650f47308239007a06fc03a867f088a06a40be812a807b01c4039857d0442120c69c89f909e100ee1c5804b00760ebc05d872f20e243d40608075061a50f473080ff117a06fc09580d9007a12ac88740ff8afa405c3e085390fe1030605d872f042502ee06083e7075e02ec2f385ed07160c343a08dcb1a4e2edc99785330c9103061c58741061a38cc06080c301fe09741c583af1b4e04941798fea81ff00ec1c58fc7069610dc73040c18176176c2f385ed0be20e2c02580c10926137c26d8101061a38cc11280ff1f0e049207fc0ff16aa2d441808b4e81ff03fc5a28b8d16de51dc30b8d6681ff03fc59f8b4106031ffc6328d1c81ff1ffc4d389ad134a31f45f68d650b3e107468e95f681830ebc18080c1012e03fa1d7c03b0716037c0e28fc68603024c07fc0bb0bce17b42f880ff061a04961c5804b09d209da060c0bb0bce17b42f881250b2a0302092c04b071612fc05d85f1024a016c01e41258176179c2f685f1018100f61c5804b1dde01d41c5804b061a15f471984f108f200f205dc03b0716012c0988dbb024a239c06180e301b206fc05d8301075e12fc25385730b92156400d805b09e517262b983af0076239c0df804b071604c4071872f1c7241c40098e868ab31564279d35909e614c477780748ae700ec025838b0262036447381bf075e12fc22d803e8ab31d0c06044a78b9612a4b1143af8ab2012c1c5803b026203640718dbb094e006c02d83ae8ab30494025872f095e13d42b980750427084c1838e60894f3edc05d803b00960e2c09880e3018636ec06043af8716012c186857704ee398427a81e9094e00f2180c04b06021d0481443018076239c0df804b071604c406c8dbb037a12fca7a804b071600ec47381bf097e36ec0de8301075d12fe10486a500210ebe025838b007604c406c80e3007a30cc1d7874300b624a21d7cf1f1d0d0c062c781bd8d0e021c34640bb837a00ec025838b0262036407181250176116c98441bd80960e2c01d813101b2038c09280bb26120f9c0de8ba100e906f623c874109e505be29d8648824b0e2c06f81c51331048e0de807481ff016c060403b8e8200ea060cb630ffe269c63e8b3b1ec2167a05dc20907ce51c201dc0c100760e2c02580bb012a040c0df8f1f115a03fc00c8e8e81ff00ec1c580bb037e2664060804b035205bc1a089508177030401d838b009602ec78d80ff1eba12b40858015048a328207fc03b1e3603041c5804b0602398413b82090b9212fa05dc0c100760e2c02580e301b2037c0908123017603fc27984a90215048e00c820907e63694008810b095a3a1a07fc0bb08f24fa403a83071eb5030601d838b00961cbc83880c11eba12bc78d84f501b21564687810a81831cbc1c5804b21ea00ec07f81a9037e02344cc84ab01be13d4279853127d20ebc03a403b8716012c060872f21ea048c04a812527d200ec826412380960e2c060872f20e2048c2ed85e71eba41dc39790711eba12bc7ed810b002e123c2bb84f0a0ef0304397804b0076405a838c23b060209da826c0ff011a12ac2be84f0824b048c060872f0716012c87a812506963d647ae80ff0352023421d84ab2057097438b5017895e15cc278403b81821cbc1c5804b21ea00ea7edd42f090631fa7c8c7ff17193dd64d38cbb16ca3ccc40f41018e763c7a060c1250716012c18687411c6639840f48f5b27d2012c3a0857d02020824278803b88f2030401d4f619e662d927adcf911eb3025c049830104ee275c21d4f1b8716012c4cc84f509e607142988da7a7d250ac03a41018716012c78d8101095a12a4081803b1b4e3d7278dc38b00960c3413b8e6103d212fe1228097012612fc77ec01702153aae1bd83171d5534be67b878d19761afc7b28e4d1c7634ba73bc7210dd9382e2ac85650d71360e5918383204535de18782e305ce0eca6a0c6ed1f5a1fdc2718de2985b1d7c5b34bada01235dcafa4aa18f161bcc10c8211274214b403a4a3d8b0a))) (q (q (ReplayFast.packedGroup 6 0x88400e90e1000a2ebc11787ff135a2fb43fc8705093e1b92110c01d21c200145d78e01281e1ffc4d28c6f06e62ed44d380130022003c4848903005e33e4a9c840904421b922a6cd350f5e153438346e58b0a5002110c8791e0a481443f41cf934a2ed41178373135a2fb438087f906c60d7c0ca86c70e0e46e46b288c3194a03dc07c8d87109247745f34005800a29b208cc01d1b2a4382002c0130022003c11089a31c02503c002865500734b94a004005802600440078119000a2524636895f07a21b9411089a3003a4384700940f26123b043ff89a518de0dfc41b8d7f07fa408c0e78950800b00748708e01281e003c009801102321ffc4d28c6f06fe00e445e8ba90f4624a450e800519411b9611089a3003a4384700940f001e004c008811926123b043ff89a518de0dfc01c803b133a360c4a48ba90df61e8c6d0896112e624a450e92450dca3c7a6c1c11900762674007801300224c247608221134600748708c6d1c32360c4af46fb97521e8c3d28a1d14e1046600e90e121720dbc85c801d21c2004c008800f1006269c67f89290df604641de80a525d9046685c86fb0232004c00780110442268c700940f003a438440189a518de24a441986551d5d0466700940f0022004c007803f117a1e8c08c89610f4a29c43948714823308844d1801d21c23804a078803134a2ed41888ff70026003c0088e8f1292269c65d8929242633fc01f89090072240c01788bd1d7e0ff41868e8b1b9629c40028ec10f5e09cc7fd8ced03e20cc41e481191c513afe00e90e1100626945da8be11d5f1634a004e8f803a438440189a5176a0c449098c6f134e23d467f80130022003c484802f17524214201884f205a1e8c7fb8ce31746287445188cb14e2063c8f0823107523dfc15382848df742e400e90e110060c4400780110026269c67f80391eba22f499286fb07160ef4198833303e2030c137843702551bee992838b217236bc70083fd281e0c4400e90e1100626945da835f18de269c41a87a3143a29c437d8cf89c73410c716ca9d0d3508861108d339c5a5002697c5810e8213d2110c22109bd328e18687411f2d0886697882f003a43840088013001e00fc01c88bd0ffe26946378ca304421cbc38a89290f4620cc328830d0b024bfca7f87f70a72123a110c039061a16043a0827704e650ec1bf8220994734bc7c2873b003a43843ff89a719fe004c008800f0b0e271c1868ca29a5f1a440088013001e00fc45e8d331c72269c1768ec1283233fc0088013001e00fc4848039120622f44af8729061a50f47458ca306fe258469790b89d171ca497d4e878f4628d271cc01d0ffe4382699cf85133a29c400e90e1105e004c008800f007222f400287ff134a3594186827707163c5c9924ca3802600440078039117a09dc139836906fe0e2c0f890b9264a0c4476a4bd397a61c1a26fce01281d00765368e01117a004c008800f0072276426f90b9070639640098011001e24a42c3801c93b31cfc65144dfa81e38e426f84bd1f0925ee117836b01ee3c5c75f889289bf2ebc18880130022003c2c2906328024c94733899d09be268c2f0880b1a121cc44bd8a7089bf399c4ce9063264a003c00880130b0a50045d7803f117a19544ec8a7109be1c9438a909f12be1e8c4b081fd197e3b046998e709ccf17946754e398022004c007927b0022004c00789c7175e0dac1888323007e38e426f8725213e257c40681fd071e4c9476a8eaf11b538e600e8f849b9f17ac6e74e01810e3e126e7c73d24c136ee07081c70259369639087149b430044009800f24f6360e348800f0022004c4e392391c9535fe348800f0022004c4848903005e271c91c8d9b106e3fd420487ff134e26bc6738cbb12ba3d54732881f208651621c3c3871cb1359e7f48b209a1f380413c4c8d8ba612c42e54c65830219325fcc5310a6e1ada5d0cb490c2e2e424fcc3191615262e28882b70f86262a4f3d2a320f1266602684f6931f0f9c3c98826902717ac4094975900a2fe49c249539506021c54f48ada6f2355a43ed24b24c9165e2cb8725186a20e62fd8b228e8713cc352c08709d1165e417859708b51a3613f83a08d0f2c2c3af8b6485ef323417b8e668c4b164c2ca8975047241f2300c75f1ec117ee0438b148b2f1c942cb45af803241f22cbcc35234d116e2b9858d08b61d7c2b9c7250ab330d458a445b8e4a30d422d85fb0ae6156455445738e4a30d40568b168ab31724589912f1645116e22d83891cb1116e05687250bea202a19ec0c3067902b63928e8b015a0fde00c845b254905fe0f18af681cf234c55840ad8e4a202c2f58e8b193e30d407380ad131e1c947458c35193e202c2f592a501cf12e49fd80970ab102b63928e8b254a1c9484f880d06d2202c2f08e8b193e428c19d8c35002a042438887170f7e1f0470b822507ee05fc2b9866b015a107c0738349077a530c0608597026e16bc2e4d63d15ed16be0bb88e9197623d486e8b031b422c2a2cbc66b0c221aac0d74177a05a54b41b240e7817a039c0bb81ae8ae71c9440585e1002a327c2cb44f3a00e2e42274cb5d16ca1dbc5b044a7948a2d2a1f6cb3508de2dea19ecb5d16762d843128b2882ff05fc1a483ed24d615fc744417f867a039c0bf882c87ef1efc392880b0bc2327c19d8c351bbe005493a93170592) (ReplayFast.packedGroup 6 0x81206dc0db0119326626994608ce719cc64c4d15844a0a224f3c45313cd29363968a4c993319d40074c7589724fec68a456f8ac206ac00744fd8ade2222144c2890e2e41f4a6a84fc8e17006400a910f0e161bba3dec7bb0f7a003a536c71f14d2311a52dca6d15e9274e5be8b8515b61d761b58d6e88cf21342338bc88eb71e043c28e310f061db43d187bd0eba1eec3db87dd0eb61ee400781a5033e274c63a8b9116f62e0c64c8b2115e62e0c5bd819f07fa11141b48d6f15b2296c1c68b8c94b70ff45bd8b8315e60da46b78ad907162af462882072a8a03bc6af8a5b1536056472f90fc9adf0c447718d6f17b9326635e8b910772107c5858d4d15b2393c5f68445070623b401c8b8c98eb1ee43db87831c621e043ad87bd0f76003c3c289d3033e06943ee875d0f461db41fe8c7516fa2e1435e8c9906d236a420f8b0d06323d6c6a68ddb15b53d6e586841f170a2df41fe8af50bee2b6c1c68f5d1c8936a63de87b90f76003c2088b229933111464c4c758f721edc3c18e310f021d6c3de87bb001e1e144e981a50eba3d6c63a8c998772107a63ac19f0fba1e8c3b683fd082211147cd90471f6e32643b68da906d21e8c3b68c751f8e0e34ac84fc78f461db47e3876d1c8a2b027e3c6bd1f8e58041e18f789f8f25e44788bdc9f6f0da45818add18ea2c241c6838f20222b0c5538ee3045e04427cdc7a30eda0ff47cd8d789d7b0c6475e4f9b833e06b40d28613030652c494580e51ec13d6e0cf87dd0f460ff458d8411088a0da464c8f5b070631d45c04f5b960a1db4abe49d3833e06b43ee87d90f461db401394b125160ef41fe8f9b16ca3edc58a93c9084e20547ad85850bd217945ed89d29eb73d847ad4fb787b60f9420f4f9b877a0ff47db93e91f353ede1de83fd083e0f6c7cdcb65103a3d764de89b719ce31bc41a95069eb74df45b34f458ec6157c3b449a98f9626a2211c423012e0a5c1d982f51e3f163c2c68f0b8ec61dac297850e88473c7c21182991a65108e1d983b908460694785800e9e3f3f341e883832ace0d141dc8585017934ce2c88d329e3706b40074f038bd20e2407181309df717a4844442387720ecc0d284229d833b045764ca79a26210c9e786498d06003a323c75f162a1d7c323838d07ae3ef429d864902f6329a760cae11c122b9275fd3c9076936ce1888db29d5f2cfc60e8b409d1f0a641dc4e878f62101441a402f882e10540174e018b16162404684851f3537e6163821c9b43504425b800f07a210440a583b49b0b4cb4502426584ca40aa6c1c411076535fe208800e9aeb01d43248307283934ce2c7808c9a5f26946378d651a5e20da2cac5950b260232697c40329ed343e2c5837f011e335e11c820901231ca41868270811f1624046c08d0122023c0074cc990362e42652c729244208e421a8b6699431edc3c287f10a521d825fac7850afe1fb25f7d3c9082211025f3c38f1ae92f6e39f85e9009e343c13b4baf8e4a514a538c5ef1a1129b65ac826917b6568251ac7c30f82003a50ec6b70d6a16042fc4a17a25a335c5d149c7958240cc4dac22f1bd9268e3e088611c6e15742738a17181d2676257900e92e7021c5a5406b905e40c4035900892c32abc5658b27167250945a7495f810e2d8a4aac31915f925463378844929317b40258d2e92533d4c5f78038888f213422385a092131a0c34080ae920700cc01a88928f3f20cc17088368df70e2c66a4535a5c23be400786731df5137e1c18814893f209437682ed8a6e361215ecbf510821594421422187ba0ee4a94806f00e60af43248d3a83470d14ab381a2807f0f744138829187e33243cf81752a5e0844a9440139df23c2c008d3371c01003e26f801d21c20bb476087ff134e33dc0028baf0442127c4b08d0d12e602bc53880110026003c01f871d0a691b9630f86618eea206a24fc0af14e21edc50e422185da3b04110849f015e29c43db800f0022004c1ce801d21c21ffc4d38cbb19ee02bc5388005175e00fc484890312c24a9438e872712be26747268f65270a1afc735816d03f64b7224fc0130022003c4a484030026003c008801d21c21ffc4d28c6f015e29c401f8e8710690bb61768a6c8443003c0098011015e29c401f8a3482333d142ce40af94da00be009800f002200bc98489b480730dcc1178066805f00e40088013001e08844e3801d21c200145d78e01281e1ffc4d28bb518de26b45f689a718fa2424481802f015e046441b8ce30f620dcc117953906ca1fe418e831b1bf20d6c0cb84471b0e22142ce89550cc102be700940f003a43840028baf0ffe269463780af10661ec40088013001e242448183731a663cbc1ac84ea815f00e40088013001e08844e3801d21c200145d78e01281e1ffc4d28bb518de26b45f68909120600bc41881992372127c1b9822f1c9e073c2a687f90d8e22141b1885112aa02bc6ff86618c2e198224fce010812503a01cc01d21c23804a0787ff134a31bc4d68bed0022004c0078909005e00e4700940f000a2ebc0098011001e2424017822f0812102c2a6887e8073046441b8ce30f6221fc32f8038844300748708005175e3804a0787ff134a2ed463789ad17da004c008800f1212240c0178373045e153411087f906220c6418e831b1c9e42e44a487b11c324c9424f885110fe102c0798364893f)) (q (ReplayFast.packedGroup 6 0x2fec957855d252a0f7c1b58acc87bf0c44481932106be0d849d78d6d01f60f7c73e8b4087bf0c447b78cf90ff6221c6448aff117e25c44728be3126a3eec74a910920823c9c3c68a9904562b4a1d6c4dd197e01ac392873f0e7a127c421884107be15940de87d90fc21ee40d088251ede110c3098c8906d20e3c49a896114c20eb42ce4471893e0af45ae441f9cb62b321eccb15057b01ac392826b8b0e00320f1cb6716ba2ca45668ab115fe2cec97a8b5e83bf2b7457d8b0315864ae457c41818d7e2d72084c09501261f5a035c10900d64f7440681811a4e20a41f5880b03be17c41c941df83be202c40681090302349c035882907d64f743c7876d03c60e4c2f785dd1646127c15e84c507ee1e8c3df8dd483c701ac41493dd021206043c1849f03be20bc4058d2707d61e3c3b681e30bde278482383d904d62c3a1ecc52b0d7e34dc583426ba4562c420f1c10900d64f7440681811a4e20a41f5839283bf042403593dd101a0604693882907d6302c405417995aa2b1ca4c8aca82130604693806b10520fac3c781e30f06202c4068369141e127c08485d50b9205fa084c1811a4e01ac41483eb03c6283c40593dd077a04242ec85e508e104260c08d2700d620a41f5878f03c61e0c4068369141e4f7412383bd02b21db424f81091d5a2c640bc86f70b92411c4cd87fb11ee2394478826b06c20d7c1d183a103be0b5c11a92ab117105e6823800d167648ac58741098302349c035882907d61e3c0f185c9083e1e0c4068369141e4f74823817902e6127c2c3847920621a142c4858b011a04240d784d91ede0f6457f44d99cde1d921ecc99b0ff6222475e89cb11e222c411283d91e3216bc1f895ce83c720341b48a0f00d61e3c0c08d27105205e41f58783093e021c26e82bd09b213141fb87bf1ede2bfc0f183fd1552210c58986511d71136626c928b107d136633982411f0d0f7ea1083958ce6210a135cc7715f501ae0c0879b0f06127c6eb8e75072a1f7403584dd108220fc1fb880d085a0b9c0de830f0c8e0af2035c39503021e6c73a8bcf093e1e0c6eb826b07be191c1868a0f00d50f7e24f81810f061e6c6eb8bcf04d639d41ca8d2702ea009c3b683df0ab2184c26c880b20622d9c7b78cf912e2313c67c89430a262cfc60b89a11b55144e4438be30a26578475745139112323c4438be31c2a53f423785131dc62efa289caa30be22b1a26cd0471aee0ed4216880c87bf127c0c087830f36375c5e7826b1cea0e543ee8d270c26396422d83df061e0b9c171931b2ae90f7e1b49031085a0e3c41190470a260f7c5be84d916910f7e82383df1d32250c4a58c7d19f223c42958e1525661ea2295d14515d50f7e5538ab51572100c35f83df1d7a124c509451395ca2ce45579125134109ae0c083950fd21f74693817b02ea1e6c73a8bcf093e1e0c6eb879917ae203440585590bba14ac7f48305085a208c823826b0aa6374c28985c30e21171657192b30c05154e5738b6116ba2d7c70f8acc8a27374c2898f73001e06bc2e287108a5706043cd8bcf16290e560c0879b179e0e5422bcfe9162901ae0358b2287ef21040d6883e872b1564406849f03021e0c3cd8dd7072a137422b83f70aa614ac262c00f037a1312295cd2702f6009c1c98435882e11021fbc39509ba0fdc2ac880b101a06043cd8e75093e1e0c6eb876d0bea0e3c26e849f1cea184c7e88bcf062210d4295860396822cfc3ae8ac88a573dbc30994fd0c062d7222bcfb117f510d673a83fd10821e8c6ea439583021e0c24f83f71ede1564405880d0f3639d4693817b179e375c01386130eda10d422b838f0bba40c42958fd106220e54af74a5b9ede43acaf794fd08de087a22bc80d072611041fe8b5d15ce2d7c3ae8acc886b1e0c24f880b101a1e6c73a8d2702f62f3c6eb86130f3217642f89031009a0e4c21a869d17de003c2bb87f50ac613c422b8dd093d73dbc5ae84db910e2f8c36e84db2bc11c665828af912d22bea26cc9eb15e90fde2ac880d06d2202c0c08d2702f61e6c73a8bcf093e1e0c6eb80270c260fdc1c9844109b21764321cb3b15ce2d745588b29284a2b3226dcae709b62b5455186bf1341136e0fe8c81156109ae5b9826b169113662fa84d90fea136c80744d987fa1e8c3df8a35206210448238a5b107643ac4e588eb09b21afc78c43f79016177488e83f718ea3c84952455983021e6c5e78558886b3dbc823899b1112272c45884351ae2574a21ad4f72b9e409c52d83f18806538a160cb7d16922e147e486bd1ae24d120c0c825104e0604406880b07e201d49358c9305821fdc3548dbd0be2179426d8265003610d4609839287e320340c0807326f618fc321853308663a24323871907e1127e3c98731093d0bb617688249eb70bcc17287ee9a274ccc6898f5b194d3d764218f5b882e003a5f8c73317e13c8e1828415088539de56a876f15a1376e6ed89fe9cbf072c92e93f69bb70fa49624da9839617b435d41e18d9233e40f087049adf18ec4164d5f870a4ac20b7c82902de209a6a0c08716b92a865728ae70caa021c57a470b81ee0dc47918e9889c70064a0244d587ce349c3f391a906890fbe0068b6484cb209484a8826807f1cc48788e771a124aec27184d51a821fb438b8265057e1c2c10d4009807e1e241f78c3f00120604550420583ae) (q (ReplayFast.packedGroup 6 0x161c57f49efa9ba36ca4f5c26b15fd2786108808e93a719c40818c8c938b18840678dfe92c3200c4d38cbb0c3e3bdc64b49158132582a483cfcb036d23de32d8fcb0d35208e18b80cb0669119e73c86dd0db607dc23347d99c8a480c84847cf83861ada346c31910a2213443f94470d191ea6261859c8447088c8fd8242857b1af415e42b9a212438a000c001057104461b881108d5716cc355464f86224822312c0192859055e2c6862482a3052c32740dd8cd63e72046c0dd011905160a2808c827f04fc046414b8296023206cc0d9011903ae0a8808c802f005c0754155802e055200ac01502ad1e3e00a815482170054085478d8a6a2c5238cc69b16b51b3e2c28b4a803b3be441f88430f9e105c00e46abab9e16e470489ee8c8f08440f7458b908621043e88672811f162c047460397222c2c5ab8ad90e162af22eccba116e517163ff955f134917067f19303122a45f20a3c147011916461f980db0689163e1de83b488f711ec64d417b87ae02a4413853b087e10f40bd82c300e9043e4d2810f18de1e7a2bec373135a26940e78bed176a35949d88e5b01f61fe4782914f1fee21fa1c4c0511bd106760288f03071217a4779819d0b1616140854559845e22fc47489711392094c43c964b0a9a23522abc0e10b61020603f80810f65144e32a893518fa3d7c6378cd912b23d5461b879f1c59137664290e889b70c440fe86ce89b3104c21f44d58bd2203a25ec1ad07f512ee39f838d252e0c342f28bdb012e45521c8c36d15650e1e51a871482ff161c016c087097a00340bf8fe9005a0e1c0358a4d097500b61c8802c8977282c2e48b1720de272468c8b12805b17bc016417f9fd2163425d8087097a2b7c2e4911b02fd098638982610fe912ee1c3800c893f12d438844798b0e1d7a1efc41b001d088e1788242820f163458a858d15ce16342c281070446163c398857d03e220341b4806b1ec22cec558831119010a4e57d8aa715f22b0ca128b02844716147f4849e820f0fdc2c2858d0b22163c69985d507be327c4078369071a01ac39287310a7a441c08384bb09aa1944338800f0526411c23c81f1044601cc28789071ede37cc3fd88e912e223949aa8c2715da422c5604479a08e003c699901908f237cc7b789711392266c9aa88f708063af441d822524b207bc13d909089ab01ac64f85d50b0a16342c885cb138a067435a86b90afe1fac6328dbe820f16142c68591012a19b42bc81070b961ae4358856308720724326853b0fe50a4e149840f07764ecc1d9449f8b1a190a005c80b0016203a1fbc3f707bd11e669993d51e3d0fde68985850b1a34cc1fb85c10d061a04407800f071a1054420901903e211c65588b5f16762ca45738ccd15990fde4218417082a2fec00743f1a2362b7a1efc58d16290f66590917f16210e5e1898888857b127479c8e0880d70f6403582bd053f32fc59d41a1a05a2bfa045c39715c901ae15e806b0e7a1cfc24f85990116068432142659d2653ca0d0c1a107b201ac39e873f00a2415c0e5838f1f8217bc99c8ddb0356397a0d0c08b034201ac39283d9057a1cf423883df20ae0e3c818829f1f7a2094823861304ca2bb499e8ae087bf127c035873f0e7a022c2cc82bd0c85022e03583d90706022a1d6c6ab1bb50b0631f8c92853f1e643f38c93121e11120d0c3d900d60b041c781a10117135404541a180d60f645e893ff0342003c2cc92af17f60a7c26e873d0ca21c948238cf91286099476042c180d61cfc1ec8bd1057a4ffc0d0800f0f8a21042cc92af17f6157494a829f0aae137439e85f5101e34041b48427292a411c23888290eda184c26d41a180d61cfc1ec8599057a1cf424f83f7082e1f643f0884301160684221838f0c850a7e15e806b0e4a127c7b78f3f0f061ee484e876084cb0f6465f806b0e4a0eb4188847107b21cf439f849f09b209948f28f6f053e37cc443897113922f8c9aa8e9507e22cbc5698e23168109961ec8311075a01ac39284d908f211c415e873d0e7e127c2ac82650c26414c6f982c084cb127c03587250e7a0af42388311075a0f6426c855908f21cfc1ef826513a6414c28945598ab22cdc5ac91f7170915662018afe8aa74acc5a443df86220f7c564908716810f7e18886d305830c4448f8943227a40dc1ef904906d62f74990835f06c228245978b8525d204e42db822b044e03e48cf4265893e01ac39f87250e7a0af42388311075a0f6426c86130ab211e438c8553200209941de85330582171420185d906d62b1c4b48ad28bb340041de831100d61cf439f80510e4a0d8488c910501da030c865838f025610dc0df85898f7a1fca2acc76d0f061c642a9c29f0806144e52d85c489b30af403587250e7e127c0548fbd0c261db43c187e71ffa0da41c789ea88f311c41ec806b0e7a1c9439f88e911de33dc63e88b108f202a47de95b30c261db41ef859d1dc611bc597447988e201ac4748cf71ac223bc45888ed1b2e33fc63e872506220f6439e873f093e37cc8f29053200256cc81b8613077a44f488183df22a6412488690410b3a41641b5844b22bd0eb618883d900d61c9424f84dd075a23a46f991e50f061ee46b983f7037a15743b043df958e2b2c7048ad2875b137415e83d9197e01ac392873f17a24ffc18884710e7a127c3fe83ad07fa105c007853f0f8a) (ReplayFast.packedGroup 6 0x304c77d864a943f1cfc1e1876d143e1e8c9ab864a9787205c35244d58e4a1db426a8a351a2a1fb43f780970aaa10b42198f410e29135640b8bbf09e6316c07b82490e4a30d4612809509aa00642d784b9044a1c4444987a311d6272c73844d581261c9411f92a50e26124c3d19021187239c20a6c14d0e4a35da0a6c817189e13546098b751ede178494b8e77045e0534488d2a70706316c95480f7049e1274938414d89aa178494b804d1cee304c5ba876d184a161462d897b049e1cf42c08dcf029a158c3f6463d88ee13a226ac7fd102e32e426a838f1631135640b8cb909aa313a23bc087001a116c3af802d00fa00fa102cd1f102e1db46d58d7719721604127857f0ad22ddc3ba8a8b140a4d5c3f782491cee014417c830b00ea20140ac89ad13be365c4888205132e11dc31e80431826178c6dd81ab1de108165bb87770eea2a2c502815910ee261c4ef88b518b616041278817049220144d28d65176a31bc4d688c31c52269c028857f03860614525820518263584612825d17862c0c5df84f302720c449618cbc978733fc1e18313133e2f0c1994d6187024fa406f92ad087d081673b881704922ddc3bb8d990086407458182591ac208126d5ca3522ba34526ccc37518b6205c5df84f316ee1dd43bb8a8b140a292c40189c5134a38a46378d6519b217f465e89b1137135de68f8d2d01fe304c6bb92bb049d35de4cb80ad184a205c26081cd1ac200fc6b6c75f09d1358673b88170492316c5bb87750eee2a2c5028a4b07860c4c27491ab2232021c46d88df0c4213cc5e48cd9225a481a69ac417280d347e2c68d129a2b28d400783050fdd344e40b84e884270c6c1094b97972e34ca683ca350fe133366cd8c85190220dc3cf8ccd1a1642bc9758cbd1b323d52681c30d0fe133366859042920f32146408803134a26bc6738c6f12ba3d54857890720863332640cc8116d1241e64288030a4e26bc4ae95af134a31bc4198d65135a365c30e8ccd0f56341c24c8a0d16ee16f43bd885918a622bc0898906999b200c4d28c6f0f3e20dc2058cbd99362ddc3bd8bca99371ddc3b78fbe982f15e4aaa8667242e13fc60b4c858b6619546424c8d9e6e485c60bc0752a6e3f5a124c2491cee305c1b98cb8990b51d4640c76f16d931de2f6925c98cb1dbc3bd8a93122a2dfa2fec65f0bf9316e5a9876f169d305e62d8d03182e0da46b88e59033a313a62dc2491cee0dac612499796861dbc59f424f96621dbc596424995b209241b58af284932b646818c1706d20dcc65c8d71033a39645a38ee10491093602d84e884932e0c59a8b57093a2dec1f6824f1a3e092412689971e99093e4b8897719ee249462d824f0999313e00684e8984b39cc5754c17982e2b641b88abc982f39dc1b88c1395721dbc55a4c11a7d210fc21e81c918170c2c03a4bdb8ce621125e8c31906e64c3a5e7c7270aee1fb25dfc7bf1c5d238e3df871d21e24e347ad85a6886b070c21a486ba692147e6c4867288cf34d43d788e280bf017c293851f08ce43a44354bbd87923ffc40e4a619f9606e2507c72300b527be3ff8cbd1ca927ae1b7831110f1278e3d78c5c92770c441b783cb1fde386a2f8d2210cd229e226dc72926ad0a4e0e586fa83bf1b5c95b40cd9b2e451a01fcaf7007e27ac39280cd15f60a4c61a929715ba205462394dd071e2a9c88b8db2807f00fc06681df052617c45538afb13d61c9457b8c3515ba385449f88e51fd227ba01fc0cd03be0a4c2f88aa70bd62bec4f5872515ee30d456e8e151ebe26f40358b0b007e1db46dc41df93d6033457c81df0bde177426d8b0314da2bda26dcb0100d62c2c4f58725019a2bec23780291ebe26f4a29806b16160a4c4f585972be9077e57b84db0baa2bf44f580ad0e4a03340ef8afa89b72a9c57c8af709b626f40668afb13d61c9461a8add01a22c040358b0b1b721db44f1893b127e2f8c4728a0f16064ea458387b726ae2b0c1bb8c82941f27ac3928c3515ba033457d8a0f0ddd278e0668afb052616947a3845f0dda2c0a26dc0cd15f627ac3928c3515ba03441498f5f11be16947a3845f1606283c37840cd819a2bda24ac5e11a11033603580cc81ff178440540cd93d6298438f8b0b09b62a9c24a8add1cce3fa46848e592186411c57c8289158617841b48afd2a5a010c1128b0113c6224c06688ef12ba2bfc0438b0d01fe19548574a61892a2b7458584db154e0a4c4f58b030e4a399c7f4880d21862be456194dd06d2411c021952d184a08949108b070ede37dc68644dba0c62bda24ac49507062bda24ace5913d503fe0358b0b13d61c942f485e515ee3fa407f8b07213e298491040ff954e2be4561804315ba0db4a968b0d16022bf432a904713d627a45378a2f09b60a2411280ff1822278c2498495238603145de92a489b72b0c56e8b030ede1afc26d4a0b8bca4182149c29314162bea530c493044a03fa526c1e904350a4e2cc82930d2201aca784293960227ac05682929427030c1a240c781e2031c055c5a10156046a149cb010b3227ac56e8a130e3e1cb4395829318362bda509cb011426327c57e4a13942629342f78af703bf2b7455380d10b66166482380f715ba0db457c89eb198e2b0c0ef8a5b808634544f14a4d94262b742cc8af713d634b440a8c47071a0a4a509d2bb13d5283e0f88db29417))))) (q (q (q (ReplayFast.packedGroup 6 0x13560e587fd01ba1db440b8e0d0ffe26946378d13010e13cc02d84d500e60c2c3eb87ef0d3a1e8c5d48dce89ab344c043881709e603743ff89a51aca31bc4d68bed134e362ca9b86b70d6a15fc2eb807518b63caca4d815919b217f4632448da74a3bc2102c911184900469ff8f8b002105fe1888ccb0149037640b8bc301ba32e4246803f0fc605fc31e85e91a1105fe40b84f301ba32e41028c13102e037465c8323120e13a40bf84d512770e4c72c4907902e037465c91331416316c4cb84771ec2321475044d59902205c06e8cb90e4a13a43af90c31cb2316c64284d48fc7205c06e8cb9091a00fc24a8d6c891b205c06e8cb9178613cc201848d19021f8c5388c128fc7205c06e8cb9015a30941e18495132e1c945ea8c9f18b5123640b80dd1972287c102c597184904a6339883e81bb192c06e848d1901037640b82050f7e13cc09480dd0eda070c3f18907061a1fdc2bf880306d20dbc22293e91849241e40b80dd025208143df84f30fc6092440047e383861e8c3b68817134a31bc5d488331b9e19446bb867583861f8c2bf8bee840b04a40c280dd102e1bdc3b6848d19024d5c3f687ef1cee09242c082050afe0c2c3b7807514a62a4c40089ad134a230c6378bb50b8a13cc6cc93c107fa100c6e793c91fa9171633a8d34891b205c3a1881709d2123430b8587132d123640b84e90d2204a42468803134e269465d8c6f103e17141de858f8822053c1da448d8252025406e881704920dd4609803d02ad04a640b84e90eda03746d580870252373c246858e8b8b373c18c840319021bdc40189a7134a32ec5da92c31b7d156e51a9128891b205c27985c5190104a6043876d01ba36ac51a8129081e003c29f858d18b6156c5e7824e8253021c3b680dd1b5604a4612848d0b1f163462d448d902e0dbc2798c811b7632144be8d551006269c4d289af19ce32ec6378bb51aca447c4ae8f550f3e240c82a8cbd10e2153c5bb90210ef645aa094c0870eda03746d58a3507a22eac1d9812918b6123404b853f0ab6093c21085771a063d022adc81709e632146408ccd1b361874646448da4a2003a094ca35093e03ac6c98a3881bb205c37b8dbb0eda1ca43938e770492241c40089a7135a269465d8cff118631bc5da8c171a26021c09484f31b32123432880dd15262ddc6028a35001e164c29f8de90ab632f468f8c81190a24ec68a8c5b184a12dc2c74c0581ba2ddc3bd8a0d1526123440b87270e5239dc124824f100226b446189a518de2ed4689808709e6366460b8d970ffa1bdc6dd81851a3e100c6e78ddb184a30141e58cbd24761974682938b18b616144cb40dd891a194440b87270e5239dc1248801135a230c4d28c6f176a344c04384f31b32305c4d38cff19ce1ff46dd876f1baa06146f78cbd0cb219743d58c8118b63a6c0e180dd1afa376c21f8103073137be40b808709e624ec6128ddb1b9e100c18c83c7240d376e0a78baa9bab123432888170e4e1ca473b8249120e20044d688c3134a31bc5da8d13010e13cc6cc876d0252305c4d38cff197636ec51a800f0b2614fc6f4855b197a3204a3a893b239612dc6128dcf0b1f0f441da8f41282e03aa246c8170e4e1ca473b8249120e20044d688c3134a31bc5da8d13010e13cc6cc876d0252305c4d38cff19ce36ec67d883714aa102c6e7858f0eee1dbc3d58fbf02b224ec61283d117560ecc0a79567001e164c075848d00ea15d427f8f371eaa32022c7c8171a26021c27987291cee09243938907100226946378837081633ec4d688c3176a366437b8a531526163c007853f1bdd163e6898817010e13cc3948249100226946378a551b9e305c3fe814f1756163c6024d99a586102418c88351b9e1eb46ed4c8d9b763fd46cc4c179bee1dbc5ae8729102e092448388011baa2efc2798411001e37dc4d28c6f146a0ff441b876f0ca21db40948fcf0ab715e460b855b191937de3948e77102e09243938907100226946378dd5177e13cc2088a35001e0ff46f48835176a26b446186f71526376c68f4de9902e1db461b8ff518b613a464084b7182d376e5bb824f258608ac16982d5062209640f886d9184a010c1e88c13070238641a59509132d37561fe87291cee205c1248907100226945da8c6f0dee373c6ea8a531526376c816822b17864f042794ddb902e061435284249bab205c6e78dbb0e860c641fe882f100210944d28ce7030a31bc5da920719c64b0c1e38c9a920f205c39482490dee36ec166890707fa103c20a84f3100226946738c6f176a338c6e7831910f232f402983c7240e347a6dfcce3106e36ec32d8cbd00a6472c6df8d1e920f205c5e1890709e5373e5838dbf8ede2c0a68fca532781241e4838d1f18b5241e40b8729049220044d28c6f060a0b34393824f1cee36ec3b68907186e55cc2bf8dbf197a197440089a518de26b46cb830514aa33ec8c787ab18262c1c0e5869c9b7f241c40089af19de269c67f8159127601d461283e3182211041c081b1182603dc8c14dbb8ef21dd45bb4db98cda19c40074d998f3e32f26bbc6b70fee0c2ca9b84e89a2b1dbc3bc8a531526283471f8b068faf1fbc7d687d6943f205c2748a1f06461a44043807c98732dd43b78b7e943f205c5e184f3143e316c27485850059287e39f8691190a287c30b8997080629544e588eb132a) (ReplayFast.packedGroup 6 0x1af41cb8887191222c45f688db0e862b1c5148b348e871274469930481172b84552808b15811c061b38cea8d57411c20cc841107e1064339442f86ce342220dc1c3001d0e5620a8417001e19cc1b38579085e203a1b3c395015a0e541b385e10bd617bc04387650c850d9e1ca85d50bc217ac2f783671b210e562ea80871696106c1ca83fd0baa17ac2f780870d561c0447489430e86331448b47438e862b1c5518f1715a51d0e01f8319010e4c8c1b88ab08e03021c5af86ab083600fc1ca83fd0baa17ac2f780870e861c045944743863233e436287431572252c07b88f106c21e341b88cc515a91c0624e85d50bde021c38083950d5617542f7853507fa17ac043894b11e2245e558878d932a2ecc5ec8ade8d57106c01f85eb0bde1aac5968b75156a127418c88d3128637cc29a8b188d57021c5af841b007e1af418c8cf9010e17bc2f5878d0d5619444b891c516511e364a1841b007e021c18c878d1be51c0625385ba88370e5420d8419001e19cc5fd4395872a1c02488c36b06e22a921b3c08710120d9c5668765998e2c521b3c087048e244411ec289120e025c049823d0eca0d9c22990a89223091c3214907a1020a223a1cb311e2e2ae2380c58b010e2d84660808716be1c042f585ef0e851f8e55880d116751d0e36280870e861f8c44488b108ae2a8c78b8ac68fc70c6401f47438d8a1bdc01f822f0632222444388b117da1aac32888450f46528a1cacf8d07291c062ea89728d4b26f44e58ff510e11a0667b8d0c87bf0f7c421464b8c3a386a28fc70505be1bfa127c1b50c95067677d873f033906d640b81b50b0e13a2116c5cf1a0106d640b81b5197203746274205902607320a6c817036a32e406e8c4f102e2f0c27981b51972301406e8f6f045a32040a685e10ede1dec831929714a6304c73b8249045e081418881fd19f21562116c817178613cc32a858518b506d640b86a50e861a042a881b51826301428f8817045a320412787ff134a31bc4d68bed134e32ec63e80dd1b7613cc7498f070cb632f430e8ffb2396207c6128dcf02d238647a389968d031d0c0da8c1301ba3dbc602851f102e08b4640824f0ffe26b45f689a518de269c65d8dbb0e021bfc24d8bc309e61a04783865b106a1dbc3bd8cbd1a2a2a4c7fd8a89184a22cc9af8e191d22265a3a1cbc3180a147c40b824f0ffe26b45f680dd1ede13cc4f18c050a3e205c1168c81049e1ffc6738f5509e61a0406e8f6f135a2fb448b89a518de269c6c58c65045a32043ff89a518de3fd20dac51f102e08b4640824f0ffe26b45f689a518de339c3a1876f0fc62f0c27981b51eaa32320dacc050a3e205c1168c81049e1ffc4d68bed134a31bc3a18bc309e626bc4ae876f0fc603747b7891719de269c65d87fd1b161db432d84e918ca016c30e81b5103e1a840b48569120e1e8c3f8830d1cee09246e049078dfe131c1ba811e8fc7301406e8f6f102e278c279808716c11d0e28f8817045a320412787430d032ddc3bb8a8b0ffe269463789ad17da269c4918cbb180a03747b78d8b1b76278ca358863151a3ea48f082dd092e48ec54491cb126d147e3ff8bc3102e13cc60280dd1ede269c4d689a5135e339c5f68c6f12ba245c28f8b770c933bac431451f845a320440b8bc309e630147528cbb0982362c6dd876f0ef62a4c28f8fcb122a18740b2881e8a3f3c1c752851f0cb62454676861d125a2ee228fcf5523b21a7a126c6810c9108b63b6824d045a160428f876d01ba08b42c0881709aa092440089a518de093432887fd09e630e4419422d849e2f0c116830d049a194412788170ffe26945e18c6f09e620dc1fe88330f4608b43b687f30afe1a9c69f8441088630941b487e2849b205c352824c89ab0c34483424d8ffa03743b68817049a08b4127858109aa0c2c48844d5849a08b4127858101ba205c1248801135a2fb47b784f3180a26946378467134e39dc26a8c130ffa1db450f8a49190a30e467d4c858ffa1db40cc8835187313a43d1805b0fd9305e3bb8fa923c248ec5464a4981ba3dbc60289171b1636ec65e8c6528822dda50fc63d138a265a31ed3a5267508b606e8817049220044d68bed1ede13cc60289a518de119c48b8d97118639dc26a8c130d221ff46dd876d0982010c3a2863d05f20c2c182901d04b208b450f87ed0f4633ec41a8d57033232f40298854943f0acc2b4857f0af243cc03a800f0db205640c28fbe8c7b20044d68bed01ba3dbc602876d1cd21fba126c63d0499241e2c0932a849b0c3440b84d518261ff406e876d049a0da41bd843d184a4fa42bf8910849b241c0e1881709e613543488c0501ba3dbc6c58a1f0afe16042bc8d3f049e013c0078c25100e0b344d389ad134a2fb46378bb5122e119c5248b77049a0f2c4f58c64849b037440b87fd049a0c343b68f5b1dba09ca524c76f1f521e948f08a8b1aae2922602c0dd1871287e18688170ffa03743b68911849a1fda483c30d0c7a11042218d4f077a0da461287e31e1a1ada3f1c4d518260ef418892d1102e13cc3488d8b1b7615fc9e48dcf100e100c70d93072216339c90382b302d657f231ec63d10020ff440b84f30ffa03743b689a518de20d43d1824d26ad18f626a83751825135626a881709d219443fe80dd0eda205c043805b0cd6199c279800f060a1ffc3f793911349)) (q (ReplayFast.packedGroup 6 0x160415b848a8a6b081467f8b63159a054c5ae44bd810e2d8429a81148253210420a812887b31cd49ab4115822a021c1028cff19760c4c722876d16ba2d8c1ec836f184e07c487890d287b304540438cbb0786207c5ad8ffb13fa08145b18e450a4e074467f831319f20dbc1cb9328822b1b4465d8e45049e1ee43b688f510820ff408a9090840b0f641028cbb1c8a093c47a81010eda12f2262c2b32812304a25ec08b1ae61ee442083fd035a424413d87670aba161426242058be208121ecc187075f0ebc7f48b22840b32ec77f89fd14860f0c0c3820516ce022c5ad87fd03a233fc40b83131ec2187430d85cf0bd23dac5a58ab106da48bc58a8cc5159a457c4bd899f16be2d8438f9291003a088e42584bc840b33fc65d820510220da47228c270eda42aa102c205030e1c7c39c8b14840b33fc1e18313030e08141d7880f06d20ccc61381f11896311c045808703a223d465d88171c8a207c15985271ec2456c42c88a7011e088c0f7827b07230e841d3819121f108161c68f80830f04048d381870202178467f929720c607642c38acd14522d742f090d883b30c8c4889180830f040467f83c3040a2c5c0c38b6903b23c3c1b58acf0e7e3bec1c841d983e207f44668ace830f081458b8a01148e040447a8cff07861cc45408efb21862cac5598b4d1efe100c07b836d21222654613884f245e076447781f119de22c44669231159e214402188a5030e0472102c101040a07c469b88cd234d08161028731078604044178cff1e1e0da465a8587162a2d2c8188efb148a0f64558420599760f0c40f8e450a4e3fec0e888f50626093c3a38205140a4ca44a0c4032271081665d8e45049e1d1c1e1881f0a4e3fec08081d1247e17c44fe8b1510ee21644688891040a07c40fe88cd159908162cc88f519fe0f0c1898f0f040a0cda2f8c58702010f661b68ecb14a908161b680d6820333fc65d83c3020200341ec820513ce17c44f98b691b220e3c4a045f18202003465d87250da208141e18817073a39146b5876d0f6e17c24f3c2050202003465d83c3102e0e74722876d13ce1b446b587b70e4a17c62f8876293cf32ec1e18e450eda003467f8b3f0e3e1bbc0f88f0f0bef0da46c8420587b2040400683230bee081459f92bb198e08f638f8c9f047908162fb83d90202003467f83230da21c946968205155a283c1bb8ac88bef0f64080800d19fe39641e1831306d20e341c78c270666283c0f880d1156a1c7c37892bb13cd0f660808cbb102e0c8c1ce83d91622003467f83c30626396453883691bf62aa2080cb151976309408085f693cf2ff400c89e6941f0f0c1898333184e0c8c51490c92bc1040667f81010e4a34b2080cb3b07860c4c55887e323560ccc5668369020117de67f8cbb141e2cec5ae8b15184a30b42fb8ab0985b1cc46964c25902e3d8477f4a0f96be0c4c51848cf80fe04ea466d2970e7e0e3418685e90bca45320e8ca8303a2458a36ac9ad1b2e45820e8ccbb1dfe33fc30b8a8715061b5454b88cd01a2298c2f781d121b22a2a0e8ccff03a2299c1b58a28919b1664006807b00f201dc02b805300aa0f0c1898333066e0da42fb8a630bde32cc7df81fd14ce1cb46968a728dab233c5338313078632ec722876d0ffa2a0c67f8c7d19f22334065833703e21b545458a0f212e1bd2466c31319f232ec722807900ee014c47a8c25114a233409d81e51dcd30961898cf900aa33fc1e188b51826305e1b78f0e98271b5490648cf9976254c722807900ee014c47a8cff07860c4c1bc8403066642446a280cb027633e445388cf03c930160438a4297f70c140e593730886009ca5a464d80e601bc3264bd99cae224a39cc08700b61ce41d7406388be018a39cc73900b52f1e1d78adb06f22e3a5dcc37315b52ece38e805a92a30c9c2cf46d3a0ce269c65d8c7d06f2449c91f881b12a21b4a544c5d91991292665d8e54943f21bc0d749e18e42016a4b9c6c3063f0c7c64448b7916e080a4a8c315250e16723c6c16502d2047a380c0190a1d17ae3ba8c1689bf17ac26f453d8e6e32ba1d7c3af1cce254429e8c2d29dd14f61d7878d0e5630d459143af95b62cdc8d98973157e0ebc57a8b230e020e0c72c43af92e625448d9832322d214f45918a6d075d265e392922085a30b443bc877b178d1c063808b8492e745a45918baf075d254695f8adb12e612545c2899716b2254459149978b0a25ce4b98d09075d25ce1d78adb257e2cdc2f78abf008617545ac8b490e4a116c57a853d01a20ddc14490a708be03dc0554951966e17848318d01157e25ec57a470196b203dc24e822f11a649c44a587f911e21c022f9c5f312e1157e0e18bee8a1f1d8c3b4855f0a1d24de1178b5e922f17ac86c483993c21bc23c6c26b16cd03d607a80f11749150e04b8093037a150a2b0c5610e291d966e2880c8e031e445ac44d79a661c4438984b709ad1aae2f08d008bef0f0c052458b88de2972217c5cf0baa163479944198f6e1d8a1cbc3c9238e491a1cac6551071035e06b80031ed10d9e1de8f0c81d308944d4408b86ce4364045836710160e5442182f50f8a1f7c074800e872b022c0dac7c70ce5022e04583671a0217ea045c087085e2d7c3808367101e0da43558419007e350435e85fb18360e3403583950b162544045839715962d5c0da85f6872f) (ReplayFast.packedGroup 6 0x134453582110bf7165454144d1896229fc24981d103e2028404e837920ce26b44d288c318de359412885bb044a4e3407e87a31dbe2a7a0e8c05500f6015c03c805300ee14a45e585fb14d61a0454b8653153613440e88a8a89a30de40fe8d0d1a2e44fa0e8c71d21e21bc43408a970bf629ac1bc8c4108be1db43408a970bf629ac1bc86531536028404e88c31b2e096411284d114ee108440089a703a229bc65d881d14e60ef4541858f29821652268c09d01461342329c5fb14d61a0454b837900aa01ec02b807900a601dc8cc8fbf03fa194a340c681109f01ac54d46818a5217ec535805500f6015c03c805300ee2f2c04e809f109e29cc1b588b1150e1a043928be72186298c53d80d10c2e047c44f881a8e731ce453746818e4a14a4535805500f6015c03c805300ee2f2c4278a7311622a1c53f88a514f60dac77d8a63119a015402b807700f201ec0298fbf1796027404f80f7023a1a0444c48cd94fe29ac4588a870a52015403d805700f2014c03b8bcb109e29cc4528a7b1df6298c1b58247013a027c37884850512089407b8bd891630dac448c89114e5229630b8ee504d92246392809d013e34b424a8a6314f6034408f889903a229bc3af8a82909f01ec03c807700ae014c3b691bf193517ee2fd8597152d17ee02a805700ee01e403d8053114a3efc29485fb1536213c5e585e1077a0d0c061889114e5229642780c3013a027c38e934d06d2200c4d78cef1832047c06f8a629123027404f83690702200c6798a628bf7224442780c3013a027c3ff89af19de047c53185fb06860e04539489186d217ec1a1484f909e2a6c96c8a72909f213c531837d0a520d241de889d0eda43c4127484f94e60e041a345e1a04a1ffa294c5e10a52165c54b80a1013a1ffc4d688c30f6e1c4c112837304b1212e3ff89af12ba09b430b9163150510be5438a9f2b5e09b432a842f14fd203e07b811c8e7f20bc4a945298a52178412392210336022239cc479150514a63db8a6b0a522a6c2f0807b00f201dc02b805300aa1ab47df8739101e1cfc408c2252441203e45f81d114de2f341ea8a728e73015402b807700f201ec02986ad1f7e1edc535852915361ce4112873f117e074453783b90ec638c40a48a828e7f07f4050809d04a91ce62f092208d5b1e0420c46539002315c89f45298bc2091c3db87830ec61d843f787ed0cd20b8c294830f192640022f0c6530e4a1782329c6530e4a2a5a329c801135a230c050809d04b2089440289ad1b2e027405187b70e4e450438d45fb87ce29ca2f0c373152d12f64018c59099d0e4641a883303320e445218a8317450e4632e8b4a840b207460e83c7078a25ccad441f3800247520f2ca070d3506460e186ad0b11054e1c093728277142c960800e818b1bbc105808e800333fc08a819103ca2f1c0009109236d000667f83c3022a06440f28205171e2b6c0a98b7d018a07c465d8b67000204ec410861f21cd04ee3ba85fb1715000608a819119fe08145c781e515b62d9c1e18313178e0ccc06290a514be074465d813b1042439c0118877130e38a40658cf90002057209dc0c5004633fc08a820503222e3c0f28adb214a074442c88a710ee23440a98b7d16ce2ecc25e832300fa1a441e18313178e0ccc0f98a5f11ea188c0658cf902ba0e443638b8b2b962e143c0813b030a36aa25ec11503222c8a0f2c4bd048e0792262c5df24b912f608a8191040a2e3c67f8cbb07860c8c40f94d722b5064632985e119760f0c262881f19fe0c8c81c81910979194e65d83c3040a131440f8cff048e079498c915a8bc3081458f84c5898a1784062802303a223d465d83c31c8a207c15985270ca6100c84881e503fa4ca43a690588ca7081447a8cff0786205c1898323073a056430e816122b62dbc1d1836903960ff46da45fb8f02194a2f0c205098a2aec1b683c3062608142628cff15760ccc068918d1689131667f8cbb0786207c0c8836f097b456c0f2c31303a203140118cbb0786207c722852703c906460628cbb1c8a0acc1e1881f0a4e008c0e88cff02a60de48ad819126510e46010861f101e21ca0b5c12b025e17b402840d783964dcc2bc8fad0fea3ec4013928a818b33fc18983c3066e00840e888f51976391440f852702d6031436880d710b24ca44538cf90e9a0e420c8ccbb1c8a23d41898cf908061d3484840d7862632ec08a820511ea44e406b8cff0786305a06bc403171d031667f831307860cdc65d881f02d6391429380211e1e08140e88cf901ae0dec0628a5716f24a7caae40d7862632ec722824f0e8e33fc1e183371e1e081419180d72a9e2de206bccbb0786207c0b58e450a4e00840e888f5062648fc91e885910ee229c44888d101ae0644ae541e5898a33e20c8ccbb1caa391447a8313019633e409d81912122351446781e484bb1f240944115822a021c0e88cff19760f0c1898e45103e1db429385fb097a1d1c3bb824f0bc21cfc625833322b6277c03089890e72097452183131676032c407d1b119f109763bb852704b91ce608a8cbb1c8a1db42fd84bd0e8e093c2f087390e7f0c8c1b49033061a1cd466887ef0f8e003c20b91e68e7332ec72285990eee0f0c40f85270d22074467f8313189657522f8cf230ce517a69e9808e8bc308144af448b94ae28445d242b78fda1fbc38987110af2))) (q (q (ReplayFast.packedGroup 6 0x3a9a180c301149509ae37b826a84ef2474128cd6523bd07462c38a42830f0c6c85b4171800a35942dc80f918de336441b879f06b247f2082caa115d1028614c8291029605042828074813f372c03d409d8e824d5a03dc06b16c501e68aa85550fe901de13b827904724ed202dcb150ebe523202bc6f108a62ff202ac61f207d014e07b836503323a62024c005003e46d402440058142299c0028a971fd229ca002c05b0142299c112800500aa015c03b807900f6014c40089ad17da027c5e5895310c62a3c11c8a73061a26945da8105013a0ff41af8365062229ac1e88d3314fe061c07b8a8702a6298a04ec0a114ce00144008a73061a26945da8105013a2a6c1eb890f0881027602d80a114ce0894002805500ae01dc03c807b00a620044d68bed013e2f2c4a98863151e08e453989a7134a2ed40828cbb013a28d40a885931505027602a805700ee01e403d8053013a3efc72683bd0142299c394805b04760c345418171150e07448b1417188821fd40e185ce820b016c11280050209027e0028801134a2ed402d8225013e0416537806712a5027e539805500ae01dc03c807b00a602747df800500b6089404f8a99286a1e8c7138801134a2ed40508a67020a0ff47f8835f202a0c441ea8a6b077205c4349413b87ae4002082c05500ae01dc03c807b00a602747df800500b6089404f8a99286a1e8c7c78245012629cc713810527921e143b3813b1505041602d809f1c4e0eca04fc005100226945da8a7300b60894002809f14de019c8168a9f01470ff4660409f8142299c394830d1942427c3db805b047208ec14693c900ea027c543818714fe127ca018145082206ec0828a1e813f07243fa8bef0b9d027653980a3013e2a7c04e85e914f5027e051809d14f602845338735061a34a404f8a9b00b6089400282510eda34e40e48803113a26941de8bb51a9a110453583fd28dd0ec64d389a5197631bc7a5881c84a30284533830d00b6089400293571f5a1fdc3d18e170cea29bc18c8ecc813f1e4c6498d6e813b001440180a30142299c39a805b044a001404e809f134a26bc5da8cef14e60c34694895300ce29bc63693c914d6507467a8a62814729cc54380a310962a6a0e8c0050c2e074440140cd9a6607a437740a38142299c39a8793265e3ddc649882680b70ec49e6805b0a5229dc00280a114ce02740518a7b04a2200c54589ad019a50622e7c579001d12f631c921a80b701dc03c805500f6014c02b8a9900b61a0454385cf153e29cc25e92af005d173e0028807134a31bc1d880a114ce01ec03c807700ae014c02a8a73097a0ff48f08a93106a1e8c9ab87810ca63efa25ec529000a201c04e89af19de0ec453f8681150e0284533809f05260c34531804f023e09dc1bf8a6b01a2173a02dc7fd00b50ec62948a77000a01ec03c807700ae014c02a85b3097a2a6462283b0897b14a453b8005013a028c25e80a114ce124c39487168d03061c8ac465394fe14a453b82510b9d10d63a085811f0e19cc65184d5061a1f1400781c3086a009c35b452994e6001440089af19de028453385fb14c614a48ac45fb861a0e2c71945f7828a01d2294c005013a027c40741878a52061a2eec001192914a632a895284a3001404e80a308de3874402400594e600141b78a6a830f027c0518186800b1cfc002837514c5001654f8529150e094453780a114ce00ec1b484030bee4fa400285dd153500161868daf088a544c0e281bf0b06001469394b48bef2a7c2948a8704a229bc20180a114ce0c341b485dd15360f9c3cc843d088a2edca8981bf0a6652d400245dd813e028c3ff89a5135e31bc4ae8d190d4229fc30b85cf8b0a29ea128c0a114ce00ec53b807b00f201dc02b805300aa31b470c8fbf04a229ea294c3690142299c1b7837514d6298c53981cb061a0a4c0a983fd077a4fa41f383d10afe2a6c2178a9f09a21adc32881ad12422aac21244d18c2614ec746937c885f15fc79184170ce6003c35b853b2c81053618689a7134a32ec637883510660ff46a78c11087a070c1de87bd103a0534136c7351a51016e02d8a8284ab3a8c104808e84a31ffc23786d4830f342c34f40a181422a5c1b980a1152e310c0c341d1935e257413640a1814209ac541418780ee01e402a807b00a6015c0509627153102860508a9b14e6372c54140a180aa015c03b807900f6014c0c38fbf01422a5c0e881f10a523a145e540a18a52015402b807700f201ec02981871f7e07440f880a100aa01ec02b807900a601dc5e58251227d0286392805500ae01dc03c807b00a6061c7df81d103e214a45e580a104a3094445f40a183a207c4050809d04aa08941b4805500ae01dc03c807b00a6061c7df81d103e214a45e5809d01461c5c249842f099e29dc510837114c510be48f825199ee4e1442741878bf62a5c035833b153629ac2fb88910bf62a5c2fb81d103e21cfc19d8a6b09a2061c39f833b14d601ac54d871f14ee091c050809d013e094411282891a1210bc2e785dd12b629ec531889b23d5061e54f806b153622fc0c387388bf707440f8865289a313440e887210e2e07a42fd46538ffe26b44618373227d13462588a7f09561c840e8824709a22a5c95d806b06762a1c54d8a0b14f6194c38990a703d21bac64c90350435194e30b87a30f7e299454f44d183a2) (ReplayFast.packedGroup 6 0x15bc2f88803134e26944d78c7d18de2ed44ae81370746566c89d8c37083a4b0c4cf858f167a2d1c32a897d0c3a186c3d589b1153a40ea2c7c005006231bc5da92c3186e35945ce8cd919a61b34362888510fe246c36a8850883b44ecacd8d6518de33642238b3d083a2dc2223c6551a320d642dc441d800a00c418e831b186e04341918cd30c421074204835919da2e8c2dd888b01aa111a225c00500620c7418d87f9134e248c0e7844d0eb110760028031063a1ff40868323106a1eb44d88fed1116155406a841d0b410e8e40189af12ba26944d38cbb19ce193422583190d3e0b361de83d1103e2c2a09bc803135e25744d38cbb19ce269426082cd077a4fa41e88507026e193440f89f9089504de40189a711ea184ca788319080641b41d18651026e1842166c803135e25744d28c6f19ce0b3459c8b3d0c9a19546c694f1196e1652166c69f14261ff4acd8803134a33646378c37134e31f46698d650982168422f85230dd60c64a78858f059a10744f0919c859b0b34204800f106a142c3d18c150b2910760028031063a0c6c43f8ba3030e111c234841c8dd700140188803134a33646378c37134e31f46698d65176a4b0c5ce913119da22145d1890d123611d473c86bd0dab03e4907469f9006269c63e8be8889700c40028803134a2ed463789a7197631f443c92c308962d345b88a0119b2258440f881b2a22515a225c0050062200c4d28c6f176a4b0c43c89af12ba269c8218ced121a112c5ab8d7b18fa167495e91310a4a11d2225c0050062200c4d28c6f176a4b0c43c89af12ba410c676890d134e31f45ce930319a6167432a844b259e05c423a464d98de2ce459e8b47223e19542bd45f19b9605ea2b7c10d0982372c0028b4916e628642ec8b911006325c4d389a5135e31f465d8d6512ba207c664951113f60ad42928bc9209624bc0f2417b821200dc818856f16ce40c4086817b0be118e69d6816e82f70e04401906d134a31bc41b83fd02f62bfa2f8d0311ec2200c4d289af19ce31bc4ae883708162d945ad857b80621e7c7aa8e388adf00dc1c085e701c6386472e8db7077a4fa424085b10c2631542b78e1b172115be52a8afe8a77030c7b084df9bfe2cea1a6d06d15fd0afe0028cd3057d0d0667d8b6684a337fc5a341098702137c6ef85f10af61934128834d1b5214b429d85ed039650fc35c80730c721fb42768e0b0ade1a3c09781090f6e402c0f7c019274104261a093e3021212ac38781ef01b118e61c08ddf0be215ec6d48639039617b435c86510a5a14ec309803700761c9c39986d50d3e030c09781ab1dfa042c51246d58ec21ef43f081ad088519361c0834d1bbe17c42bd81cb0bda1ae46d4853b0c7201cc26f803b07a210fc208800f0aca1fb4399864c8d3f37fc5a48b4121662d0a326d2371e4208722f8c5ed27d2397426f81cb24ba19342df45e9976a421457f44df89be38322e7c95510f114161d083a902be063a26fc3810cce19ac1a6800e816f103c05b434d8bda072c2c08bfb24b90afe96693ba806f0dcc01b426b839617c470642518bda072c92e934917f610fc12486732a2606b434742498b024d245fd8db8806f00ec01b8ad91b960afa01bc24909be00dc6cf803b15a22b2465d8acd04a2206c1278f350cfa2b0a128c25115910926135838104920d1215fc03b1599092606c80c30076137c568826b006e2b241c087fd068607c4ab3821d1bf20afc2828ad3159a021c5e08adb15aa1afc7f681531ba6372c5678acb15b209248be834d0c65141656886bd1d062b346e58bc10491137e01d826b07020d0c1088595159909ae01b803b07ce2b641de8ac90ffe269c65d881f04a3184c30b8acf03a3072c63b40378076462a01ace510d7100ce304800e806307441288a33147626b46cb826b149e137c51389a51aca41241808a370062292c5da8032806300c401b912a806700cc6028a5f006a48d451784df144e17a4636850484a309442e745e989be289c6028a5f04a2295c01a8033246a0dbc5178c6d145515565f890650b7d137e1288a5706e6094452b8801006200d44d688c304ae26bc67789a5176a301452f8033246a224c51581f1145e28cc1e8803100660d2491b85e886031cbc13bc4b1172d094618082511aca4122128c26b149e094451b872b006200cc44b8a3304ee204c26f80ff1a5a289c5158a3b14460dac9054277980a28cc1358a4f04a228dc39586d5060228fc5238a5f0caa09ac5278251146e1cac01b85b7129623c42aa880c84a307441288a2304d6293c5d78a3284a309ac527825106d2364434f8a4a84a30c0451f8a3b006200dc519825104ee292a128ca3b060228fc1358a4f0e3e094436acc3514550946018803301a2046c12888968d3f0c0451f8a3b006200dc13bc46f04ee1332349c5d51a1114a60688c8286031634521426b84d628fc29483008aab0da4481430194ae155401a80370d260dbc1b98a2b1466289c34083008d271a4c34f8a268d2700dc01a8ded149600cc62888930d2628aa34fc035006200dc40289ad1186365c5f6825919d2347438382f914a6292c3d187810fde1fcc3998a370ad2133a349ca330d030dfc63586538e6a085c1f28c188bd3030c08d8a228b9f1ffc52b4555980a297a294c6f7147a290a135c26b148514164818a2a84d709ac52b8033006e)) (q (ReplayFast.packedGroup 6 0x1ec1888b3b01162d947b091191d420f0c3289289007d041e3fe807b0e6230d45738107257e287a083c731101a0e3c5588c3515ce219c5af8cc5159a1ff4594810712f6430c5a548678ffa285a083c107142e2d7a083cb2916c633144338107070601946998ab1159a08161028b4a820f2b9c5948b63198a2b34558810712f62d2a083c10716c5287e54091230a7a2cec7b08a211561285e5b18cc50e3e364461a8369071e2b9c5588a1700f6287c540853d16763d84510cb4b20623a8250fccc5075e1c7c61a8d9106d20e3c50b8ab115ce287c8618b4b2062129c14482251fca224c24988eb20f2272c74f4a1f998a1c7c61a8d9106d20e3c50b810714d9285e573831115621c7c56692bb01fe327c59487e3094e296a509c71f05121c5c1268dd886b7308c6b2835a941f0704914812c940f0dc45ee4927985e1b523e5c9270a591dae3e5876a8263038c1c285e700964edc09849f981c60e146d849f3811e16be11c85ae93cf0394a8049e1a7b6023a4efd3d70de526d6070818283f307e41e4930693670ac44d8c16d0c4509961328b74930f2e1c1b78aee92e7093c40d495f89e620da4a9c2491911252e40d91cb128f1ddc3ba852c915b257ca3b457ba066490456b44bb842248da1adc35b0b75107e4ad857a833b2d7c35e8b5b1652067424e8ab1204222b44a387a317da12ec20f491b96be382459449159fbe2d02488c22f01ee0dc40c38363081610243fc831b063a212c938490f87064aa2486c7190a590ace2378c1f0db60acc45849038d3e14b2469c49d11a625ec90e86c51571234e24e8aa315aa03dc36284fc840b127411780f706e2234c938894b0ff24bba0c3c0f706e20d92018c031030d05c60188170800b0014102448b800a122a478c00526511b4e01880050da5017e018800500bd03d6018800501e917ae00285ea805700c4002802a85a3001416846a580620014352468d8062001434645598062156246ac00500622452289c0310a2515f601880050af9233e0028031142d0576002803102b90b2e01880050595073e0188005039d23360188005250d13ae00284ea91630014ad446578062001432b46638062001433148a5800a277a44fc0051365226e002945a912f00c482d4895800a3f9a448c0311d61222e00280311c7d01a60028068910b001496e487f8062235243bc03119392156002803110a921d600280311cc521ce0028031278121c60028031288d2166018929e90af00c400289b090a700c400290da90a30014937484f800a4eea426c031000a2eea425c0051b0d2126002923a908f00c473c42b9800a00c415c4815800a00c46044813806200148894623800a188a407c031000a45aa3e8c03115391196018800508c91e3e018905c8ecf00c400288948eb300c442b40078062001a39fc03110a51ce6018884c8e5700c4428471980622122375c031000a2e8a36ac031000a21fa34fc005006233b2347c031000a2212326c031000a21d2042c031000a021231cc00510b117c6002887680c30014030458f800a21ca2b7c005179114b60028e2889e700c482f44df800a00c443844d9800a2faa1cacb17072a2c4a240cec91e4910860d686b4883b159434741ab838217bc09988150fbe06ac35c43a387a2360a06ec0dd1dd10d1e2f68f0884eb0014018849d2ab215f4402426b87ba495c0b7424986322c220bdd595170904de5c78b09170209d45bc41218ed615747854109a666093201bcd9b17522bfa00ac38102120054019c1cb0bb6092492e40158212161401b8137074600541de8f611c362d9200ac41d00e20e8c09b81090b0a16cc01b803b070204346998343042207ac2108015037e04843c78493096212b41dc800f04d61054423880102f61f44ad289a6802b07ac03883470066105c0818d83002a06ba019cf8b00650d1e0f481eb03aa01c4240878f07720d1c2589416868f16cc0868347087e1e14a9044818bb616cc08681031b06172c24984b104d5108669981e903d616cc08684d9090210840d6843e884307543c783b90841136669981d50b6604340df878f07721084240d3ff04991086345855d0aca139c3b58346883b04241c08d33068608342df43a38b1a04221a3c801134a2ed463789ad17da269c65d9355016a13cc544426b800a00c440089a7135a26945f68c6f176a29440bd83191752295420180b510f21544001889482f72c1458189b5158502d6002803111ea0c645d48a550806421496188790aa2225404280b511a233e47bf83a9054e452a090c5db0b9604841a24137821216341f381090b0a18e2084c0370212021c09b817b07ce377c31c417b806e042409b808700760e04086832304d63d8440181551eea05ec1fe8415082e003c57f8031000a14fc40189af12ba26946b28bb509820c648168361044a10849d7932125d203e41a38ced125a0e8c02e816503c90e8e002803119da222c06a84de868f08ac1198ad282f7021c7ba83bd135e25747b0843f087a06c40df8305001e1f1442286510e310556043838107a232b4209817b11ba06fc0aa878f059b03641a2426b870209aa0bdc3d109b104de07183810bce36dc72e93e90902023c9fc85b1004e0d1c70c852d27ae184c1de8801134e32ec09b8319059904de65d8cf9103e3cb2084c17b0b0e0014018817b021200dc1c0810d0982) (q (ReplayFast.packedGroup 6 0x2e44063869116f628543af803f2ad6180c18c908526b6197c477884719de22ac0dc811c87df0dac1c485f50b1a004a0abc22d00f60a8c396815687130a8c1c48b21071e47321c4cabd07122c82151c22d06d60a8a1c4cb3506d62d1c0448b7b252e340456c942515e50cee42b852c85d73414175432590b21b7a175c69f0d2902260448b20851308b41514089845a01ec2c382eb16ae022459a8b47001a1d7c38f833b198a30d46968ad9101a2bcc1448abd06d2411c11280f706490cee04482eb14da0032175c58d16c90a8e006807a81132f5c48b808906762bcc6a58b4716ae08b4a418d67164235c455e86030c023a82044cceb0bca0fba00ec2eb0111006e1b5801d072a0a8c417903100361d7c2cb803f26e211da1b5c587002500761ca8651003a40c42c38651072a0074818801b0ebe00fc22d8fe900f90cf646586ea866f032c069890c85470ebc116c08700250816421883f0f8a00ba03cc30d0e5201e438841e386aa34720ecd335109506ae1c08e9683472cac77a8b6a82d70de40b5419d895e15dc27a416b83fa3242088c613192d03fe59d801316c62ca42378acd06e602dc4d28c6f134e31f40e5838113fa2d2c2ce8c371b46184c0b880c30ca205ac4b280ed0af215fc2f493e9182255846bf40b7a162004e58a80b715ce01ac5b2807b01fe2ac40888b4b00262d8471b87b9007e210408a83fd24f9004e05b8ae708ae2b3407f8ab106ee004c5ae81fd00d62d9403d86bf1a1a258c4b68c2311ca309c01f8bbf1c5e39a45af4111802201ea07fd05700262d746b88b2900f6418c59d846f011601ac7b08457159a02dc57381fd1d861af45af87250ec902de0358b6500f6022c0098b5d0ae62d7c58a8c350e7a2ca405b8ab120c63b8459d8f61169625a475b8bc30ca2007205bcb15186a1cf4594857316be115c566820500f6004458a407b962a03fc0888b5b00262d740d18b3b00f62b9c1c180ad121e2d7c3178b2880f704445ad807b033a2d7a03dc0b7007e1ff403d8b650786115c566801316ba06ac1d741a38ffa01ec5b280b7007e04445ad83af08ae2b340098b5d092a1aac5af8ae7078606aa07fc01302222d6c58a80ff0d56243c6c080b708ae02b40f140ff8a7a2d940888b5b162a02dc01f8457159a004c5ae8ae703fa14d418988e901fe23845f181a315620ddc0ec8b3b0a524afc59441d9816e00fc0888b5b075e115c566849522f1068e0098b5d20c634b46b88b3b0e4a2ca48728b5e81ff14f45b280b7007e0c4c22b8acd00262d740fe8b15077a04445ad8c27066e0da41bb80c325520e2455840b7962a02dc9e4811116b60ef40d18ae7045a14f45b283af08ae2b340098b5d03b20a8c21980ff17ea1c945af81ab83fa0c441b583311ef233fc3bd855881ff115c954805116522b340098b5d0f7a1f840d580ff1562509459d42a38f0a15fc22b8acd00262d7457381fd0fe60a8c3fb87bd0e7a070c221838f101212f423841d9a7921e14208840f08521ef416840b783462b9c0888b5b08ae2b340098b5d162a02dc3b681d907fa1d745af8725092a4aec696864283b32c540888b5b045a02dc71881c92ac2115c7a0844105f21f9c19e922116bd02de58a822d07ee02dc0ec43f7962a04445ad822d0f7a1edc20881c316be110417c833c83b3115c0d18b1502222d6c16882f9067a2d7c392849503b20ada19ec1a315ce115c566836b0622004c5ae81fd0d7a08bc1298cf9117d0b463f985790afe157c00742bd80e60c2c148870129950a8e39287b70fdd068e009811116b6115c58a838307a23f34aff86ab034508b629e811116b6004c274822d15ce2c541c183d10d560d14487833c845b2d8458a801316ba14f45b28457159a04445ad8d0d12c6308c1d7819d1ea62d7a0cec457159a004c5ae92bb092a1c945948b3b1a5a5094558411184462cec58a8e6702222b9c2cb822d033a2d2a088c2231676399c5948457159a418c558804300262d743fe807b16ca0ebc4fe81fd06ee044415189671182237c12b825b243e08941688ee3132e2d7a151c3af04462cec088874720c62ac422b8acd06ee004c5ae81fd1cce2ca402187fd00f62d9434889fd137a272c91f8ffb270615bc46b898d23b622fc4628cf719de24942c28b4b206234647388c530f3e253c40a87b28223418c5588457159a0ddc0098b5d03fa399c59480430ffa01ec5b289fd16c22324686896312da259c0888c6f10ca1a941158ff504b620cc32c887e844701ac1118b4b0d2240c42cc8b651ec20ebc0098b5d05462b9c7508b151562144c6b88f8900510a8e1118b4b0d2240c42cc8457159a004c5ae845b16be08bc15e8b29130a2c52111cb1516ca166422b801316ba2f5c59490570c86116c5af81e305460f44211824e83b3115c00991330e4a2f9c321419d8b661a440098b5d075e40c40ce8b14824f144c2ce4107a74620d2009cb15020e004c3818ae6820f07640838f3d0e3e088c38f8c35188e33149998ca71426241c2d490a6802714f40ec8b29020e022c6628acd16be08bc1fb8781003a004c3288b4b12f61274558906316763d8475a8bd308be1e8c717812687ef2d7c191831103b22ca40838cc50e62418c46983f716951cc60ec810701161cc4405801114d114f63fe807a83b3041c66287fd1502448c29e873715622d2c61a8ae703b2) (ReplayFast.packedGroup 6 0x2d8c29e852900c615648028b148ab3004c2a68b6280c7004c5b180630a9b0dcc56645478c2e3d0a031c529102e151c59d8f610a9a2d7410b8b15016e269c63e8cbb103e206c1de876d288a018c379454d962a004c2a38b3b16c61ffc4d38c7d102e3d84294859d08de2ca401d853c8a8f004c2948b630a8e0dd458a8ab113f21ffc4d389a5197631bc186854d049e1db470c8aff16b656345a58d8d16ce1ee43b0926d0fe51536071881d077a53422a3c52900262d8c098853d86ea2ac229ac6bd08ce2352294c01316c60dbc573432b8dba0cac40e44b995fe00044d380b6892b0c349b942b985722d9a10dc32304362c54186956117de3eb4007449192160c6c1af4471870a1cec248446582d22212219c73f115d0a1e009909a83bb2d7c4d38cff19760c445de801316c62d9c4d28c6f176a0c4496189eb134e32ec72a8c7d0b3227f424a823103ba1bac219912708c9077658a849513fa004c5b18b67050e2b344d28c6f176a0c4496189eb134e32ec72a89ad17da119c7528ce308e22d6c1fe81dd05262ac224ac9fd00262d8c5b389a518de2ed418892c313d6269c65d8e55135a2fb4206c54d08190a1e4d28c6f176a0c4496189eb134e32ec72a89ad17da000463e859903f208bc7a9854d0dd6232c2198287224e51fc23244839bba2d921e7c63911e223f477483ce88f303ec1b081991e5d03562d095a701a911de40189a519b21032238c35d19c6103634f89610a59092e1888803134a2ed463792c3134e33fc65d8cf9072e39541b1836103ba2abc4b091ed10923cba0eec803135e33bc4d38cff062203446d98dff0236092c0ee43b9881a193447f4289946a4f120baca35271903f60cd829c817f11dc70084851ee21c843788471149a4dfc3d18fdd13b6161404781f11a561db426087930f6e2a5469c8a0b01fa28e40ba85b10bbe179c8bb807d051205041dc83bb077a4f241fe8b211f7202fa144cb09161a2b745858b0715fa2a9c58089e9051105d63b68613274a009c0ba917700fa0ee45868eed161511de70084851ee21c843788471149a4dfc69585ab090a34e43ed80e1133111c6242883888b71edc3f8441f99ce098420f419f861a10f46a69357033e28d222cc76d0f162274072927288af11e400943dd92b626f44e58f550d32206c40f878f0a42213a135cd39242d08861ee816f04d654bc0ba81eb044110ce4fe8b3b0c3e15ba211c013113a2d8a0eec6210c3e33fc63e85a1066a0ccc0ef81dd079225342c743f786f6034476a8eab06720c5438c83c90a590fc64f5869e824715e42bf8d3f27d235340cf81c913ae048a1f7cab106f61f8c59d8581165215fc12d947b0c26383c18889a716522cec63e8cff1e8e3b545ae81f11ab5096e3b687830f262d845ae86bf26d6201200fc01f0046096a1efc37d21f50ede5588aff06ea52b42018319242600aa1c9c3050fba2f6a1c7c30b17dd0bfe2c085df1b1219cc31e86b90616070c668800e856f0c4489842899c1e0dec4d389af113a25f465d8f9912ba0f243d687ab020221da131c38b1ff109864d7895d134a31bc47b425fa81a27fa120c30d2839089e4d28bb518de269c0338227016908f60fc822f071d073639a830d05fe4d5a080c61b0cc102b665b808e8117004c005906880b752b455a405795de034455c401b806224c2005c00b0b32006c0568288805b1d8c8b687f2802f003c2bc866d2bd1003600b906a8017006c0058c1b00260edc02b85990036022c1d7800b039a205c006875f1a121c9472c803f0baa0da401681011bce1e8c02d4101849e411c722852b154a2b94053c40326b5016e3928d090baa00b472c87110e260adc93a805b0032116411f80930a22029c12086a90c21016e2ea85c309724fec63a8263086610e49f986b6805b1edc910909f0cd229e48608c0e80170edc2cc801b005a016c00585d5002600343928e590f6e427c1c982610b264fea02dc05b003500b600d802d00b716645388288805b015c2cc8013001a00b449d40578026006c1db8599001a08f400d8cc50b321d7c01f800d076e022c1d78e5900ae1e8c02d40578e3e509c83c825f00ad016e02d89c902022b7a1dbd2bf003508b60fe8db2803708b400d438f90fe096215ccf8d1f1609341ef4223a0e2003a00dc5990036088c3af803f001a0ebc30b845b00fa3fa45d695f52b86100c1ca89bd136e4df479d88df11e60fc415c8ade8713276c1db415ba57a2722044cc6b18fe120c9f4401b82b62f5c04480130b32006c5a6815b010e1d7c22d803f15d204044a18b171ae2300a0adc599162e056c1c7836a82b71664009875f007e021c1d7800d02b62ba4559858d169a006c2fa870b18f62b3a1b5ce590511056e027859915662c5c595822d075e004c3af803f0786040444c88e906461664009875f0a8e00fc068836d014a484c8428403205a236c11288f313b23dfc5678dc302b6063c0dc88a3115502262cc828880f72c84116836b0546116c579807b0e7a2d1c0448b7b1ae22af489980d116ae4aeca418fe915b2523c1bb838906261a1a1c4c33511b6359464485b718e23cb20abc70b113d02ae0a583b480f70dac1168013001a116c1b580130ebe00fc1c4807b0bde055c116807c80f708b403d836b168e2af40ab8ad906e20e241f785d501120fb459a804316ae03dc05580cf045a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9c1b7814c82c718ec32089ff0c7e0fa46ba414d81722b9c0098b6303422d940b18579055e05320b1c01316c607745b381a116ca058c1fe80b915ce1a443f9876d1dd2200430989a518de2ed441a88370ca21adc1888879040e3fdc0e58a45005506860ee8b6702c60ff40098b6304b61fcc3fa825f0f06349c5b08fd70ca206844028acd134a1ca463794e316bd096e1fe825b0afe324a12dccbf167602e4573831100262d8c2c08b2904b638ac4168613100a269c4d28c7d176a0afc5af8bdd159a09041f742bf8e3a2f7c5ae42af881e35fa12ecddd16b907760b18413082e10543398aff001e07742bc8cd10fea097c639882883bb02e45738b65022a269c143416382c60b9c0098b6301722b9c18685790fd61fa4566800f1c5610445b281f315fd058e0b182e70ce62d9c328830d159a0ff40d0c0b915ce004c5b18cdb20cd058e1868acd061610c4216801316c602e457389fd0d721adc1d68613274a2d9459d816320ce269c65d881b1caa1db436987ed16ba1c740ee416380262d8c209814d8bba2bfa074c2af169502e62b9800500262d8c05c8b6701d22b340a68b5f045e20044d389ad134a32ec5f68bb51aca068412e86510cde19cc5a587c7060a058c0a982af9d322ac212ec8452b821e8ca518b6083430ff420981a0829b03a405c8b670ae600140098b6304ba1efc2e28129029a0c143398bdb085a10a421883430d6e169c309938d01b9053605c8b670b8a04a412e8b610f7e15cc34887f50e4e1c745948b5d027b1afc09e41298af215fc00793e90c121054182928281d302e45b3812901722d9c21a8b29061a15cc002801316c61a44340880116ba269c35e8cbb027a1ee407481630af200bc07f413d80262d8c0028801134e33dc5ae8e6b197627f45b0824f12e639342d4938481d3004c5b18573000a02e45b38801134e32ec3408b5d0d7a0dfc18687b90fe6058c4e840b98ae600140098b6318aa004c5b1857301721e8c41a83fd17522bfc1e880ff159a20cc32880051002269c4d68cbb17da03a409e8ee9038619d442f40ff861a0dfc21e40e981721e8c5d48aff07a2004c5b18573106a0ff40028801135a2fb407f8acd027a03a40e18ab1070210fa07fc37f029903a60098b630ae6001440089ad17da365c46189a718fa269405c87a3106a10244198651175203a4191869101fe2ca42c0813d03861adc35c86130bbe207c59d8961057d04f63de8a35027903fe02191d110aa159c157887e817303a42b9800500262d8c191869113fa20044d389ad134a26bc65d8d9719de03fc0b1815315620edc1ce80b90ad21604594804f02462b34021959f099e124c1ae876d05a255840d886af0d4e047407685cb094d0d7640089ad1186269c65d8ee9103a148c0b68919110902e60098b630ae6001440089a50d22269c65d816302a60edc1ce8ab1135a2fb446187f50fe61db4774881d01722d74636871d0f022b3409ecb5f1ea62d8205cc16d19ee0c8c4fe835d03e20ac444283cd1c7623ec3fc86c30d82228438c813d01de4f6405c435d82da004c5b189fd183a1b8c5af85230e4e1ca44428b2912022b320b1c3bd27d220742bf876d0fe503fe0098b630ae6001440089a5135a230c34889fd05f20c341828acd06ca2ca41ae81631696159c558806301fe2d742d58b5f210615f22d5c71d09c608fc9c6456780262d8c086901d01ee0edc0f889c307a24f621aec30d06ca0144182830b00262d8c2b980051002269434885790afe003c9f48075038635841db814117c9058e1828db90b660d94594830d159a0be40098b630ae6001440089af19de26b446180e90d2227f4af48ab1203a010c1ef8225045608bc0158b5f06ba04744e1938d0362058c5ae86b7037207ec30988ab1dd21de42b74365861a2b34182830b00262d8c2b98005100226b45f6858106ca36e42e991290d722d7c0e481c31ea601d40078b610a0212b42b3436580262d8c2b98005100226943488015076e0e745588581061a2b346b28bb5134e33dc4fe8b4b06ca1fb4393891116bd0d960098b63002a2ac45a5830d159a0c2c2b98005064627f43b68ee9113a184c0b6836500ea38c469c851516c22d7444281fb27090d962c08f011fad03a60098b630ae6102c41b8197106a1e8c61b8b4b030a001440089a5176a21e484283650ff22bfc11285ab01d2003c20782972cb516ae0098b63000a20044d38cbb19ee20d43d1869113fa2d848f08b5f22524e345948b5d049e25cc9c28e3b1c9a16a670989b281d315cc20588370ca230dc5a585792bd22ac404b8197000a421457f83d106ca20d43d180e916be08bc566830d1a9a0b44079c1c91c6103a661b80f3169603a41b245978186270a2c9cfa71a6504a65af933325c204a43e9800e81130dfc04445739bbe2d922afc68115990ede57f8bb518de004c5b183b706324b0a2a6c01316c600144018ce7102e27f45ad8f6107b914f640189af19de1e34325400580262d8c2a68529000a2cec0098b6306ea095455840638396178c25e93e91cb90016031852906d2004c5b1837506e62c545588acd03960a4c1868d4d0ca64fa45ae857f085e2d9c566830d00c614f457f852906460da40098b6313fa1ffc4d389a519ee31f465d814d19461fd43f98b290e521db4759800516bd05363d1814c8ab317f434f453d8026) (ReplayFast.packedGroup 6 0x2e4573813d0eda1f6c0b18b65000a057430981b50d6e3f5c0e18e311a7228d45ae8f6f113a55dc74141b5829a19440e681b516cd07360a6813d02c62d9400287a3002633ec5b141638fb61f743cc8d27192619040e484410d6e0bd40d68565001d0576002813d0eda004c7748b62827b0574309816316ca04f459484d50b0202e457381cd134e32ec0008aff057e0ae49d2830b07a6206c3fb8733057a093a15fc01316c602e4573813d1652135456683790b0205343d18e0d0bda21ac328834085732cec0098b631c062ac20e6c01316c602e4573813d165213548338acc82bb004c5b180b915ce04f459484d5159a0de440081cd16be04f459485811b52058c5b284d5159a053405c8ae7134e000457f82b902ba0bfc262933b038610720aecab101722b9c3f1815c8573004c5b180b915ce04f459484d5159a0de42c0814d0f46174c15c8cfd0d6105760098b63167626bc67789a51aca26b45f689a719fe02e45738379029a1e8c4fe8b4b201a37fc4fb861f0c4203c40ae83f6839b004c5b180b915ce04f459484d5159a0de42c0814d0f461efc51a8b67038633f435b416380262d8c05c8ae7027a2ca426a8acd06f216040b1882d1b520ef41eb8ab1197e2bfc59d8313185646aa0b1c01316c602e4573813d1652135456683790b0227fc18587f70e661c9c5ae8b5f100a1af4667814c827b02e4573801316c607345ae813d16ca0e245af86bd057e058c56681fd06ba18ec59d8c61183d0d7605c8ae7039a2d740b18acd03fa004c09e8b65057e2d8c41683bd07ae43b457f4163839a04f45b282bf16ba0e245af86bd00262d8c0a687a301722b9c0b1882d077a0f5c57f835d06260a4c5588e0f134e26b467f8bed0666355c36787e286bb073409e8b6516ba058c41683d728f60c340a682f506ba086c213842f2a79058e05c8ae700262d8c309863b02c62cec558846f09450d760e6813d16ca0afc5ae842b06ba20b21c4c0b915ce004c5b1836f039a04f45b2801316c62d7405c8ae706ba20b4a3d83bd07ae15fc57f93ef21de2b321aec01316c6184c31d8b3b08de325a10dcbc528f504f60098b6316ba05343d18691000a086c5b3880119f626b44d28bed18de0d745af87b702790d7641a81990d7a3c94783846710a9086e0a687bf0f722d7c10d8b60839b0734241426d861a09b212fd085242603bc26c41cd839a2d840a687a300262d8c05c8ae70d2227f4002821b16be1efc38e8dab16ce06140e18cfb100219444d389a5135e32ec0008c6f176a33bc8e18aff0cea1adc35c87f70c260c341858ee9103e2b349d2877507962cec2b788ab037247ac55885d70722097618892c2843700140098b6310021b14002814d0f46004c5b180b915ce1a444d389ad134a00045f68c6f15fe3564a5186ff1696126c15c8cfb106a081e0cc82dd10a90736368814d0f46004c5b180b915ce27f43a391d70f721ef45b28b67038600144008cfb134e194465d800115fe104433a86b70c26207c1de83cb07920f3c2208fa70a2a1f84185821b0ddd053605c8ae7029a09745b2825f040e07345b087810342269c000828715fd073612e8b65039a06820f9c5810e661fb20e6c35d03e62d7c0a6825f040e0734566825d16ca02e457389a7135a00045f68aff1ea62d9c4228bdb1b121a9cab041f3829a097c10381cd159a09745b280b915ce004c5b1871d1b561fb43f7857f061601d40f98aff02820e2487843658bfa215c3758833106a0b640ee435d80262d8c12e8b65029a097c1038d39039211041c98b670fce1fa4182876d0e8e0734566800501722b9c40081f31dd2269457f861318de1adc3288fa916be0ecc4378cdf001e3f142b0420784ba2d943488b5d040e2ca41ae813d827a2d821aec0b915ce09745b2814d16ba06844d3800115fe097c1ae828787663e9c143876086bb02e4573814d04ba2d941038b290342269c65d825f247e33dc34889fd0eda38c440e881b039211041868acd03fa1a2489b89b0840f097c12e8b65000a053405c8ae70d2227f42c08ca3159a07f41ae89a7135a269467b8cbb19fe00044618c6f176a343457f8b6106ca2d9c1698689247e0eb4103844105f2094c1db876d0ada1b74874881b0ff2077c4d843b78fda1c9c49b420780262d8c12e8b65000a02e457389fd0396070c558800f243e14fc10343ad860a558407987f286cb211437e8bda86bb02e4573801320e9097e12e8b6501722b9c12f857f279212e212fc3bd04be1db412e8b65000a108a12fc3bd04ba2d94002801316c602e4573869113fa1fb43f9830d086e0c1456688011c3607cc4d389a50c262bfc65d8cff1aca1adc9e4881d0ca236e428a8b4b04be2d740fe923f264e39ec7cc93890b36188a12fc7330e3a246a12ec25d029a0d741d6825f06ca1a9c3f4844084bf0eb40a6801316c602e4573825f105a1db43c18d2716c2072435f843f08820da41868e8115990eb60098b6301722b9c1de83d719262bfc2bf87990fe60c349118acc86bb0d74649863f0afe1e6435b84370fe50d761ae83651a4e1fa47f043658afe38aca3d87eb2c650d7612f882d1fae349a15fc0b90a510a46009836f16c50a1e1da80a1852e0a44050800f0a0214242fb425b802627ac5b1420787e214b20eec7530eaa1b2c28c85490f9613ea0d0c005050d05360098b630172)) (q (ReplayFast.packedGroup 6 0x86420992d3040a0a743a1854316bd083600980b9034226946b28b63006e2d6c5a592e9000a05cc5da89a7197627f44cf81dd15fe081455880e7094e3a645f08499246640bc1dc420587a2001440b80b900262d8c1c08e190a760d120eed2e92396023432b41d58eee0ac444e418180262d8c18c8aff07a248dc1a48ab1094e165a0b9c61b0eea3ba2046c777078a227201bc0b716ca0234191801116ce05cc0c0871d00262d8c2a087a30f821f0c38b803707a20abc9b44181864602dc5b28173034226b45f68b5f0d023d4c566417381722d6c0d089a518de3fd44d38cbb020233dc3a389fd16ba25cc72693850c3a0ac42968885027b215c5d440b781721d1c05b8aff0632004c5b187ff134e33e44c78180816f02a465f8220811b02dc5b2801316c607545b380b916b605cc0d089a7197604044d68bed19ee1d1c046849313fa2a345af84b10f864e345948b5d09d225cc09e85e1270a18741bf82b1159a14b40fa81dc816f02dc0b98205081e2bfc17a82e707fa02e40ea8b67012e023424985b300262d8c4d689a51b2e31bc8f08b5f09624e34594915516ba1ca45668373044e0a7c8ca420582e60c1405c83e70126090a0eac5c70c1205ce249801316c605cc25684b1002a2d7c55886c506ea201c4d68bed151a1bfc5b387a3121200bc422417382e62d7c249801316c61ffc4d68bed151a2d9c484820482e72ca40468d3302e62b341bf820c82e7075405c8b5b00262d8c04684930e8e27f41b98807134e26b46cb820d07022ac40219195099e117c28e817316ca14f415f8b5d09d225d40fd81dd0a590afe10885cc82e70a7c0b98b5c853f11bc14f420d80262d8c3a382bf16ba04f435f83e7068607c41068e911d062cec3b69412857f084432383431a8e4f8a122c46f167504f60098b6316ca001440189a726ce2d72046c49300262d8c09e84b7096a1c3c258870d16520afc45e8245159a0dfc11c934b16ba1afc3ff89a7011a4d9c5b2408d80262d8c1f38db7068602340f88e91167509165948225048e08fc028801316c60dcc0c280b916b6201c4d389ad134a248c4618d97176a0b9455883df0086091417c84cf05aa3f4c16785690ff24d743a942e580262d8c1b98807135a365c4d38cf7070206fc08183f302662d742e88b3b0b1649dc9c542bf8126135a122d3fd07be010c15584cf0ad621fa09ec225092602e45af962517da26b409e809305ca0bc40d08b6507ce090e98588c6827b2d7c1128493048a090c0f4837f2c4a2fb44d6834307ce04f215cc55f16b90a561f3900083db34cc14c8f4483bb33dc4fe86bf14ba118c50d871882e708448cc411596c2215c41940e3962a045407186511e7a08145af412184fe0772071c01316c602e40908b65000a200c4d28d65015e4f345b081d516b627f42dc80e315ce200c4d28d650b72339c7aa89af12ba2ed44d38cff19764ba474c80f9062232244cf83970e72195c455919081c702bc0098b630b0a2d84253825501c60e0470c8acd27f22bfc5e88b5c822b004c5b180b90b0a04845b28005100626946b28c6f134e32ec67380af279a2d845ad89fd16ce45dc4be91210bfa2c547aa85b90b6e1e8c26f8b5f10ae124c57389470e36207425381e9077a06aa057c38900262d8c5b2800510062d940b980af052a2d7408a82bf15fd04564d28bb5134e00140098b6302e602bc1fe81ed16be045418c8ae72a720d841088acd0b0a3a8c253429583da2d7c35e82951fb22bfa14ac173057e02ba0b9cb67015e0ff405c8393016d02be05795c100262d8c0b98b5d03da2d7c0908b65000a20044d28c6f134e32ec05c8b5b13fa2d9c04c8ea5279a45dc68c8cb711162bfa0b9c0af2b8200640098b63052a2bfc7d39341077a05cc3c5814d00e60ae480d8edd15cd0a565b3829502422d9214ac01316c6001464a800500262d8c0f68b5f00022b9c40089a5176a1e046ae80391599093665d81eb8a362352057c0af01721ee41c84121997e2c52057c01902420a540f58f8f0ca207b45af80af0aba1d841d6824d16960e243b68aff00262d8c5b28005113a4b241de8ae706862c5422c838116ba30a455843ad81720e42057c0b9015e0e462c28684815f3e3c57f801902420a540f68b5f015e0c640c281eb0ca209345a583910ec211541c481ed16be004c5b18b65000a200c4d386f314622d721c8caff063207b45af81d501722d6c0098b6313fa1db41c48b65000a200c44e8117134e26941e383c519762ed46b2881b0c36195a1c4c645162907b61c4929107121f2400c81ed10c20e2605c801316c62d9c1c483fd07222d940028803072726946378ed287230e241fe801316c602e45ad8b670722200c4d28c6f1a324f321c8c01307262d8a1c4cb6700262d8c1c88b6507120e4e1ba837306de2c545588acd15ce0f9c10481aa87132d9c009838915fe2d8c40189a501722d6c6378d8d27990e4637b874706ba2bfc1c4c7b71f1d0d7618c8403000a004c5b180b916b641b4401865b134a0d066378bb505ff4b0c43941ed824206b40f684e727a90afe2098b148333004c5b18b5d1f1e2d8427486bf1962128456640b981722c520cac195033216e215eca7521e10ae69a7848713c1073624e81b58d3e445443a41638b021ccc3fa415d802633745b1414da44e143a09ec1a116c902e60a6801316c6) (ReplayFast.packedGroup 6 0x3a45b3868b0a7e02b45ae8013017201e45b2800516c600445738b5b13fa06840ae8cfb134e26941708cbb18de48fc9c18ffb0ade3fd437540ad817203a43458565015a02845af84b70a8103a60508b5f021202b600980b900f22d9400280a116be2d8c0088ae70d0a02a640189a700022efc57f40a381422d7c566841300f22d940088ae716ba0664686823f14fa2d8203cc0a116be02e405480a31696042403c809714b101e60508b5f0152028c5a5810916ce02b40098b6300222b9c03c813b052241b40748afe827702845af80a901462d2c08480b90d1612dc2b2854080f302845af80a901462d2c084801316c6004457380b916ba01e45b086bf02761a2c51a8141159a0de440081fd1962269c3b68cf7179e32fc36f82451651050618687291f6104ee0508b5f0152028c5a5810916ce02b40098b6300222b9c148813b061a39441eb834c827702845af80a901462d2c084801316c6004457380b9159a01f46588aff0eda3ef203cc0a116be02a40518b4b0212004405c87b70f064ad494a80790aba01f47c28aff08220f5c14340e987ae21ba051c0a901422d7c05c85b30d0a028c0098b6300222b9c05c80a116be02a42d9868506de200c4d28bb506220d7c11280e9082e139c0de40e9817202845af80a90b66330434240a981422d7c09d8b67015a004c5b180b901d2200c4d28c6f20da2bfc41b83fd197e02a2056c0e901422d7c05c8651027645dc0508b5f0ca204ec5b380ad16c22cec0098b6300222b9c40189a5176a31bc4d38cff18fa02e45ad86590cb627f418892c30dd6050436686cb221a204c39c80cb10460ac4199414180224b8c573413ba66634447ae40ad8ca202845af80b9015a218481840ad8ca202845af886100222b9c18880a10e8e004c5b18803134a2ed463780b916b62d9c056865b15fe100c17f40ad87ae02845af801316c60044573831106de02b42c941179f4e0ed41d9814b052e3e12056c3fd055e3e944d440a987ae05bc9f880a8814302845b280ad00222b9c09d801316c6140c5b040e9802214a2056c0ad16ba1af40098b6300222b9c4c88afe815b02845b29423015a2d843c48c3f1926300429b89de815b004c5b1801115ce2bfc18987d48143004457384b9017200445738b5b13fa02b45b381a1134e26b44d28cbb17da31bc7fd8ea501422d7491f8ff511a9028605c8b5b015a2d9c08b865b0026028459d81a1134a31bc0748b291d4a004457389a719763fec4d7895d135a2fb4461800516c627f4ab686eb028220d41fe8165159a1cd40578b610202470c2b740af815e1e048ce847f090e05340a28ebe82cb1bac11781f9047a1c1c2b784c70086186c3e886a082830044573831100262d8c05c87a310621e94a9c8b61159a1e0418687350ec249b43f8411781422cec05c80ad0342269463780e916522d9c5ad8ea500222b9c4d38cbb1ff626bc4ae8bb519fe00144fe879f215e096c18886eb177a15ba074cb6701721ccc242919d0b0a2d848188fa8816f075c10140ad80222b9c188801316c6001440189a7219e38dc5b040a1816e004c5b180b916b6004457380051006269c63e8617197602844fe881f079202b205bc01316c6001405c8b5b1006269c65d8c7d0c2e290440d40ad98fa33e42cf86c90d8e0cda050c951103d00de0778852805f0ad447d892d13060f3402e816902ca03a43be4011815a2d7c05b8b6500262d8c0028803134a31bc01b8b6101722d6c0088b671fea3a94017811715fe0f4405087bb055e164a050c01116ce02dc5b2801316c6001440189a518de02e45ad8ff5015a2d7c752811715fe00bc01b8b61014216140f68b3b0eda35ea050c3d1006e2d841578fa725a62eac14b80a11f0a05048094117815a2d7c05b8b6500262d8c0028803134a2ed463789ad17da269c65d80b916b627f48e58039049a0ae2074c5a508de0792017cb67016e2d940098b63000a200c4d28d6518de0c8c05c8b5b169640c46c6854d15fe38640744011815a2d7c05b8b6500262d8c0028803134a2ed401b8b6113fa38dc3dc801115fe210441f8b4b06320ff40178651022e14fc44d40ad806e2d843db80ad2666268c9f68f84815b00dc5b086f7016e2d940098b63000a200c4d28c6f064602e45b3835d15fe060481880ad0a99060601b8b61016e2d945b386f706ba2bfc0098b63000a200c4d38cbb017206043b6881b01cf039c7b041818f6e1f343b1829909b608fc6d0871a81cf02bc04740b7806e0a545b0403780262d8c05c803716961d1c1918b5b13fa039c5ae87ff134e269467b8cbb176a359405b8b65000a25cc726938503aa05cc7b0861d077a07c40d58885094e0c644cf836303ae0602073c0e7131e2d92073c01316c602e401b8b4b16b627f400281a1134e269465d8bb51aca05cc0738c6d15fe0c644cf821303030c640ee40e780262d8c05c8b5b000a05cc0d089a51aca2ed44d38cbb006e2d2c4fe821301ce2bfc18c899f03b9039e01b801316c606045948015094e2ac456680b9034226946b28bb5134e00145a58b5b25d2039c74c92fd2062104c969827b003a08144cf90cf2466249c252420589262ca400981a1135a2fb45b189fd063a112c3d18da503b22d7a0c0cacd017206844d28d6518de26b45f689a70e8e00dc5a58b5b042608343fc8447063206045b38aff0422))) (q (q (ReplayFast.packedGroup 6 0x5940ea83030c2e02dc231c1d5037a05bc12d895e816f075430b830d028a1db4305815d0e46364c00780b70f461fc48ba8de2816f1ddc12381bd106a4df44e583bd07860f2c46f80af114a104445a8d21029a0db46d980b71c850c0e214819885231c8c3e1823b06061c543f882910dd90bbe39a87d70fde0bd417783b2888f04540d3814b01d6111a22cc68f049a24ac71a445783ba052ca5781a688ab0004924444784b641fa1f8c22f0f21039e16c80e687d30fc422343bb816a0eea166c5210a4e14945ff9302822b06ac1248115085e05143b6831102ba0f441c086f9059a0fa441542cd862205742178145022a0e041e88c6d0eda12ec16686f908fa1bb40ee845502ca07540d381990c2e055405685f3086d115608a82491c32112e188815c822b004c08a44378e3a10da08ac31102ba09243b6844b1a7605940ea81990c2e04540a6444b829a10bc0a28249062205741e8844b07e20e24229c6311f05112e3098199022b02e407580ad062207540de816f04b6045474c444787d201d221bcf53029510d667186ea885f1b44216c22108571db40d58429904e20941f48c92884f069c0a5800b09024482211c6c50f4e317220ec0f90e71105e7bd829304e510561c5844502fa04ba0bac9d702e9103e189929a80bf071c1dc86b280b3016402f419f8e52067a1adc7f906b5043e32a810e83bf1fe40ef43f7893a15f20a3c7210aa900160a3800487e318dc0024143828600120a4c1490009053e0a7800487df183c00243e98c6a00121e9c66b00090f3e3338004879b199400243b98c5a00121dbc62b00090ebe3148004875b189c002439b8a1600121ccc67700090e4e27f800487231434002438d8a0e00121c4c5950009045e3fc811680bf148c02f43838a6613420abc65502ad007e00f889484bb0dbc12e419f86fe067a1bcc09713150dde40b8d6a84a309440cc436b938e05721b1cfb503310cde1be8dc08043008419b4347868e13b207acc5f01e900f6397803c804b00944664023804622c21aec025112d0d362c289f2833b1c9c0ce43438e4211ea19ec7c113390bf639d885a85f70dfc6d340bb8e4202ea178c07305f90b9e3df938c85cb02e465242e1987a05ba16aca2d03010b3e37481bc857f553c0a242b989ca0592151cc69015d0a7ea6b80ac853b35540de429598c606f2148c45319310876308800481b701d406d95010c1a0872005c00b22dd0a1e00589868507002ca674273801615ea12dc00b1159094e00589528493002c124424d8016122a09bc00b026d091600591968487002c50e423d801617fa110c00b197108360058964840b002ca9d4203801637aa0f6c00b073507760058ad683ab002c5b741bd801628420d5c00b163d069e0058b868343002c1cc419980162e320c0c00b166505be0058b5482d3002c2fc416580162d120aec00b15e105360058aba8297002c5c0414580162de20a0c00b0e8904ee139838b009d045e36086c30cad022e3a0804b0bda4d62043c00b27ca2c7a03dc0c3030501ae0058f90807f16742cf80cf1199002e00285870116002c1c1836a801700140458fe9002601ac03d800b01160a8c39281171a5a2ab404383af08ae00fc571800111d22b241bb813b295a2ce209dc1170d260a8a08bc087075e004c035807b00162b8c1518e590116115c01f838d1a6d04564a283dc82132c4c075c58d0009022e035808b00f503a60098b1081cf0cf414140e3817202b2018c0310b1d02e60438004816b03ac00240138b0e004a057c03f161102b61d78b8e81531d84936943681474ddc7d0400399c60c6405a80030ecd028636b8da280f30a14282401381c6023a008c3170e55001658a80a116be028c0028f3d16cd001603c8b6500222b9c0098b63000a200c4d28bb518de097405c8b5b002601e45b28b63000a200c4d38cbb00222b9c0548ffb13fa2d8408091c30ade26946378ff5015e196437540a9817201e407380a88103196c0408832815302b40508b5f01460044573807916ca004c05c8b63000a200c4d3800115fe02a45ad8cbb1ff62d9c4d7895d134a2ed463789fd04c2206c40f9043056a15bc12e86ea815b02845af807916ca004c05c8b63000a200c4d387b719762d6c28a861b2706206c5ae876d0e3a1d849ca87108153104c7d940a3802601e45b2800501422d7c0088ae716c6028c0548b668147194403c8b6500222b9c0518aff00024112051c0b9105e1a1403c80ad030a19445b2801115ce2d6c4fe80a316c20684057c9a7134a32ec63784df1065028e05180a116be1c7405681ad034e00443c09341015e1edc95a876129ce136c9f586f4814702b40d680950ca2004c05c807916ca00140508b5f00222b9c5ad8b6313fa2d740d089a7135a269467b8cbb0002230c6378aff01d234340fe8b6101462d9c342938305a648fc7fd88330be21e8c46c82fb04a64c1c11283bd282a045a051cb5d00f22d940d089a719ee004457380e91a1a2d84123800115fe26946b280ad012619440508b5f0d061f245a591a1014503a60088ae700f22d940d089a700022bfc0508b5f159a03a45df8b6681d30044573807916ca02e40d089a700022bfc4d28c6f19762d7405681ad030a025432880a116be2d6c4fe882f27061a1491f8ffb106614b43d18115061a1ca4650849f2792045a056c6510172) (ReplayFast.packedGroup 6 0x1e04143810305720cb41ba836f1ef609cc14183690f2e34e40e2813515d2105c2f193a50842038209ac0b915ea1e4c5798d3902b21cd4260876d069a0bca081c103065a0dbc05c8af506d20a0c7bd83fd08062b7469c81c507aa10fa081c273065a0dbc7bd828306d20db2006c5db00960c1c0818135001e00340be8f5886db02e457a876d061a1e4c57988351af2272430b8cbb15d220741de9372865b074c139828306d20574188836d029a02e414f830d0f2634e43ca87810332071417c832d050d0e6639a834c865b05343b6832d055e02bc0008e450fb227244de917b10690cb60e28cd48207040c183c5db11cd04be18382c9283903862f180e10b0a04bc085808e863f18941c4430387d6098a0e9c76d04e60a0c1b4830d0e6a1e4c69c87950f0202e40e9830302ba07541b680d702990c0e1398283061a0da47bd836f01ae2ba20e9c29f050e0564139873505060c340e98f7b06de0dd457983031b260bca181c283038a0a7c04b809506d22b9418189c91976206c40e8e650c260ef415c89b50876052421243039a3236341fe8add279210ea179c9e515da4d8c3ff89a7135a26944d78cbb12462fb4637895d0202207406493351fea0a9c40741d386d205740cc836d029a071417c82f30732364c0a5800b23c21b146bc89c903a6184c00084f9043a052405742f987fa100c21d93c9015d0bce348825b02de20dc49089c9077a0cb41e18cbb0c6602bc40d81650292184c4da42c18b5e0e2210dcc9307d60f5c69382c10afe544ca5a8f1b0435003645d800c85d317ec3a0830d05e604943e0803c85a31d0418680970aee341c09242cd9ef605741b6814c84af1cac498422187a6090a10cc31f1121075e18581af875e0ee403a40e389ea158c9ac40b7838628d2058c3d3079e003a052c71d1b5501ce05b876d002602c405c80ad035610b46ee8199060602941e8807302fe0864071417f875e0ee4605817e81c7053403980b9076a36ac071858103e61fdc174800f06c210e408fc3f30711038e63681dd029608bc0d38181294625dc4bc8cef10ca075c17c8d29023d01ce63681dd07a202e405681a70e3a1ccc166814b030225e4117886501c606bc038807304320534021837104ae07c41a480bd0c6254a210cc3d103960e041b082af087d075e021837104b106be38e80e3034e02e405682cd12ee33bc399811f06160c142df8075076a07241b0800e823f060463681dd07a2054c168814d03620724021837100ea047c10c95e681c70f441d783b900ea0c2c10c81531dae5402052c1ab016e02c42168ddd033202e40568303034e1db40ae831108f602941d783b9279201d4185817f0e3a1cd40a581dd045e038c5cc417f9f5a1fdc1579632814b057418880b9015a06ac05b80b1085a37740cc8303034e004c0b2876d035e0ff40eb8221029a02944708bed076a0b346d5814b0d8a05fa166c73505990ed61e981c301d6090a110c1cb06c20ed400783d304421adc2bf93c8876b07440c081cb060a1a742bf921b2ae6175c0a5931302dd0d862bc83cf0d6d075e05c80ad035e102c20483fd02ba06ac05b80b1085a37740cc8013034e06f43b683bd0796251c34f853f03ae072cab0800f0443053c1da41d783ae003c11081c3034210fa0ebc0b9060a10f40d0829105dd06be3b680b7016206ac2168ddd033211ec0ae8311017202b418181a7002605940de842f088e0ef41e588351c86251c4e588eb1d8e44441b080ed035e05346d980ef03ae1c620d7c0b9015a069c0e5824103ba115c21b8dab029e0f4c0d7447b82ba09cc1b68735061a05347d682af0525111e1888ddd03321dd43bb80b9015a1db4217833303360c448fa419b8d96066a217c0b9015a236c6378bb510760d8432880ed19121b140a5871d1b56053c0e181af882206ba1c3c71d070d10aeab0800e87cf102434f43bb8b023c72168c69d17de1f5c168800f0fbe54ac35b4303816e093c0d381bd0eda1e8c005871d1b561fbc3f68185061615fc42b807502b2251a110c735061a070c6948bee82bf0ff414940b1817202b42158199044206ac12480af002602dc0d3876d06061c746d583bb0d961b343a4874d0e3a100c5d48165037a1db44e589c91ebe23d41d483a102be2064376894708be1c6405885a2877706140de87fb133623e44e583bb08060ea41d0815f027a251a1ddc99b13961d2c5d44303815e02b420181a70492413c0a5414382860872166c43703b9066e36680208277069410e411583921ad2071c3fd088210f40e581a0819b0d141a4821703d902de071842f028a1db422380b702ba033410890f0819b10bc08a81a70026059422380b702ba05143b6871d0dda117c06681d50eda184c30b819910560f9c0d540cd8b3a24d4699825b019902de21781a7022a004c05b813b015d05460078a3903360eea09dc0eb02ca07540de816f04b60b34066893512ae04ec2ce846309e61a6497588330f3e0bac26187491e9d04ee3b686130c2e066454281aa819b31bc6448749106502de69b842f028a111c0d5876d0026059408a81a7016e03340b7825b028a1db4305815d0e4607540de86ed08be10a40cc861709e653f43a48e70819b0ff414887231b26003c20180af02761c8c066413b8e4630cc38b84b50122082c0a84091861a04ec04840b78eda0514148860b02ba)) (q (ReplayFast.packedGroup 6 0x1d8c0d3420b84e60ae415d873504150aee0d280b9050601140c080eb04b6075414f816f02ba06f43d18833139627244a28cbb1c1216e48d7814b01f21edc14382db0d9a470c0808ffb1219082e0228283004e09cc0d2830d0fe249b415c83690ec20a1c362820b02950ae6022802704e60a0c15f86bd0406086e26d814a834b02e4022815d0622009c166827305060da40e584d5092a0a4c1de821b0332069430981af07720eb416282bb05720bcc2ce94fd1ebe26f441080730ed22f34a73820319c20512179c45f19c208f20d2c04505060da413982cd092a072c05c8293043606640ae810b279202bc00089711286247c01384d503021a4414f80eb02de043412381a509b60f640a582bf093a347435e851f06aa278c0da865f0b790696022828306d209cc1668495039602e4149821b0332057408593c9015e00044e4951307fa009c26a829f0f460bd441d800f0ca2069477886b7043a1f7c27c94e705e6080c376814485e71e8c022828306d209cc1668495039602e4149821b0332057408593c9015e00044b8802709aa0604075816f0622266c4bf82f302961edc14380730ea10bce24e84fd05c30d54384410b875e042ca2442db813e0662119c3910ec1041e20487b10466041a16ad383173e39aa168c30d0fe2027c0cc830d02ba49b46de80710aea0b4405784550f46404a168c30d055e404c33f87bc859712dc388413b8a6606b409d41c5876602ba006c74105fa380403a81c500190b1e713832e84733ebc165870684170e24105823904e1079e105823903cd098e1cd81b1a6a60e220c9c0eb02dd03163e6896f0ec20e6c1c8838d055e003c9e480aa808b004c15c80c506de064c5798273008a0ef401382cd05060da4186937315d2185c04a82d50362392c15f41b1808a0a0c166836f04e602e457a819315e6004c15c80c5077a0da41869373004e06c43948e471a6506c65748ae5021e1ffa04ac03d012a0b420c9c283004e10a2022c36f01722bd45768045050e49643ff89ad134a2fb4637819329450116139836f01722bd406283bd06d20b34141830d26e62ba4013810d048e1d1c0d882bf0e6a10a457987ff134e26b44d289af18fa32ec6cb8c6f12ba3a947fa956d0d3e21a402281d3057238048ce82d508be133424e858505c1074e34789890d3e185c73282b5005e1df48e587d126ed06c63a3827306de02e457a80c5077a0da41668283061a4dcc57489e5004e004c15c87ff0852269c4d689a5135e2bcc63e8cbb01322fb4637895d0c2e39947838ea51fea1dec34f852d078e00ba0c9c3511069040e3b0828d071a01d2062c2730506009c0c987a326ae031415f819302060dbc4f2827301722bd416682830e522bb43d78cbf15e606c457481cb0bc6105c1fe8d9d0ca20eb435a41b18ffe269c4d689a519762fb4637881d103e3fd43bd861d11a903161398735020609cc01380c48327064c14187ff134a31bc1b780b915ea20d41fe841683270dbc3ff89a518de02e457a8ae9020639c49e6409d85d20272082cc6f19b230dc3754103857209cc1b78027059a0a0c1b4830d02064dcc57484290a8e2bca081c36f01722bd4141810303262bcc1eb8add080604146ce419385720dbc081854715d1040e15c836f13ca02e457a82cd0506105c0e583fd04362bcc6fa881d103e184c293862106c20abc8238add0ffe36744d389a511ea31bc7bf83a1227220d4671819305b6240a013c2cd04e60a0c1b4876d061a0b1c013836f15e6040c5748e3d26e5040e013827306de0a0c16682c715e61db43ff89a71976399400982b881c31b6c37186c30562008a013c0b9004e07540d8828304e60b3416381990eda040c07082b882070a0c13982cd058e009c14f819902ba0da4186876d02061e1471881c505f245dc49083bd0786074c0574103850609cc16682c7004e0a7c0ea81b10332040c0ae81bd057e1db4086828714ba258c4b58be312ce31bc4ae89bf0d4a48fc9c18ffb106a04be204840b101d038630b8d231cc9009e1418273059a0b1c1b4830d03960a4c9b9812f004e03841fc810b86c20aba070c2cd06d20a0c1398103057e057418881b1061a09e4163829326e604bc07082b90216175c0b78027039606640c0927507aa1d6c0578001123e250c13186b70ad21f947a890df0082052c7e184ca84c719443518e090fea1ca40a5410b861a4dcc013812f0526072c90d86b50d7601d40d685790fca10544eb8271276a0f3408540e18396178c25e848d00ea06b407041b186d209cc166810305060c3413c845f047a06c40e593730bc604bc25e80270aae01d20d8c0b9053e0da41418273059a040c186827903aa0b1c0cc81810eda098c1de881d137a26dc4e0894518de2574179816f04b634641fe83530df616f40d88c3085e70da41418273059a040c18682790b0a08f2131c369050609cc166810302ba0c3413c82c70332060415f876d088a10f413181b1037e0ff47188287048a0c0c183814b23c20bcc4e443078e52364c1fd430383aa05bc12d84271a321ca451a89cf0fea25747d542c7861a0c0c693427980961d047a882c704f10bce67b8cbb06550416075810483a7052409ace8f0711040e3c0810304e60cb41b780b915ea3dec0e9828326c604d401e817d8e6a0c7a09ac03d0731040e1398103057204d470082d4826b) (q (ReplayFast.packedGroup 6 0x11c654822b0209035657580e700f61ffc4d389a501d600246b28bb518de27940868af315ea32ec63e8cf715ca54442fe805503f6091c01382a715c211bc06a877b01c220720fdcac1004e00245798c7d00aa2bd46378d6515ca17f465d9511176a27940868cf7054e2b8423780d50ef607ec37140d598fa163c08b888f14360352153c31d15bd039e01380eb054e093c07382bb140a2ddc5be8b4f12c2200c44e89a7134a0f241e58cbb124631bc6b28cd90ade14b41b2897285770a9c073807b05e60c6c127889d077a090415d431b849e20144d38cf704ce0eacb0a42f380f60bcc4a484af007a0aea179c803134e33dc65d89730c26074458e8d0d15890a9e00480e71e5a220a146c9d30ab5039e03d87ff00122bcc4d38cf71976039c4b98ae10c26074456f407b817201ea125c009168e093c59f82c519622b24964888115f501ee075807a845b1ca4079cf311a65039e0048aeb15e6093c2958e1280f70024013807b033205140ae8165029a02b40d580e70f6e03cc0ee830d0e52136c65187f51c6208f42bc81c9034224f405741a187aa0bca079d425063a0602073c31102de05340a28073034e09140738cf926b620c4949407b8012009c37b82a70f6e03cc1168b3f155a2d1c59c831110062c444d389a500022ed457d89950d2e0a3406283fd03422b240d787851c6223740b593c9039201ea116c00901e6009c1168a0516f6092c5be422d81e61bdc153802706362afc1728adb045a201a18dc0f30dee0a9c3db802706360a7440189a7134a32ec67f8bb51aca395491f832101a20c446d980a117390c865578961050e045c441431d8f6e1c9c2c08f9717ea19a41828075035e07247eb836105650c6e0048b2100122af40688311063508b65fb822c863700240b58e4915b2328c59a40f38dee0a9c0138af5154a2b9407b88031e5e26943288bb5295a2b7456f87b7051a06bc06280f304850a9e0048027054e0c6c59f8b43058a2d1c3b78e8115924b2457d869705750c6e013831b063a2df46e48b8a863b093c013889d053a200c1e489a7197625cc18e824b956a2d3c07b824a863b077c5c98ab883bf200c4d38cff18fa03442d081df06410c6e0048f2d0ee10a9e004802715e62794575852b15de2b8c5528ae5049e03dc4b089c5113a200c5ce91ed134e0c6418e831b19ee248c4428e13054e11343ab432b829e0ed492981ae86432e744e28315062e0092183c2af001e070c21f42fd959e2db45808b7312522daa132cf6f04c9002617e8008860705140cac23d1915039e0b7814d01ee0c440b280d119f21fec9ad81d9128623940ca840325fa4b6c19982a701cd0126068831111121fec4d08c8f19de239430a86190b4236cc0ff884d0092394a17ec4290f36349c1f48dc685e70abc22042e98e5224d449f8bb511ca019c6d9822505d10bb639488871d7a2f8c11286e105d307c4048405da0861a6434d82eb00ba1f42170c213133e0082168d47520d90b366378ff502e10afe697880285235764a7b41b980860cdc08d81b901e210ca004c0b90011076676c87528233124c1a340b38d8a0762004c0b3059a04640048783057e2bdc03e87351c8e0e220f1c6ad052229d20d8c7b7271904660598783023202cc3c1804507c204d208cc38d036103a630a8118816706ac58e80b30d8a0b343c982d1163502ce59182bf01d203ac0594111900658344d640b3872a2c4c58d94c50166272c4e48cf9069e3392074c0e9059a04444418ade82231e4c789845f0c1603ac15f81e31006269463783952012044469d42db844a4e32166c2cd035507664d38cf9135a2fb44d2835b1436084c0ec42d58d7e1dcc0fd86dc859b03ac15f8b2316321ffc4d289ed072a2c4c88f8170853b0a744f242bf857e06aa10fcdb91d7507ce3d181f3043d0afe15f83b71e7d0afe16d82bf267e0b545c58b850d8a0b3216dcddf004d0b5615f933f0b9253b215fc2bf0f260b4638e82ed1e250b365488b0c858b2d0c35f8b3e857f377c15dcb1d16322e4c56f42b999ee31f467c8939183d0ace1e9800e853f173c143c65f01f63cba141c7f906220c6c71d82b284e7267c32b40bd8c6202f49274011862a00420fbc1f727110116022814f0f7909c63d193e684df0c8439c424d8b0a086e40189a518de2c8c1ca9008841720bc2e483951b39078eaac81aa837f46e412641a580e6069c0c0814502ca08f46f8858a8323072421885b482770ebc0d793e906161e1c0c88444813f09bc1388741009d02761c68768808b052411990150169009e1398283004e0b3404e820b008a03ac0d2825b01720a7c0b78181013e1e8c09d87b703c6052a09dc09f0f46082c02280eb034a096c05c829f04e60a0c01382cd050e01cc10d814b0e5228d441989c912461d4427c81bf061a1fdc6de813b0df5086e05c829f008a027c3d18181041603ac0d2825b03c605ba04fc0450302082c07581a504b602e414f816f004e09cc141809f09b6052c00581e3893a3e4c4a28ec705c216f204fc045004e09cc141821b034a02e40228283013e06640c0820b01d6096c0ea829f02de05740de8027059a0434139849d05a21cd415f82d503c6256c4de89cb1eaa48fc0978d1883c7251476381e30b79082e02280eb034a096c05c829f02ba0c4401382cd04e60a0c105809505d217ec0a58e2720fe) (ReplayFast.packedGroup 6 0x35ec401800915e6185c05c8af5135e25744d28c6f2086269c65d881f135a2fb463e8aeb0ef61dbc127826113ca043c57292b515da3c1c46a869f239600ba01ec0b9004e00f202cc30d071609e201ec059007a03d40b240e39caa188406980e31a4503d6056814b028a112c004815d033203d4004819902ba039c00486bd033206f467c8c8911d225c44e4896308ce3c1c863856f10f21baa071c3cb0c42038c2cf40f58ef60f240ff887c81cf0f2c31080d32209038e49f8f5f11ca26f419c86d9104101ee67b8c7d197648f467c923f1caa0c5c01283290b41016602c8ae3007a2454441406180c214b4489871908e607da02cc0b9007a016403d8b7d01c603ac0734045829238c402240e7965a2dd45a78b19001228145bd8d690ffe269c4d68bed093a07840738ab500022c0c0e580f50526090408593c881eb28143ff83f715a1039e3ff89a718fa3acc4d28d651e2a12744d68bed19fe32ec4f7837b2b6203c4230871901ea14b41cb851e81c701ec01e8059001213045bd8b75140a1ffc4f789a718fa32ec67f88830d8e1b241b78961072e0184010891308ea168203dc03d00b201ec07380e30ffe1af40ef40e3965e11bc3ff80e3134e1b0c3608c7d19763924759923f0041039e0048b3507da2e0c35e80e38ffe0ae44d3407b807a016403d80e303760dbc113836f007a20044d389ad134a33dc65d8bed18de2ed46a1923f1caa039c11686bd08ce27ac46a422d8bda160456987410096252427b84a91ba2074458d41bb801222345c140e380b201ec1b7803d01c606ea113cb850d7a087e40281df934e48f403b40e39002269c67b923d1a86039c07186bd00ed038e2f6858115a61d0402580e319462c6a0ddc05906de002401e8b830d7a1dc402c407b80b200f4013807b00122e0c35e877081af174c2c08ebb0d7636b46dc407b8ffe269c65d923f247a01dc3fc86bd257a077c55b40778ffe269c65d923f13de4b5418b80250efe4e2202cc009007a2bcc5758af51b1e2bb402c807b15c211bc3ff80771a921db406b85d7079a009c0dd8adf039609041b386b48377009c08689ad17da16cc560836b2c02089c24987a315ba172c4b7823320d5035e0048aed15c2363c57987ff135a2fb4575846f1a921db44f28aa5004e035c12381198ffe269c67b8e4b19f2271414140d7954a2b845768d8f158258040a0907b2b3d01ee5758af5007a2bb402c807b079a383456f407b801200f4579802710022bb4575805900ee01ec56f84d5061a328c3b68e310f461ef40dd83b080f700f40138801135a2fb44d38cf70ba616045768d8f15d62b7c026836b2c02124c3d184ef08be3d5c3b687f317360c146e8821e80ef00245758aed15e61ffc4d28c6f135a2fb478389a7013232ec6c789e5049e4d8c4b98e07103a20d44198c670c420ac4424405980122bcc4f28ae50ffe35a44d389ad134a31f465d8bed18de3594a8885fd11aa1dec2288e06807b02e4075803c80830aec0fe8c87262a1b0c36082ec807b0164056815d00f600f408c8181047a009c188822d03ba06ac004872902ba0c443db819903960c341c5829304822fd406b82f90fea0abc03b8569015e010400088e9123e0d7c265822509263a2a116c009047a06040b281450332321c11686c30d820aec176c0210ef2137402a42bb83fa1dec1e48c78845b00240c0814502ca06649478ec510320c0a096c61306c1046601e8059063a06aa01ec027001201641228073015a05740a2807b007a08f408c81dd062206ac0e5830d07160a4c120810b05f24f2417680ae823300240c0824500e605940a2819903fa321c181832710f900f62f681190096067401e81aa82331604393816f03ba07f4188888703562f8c70686e10ca2117c08c8f4e80b302e40048059168e2d245718027167e27d403d824b1006269c4d689a519ee32ec67f8001118631bc5da923f15f6220456495e10d123e64169852d045a2ce42eb828d00a227ac69e930716221a7c06183bd039614fc0969561285108b60048ae3168e009c40189a700022bec44089a51aca31bc4d688c3197608b45928009168e2b8c65d923f19ee27d456495e10d123e64169852d02721562116c0090f6e2d1c3938581162207447b187ec81cf07f483389a719ee32ec67f923d247e395434488230a5a0094192405981d6016206ac7b70459016606a802700b2039c5be8b4f12c2220c1438803134e269463e8cbb19fe31bc5da8cd92a220e5c12e8fbe81cf0aec02c80d5004e039c3db807b053a200c4d389a518fa32ec5da8d65247e395418d8b5900aa0c444418479022d0c6e40189a71976395491f89a5054e0c6c12084db077a280a18dc803134e32ec72a923f134a2ed46378c7d19ee48f402a825d05e62b2c59381fd190e461401042f3900626946b28c6f0bfa11da15dc05901aa039c15d831d16310aee013829d1006269c4d2831d197648fc72a8b23054f2c4c0fdcd65176a31bc4b08cd90bfa15bc12e86ea80b3002406a802700f604345ab8b7b062207ec59a83ed1006325c4d389ad19ee31f467f923d19f2365c2d086c101a6032c02c802103fe491c15a86e283f7002407380d5004e2e443db807b021a130439385ed0b0207ec025894909ee12ac1fa8f95091d07ee004831116f6285456c948f100a269c4d28cff19f2208c42c884710d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4263a38a4111e100360068b170026003458880551006043c0844103838a000457d400d8026003434b80eb1006269c63e8cd302062dac57481b3169a08ce40189a51aca31bc2fe89a71976395467f956d11060e5c23b4103802603ac40189a518de003434b801f0da2040c142810f00f22b92081c803134e31f466989a51aca31bc65d81030376057c14182031a321e7c1ac84ea8207011430b881f077a04d203bc04526821d8c3b0810304660a5c1cd83d500ed0c3e362864885c70d5c4314079934e32ec7328617103e0ad44d28c6f135e2574821826118fa330c52482e305fe330c30b88f10a4a4ddcab685a501a21f42006c01300f200344018215061e2b8c0f2831b821e2b92187c803134a359463783130bba06ec0af8283277216da10acafb024a043c57e407995d206cc2ee8b00801b003403c8aed15ba42f4577407980f2177413b8de480f304944f48b0705fe200a006c013001a2b8c0f28aed15ba200c30b89a7134a098465d88f518de2ed47528e87010a193446888a700f1003600f8781001a0c4c2ee81bb1006269c4d288f518de2ed47528ff31d0e1934453822d210a2ea47a48504801b007c3c0873515f608d4401919d0dde391c4d3845f042a31f42d293a101a2539c1cd838d154e0e2c00642ff934e269465d8c6f05933fec16442f987ee2be2176cf5303ed0b8e7fd8b7f0593470c08082c8850b06ec1418fa903ed01e657681e515ba411ca9a840300ce42143a3913900f108c6118828485a702340b9856e85930b2429642cd90ae26e434f42c99fea137c41988350cb20f9a004c00928d909460048250858f00242ec42c38012332215dc00917410ae60048f2c8517002414542b7801244ea141c009290509e600494a084ef0024a69406b801201aa125c0092a0508de004959a846b0024a78422d801255aa113c0092b1d087e00494c2840700243da41ff801249d20fec009142907de0048b88833300240cc41e580122bca0efc009157907160048b46837700245c141b380122dc20b8c009172105ae0048b3482bf00245ab415780121e82097c00916f5049e0048ad8824b0024585410b8ef2186c7744079846201e2030c61303a100f63bd881d05621b72012c7bd0fda1fbc2bc8024806b177c3938581007a01849d282c905861fd451a81c30069038e40180ab934e000457b402d8eda093c3db87630ec20254393926d1cda00b204ac7630cd21fbc171830e80431edc010408180120d8c0af835e80ef02ac00740618e4e00f42c091712749016640089a5176a31bc4d38cf70ade221445c83190806019c96184910469007e009801e8093100c43c82fe808f1db403b824e808305b436e8e3b0562188a01ec7270bbe0744ac4804d146a06747cb8025860a003a010c5810e4e1fb200fc0270042007c0d540218172002401e801f03aa059401081810332185c0ae8145004a052c188933c804b002401e801f015a07540b28021047a066430b815d062200940208729028a53f410180f2808300240cc81d50c2e05bc0408126804b00240b281990622060411e814500820772010c01f007a059405c80090042052c260819903aa185c0ae8145037a02b401281dd0e820c34023814d009617ec1c581251cc20b1c11b8ff103e24ed469281c4808f051435e804903a9009635e8617074a07f4303802501ce33e42c7856f117e25644b889c910da235c49792f92086476c0f286eb0366011a012c315062e038c0128ec2804302e40ae802103ba0c4402c814d01024ad40304081801206640ea861704b63a840b7405980b20252030c0090332075430b8073048a40f2010c0090332075430b814503fa0c440738d31079203ac0048311015a06640ea8617037a096c0b781570a264af48208959139204bc41b401f80422b8c1b7802115c62cfc01e8b3d003e2c94125874701722d245888009168e2b8c3ff89a7197648fc7fd89f5270615bc4c688d70b1e000457d89af12ba269463789ad118633fc67b8697159257848ed82d3230a010c40780110102098419888191dc500860138009007a007c0108a0516f651cc5b48aeb165a200c4d389a5135e31f465d8a4918de2ed44ae8973103e206c3a380b9079223c45be846b26ee098482185a501a209743e84021817200f400f80610216200c4d38c7d19fe32ec010410b807a03d640180d3934a01ee075800916e22e446378ff5142a520c0b88b5680c300245798ae915c2185c725401f804e007c01e8b3d167e13045888009168e2b8c40189a719763fec9c189f5247e15bc46b858f10da14b40008afb135a230c67f8cf70d2e2b24af091db008e3aac42c86df056e018200fc009007a03d400f8a0516f651cc40189a71976292440f897310360f243a3896111e101560048b20803f00f407a801f1006269c63e8cbb19fe06ec010d23f00aa008410f40559006269c3fc807a803f02e401e80f51006269c63e8cbb19fe042c00f923f00a90086361802080ef1edc062401f8216007c01e8803134e33fcadf872704ee00245b88b9110062694a4182cd16ad007e01e80f50982007c40189a7197648fc67f8c7d00ab48f403b80218d82015401080a10669007e0048803134e33fcadf89ad118631f45b88ad9291e48f40b5833119f23b5441180d30d82410442c801f055a0082085c03d062203d60048af315d2) (ReplayFast.packedGroup 6 0x3400480e700ba004c075805701f220044d389ad18fa2fb466981791ea62cc41fb8b5280af004c004801f001a039c02e80f901d61b44260810500ae077c0af812704ee07dc06886c504a220144d389ad18fa33fc67c8bed044e312418b900d0a460d7202bc01f001a0024073805d020a013400980eb0e66160426080f90da2325463e8cff100626b44d289af00ae2fb46b28cef021231247a98b53157225842cf85ad0c26117c4fb84f101e2124c1ae90a1201a19440f98fd71a71042607c8cd304662b2a082ce0d039607441e783d3035e0bc400740f9959204445a140e78f02011413182af036d01f68f5856f1156298202ec26d0e6a01749e483b91a7205fa03cc3cd039657a42eb86b50afe15e40d793c9055e4862004c00902e202b4030caf50bba2c32004c013001a007c0048199037a05740a58165015e0c4c000894312e227240d58061030201e40b7849d0272039c03e81a700e6002c3628ce903b2322416b827d126a233c759856e80fb007c3c0815d02ca01840cc80011392100c41a87a307b21d8c3b089db29ce1bca03cc5b302ba02bc0cc86910002272447483130806115443c8ff7005501860cc83c30626052c01481a700e61b144cd840f137a0344410806102990026009800d01d6041403c801f021207940dd81c502d6057c0928009100a269c4d689a518fa33fc6cb8bed18de35948f1910900fa382409c865f024a07f474380f90dd6049c852856e82131a4440189a7135a269463e8cbb11ea365c5f68c6f1aca04244f28ae315da2b745728ae12a223a1c4b0849d1ad217f478a864d0dd61a3c17981e1114e24cc1e2818f0ae2227426482a908c209bc1d34109900604244d3410581d6004c0068079003e044c0f281bb024a00a4a5381f680531ccc2c0878100520eec0e183d306160412089c01f0e66160464a8c7d197604244f28ae315da2b7457288032a2226946378d650bfa3a1c23b82a1011a06bc577802903860f4c35b410980022c144f48afd04662bea082c1af0d6d02ae1e68ebb01560ee469c40f98f021cd49ab87a3045a20d2055c3cd1d76075c1dd407d837605ac0af82771ab207da03cc80115be02ac02a407787a61ef202ec30d04da4f241778d3903920d840d040298f020092006c077035601dc0cc81d50026059430b80ad02ba007c00680f900fa02bc03c80eb00e605bc12d8e651fc626f44db89c11ebe2514637895d005238542fe879f1d9e017207cc19903aa059430b815d037a007c368810900e639944de89c11ebe2574075816f0622170203bc0f900ee2c5a080c10f162503e603b80551646007c00680f9020201dc40189a7134a32ec637829d15be0b2458e40f980ee2c8c03b801300aa03ac56f8803134e26ec40189a719763fec4d28881053a185c8ab82a680ef01dc5b98a0103662ba400f800d00262cf440189a7134a32ec0008c6f176a359472a8b0100f203ac5b68b4d238617f412e847680ef01dc0f2817103fa007c00680131006269c4d28c6f1aca041403e812500f203ac0fb815f0506080c66c879f0bfa1b54188821301f2267c3954105900626946b28bb518de269c0b881fd021207dc12e831101d6057c101899f020a084c20e4077803e003403b80790026200c4d38cbb01d6044c5a482bb15ea2e2c6ff881f10361dd419382b505c1044e401811306362b8a089c803018a0a7417f40c59686043c5a940798f6e1e040624077803e003403c810100fa200ca7791f913d201da080c6ad13b643da03cc00d0202200c4d389a518fa32ec5da8d6500f22d2415d8af505ca207c40d8a49079225445c5877501d628645ac89fb042609ca03cc01f1006042403c8697053a043c0758b5305fe2b9203cc803134e32ec0898add239601e2089c9a719fe313403b41098f6e1e0406281e321ed040600f800d0e3a02fc1a640799006269463789a719760a7403b8add15de3fcc5d4808d02020cea03bc9a700020bfc583400d803e004c006807d00f2057405681ab02ca07540cc861703ba052c03b81a700e6002c7328d79137a26fc4db8f5f1d8e2604637915301923a947d482d90cb606fc188911080ef07540cc8617037a1b4403b89cb13923d7c65d8a491cca207c1e4810880ef02bc3c081d50332185c368831101d605bc23180771ce101e6009801f0da20a140068013022601e45b58ae9036628045678801134e26b44d28cbb17da31bc5da8e55275e55b44f581f9081901e60068803135a2fb403c827903ca06ec09382ed008a0c44a9c83fd036f4d041c44079802600340898803003e35ec08791bd134e32ec30b881f056a31f466186d11ff60424368807880af26b45f680d12376015a089cae3038a27d459e8b41159220044d389ad134a26bc65d88c318de2ed44ae8ffb1d4a58bcab689eb03f2224c34f852d10fe22a430d82591dd24ddc08981b6801b004c00680ad035605940ea819902ba007c102829700e6002c73289b718de39c40c9429783aa066430b81bd0da21e0418880eb02de096c23184f3106601de1fe87a300ed08160ea81990c2e052c0ae801f0e6a02bc10283130786000469289bd137e30344e481f11302032c7f98ea51aa2069c00586c523c244442028458801b004c00f86d1001a0a165c28b4902e22dcc50c82bb15ea200c4d38c7d19762924161881f056a254408490cf1715)) (q (ReplayFast.packedGroup 6 0xdc34885b3004a200c4d28b0508060c646378bb502f600ae9618ce301c5009601b8801134e26b404c8d9702061a4440089a719ee350c04c80e7049e1db41e689a518de26b45f68f070b660034068804f020e05040128185080600aa083c001049e0dfc186812302761f3c0784103812233dc35e8cbb007a350c01b858515f6286c0818ee9103a18844424103849e1af4348800d15f211bc74880d1154e046407dc1f521aa095c94640d180020f340e583810bae04ec35a400d80020f3412785d30b02003406b86b901e210e409d40378122161440189a7134a26bc63e8cbb18de2ed44ae80d116ea2df45b48b03140a3a6c59f94731d0e3fd47528319210a1e9440f803703a5034640189a701a22e1442e8b0c81a3200c4d7895d134a2ed463789a71976161407d8b0516d62d0428d861723963fd408590430632034207dc803134a2ed463789ad17da269c65d8cf70b0a16cc35e82951e0e00f4233802f00be08a418c80e281e71af440089a719ee431c07340f18eda162412740e79002269c67b86bd197600f44d28ee9103a3d5c1e389b108d20864296402f812220044d7895d134a31bc4d68bed134e32ec63e8b0515f62c0411a8b031e0e39947528e1b1eca00bc130869e81c721e442a40858a9e21c2001c1fd037604940b8812f036608b435e8319020e20044d389a511ea31bc5da883519c647847f98067210a0214326800304be234445391310a0a48449c440d1a5862a62065c1611efd0246191800081071e8c0794079aa220bca013c65f080e20da000c0270001017e65d91cb1fe614d2000c0b90001015e58d8b13161e09d4562401f96fe28345a98b3115aa0fdc40240118b02174c258830119e100360e185810ce2174c35c400990023ba470d89ad134a0f1c5f68c6f1d0e17aa000c00d003e00240088001010606aa000c011003e0034004815d000201e40cc80af07860c4c05f816500ae184c88c805e80af02fc07583d300ae06ac0e18242800300440578009146a00440cc815d000223a4056801f05b6019a03cc01f01d6024202fc14d00af01e40d54011803e0024006801101d6015c02f8091029e007c05f8803134e31f465d80cb0c2606bc145881f077a13841c440cb829e0f4c38e821d08ba2fc406087810041017e075805f01231c741c480131bc2024204bc23b1ac5017e38e833d0195015e075871d0026015c049805f01230c7c483405f83820f4c38e85810bda017c3598d39035e083c1c4405780261c7402b8091012e032e51c8388812f03ac38e8097120d024638e831e80af16042f68343067a015a041c0130106022e03f808188220caa03fc71d146a02040e4807e810703ac38e81cb020a020404183af071e06ba041c14f07a6083410e867505ed020638e8a3500c201fe69c87ed0fde15fc605406187720f541b0842a80af1c740ba81508023004403081708023002402b80eb15be2b7400f801100fe2bba02ec05d100d01fe57281e513ca004c5718803011a269c4d28c7d197631bc6b295110bfa11dc20190d680af0034004805700aa003400480e300af1a4400f801101d6015c0fe815f024a07dc00981c500fe05ac04081df0106049c11682e917aa0a2c11383c1077e11ac034408381a20c4c75489a7134a26bc7018cff133e3594677915b18924c7c0dc408180ae007c075815f0022049400981c500fe05ac18981f703fa1a4404081271006269c4d28c7d19fe267c82c8bb51aca442485286cd0272020c034846b0b42032c84280670e7203ec11586ea8107167c2ce846b033502060b581250626007c00881f702be07f438e86d1048e090411683bd0c9e020c47489430102421409c822501f602440f88f0f11b623cca2a86cb0d9a1a32041c31319fe23d44cf82131e1e0e843ac82a5116d01fe2c0807903be08b476d40798b0238340e883d3077206bc51a826a80bb26945da94ac80af325400980eb003e004463e8cbb0002040c6698e55160e2bf437291c3100614b417989a500fe020c63782cc80231c74356878117620af2004c0110356004c008814b015a0574004800d003e039c0d3800b00ba1b14075816f00ae301c0c0405782ca0774075816f01ce069c03986d1098204140a6805711d20c441f840578d8a31f449190cf0b5a38543a88315062e148c224835c80230024009800d003e015c57a8b23170a1a4436880e7171601743628adb00222d6440289a7135a26944d78c7d219e2fb46b28cef062a0c5ca208c3b00f22cdc7048663032e3c5203ccb5902e22d2434884c1020a2afc13480d10b5a187c97b835d0cc63082008c0e7171628645a48691015601e459b8abf1006034402189a7135a26bc6cb8bed19de510421191eb0236062443a86d5092e0044867405780ae002456f8aed001a007c0738aef00ba0444560405780ae2c6c04580571006269c9e38b1c8117003400f800900ae03ac00980551622022c0be80f081172c4404580f19002269c65d8e5518fa334c4d28b13158a07e40fd408b8e661e04131807d1006269c63e8aa90f3a16b203ec5810115015e0048013001a007c073805d00ae28240dd8b7f15a62d0403e8b5112c2200c4d389a5197631bc6b28cd91caa470c2fe82cd0a5901f60dd8b4101ce2dfc5048691015601e45978ab71002269c4d289af13de32ec6378cef0dca470c03e4057803e) (ReplayFast.packedGroup 6 0x8439380eb023e01b204ad06500010226000802f00060a3401a8021002601b403cc07921e101b61278803134e2c7465d806d103501de01a80770eda022440189a7163a32ec042881a811b00042c085ed107a0e140258eef09ee14e40ab4089800201dc01a85c9005e000c37b8747256a0b94718899318aa200ca4689a5176a05dc16f829f10e501de00080350006182c03b824f1006269c58e8cbb2aae021601a801301d601b60368b2280e300042c087270bda0e14025894921ea0674255807101b2283a03bc02f0b02000c393845b06121edc3b18a79244101c651a93f5001d01be0d783d3028501b644e816d1006269c63e8d1b134a31bc4918af7078a2c4c588802708ee1e7c3d6812080230004393906517e201d41dc8010806b0004001802f002a160440189a7197601b4044804d017601bc3b6881b0c260046000872720ca2fc403a81c9002200d402e8361146a003c182816280df0004393906517e201d49f48591039236ac8788211067e04fc0d7818280db0004001802f002a00d440189a719760c74008824f12e6227430983bd0072013402e805f8e4e28d46d58f9703fe0c141858075001e14e480b405d8386088201cc001194602dc6a640118e4e004201ac0011a1e00d2017c0b9005e086c01c802f00061c9c25892b500ba45d438b87a3044a200c4d28c6f176a523425f8b0c80bb37f47104039849a00be00080030e4e01b400a8803134e26944d78cbb18de2ed46b28cef22ce03ac017803900be0224037807100ba2dcc5f98b4880e30c645ac8b4d2b562d4c5d4921310ae252a037c7270f6e1ab43c0919d003a369426987ec80bf200c4d3805f00ba2dcc5be8b49057619f2036c00100061c9c05f80150b0a200c4d389a5135e32ec4918c6f176a35946779167005e00e402f80f7063201745f0923316e62df420091cb00da25cc1278b8b0c36207435f808d073e15bc3a987570a961baa036c803134a2ed403682250f6e1c5424991ec80bf200c4d28bb518de269c65d8b59169a2d3c4aa851b1fe64e0c8e58403258615bc21a4039957e2acc6c68aae805f0a4458640038172000a00fd433000100360488b03001300f444240038006003402a4003801a2c8c0068b1b0006004c16780088007004c006800304e2006600087810ec20e2410893db2a2e1bba004c801134a31bc4d68bed134e248c65d8c7d00121a44009800d00322c74a6292050f4a1b1443191e10cbe2c4480682dd0d1e1b94a88892b0bd613ec3a84019801a20044d689a517da31bca628b1d0d8a218c8f08467040d00260068b23001a000c0098b1b0b9220044d389a5197631bca34948d23c21db43d18009163a02a43b14009801a000c0098b1b10022694637948d0f46269c65d94690eda17248f087330012025458e40098002003458d80031aa611c440089af19de459c57b8b17163a2c4430b8008801b00040068171024a06ec00186812312049a006c001001a2c3450c8b8500061b443408adb0632004c00c801f16b220144d383f7219e2cdc0148b8a803f2b6c1178319143202ac59b8051100626b44d288c31b2e2fb45da8bdd00da0ffc20080ed005e2afc00f93fc805f00040e583810bae04ca00fc3df01de010c155887f0472153c2a284ce80332d24117831914322dcc16395391c363ba41e383c5003255ec4784019900226b45f682d32c4a0214a51400d8002000c34080eb001a20044d389a5197631bc5da802f0d22009404c801300be0b3c373801f00321e04038806f00724f6c1c44019800234e41c4801927b6539c24485310a6e1d8403b820c803f009c00f8ba9011a1eb423b4099801a20044d2802f18de000c26080290b022ea43d181f302c61db469c83051dd207241dc8fd7025a0aca017c00101d620044d28c6f00061a040068ba90f4600dc3d2802f003e1e043b08763071a0e2400993db051e00e2017c00101d620044d28c6f006e26bc67780030d020034399801522ce00bc3c086ef00f308441c44067878a14b409e88f080bf2d042a98e7c8073539c0f78488805f20044d28c6f1d0e2ed44d38cbb05fa472c7f98ea50dd6228c46582d3007226945da89a711ea32ec9de818f0632100c03383a9227208c2006c00301d62004009800115fa085458089ad17da27a4582868115863d4c583802905f1000e001805500062c8c001800d1631000e00181bb024a00bc09740038002000c02f8b7516fa2c0c5a782d10632100ca9c8ad1061a017455a8063002a50749f4906d075e15fc328820c80bf00345c28b0d005f1af4548400d800600345828b51050e0c642018803173a269435f8340801b004c00186bd1002269c4d689a519ee31f465d88f517da31bc6a1803d1e0e119c006869101322bf403c8afa801b20044d28c6f135a2fb478389a719ee1af465d803d1a8631f4001802f00be003204cc025004e23541e380cb103d00dea40817a801b2d3403c8b3c8007000c0068b19000600345918003001a2c6c001800d15ee16cc40089a7135a269467b8cbb17da31bc6a1851b00be0092001c5b3024a05c4001802b8d2200aa006c5b3006e1a440068b7d160600ae40089a5004b100c18c8c6f176a00ac52a400d806e1a442c28025170a2d2450c8b0d0d7a03cc400824f0ef2269c4d68a1b1b2e0f3400680d1166e19ec55f804f1d22041c07d8ada804b))) (q (q (ReplayFast.packedGroup 6 0xe5404b90f51dde402414d89c9197651a4710876d0831005600080eb0006024c80f80150056072c0288bb9011e0da4024402b8126000c15180eb0ffe00ac5dc89a518de0dcc979409980ba28d2031c001061a1ca401d8063052612549f4857f1fd64dec51a81ad0419024e007800306d202241c4408f86e6049a044ccd70001003e0008003001e5564043808910f61cd423882171d3a2e52044c001010e0954aac407784aa0002033c37503bd00763de85b4801f000400781250376000c1b981270d02026c097400f80020074075800f00060da480f8bb9002a072c0288049806e4dcc22183bd27d20ff41c1857f1c4a367201bc00100c60c1418580b1035e02a4921820c803b0004340830d001e000c1b480371eda012403385810e8200743ff406f80024fa469f8d4d2a260bd420d40678002003c34080370092000c7b6830d01d60da402787ff0246269c4d68cf719762fb440e83bd1a9a03fc0e19513084a275c17a809f032207c47b786dd29350126000830d0eda13540278123020e0f4c078403780021a0418680eb001e000c1b4801500c60a4c24a83fd077a0f949f483af0afe083432883d3084a03c4a5a8e3112422e145868b59166e56e45c5401d934e269465d8c6f103a0ef43fa8f110879003e075800f00921b44001901f0ffe269c65d802b135e25745dc810d054626946378ff3239600dc7438ea50fa2028c5d487a30026006400e404980062ee480f83730091003e00080eb048e1a040078049170a2c3404d8b7c8093000400a87ff134a31bc4d68bed1b2e04340248b6b16d208a45a68b2b03463c1c61b85510399003e001800f06ea2a9a024c001134a31bc01b8ea5135e25744d388f5197633dc08680151a8601248e58e871fe61f44051880f06322502024c0032bb22bf457c8d9d06a63df200ec9a718fa346c4d28c6f1976472c7f980490caa56ac00e4049934a31bc20f88330c2e3842015c373159d007640d8067103d003e3ff8f6d134e26b44d28bed18de003c1ba8ab2801f0dd47f98cbb23962adc4ee8ab51d4a07aa001c0b900050036000871d005a00ac47184e3042234e43ca89e680070034001800f003a07dc0b88125045a0c6440089a7134a23d46378bb519c62ea49618879210a193445385050e9e3222010c0f5025d003e0068171001a04bc40089a5176a31bc09280030dee0c649878048801b00040068021002601ba002c00100b634e40e483e50e3a02540d784e3000a00b402880a900ba0d84007830508820ff41218651100626946378d65106e000438e84e3005600b40288095035e00145ac805b1a720f940e480a904861944ad0405b8e3a1bb4a73805a80570004016871d00560b9a002c02d0e3a0f346e9808900b608740028d3880df000c38e84e30711016e38e86ed012a02941e981c300de2fe403a4059812220044d38c7d1c3611942d2402d80021c744ea402b847e024c1bc81290a21009e0008a9527d21c7404a807501ca3e0c047401d8e3a02543568a790361003605c801d004200340098c95004b093c67b8b1d161e2c642c58b10801b004c010802b003a016440089a719ee026465d800d049e20741e283c7077a36144d28bb518de000c06e861300a21bdc03b86910092009401380a900b61b9401640a980020e040a981cb060a0c2c1b0843f001e06a41e9812b041a037ca5d402b8006008400e80131002269c65d8cf7001a16cc04c80dd005601da04cc67b200502266e980c10afe14bc35b81c31b5501de1278801134e32ec40e83c5078e33dc6c289a518de0b1ca398605056e1afc709807680b30004001872906fe091c009801d049e008437b8801134e33dc65d800d103a0ef41e383c500b212546a680ff009e070ca89822280b302441278801134e32ec40e8cf71b0a3ba415b82c728e6181452e846d00b1016e00e824f1dd2000c37b80490132022402d4099878a00741278801134e33dc6c289a5176a31bc0b680030dee01240448e9b004a3fd43d587ad0c363efa044c3c51002269463789a719ee05b435f8077808238ec7f9802d827a14b2006c24f1b0a25cc40e816d160e2c0c35f8e3b0019007600080b90042000c03b80891002269c65d8013005a03ac00e876d1c6220741dc83bd01322c8c0f68169057e062c32886b4813300041dc81c701be060c1a483ef2ace303a00ec0eb00060224010801c805b00b4a3440898006008439480eb0581021639482c080ef02e43a380eb00260214044876d1c6201dc0ac8021100a269c63e8d1b135e33bc4d28d65176a32ec67b881d1036184c04c8b0d16fa2d2459b8adb157e2d641e28eb31c26010c74c818d022d02660108169100a0afc3288115134a35945da8c6f00061bdc0248290811303ac0108003010a00763db87610ec647cc00e871a810b0004010800306fe1ca41868ca127d2021471887870112013ca1e90f514f2303c1c880da811300046af8209071102163db84da80ef4eb4000404986320122036c453000100d6000931d071100be00a8000804302e401a80210eda200c4d38cbb103600bc0428b1c805f00d4001802f100626945da85c90e4e4ad44088176805f00040178581006a004c0018021051a17b403b876d00da34e41a181c701be0ee444e83bd03063e0c00240779c62071c1dc86ba8043000401a80030026022403b81ed005e) (ReplayFast.packedGroup 6 0x254009800301d600b40258023001e20044d78cef22ce26946b28c6f135a230c4d38cbb18fa00bc5a68b6d15662b3c59e8c3701ee33644b095110b760b344a3852d092622a440e8a611b9a4b5c11280c30e2a0e1c0508f67012d00be0078801134a3594062802f021e19547d1402f82e6003c40089af19de00248b389a71976000c1ce8b39046e39943b687771e26117c02c402380120054011800f0006004c01781ed00ca0e22018c031162100be0f383888047008c00a402180da0e2200ac01501062c8c0108800804b030c05b4021934a31bc4d68bed134e2c6c58e94e90d8a0b8a00ac801135e33bc4d28d65176a0024007800300fa020c010916701d600545c28adb17162d641178053016500564008009000601f400a8083001e26bc677802122ce03ac2cc80250d22012c4d28d6518de269c65d8c7d007e2b4c5bf8b510dca544466c828701ee3a641668651115214b453082a125ae04740d780c30086090c02b802f039210e469c83ba807f269463789ad17da269c18789a51aca2ed456a8b53045e3a640e78831030d00964d68bed004a26946b2803f170a2e2c5ac89fb016500fe2cc89ad17da031408793cb2c710056004800300fa020c0098014804b39fc5b94021935a2fb40078abf156e46ec55c40098172002402a8049008200843488009057207dc0078013038a04bc0128067024e20144d389af19ee286c6778e4105aa03ac63e800f03be07140fe815f042600fc0348167019e4b5a024c0410047008c0014041801206ec04181f702e209dc004812f0d7a05c403589a7135a26945f68c6f1dd64dd2010c009004100f61418e98804b000c025800f0e52029400f830d03fe02f4a48830701261f047f5402380960e2414c8e8f1f4e0fbc3b582ae8013020c12792c70046003ca5b89a7197633dc041824f00122c62011c00f0026009401e804d0046093c96387ff134e32ec4b9816d0c2633dc6c289ad1186000c1ce80490d220ed4020861f011a0ab4158805f04ce2ad4568901d165901260098025049e4b1c02487fe807b008c12792c70ffe269c65d897302da33dc6c2800300960e74394801f0d2e022430f808d054254a40a780b5146a1c4407e87130966275c05140238172008a00ac00f002a2d2407c8b408047020c011800f203e20144d68bed04ca20144d38cf71a8632ec7b7824f00060e7477492c7007a38ec0b6808c8047020c7b7824f0046003c009801f0069008e123800f296e021c4d38ee9163232ec40e816d19ee1b7401e8e3b0046076c67c40018276000205bc0cd000102ae0918000814b067c000409181220f72051d2d3000102867c18000813f1a04000409d82a6000204dc1470001025e1d18000807700ec000409385f60002011c0910045023e7778000811b02444424085a7d20002032c065000101f6636800080f30f9400040779756000203ac091040101c61a5800080af0d14000404b87a20002015c3e30001007e1bf8000802f0e04000400f81720004001800f002e01e400087811a720f6c0a480df1f06493a00bc02b001e007c00b80eb00261ffc4d38c7d1a36015a00fc001070a007a015c00f000601ec000873317e241949a780750292037c7c19528801f00ac00780172ab2200c4d38cbb19ee000c03d824f113a093c00b8b19002e00260048b1c8093269c67b8cbb103651cca3c800981221afc40d816d00060e749968e3b001100c60808b16801f003c015c01700a9003e015800f0002000c03d824f04aa1a441238017258e1ffc4d38cf7197636144b980411632024430f92c702da038413384690b360284158803125a901066c28b3f058a0102007c0030056005c0078b23049e01247b78741009617b42c084f708be252424987ff134e33dc36d8b7528d6319a007c0010e820e140258eef132601d402480eb008a003c03e402b80e201dc0418003073a1ffc4d38cf7197600aa03dc3890002011403d4071802e01c43ff89a7197626ac041c001000601141c4807b85323a3c9a78785013901c6000801702622c4200bc001002e000c25d8388805f26b45f68b37158e2cbc7a98b30804304bc069806a802f0084038808f0002000c03883811c320f440178051002e01ea038c00100060e041e8849500e2020c09780d30ffd020e000800307a200ec70c8381092a01ee3ff8083134d0086000800307020f440108155010a04bc01780511006269400b807a810b000400180211c320e041e8802f00a220144d38083002f072c0a99561087e104400b8036810732ec67b8003073a0094015c091049e25cc1bb8d8528e618140b694790d7e00f47358884804300040018e1907020f4401d849500e200ac010407180020c341e88cad08263e7a015c0030d2e091c01280911006269c65d8cf706ee093c4b98d7b28e6188430f8ba701c10096000800307a2011409a40038172000a00acac906fa2ab2007c3af079e0e4c10e4003800600540078b2300560094aac808700920212012c0010006556404380490e5201541b480d500ee19e401289c901065232024c0010e52264c0388e31011900ae00a8b230b92003c10580010056000caac808706d219e402487a31b2901260008729093e3cc406c8049043e5342024c72900921fd43f6830901aa055a024c2cb0b0500ae00080032ab21ca402a808706d20c04098883d0096)) (q (ReplayFast.packedGroup 5 0x75430b80b9015a043400b803b01d605bc12d80910a2625142cf85b70186124c002804b00e21c5c0f492a4800b000c0048617015e09240ad8d8c800302e400181ab000603ac0098015000202b40a5809f03ba002c00c81a700e6000c362804b02de001c0ea822f000a060424e8cab089e0d6493840058096041404080050041006603d80148017000c00a80ad00f6002a00ac0030356000c0a58015034e02b4057824920a1005600180150f46004c000809f03ba02bc075816f015a052c00c8029030212748e04019801e0024001816f02ca075412d86171ce2024479489450e6638240c04015802600640004007800600240b286171cca35e44df83fd130243fa000c0030356000c004800f0296051435e80ad002a004c0b2800100f6069c039800b004607747a9897117da33dc4918a1b139a4e1470287510ea607d4234827b000e028c49583fd0a2e20ea011c04b003e090401a40018006004c00a814b028a1af405680af0492100c01181dd045e00940b78cf91da23af44b8800b06d20dc43828001029a12740e88180804b000c0a5822f028a100c0b28025034e01cc0058f53173225c41b4837119ee05342c5803303010096001814508061af4068814d140e23b45f68e4f0f4600940c0823d24d100962c080d72afe06ba011c003015a02bc20182490296051435e82470046069c039800b004a05bc4cd897f1396094c0ec90eb0ea2258c13e828104fe197446788b3120a01d497886e0804b000c01180730492004c00a814b028a1af40ca83cd19463aec1d7806e8047000c00f824900260054348814b028a1af4056800101d605bc4cd89cb04a633e448e894312e2008c0a6805d01ee1ef427e8ca3093a0602011c003048e043401d8181093a04e47838c3703690056007800300120514056814b03aa005400981650c2e008c42881928047000c0258023008a03ac03b89f102dd008e00180090296069c039800b12e647844df83fd13020ecc13d80c8802b000c075825b026d003e00181bc8013000c0cc400583920182001c0b9001200140098003001e019c40289a51aca015400781df01d6005401e815e8007001402a800f000a019c40289ad17da05c4004800300fa01ec1254015801e022c0014005800a002400a800f010d0056001800f00fa407a002c0051646001400480eb004620044d78cef134a269c65d8c7d002600c4348800f22ce31bc5888b1d15522c4c66c9511050e0b344a388a9103a29841de802525ad001600a8009004620044d3802f004e2d24007871d17e600145b94027802a009c004402f8026008c00a8009001e00bc002c011000900be00a80090e3a) (q (ReplayFast.packedGroup 4 0x2400685c50b0214441444009800602b4001801301d605bc0038001000a00b40ee871d012a06bc004805100b634e403c81c90152090c0a6805d0ca21c2c03f80ae8013001c002800101360042003c0b90006003c004801302ca075430b8001000a1c7405680eb02de096c5f980911e52250c4ac8f5f0f3e17f42db930301d21ea41754005800606ac0018009001e02e405681450026059400080050d2203ac0b78007029a03dc0058181047a013c00a81dd002e01ec02381a7048a06942c583030c3e258c4b58d65124a48c400d928c802f000c0078009002605941b88043018e02bc1248403295a4d6c47488ed10b231f46cb892d1d664a3200ac01300021ca400f830d0156023c3fa81af0131002e0018007029a004c075816f000a02e40568001063a091400581dd009a0dc402f8081015e0924053400b800a000418e800701d6004c01c8ca309aa00ac51a8dd700b9001e004800301d600140098001002e018c0038051006e02740258079010a09242bf83af041a0f4c078801d048a0c0a003c0170b0238340e88bfb016100160018009001e02e4056801302ca075430b8005047a03ac12d859d1ebe0242002c0030012003c009816503aa185c05c80ad028a00140a680eb02de096c74c894501210016001800f00120004393801302ca) (ReplayFast.packedGroup 0 0x303560004002871d000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458208 : (runProg 6 (evenMask 217) (s2458208,get4 s2458208 0) p2458208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h45 h52 h58 h59 h61 h64 h91 h105 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z866,Z3923,Z866,Z866⟩,(R u27 Z1546 27),Z2306⟩,⟨⟨(R u7 Z296 7),Z3386,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1022,Z3996,Z1022,Z1022⟩,Z1730,Z2425⟩,⟨⟨Z504,Z3611,Z504,Z504⟩,⟨Z1194,Z4082,Z1194,Z1194⟩,Z1881,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z679 70),Z3806,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1413,Z4155,Z1413,Z1413⟩,(R u120 Z2054 120),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3183 u58 58) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3942,Z896,Z896⟩,(R Z1583 u91 91),Z2348⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3441,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4014,Z1057,Z1057⟩,Z1763,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z554,Z3654,Z554,Z554⟩,⟨(R u57 Z1235 57),(R Z4100 u32 32),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1921 6),Z2676⟩,⟨⟨(R u71 Z721 71),Z3841,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1450 u61 61),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2804⟩⟩,⟨⟨⟨Z141,(R (R (R Z3259 u123 123) u125 125) u128 128),Z141,Z141⟩,⟨(R Z948 u91 91),Z3960,(R Z948 u91 91),(R Z948 u91 91)⟩,(R Z1637 u128 128),Z2371⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3510,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1097 70),Z4032,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1799,(R u57 Z2496 57)⟩,⟨⟨Z609,Z3716,Z609,Z609⟩,⟨Z1312,Z4117,Z1312,Z1312⟩,(R u7 Z1965 7),(R u120 Z2692 120)⟩,⟨⟨Z772,Z3878,Z772,Z772⟩,Z1487,(R u105 Z2197 105),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3335,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z982,Z3978,Z982,Z982⟩,Z1695,(R Z2404 u45 45)⟩,⟨⟨Z460,Z3568,Z460,Z460⟩,⟨(R u7 Z1130 7),Z4051,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1834,(R Z2566 u58 58)⟩,⟨⟨(R u6 Z642 6),Z3773,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R u27 Z1345 27) u59 59),(R Z4135 u45 45),(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u71 Z2002 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3905,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,Z2261,(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3098,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z3927,Z873,Z873⟩,(R u27 Z1552 27),(R u105 Z2313 105)⟩,⟨⟨(R u71 Z302 71),Z3410,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z4000,Z1032,Z1032⟩,Z1741,Z2431⟩,⟨⟨(R Z524 u91 91),Z3623,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u120 Z1202 120),Z4087,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1890,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3817,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1417,Z4160,Z1417,Z1417⟩,(R u121 (R u105 Z2098 105) 121),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3946,Z902,Z902⟩,Z1615,Z2357⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3469,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),(R Z4019 u32 32),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1774,Z2472⟩,⟨⟨Z569,Z3663,Z569,Z569⟩,⟨Z1277,(R Z4104 u45 45),Z1277,Z1277⟩,(R u70 Z1935 70),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z729 71),Z3860,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1454 u61 61),(R u105 Z2145 105),Z2819⟩⟩,⟨⟨⟨Z164,Z3317,Z164,Z164⟩,⟨Z953,Z3964,Z953,Z953⟩,(R u1 Z1647 1),Z2377⟩,⟨⟨Z428,Z3517,Z428,Z428⟩,⟨(R u70 Z1103 70),Z4037,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2503 57)⟩,⟨⟨Z616,Z3722,Z616,Z616⟩,⟨(R (R Z1320 u89 89) u122 122),Z4122,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1973 7),Z2701⟩,⟨⟨Z781,Z3882,Z781,Z781⟩,Z1499,(R u105 Z2211 105),Z2843⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3351,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z993,Z3982,Z993,Z993⟩,Z1701,Z2411⟩,⟨⟨Z471,Z3574,Z471,Z471⟩,⟨(R u71 Z1146 71),Z4055,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1842,Z2583⟩,⟨⟨(R u6 Z650 6),Z3780,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1375,Z4140,Z1375,Z1375⟩,Z2011,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3911,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1522,Z2265,(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3102 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z3933,Z880,Z880⟩,Z1563,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z310 71),Z3417,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z4004,Z1039,Z1039⟩,Z1745,Z2435⟩,⟨⟨Z529,Z3635,Z529,Z529⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4091 u32 32),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R Z1901 u69 69),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z700 7),Z3823,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1421,Z4167,Z1421,Z1421⟩,(R u121 (R u105 Z2106 105) 121),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3231,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z913 27),Z3952,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1621,Z2361⟩,⟨⟨(R u1 Z373 1),Z3477,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),(R Z4023 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1780,(R Z2482 u128 128)⟩,⟨⟨Z577,Z3691,Z577,Z577⟩,⟨(R Z1291 u58 58),Z4108,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1944 70),(R u120 Z2684 120)⟩,⟨⟨Z739,Z3864,Z739,Z739⟩,Z1468,(R Z2169 u122 122),Z2824⟩⟩,⟨⟨⟨Z190,Z3321,Z190,Z190⟩,⟨Z972,Z3968,Z972,Z972⟩,(R Z1661 u41 41),Z2382⟩,⟨⟨Z437,Z3524,Z437,Z437⟩,⟨(R u7 Z1116 7),Z4041,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1825 u44 44) u52 52),Z2541⟩,⟨⟨Z625,Z3754,Z625,Z625⟩,⟨(R u27 Z1327 27),Z4126,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u7 Z1978 7),(R Z2721 u61 61)⟩,⟨⟨Z790,Z3896,Z790,Z790⟩,Z1508,Z2253,Z2847⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3373,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z3988,Z999,Z999⟩,Z1710,Z2415⟩,⟨⟨Z478,Z3579,Z478,Z478⟩,⟨(R u71 Z1153 71),Z4060,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1848,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3786,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1383 27),Z4145,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R Z2035 u56 56),Z2759⟩,⟨⟨Z845,Z3915,Z845,Z845⟩,Z1528,Z2269,(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3178,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z3937,Z889,Z889⟩,Z1575,Z2342⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3433,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z4010,Z1048,Z1048⟩,Z1751,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3645,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4095 u32 32),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1914 6),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3835,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1425 u91 91),Z2117,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z3956,Z928,Z928⟩,Z1630,Z2366⟩,⟨⟨(R Z391 u41 41),Z3500,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u70 Z1089 70),Z4027,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1794,(R Z2486 u128 128)⟩,⟨⟨(R Z601 u5 5),Z3710,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1295 u58 58),Z4113,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1950 70),Z2688⟩,⟨⟨(R Z763 u32 32),Z3874,(R Z763 u32 32),(R Z763 u32 32)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3327,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z976 u52 52),Z3974,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1679 65),Z2390⟩,⟨⟨Z450,Z3550,Z450,Z450⟩,⟨(R u7 Z1124 7),Z4046,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1829,Z2560⟩,⟨⟨Z633,Z3759,Z633,Z633⟩,⟨(R u27 Z1334 27),Z4131,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u71 Z1994 71),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3901,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2257,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3380,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z3992,Z1003,Z1003⟩,Z1720,Z2420⟩,⟨⟨(R u27 Z490 27),Z3596,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1163,Z4078,Z1163,Z1163⟩,Z1852,Z2606⟩,⟨⟨(R u70 Z673 70),Z3792,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1390,Z4150,Z1390,Z1390⟩,(R u120 Z2045 120),Z2770⟩,⟨⟨Z856,Z3919,Z856,Z856⟩,Z1532,Z2273,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z3924,Z868,Z868⟩,(R u27 Z1547 27),(R u105 Z2307 105)⟩,⟨⟨(R u7 Z297 7),Z3388,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),(R Z3997 u45 45),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,Z2427⟩,⟨⟨Z507,Z3613,Z507,Z507⟩,⟨(R u120 Z1196 120),Z4083,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1883,(R Z2617 u52 52)⟩,⟨⟨Z682,Z3810,Z682,Z682⟩,⟨Z1414,Z4156,Z1414,Z1414⟩,Z2059,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3204,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z3943,Z897,Z897⟩,(R Z1585 u91 91),(R Z2351 u45 45)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3443,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z4015,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1768,Z2466⟩,⟨⟨Z557,Z3656,Z557,Z557⟩,⟨Z1269,(R Z4101 u32 32),Z1269,Z1269⟩,(R u6 Z1923 6),Z2677⟩,⟨⟨(R u71 Z723 71),Z3854,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1451 u61 61),(R (R Z2142 u41 41) u58 58),Z2806⟩⟩,⟨⟨⟨Z161,(R (R (R Z3260 u123 123) u125 125) u128 128),Z161,Z161⟩,⟨(R Z949 u91 91),(R Z3961 u45 45),(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1638 u128 128),Z2372⟩,⟨⟨Z421,Z3512,Z421,Z421⟩,⟨(R u70 Z1099 70),Z4034,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1800,(R u57 Z2497 57)⟩,⟨⟨Z610,Z3718,Z610,Z610⟩,⟨(R (R Z1317 u89 89) u122 122),Z4118,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1967 7),Z2693⟩,⟨⟨Z775,Z3879,Z775,Z775⟩,Z1488,Z2201,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3337,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z988,Z3979,Z988,Z988⟩,Z1696,(R Z2406 u45 45)⟩,⟨⟨Z463,Z3569,Z463,Z463⟩,⟨(R u71 Z1139 71),Z4052,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1836,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z644 6),Z3775,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u27 Z1346 27) u59 59),(R Z4137 u45 45),(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u71 Z2003 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z809 1),Z3906,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1518,Z2262,(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z3928,Z875,Z875⟩,(R u27 Z1553 27),(R u105 Z2315 105)⟩,⟨⟨(R u71 Z303 71),Z3412,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z4001,Z1034,Z1034⟩,Z1742,Z2432⟩,⟨⟨(R Z526 u91 91),Z3629,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u120 Z1204 120),Z4088,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1892,Z2627⟩,⟨⟨(R u7 Z694 7),Z3818,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1418,Z4161,Z1418,Z1418⟩,(R u121 (R u105 Z2100 105) 121),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z903 27),Z3947,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1616,Z2358⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3470,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4020,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1775,Z2474⟩,⟨⟨Z574,Z3670,Z574,Z574⟩,⟨Z1280,Z4105,Z1280,Z1280⟩,(R u70 Z1938 70),Z2681⟩,⟨⟨(R u71 Z730 71),Z3861,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,(R u105 Z2147 105),Z2820⟩⟩,⟨⟨⟨Z187,Z3318,Z187,Z187⟩,⟨Z954,Z3965,Z954,Z954⟩,(R u1 Z1650 1),Z2378⟩,⟨⟨Z431,Z3519,Z431,Z431⟩,⟨Z1105,Z4038,Z1105,Z1105⟩,(R Z1821 u44 44),(R u57 Z2505 57)⟩,⟨⟨Z618,Z3724,Z618,Z618⟩,⟨(R Z1321 u122 122),(R Z4123 u45 45),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1974 7),Z2704⟩,⟨⟨Z784,Z3883,Z784,Z784⟩,Z1500,(R Z2221 u123 123),Z2844⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3352,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z994,Z3983,Z994,Z994⟩,Z1704,Z2412⟩,⟨⟨Z472,Z3575,Z472,Z472⟩,⟨(R u71 Z1148 71),Z4056,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1843,Z2586⟩,⟨⟨(R u6 Z651 6),Z3782,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1377 27),Z4141,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2016,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3912,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1523,Z2266,(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3103 u123 123) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z3934,Z882,Z882⟩,Z1564,Z2329⟩,⟨⟨(R u71 Z311 71),Z3424,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4005,Z1041,Z1041⟩,Z1746,Z2437⟩,⟨⟨Z532,Z3641,Z532,Z532⟩,⟨(R u57 Z1223 57),(R Z4092 u32 32),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1903 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3824,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1422 u91 91),(R u121 (R u105 Z2107 105) 121),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z916 27),(R Z3953 u32 32),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1624,Z2362⟩,⟨⟨(R u1 Z376 1),Z3489,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z4024,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1784,Z2483⟩,⟨⟨Z578,Z3696,Z578,Z578⟩,⟨(R Z1292 u58 58),Z4110,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1946 70),(R u120 Z2685 120)⟩,⟨⟨Z746,Z3866,Z746,Z746⟩,(R (R Z1476 u89 89) u125 125),Z2170,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3323,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z973 u52 52),Z3969,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1670 65),Z2387⟩,⟨⟨Z440,Z3525,Z440,Z440⟩,⟨(R u7 Z1118 7),Z4042,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1826,Z2547⟩,⟨⟨(R Z627 u69 69),Z3756,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1328 27),Z4127,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u71 Z1988 71),(R Z2722 u61 61)⟩,⟨⟨Z791,Z3897,Z791,Z791⟩,Z1509,Z2254,Z2849⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3375,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,(R Z3989 u32 32),Z1000,Z1000⟩,Z1715,Z2416⟩,⟨⟨(R u27 Z480 27),Z3589,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1155 71),Z4061,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1849,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3787,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1384 27),Z4146,(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z2038,Z2760⟩,⟨⟨Z847,Z3916,Z847,Z847⟩,Z1529,Z2270,(R (R u120 Z2909 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z3938,Z892,Z892⟩,Z1576,Z2343⟩,⟨⟨Z315,Z3434,Z315,Z315⟩,⟨(R Z1051 u69 69),Z4011,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1752,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3651,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4096 u32 32),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u6 Z1915 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3837,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1426 u91 91),Z2135,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z3957,Z931,Z931⟩,Z1634,Z2367⟩,⟨⟨(R u65 Z396 65),Z3501,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4029,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1795,(R Z2487 u128 128)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3712,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1306,(R Z4114 u45 45),Z1306,Z1306⟩,(R u70 Z1951 70),Z2689⟩,⟨⟨Z768,Z3875,Z768,Z768⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3328,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u52 52),Z3975,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u105 (R u65 Z1681 65) 105),Z2392⟩,⟨⟨Z453,Z3563,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4047,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1830,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z635 6),Z3760,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1336 27),(R Z4132 u45 45),(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u71 Z1997 71),Z2729⟩,⟨⟨(R u1 Z800 1),Z3902,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1513,Z2258,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3382,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z3993,Z1004,Z1004⟩,Z1722,Z2421⟩,⟨⟨(R u27 Z493 27),Z3598,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4079,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R (R Z1874 u5 5) u45 45),Z2607⟩,⟨⟨(R u70 Z674 70),Z3801,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1391,Z4151,Z1391,Z1391⟩,Z2048,Z2771⟩,⟨⟨Z858,Z3920,Z858,Z858⟩,Z1533,Z2274,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z870,Z3925,Z870,Z870⟩,Z1549,(R u105 Z2309 105)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3390,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),(R Z3998 u45 45),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1733,Z2429⟩,⟨⟨Z513,Z3620,Z513,Z513⟩,⟨(R u120 Z1198 120),Z4084,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1884,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z686,Z3811,Z686,Z686⟩,⟨Z1415,Z4157,Z1415,Z1415⟩,(R u121 (R u105 Z2093 105) 121),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3944,Z898,Z898⟩,(R Z1586 u91 91),(R Z2353 u45 45)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3445,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z4016,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1769,Z2468⟩,⟨⟨Z560,Z3658,Z560,Z560⟩,⟨Z1274,Z4102,Z1274,Z1274⟩,(R u6 Z1924 6),(R u120 Z2678 120)⟩,⟨⟨(R u71 Z726 71),Z3858,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1452 u61 61),(R (R Z2143 u44 44) u58 58),Z2817⟩⟩,⟨⟨⟨Z162,(R (R Z3261 u125 125) u128 128),Z162,Z162⟩,⟨(R Z950 u91 91),(R Z3962 u45 45),(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1639 u128 128),Z2374⟩,⟨⟨Z424,Z3514,Z424,Z424⟩,⟨(R u70 Z1100 70),(R Z4035 u32 32),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1803,(R u57 Z2499 57)⟩,⟨⟨Z612,Z3719,Z612,Z612⟩,⟨(R (R Z1318 u89 89) u122 122),Z4120,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1968 7),Z2697⟩,⟨⟨Z777,Z3880,Z777,Z777⟩,Z1490,Z2205,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3339,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,Z3980,Z990,Z990⟩,Z1698,Z2409⟩,⟨⟨Z466,Z3570,Z466,Z466⟩,⟨(R u71 Z1142 71),Z4053,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1837,Z2579⟩,⟨⟨(R u6 Z647 6),Z3776,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R u27 Z1347 27) u59 59),(R Z4138 u45 45),(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u71 Z2004 71),(R Z2749 u113 113)⟩,⟨⟨(R u1 Z811 1),Z3907,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1519,Z2263,(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z3929,Z876,Z876⟩,(R Z1558 u32 32),Z2317⟩,⟨⟨(R u71 Z308 71),Z3413,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z4002,Z1035,Z1035⟩,Z1743,Z2433⟩,⟨⟨Z527,Z3632,Z527,Z527⟩,⟨(R u120 Z1207 120),Z4089,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1895,Z2630⟩,⟨⟨(R u7 Z695 7),Z3820,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1419,Z4165,Z1419,Z1419⟩,(R u121 (R u105 Z2102 105) 121),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3210 u122 122) u128 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3948,Z905,Z905⟩,Z1618,Z2359⟩,⟨⟨Z368,Z3471,Z368,Z368⟩,⟨(R u6 Z1071 6),Z4021,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1777,Z2476⟩,⟨⟨Z575,Z3689,Z575,Z575⟩,⟨Z1281,Z4106,Z1281,Z1281⟩,(R u70 Z1940 70),Z2682⟩,⟨⟨(R u71 Z732 71),Z3862,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,Z2156,Z2821⟩⟩,⟨⟨⟨Z188,Z3319,Z188,Z188⟩,⟨Z959,Z3966,Z959,Z959⟩,(R u1 Z1653 1),Z2380⟩,⟨⟨Z433,Z3521,Z433,Z433⟩,⟨Z1110,(R Z4039 u45 45),Z1110,Z1110⟩,(R (R Z1823 u44 44) u52 52),(R u57 Z2506 57)⟩,⟨⟨Z619,Z3746,Z619,Z619⟩,⟨(R u27 Z1323 27),Z4124,(R u27 Z1323 27),(R u27 Z1323 27)⟩,(R u7 Z1976 7),Z2707⟩,⟨⟨Z786,Z3884,Z786,Z786⟩,(R Z1502 u32 32),Z2250,Z2845⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3353,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z995,Z3984,Z995,Z995⟩,Z1705,Z2413⟩,⟨⟨Z474,Z3577,Z474,Z474⟩,⟨(R u71 Z1150 71),Z4057,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1846,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3783,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1378 27),Z4142,(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2022,Z2753⟩,⟨⟨(R u65 Z830 65),(R Z3913 u32 32),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,Z2267,(R (R u120 Z2906 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3104 u122 122) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z3935,Z884,Z884⟩,Z1569,Z2340⟩,⟨⟨(R u71 Z312 71),Z3425,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4006,Z1043,Z1043⟩,Z1748,Z2439⟩,⟨⟨Z538,Z3642,Z538,Z538⟩,⟨(R u57 Z1225 57),(R (R Z4093 u32 32) u45 45),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1905,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z703 7),Z3830,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1423 u91 91),(R u121 (R u105 Z2109 105) 121),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,(R Z3954 u32 32),Z921,Z921⟩,Z1625,Z2363⟩,⟨⟨(R u1 Z379 1),Z3491,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z4025,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1786,(R Z2484 u128 128)⟩,⟨⟨Z579,Z3707,Z579,Z579⟩,⟨(R Z1293 u58 58),Z4111,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1947 70),(R u120 Z2686 120)⟩,⟨⟨Z752,Z3868,Z752,Z752⟩,(R (R Z1477 u89 89) u125 125),Z2188,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3324,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z974 u52 52),Z3970,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u65 Z1673 65),Z2388⟩,⟨⟨Z442,Z3545,Z442,Z442⟩,⟨(R u7 Z1120 7),Z4043,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1827,Z2548⟩,⟨⟨(R Z628 u69 69),Z3757,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1330 27),Z4129,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u71 Z1991 71),(R Z2724 u61 61)⟩,⟨⟨Z792,Z3898,Z792,Z792⟩,Z1510,Z2255,Z2850⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3376,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,(R Z3990 u32 32),Z1001,Z1001⟩,Z1716,Z2418⟩,⟨⟨Z481,Z3591,Z481,Z481⟩,⟨(R u71 Z1156 71),Z4062,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1850,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3789,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1385 27),Z4147,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u120 Z2040 120),Z2761⟩,⟨⟨Z849,Z3917,Z849,Z849⟩,Z1530,Z2271,(R (R u120 Z2910 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z3180 u58 58) u61 61) u64 64),Z35,Z35⟩,⟨Z894,Z3940,Z894,Z894⟩,(R Z1581 u91 91),Z2345⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3437,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z4012,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1754,(R Z2459 u64 64)⟩,⟨⟨(R Z552 u44 44),Z3652,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4097 u32 32),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u6 Z1918 6),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z717 71),Z3839,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3257,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3958,Z937,Z937⟩,(R Z1635 u128 128),Z2368⟩,⟨⟨(R u65 Z399 65),Z3508,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z4030,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1796,(R u57 Z2490 57)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3713,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨Z1307,Z4115,Z1307,Z1307⟩,Z1952,(R u120 Z2690 120)⟩,⟨⟨Z769,Z3876,Z769,Z769⟩,Z1481,(R (R Z2195 u44 44) u59 59),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3331,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z3976,Z978,Z978⟩,(R u105 (R u65 Z1684 65) 105),Z2399⟩,⟨⟨Z457,Z3564,Z457,Z457⟩,⟨(R u7 Z1127 7),Z4049,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1831,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z638 6),Z3762,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1339 27),(R Z4133 u45 45),(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z1999 71),Z2730⟩,⟨⟨(R u1 Z802 1),Z3903,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,Z2259,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3384,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1013,Z3994,Z1013,Z1013⟩,Z1725,Z2422⟩,⟨⟨Z496,Z3602,Z496,Z496⟩,⟨Z1191,Z4080,Z1191,Z1191⟩,(R (R Z1876 u5 5) u45 45),Z2613⟩,⟨⟨(R u70 Z676 70),Z3803,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1395,Z4152,Z1395,Z1395⟩,(R u120 Z2049 120),(R Z2776 u56 56)⟩,⟨⟨Z860,(R Z3921 u45 45),Z860,Z860⟩,Z1534,(R u105 Z2303 105),Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z3926,Z872,Z872⟩,Z1550,Z2311⟩,⟨⟨(R u71 Z301 71),Z3403,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1028 u5 5),Z3999,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1736,Z2430⟩,⟨⟨(R Z521 u91 91),Z3621,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1200,Z4085,Z1200,Z1200⟩,Z1886,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 Z688 7),Z3816,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1416,Z4159,Z1416,Z1416⟩,(R u121 (R u105 Z2096 105) 121),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z900 27),Z3945,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1614,Z2356⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3446,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z4018,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1773,Z2470⟩,⟨⟨Z566,Z3661,Z566,Z566⟩,⟨Z1275,Z4103,Z1275,Z1275⟩,(R u6 Z1925 6),(R u120 Z2679 120)⟩,⟨⟨(R u71 Z727 71),Z3859,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1453 u61 61),(R u105 Z2144 105),Z2818⟩⟩,⟨⟨⟨Z163,(R (R Z3263 u123 123) u125 125),Z163,Z163⟩,⟨Z951,Z3963,Z951,Z951⟩,(R u1 Z1644 1),Z2376⟩,⟨⟨Z425,Z3515,Z425,Z425⟩,⟨(R u70 Z1102 70),Z4036,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1806,(R u57 Z2502 57)⟩,⟨⟨Z613,Z3721,Z613,Z613⟩,⟨(R (R Z1319 u89 89) u122 122),Z4121,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1971 7),Z2700⟩,⟨⟨Z778,Z3881,Z778,Z778⟩,Z1491,(R u105 Z2207 105),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3341,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z992,Z3981,Z992,Z992⟩,Z1699,Z2410⟩,⟨⟨Z469,Z3572,Z469,Z469⟩,⟨(R u71 Z1144 71),(R Z4054 u45 45),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1839,Z2580⟩,⟨⟨(R u6 Z648 6),Z3778,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R u27 Z1348 27) u59 59),(R Z4139 u45 45),(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2005,(R Z2750 u125 125)⟩,⟨⟨Z814,Z3908,Z814,Z814⟩,Z1520,Z2264,(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3930,Z878,Z878⟩,Z1562,(R u105 Z2320 105)⟩,⟨⟨(R u71 Z309 71),Z3415,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z4003,Z1037,Z1037⟩,Z1744,Z2434⟩,⟨⟨Z528,Z3633,Z528,Z528⟩,⟨Z1210,(R Z4090 u32 32),Z1210,Z1210⟩,(R Z1900 u69 69),Z2639⟩,⟨⟨(R u7 Z697 7),Z3821,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1420,Z4166,Z1420,Z1420⟩,(R u121 (R u105 Z2104 105) 121),Z2787⟩⟩,⟨⟨⟨Z88,Z3211,Z88,Z88⟩,⟨(R u27 Z907 27),Z3951,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1619,Z2360⟩,⟨⟨(R u1 Z370 1),Z3472,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4022,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1778,Z2479⟩,⟨⟨Z576,Z3690,Z576,Z576⟩,⟨Z1286,Z4107,Z1286,Z1286⟩,(R u70 Z1941 70),Z2683⟩,⟨⟨Z735,Z3863,Z735,Z735⟩,Z1462,Z2158,Z2823⟩⟩,⟨⟨⟨Z189,Z3320,Z189,Z189⟩,⟨Z965,Z3967,Z965,Z965⟩,(R u1 Z1656 1),Z2381⟩,⟨⟨Z434,Z3522,Z434,Z434⟩,⟨(R u7 Z1113 7),Z4040,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1824 u44 44) u52 52),Z2511⟩,⟨⟨Z622,Z3749,Z622,Z622⟩,⟨(R u27 Z1325 27),Z4125,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u7 Z1977 7),Z2713⟩,⟨⟨Z787,Z3885,Z787,Z787⟩,(R Z1505 u32 32),Z2252,Z2846⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3372,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3987,Z998,Z998⟩,Z1707,Z2414⟩,⟨⟨(R u27 Z477 27),Z3578,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1152 71),Z4058,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1847,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3784,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1379 27),Z4144,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R Z2034 u56 56),Z2758⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3914 u32 32),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1526,Z2268,(R (R u120 Z2907 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z3936,Z886,Z886⟩,Z1570,Z2341⟩,⟨⟨(R u71 Z313 71),Z3432,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z4009,Z1045,Z1045⟩,Z1749,Z2450⟩,⟨⟨(R Z549 u44 44),Z3644,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1226 57),(R Z4094 u32 32),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1912 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3833,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1424 u91 91),(R u105 Z2112 105),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3955,Z925,Z925⟩,Z1627,Z2365⟩,⟨⟨(R u1 Z382 1),Z3495,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),Z4026,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1789,(R Z2485 u128 128)⟩,⟨⟨Z580,Z3708,Z580,Z580⟩,⟨(R Z1294 u58 58),Z4112,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1949 70),Z2687⟩,⟨⟨(R Z760 u32 32),Z3873,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1478 u125 125),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3325,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u52 52),Z3973,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u105 (R u65 Z1675 65) 105),Z2389⟩,⟨⟨Z443,Z3546,Z443,Z443⟩,⟨(R u7 Z1122 7),Z4045,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1828,Z2551⟩,⟨⟨(R Z631 u69 69),Z3758,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u27 Z1333 27),Z4130,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u71 Z1993 71),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3900,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,Z2256,Z2858⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3378,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z3991,Z1002,Z1002⟩,Z1718,Z2419⟩,⟨⟨(R u27 Z484 27),Z3593,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1158,(R Z4077 u32 32),Z1158,Z1158⟩,Z1851,Z2594⟩,⟨⟨(R u70 Z670 70),Z3791,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1389,Z4148,Z1389,Z1389⟩,(R u120 Z2043 120),Z2762⟩,⟨⟨Z854,Z3918,Z854,Z854⟩,Z1531,Z2272,(R (R u120 Z2911 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z3941,Z895,Z895⟩,(R Z1582 u91 91),Z2346⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3439,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1054 u69 69),Z4013,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1760,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3653,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1234 57),(R Z4099 u32 32),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1920 6),Z2675⟩,⟨⟨(R u71 Z720 71),Z3840,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z945 u91 91),Z3959,(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1636 u128 128),Z2369⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3509,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1095 70),Z4031,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1798,(R u57 Z2493 57)⟩,⟨⟨Z607,Z3715,Z607,Z607⟩,⟨Z1309,Z4116,Z1309,Z1309⟩,Z1958,(R u120 Z2691 120)⟩,⟨⟨Z771,Z3877,Z771,Z771⟩,Z1486,(R (R Z2196 u41 41) u59 59),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3333,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z3977,Z979,Z979⟩,Z1693,Z2401⟩,⟨⟨Z459,Z3566,Z459,Z459⟩,⟨(R u7 Z1129 7),(R Z4050 u32 32),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1833,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u6 Z641 6),Z3763,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u27 Z1344 27) u59 59),(R Z4134 u45 45),(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u71 Z2000 71),Z2736⟩,⟨⟨(R u1 Z804 1),Z3904,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,Z2260,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3385,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,Z3995,Z1019,Z1019⟩,Z1727,Z2424⟩,⟨⟨Z501,Z3610,Z501,Z501⟩,⟨(R u120 Z1193 120),(R Z4081 u45 45),(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1880,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z677 70),Z3805,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1412,Z4153,Z1412,Z1412⟩,(R u120 Z2051 120),(R Z2777 u56 56)⟩,⟨⟨Z863,(R Z3922 u45 45),Z863,Z863⟩,(R u27 Z1545 27),Z2304,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
