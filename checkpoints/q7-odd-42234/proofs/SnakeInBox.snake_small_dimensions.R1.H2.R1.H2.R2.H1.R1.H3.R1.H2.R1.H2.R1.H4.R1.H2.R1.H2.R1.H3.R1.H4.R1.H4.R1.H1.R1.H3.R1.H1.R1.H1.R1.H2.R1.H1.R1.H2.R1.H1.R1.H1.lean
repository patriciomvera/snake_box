import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s1847690 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3227941) (lf 548871) (lf 548871)) (node (lf 127004935774371) (lf 102266795671606) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117051) (lf 7181459523)) (node (node (lf 270353) (lf 3375461) (lf 270353) (lf 270353)) (node (lf 3288719403) (lf 125358956118106) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 136904835899561)) (node (node (lf 6789122479188201341064) (lf 1089608) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772698647) (lf 1712209) (lf 17114718415)) (node (node (lf 14966841503) (lf 589841) (lf 14966841503) (lf 14966841503)) (lf 103916399648923) (lf 12765570287955624935450) (lf 1720445434923434046))) (node (node (node (lf 172037) (lf 3424565) (lf 172037) (lf 172037)) (node (lf 89464347826477860678565896) (lf 12482953274) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371810785588751483038) (lf 13134568226422340206660)) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 139653278580836) (lf 12819226791) (lf 12819226791)) (lf 12175256455500821782594) (lf 130307900137643)) (node (node (lf 120407060603027) (lf 16644087928) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558581) (lf 14295916691) (lf 1071986469257216176)) (node (node (lf 2617548835) (lf 16912621692) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 68725718605909) (lf 70927023611969))) (node (node (node (lf 40134926082057) (lf 3277119) (lf 40134926082057) (lf 40134926082057)) (node (lf 102815948431523) (lf 128655746220096) (lf 102815948431523) (lf 102815948431523)) (lf 869299194305118368) (lf 61029808365639)) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 6241755205) (lf 68726792429613)) (node (node (lf 6241624093) (lf 12886007872) (lf 6241624093) (lf 6241624093)) (lf 35737953443865) (lf 117112082825364) (lf 16712130791)) (node (node (lf 55528088969251) (lf 136349643374616) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 995415378645057692) (lf 3482023))) (node (node (node (lf 1679517) (lf 3408215) (lf 1679517) (lf 1679517)) (node (lf 7315267629) (lf 14227865684) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 57731273498697)) (node (node (lf 100615582834835) (lf 1089543) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834789) (lf 5302214727) (lf 9298226494919463764140)) (node (node (lf 2080595991) (lf 16644104312) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 5839069209) (lf 1711438235534458972)) (node (node (lf 125905692598437) (lf 138549740404776) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244535) (lf 139652943790286) (lf 3326223)))) (node (node (node (node (lf 1204357) (lf 3408169) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 12214517814) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117039) (lf 15369789635)) (node (node (lf 1319057) (lf 3539301) (lf 1319057) (lf 1319057)) (node (lf 4228243499) (lf 138553095848026) (lf 4228243499) (lf 4228243499)) (lf 126457193447558) (lf 61030211084331)) (node (node (lf 828750302635278472) (lf 1089622) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437260579666835849238) (lf 1728595) (lf 140203773485263)) (node (node (lf 53328528793625) (lf 1187926) (lf 53328528793625) (lf 53328528793625)) (lf 105015911211163) (lf 122610379350219) (lf 140204310257855))) (node (node (node (lf 1220741) (lf 3359031) (lf 1220741) (lf 1220741)) (node (lf 8560081976655523119240) (lf 126456320278586) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356260913) (lf 13134568226422339960868)) (node (node (lf 14161240211) (lf 3391859) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 139653412798566) (lf 35737416622121) (lf 35737416622121)) (lf 120410282221763) (lf 1071986469458690250)) (node (node (lf 120409073901723) (lf 139271) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558569) (lf 1744981) (lf 811091)) (node (node (lf 6644129827) (lf 98966247473176) (lf 6644129827) (lf 6644129827)) (lf 68723839311917) (lf 68725987057741) (lf 70926620958785))) (node (node (node (lf 756683911430455428) (lf 3440961) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129204361715875) (lf 14227767368) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 13208364209916567371846)) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691405331) (lf 14832738507) (lf 15906726093)) (node (node (lf 14832345243) (lf 704519) (lf 14832345243) (lf 14832345243)) (lf 94300641436780481776779288) (lf 52232641470535) (lf 16577781943)) (node (node (lf 55528357437477) (lf 100066832859176) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472885) (lf 69825498701915) (lf 3227913))) (node (node (node (lf 647215) (lf 3440987) (lf 647215) (lf 647215)) (node (lf 11879686315) (lf 136353669906516) (lf 11879686315) (lf 11879686315)) (lf 97926090784102505085681668) (lf 57731273269289)) (node (node (lf 819738705199775878) (lf 10201636888) (lf 819738705199775878) (lf 819738705199775878)) (lf 11363446580124630417428) (lf 7449862223) (lf 61030076833839)) (node (node (lf 6375596055) (lf 17046757502) (lf 6375596055) (lf 6375596055)) (lf 136902151184537) (lf 6510256153) (lf 1711436585126035516)) (node (node (lf 8412526037914533249156) (lf 105565196386356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956063) (lf 6510338141) (lf 3195157)))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447494) (lf 126456051843126) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551866551) (lf 15504007331)) (node (node (lf 1543675923) (lf 3457383) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 15704342624) (lf 7449600047) (lf 7449600047)) (lf 4899512329) (lf 61030076801067)) (node (node (lf 50031738724379) (lf 1089632) (lf 50031738724379) (lf 50031738724379)) (lf 135802505322663) (lf 6107619411) (lf 16040960233)) (node (node (lf 87045020344130017658339344) (lf 1187936) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 855787295844155546) (lf 999920078253867210) (lf 140204243140798))) (node (node (node (lf 73735) (lf 3522871) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 139650460008506) (lf 1400875) (lf 1400875)) (lf 96718788228420168508112928) (lf 128108474179749)) (node (node (lf 46732801122323) (lf 3539315) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702697) (lf 138555109113976) (lf 11879702697) (lf 11879702697)) (lf 129207314800843) (lf 1071985919098699946)) (node (node (lf 1286173) (lf 11274616839) (lf 1286173) (lf 1286173)) (lf 66524279136297) (lf 5704818709) (lf 2023651)) (node (node (lf 15235063971) (lf 10201137176) (lf 15235063971) (lf 15235063971)) (lf 95509714830349899919622172) (lf 105180088500219139439820828) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 3227975) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 15301640264) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 13208364209366475784230)) (node (node (lf 30238247673875) (lf 3539325) (lf 30238247673875) (lf 30238247673875)) (lf 12148170899) (lf 15906513101) (lf 139104127639725)) (node (node (lf 12684861589) (lf 786439) (lf 12684861589) (lf 12684861589)) (lf 106115288719513) (lf 6510272597) (lf 136905775456441)) (node (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971869) (lf 69825364451415) (lf 3260685))) (node (node (node (lf 1302663) (lf 3342685) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 786518) (lf 11879686309) (lf 11879686309)) (lf 954875284410613892) (lf 66527500509225)) (node (node (lf 13745439023113) (lf 12080685108) (lf 13745439023113) (lf 13745439023113)) (lf 103916265447589) (lf 16040730831) (lf 69826438291503)) (node (node (lf 10805829783) (lf 11275477032) (lf 10805829783) (lf 10805829783)) (lf 9150449853405433594008) (lf 8120770585) (lf 16980476092)) (node (node (lf 30239321546787) (lf 119858847760436) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705583) (lf 1859683) (lf 3277079)))) (node (node (node (node (lf 1597603) (lf 3211569) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 139650191573046) (lf 57727649128485) (lf 57727649128485)) (lf 140200551833759) (lf 1876069)) (node (node (lf 5570256915) (lf 3441003) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 126459138850916) (lf 16040468655) (lf 16040468655)) (lf 58829040083011) (lf 13355929156955920744490)) (node (node (lf 10404368998033204142098) (lf 15436128358) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076626847213796245654) (lf 6107586579) (lf 15906709681)) (node (node (lf 106113677893785) (lf 15704662122) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026805) (lf 999919527894007962) (lf 70927023841377))) (node (node (node (lf 1122439) (lf 3391803) (lf 1122439) (lf 1122439)) (node (lf 58827831861283) (lf 119859653066816) (lf 58827831861283) (lf 58827831861283)) (lf 106115557171377) (lf 1062975421309026468)) (node (node (lf 83417800140907063963435012) (lf 3424633) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953460905) (lf 1679437) (lf 59930565189677)) (node (node (lf 6241361947) (lf 12214919222) (lf 6241361947) (lf 6241361947)) (lf 66524816023605) (lf 121510330671253) (lf 1859763)) (node (node (lf 15235113123) (lf 10201333784) (lf 15235113123) (lf 15235113123)) (lf 139101174472891) (lf 139103053766861) (lf 3326211))) (node (node (node (lf 1286277) (lf 3178833) (lf 1286277) (lf 1286277)) (node (lf 3020251173) (lf 16912449608) (lf 3020251173) (lf 3020251173)) (lf 14161600707) (lf 9076843046387410583718)) (node (node (lf 47832446984211) (lf 3441023) (lf 47832446984211) (lf 47832446984211)) (lf 12550824099) (lf 1695823) (lf 16980484301)) (node (node (lf 1302559) (lf 15435874311) (lf 1302559) (lf 1302559)) (lf 106115288703145) (lf 6510272585) (lf 136905708339384)) (node (node (lf 99517413499043) (lf 125355600674856) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401632412) (lf 69825364418591) (lf 3211535))) (node (node (node (lf 1695903) (lf 3514795) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 16643981398) (lf 15906218149) (lf 15906218149)) (lf 1026937276964839556) (lf 15638257833)) (node (node (lf 3825410069) (lf 12483338298) (lf 3825410069) (lf 3825410069)) (lf 828761849185206420) (lf 14966972615) (lf 16040943823)) (node (node (lf 12819095707) (lf 12482723857) (lf 12819095707) (lf 12819095707)) (lf 11584825526706189451290) (lf 51133398278171) (lf 70927023726655)) (node (node (lf 56628540137507) (lf 128654940913716) (lf 56628540137507) (lf 56628540137507)) (lf 96111964126363120197550110) (lf 6778806307) (lf 3277083))))) (node (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 105565330604086) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372719) (lf 106993846205060452603936802)) (node (node (lf 401425) (lf 3391845) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 126458467762266) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 16712016041)) (node (node (lf 720660063086346376) (lf 14227767301) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579666835947558) (lf 12396576851988690042896) (lf 17114718383)) (node (node (lf 8191210140627843104918) (lf 1187912) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 12765561280206010400794) (lf 1720445434923302974))) (node (node (node (lf 303109) (lf 3473717) (lf 303109) (lf 303109)) (node (lf 101716705222821) (lf 119859250413626) (lf 101716705222821) (lf 101716705222821)) (lf 9371810785588483047582) (lf 13134568226422340206628)) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 128658296356966) (lf 16040452263) (lf 16040452263)) (lf 12175328513094859710530) (lf 131407411962027)) (node (node (lf 120409073885339) (lf 16912523388) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813353) (lf 14698569923) (lf 130857723101360)) (node (node (lf 2885984291) (lf 17046683665) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 68725718605901) (lf 70926889590881))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204227498147) (lf 136352327729216) (lf 129204227498147) (lf 129204227498147)) (lf 869299194305052832) (lf 61029808365607)) (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 7315628109) (lf 13429720636300764741676)) (node (node (lf 10805813403) (lf 589831) (lf 10805813403) (lf 10805813403)) (lf 66524816023593) (lf 990909030104334484) (lf 16712130743)) (node (node (lf 29140078338083) (lf 138548666662936) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021021) (lf 1135028616763637916) (lf 3547567))) (node (node (node (lf 1679533) (lf 3424599) (lf 1679533) (lf 1679533)) (node (lf 4094009381) (lf 125358553464916) (lf 4094009381) (lf 4094009381)) (lf 55530236715075) (lf 57731273498665)) (node (node (lf 100615985504407) (lf 1187845) (lf 100615985504407) (lf 100615985504407)) (lf 33538661720085) (lf 7449731147) (lf 1957999)) (node (node (lf 4228112411) (lf 16912449543) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 8120885273) (lf 1711438235534458940)) (node (node (lf 125906229502117) (lf 139649252048936) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956091) (lf 122610177917086) (lf 3490067)))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 119858981978166) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117023) (lf 15369789603)) (node (node (lf 1450129) (lf 3359079) (lf 1450129) (lf 1450129)) (node (lf 7449468971) (lf 139652607492186) (lf 7449468971) (lf 7449468971)) (lf 126457663250566) (lf 59930565173323)) (node (node (lf 828750302635262088) (lf 14630469637) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579116744491030) (lf 5839167571) (lf 140203773485231)) (node (node (lf 53330676293663) (lf 14630469649) (lf 53330676293663) (lf 53330676293663)) (lf 102816351084699) (lf 122610379350171) (lf 140203773386943))) (node (node (node (lf 1351813) (lf 3408183) (lf 1351813) (lf 1351813)) (node (lf 8560118005452542083208) (lf 128655343566906) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96718788228421268288241712) (lf 128108474425541)) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 136355146301546) (lf 35737416605737) (lf 35737416605737)) (lf 129206375243971) (lf 1071986469458690218)) (node (node (lf 120409073868947) (lf 1105937) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558553) (lf 5704933397) (lf 811059)) (node (node (lf 87650737709102135901454371) (lf 100065759117336) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311901) (lf 68725987057693) (lf 3162371))) (node (node (node (lf 630801) (lf 3522881) (lf 630801) (lf 630801)) (node (lf 129205167055019) (lf 704584) (lf 129205167055019) (lf 129205167055019)) (lf 5033730115) (lf 13208364209916567371814)) (node (node (lf 7822122132367603810436) (lf 3441021) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282405043) (lf 15906480331) (lf 15906726061)) (node (node (lf 10805813397) (lf 1106006) (lf 10805813397) (lf 10805813397)) (lf 106115288719541) (lf 52232641470487) (lf 2039929)) (node (node (lf 55528894308389) (lf 102265856147496) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472877) (lf 69825498701911) (lf 3178765))) (node (node (node (lf 9961593105864873607174) (lf 3490139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11611234469) (lf 138552693194836) (lf 11611234469) (lf 11611234469)) (lf 117111747289283) (lf 66527500738633)) (node (node (lf 819742003801809030) (lf 11274616837) (lf 819742003801809030) (lf 819742003801809030)) (lf 11363464594523139899412) (lf 14027448523) (lf 69826438324303)) (node (node (lf 6375858207) (lf 10200743953) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 8120967241) (lf 14020102025498287898684)) (node (node (lf 8412526040113556504708) (lf 12080185396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 34638576148527) (lf 8657838175) (lf 3227925)))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 128655075131446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866543) (lf 15772442819)) (node (node (lf 1812111379) (lf 3539303) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 16643981408) (lf 11879702699) (lf 11879702699)) (lf 99135754491495030974873608) (lf 58830516477995)) (node (node (lf 50031738740763) (lf 15301640197) (lf 50031738740763) (lf 50031738740763)) (lf 7010591510958326464662) (lf 5839151171) (lf 16040960177)) (node (node (lf 87046200935750735069642768) (lf 15301640209) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 846779546229620890) (lf 999920078253867162) (lf 140203706269886))) (node (node (node (lf 188423) (lf 3211577) (lf 188423) (lf 188423)) (node (lf 32438747504683) (lf 12885491776) (lf 32438747504683) (lf 32438747504683)) (lf 106115691421881) (lf 1062977070778040516)) (node (node (lf 29139004497941) (lf 3252619) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 139654620758136) (lf 12953460911) (lf 12953460911)) (lf 129207314768067) (lf 1941613)) (node (node (lf 2214830107) (lf 11275395112) (lf 2214830107) (lf 2214830107)) (lf 66524279136281) (lf 12544200348022960848916) (lf 2023635)) (node (node (lf 11476983971) (lf 116558433779736) (lf 11476983971) (lf 11476983971)) (lf 106115557187765) (lf 121510733455565) (lf 3227907))) (node (node (node (lf 1286289) (lf 3457353) (lf 1286289) (lf 1286289)) (node (lf 1053944579064430763) (lf 15435874376) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624713411) (lf 135805324288167)) (node (node (lf 47830433718291) (lf 3359103) (lf 47830433718291) (lf 47830433718291)) (lf 12550856883) (lf 14832738501) (lf 16980484325)) (node (node (lf 14832345237) (lf 1106016) (lf 14832345237) (lf 14832345237)) (lf 136902151184567) (lf 5839167561) (lf 16712122600)) (node (node (lf 95119098552483) (lf 11274993704) (lf 95119098552483) (lf 95119098552483)) (lf 7084401006900703232156) (lf 69825364451407) (lf 3293453))) (node (node (node (lf 1433735) (lf 3318163) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 15301640278) (lf 12685025453) (lf 12685025453)) (lf 1026932878448541828) (lf 15638257893)) (node (node (lf 1677910037) (lf 12214255621) (lf 1677910037) (lf 1677910037)) (lf 103915996881045) (lf 13893198023) (lf 13503516619794991923246)) (node (node (lf 12819112095) (lf 12080783412) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 1794139) (lf 16980345020)) (node (node (lf 56627600613411) (lf 12080382004) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 6913040483) (lf 3162395)))) (node (node (node (node (lf 873787397950718084) (lf 3260721) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 105565599039546) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7084410014100092207262) (lf 57731139264549)) (node (node (lf 82814444134824463330082835) (lf 3457387) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 128658162139236) (lf 11745452199) (lf 11745452199)) (lf 58829979623499) (lf 131407546245323)) (node (node (lf 102815008792731) (lf 15704342533) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651826838) (lf 102157552558725185994768402) (lf 15638077617)) (node (node (lf 725166411895472272) (lf 16643981329) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723839311931) (lf 1810525) (lf 70927023841345))) (node (node (node (lf 1237127) (lf 3440955) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616866) (lf 12885688384) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171361) (lf 1062977070777794724)) (node (node (lf 83418980732527781374738436) (lf 3449251) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7084346957107568115856) (lf 5436448843) (lf 68726792478797)) (node (node (lf 6241394717) (lf 12482723847) (lf 6241394717) (lf 6241394717)) (lf 31339638497305) (lf 120960574963908) (lf 1728691)) (node (node (lf 8338730055520019054755) (lf 125354526933016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665325) (lf 139103053766813) (lf 3350935))) (node (node (node (lf 1417349) (lf 3211601) (lf 1417349) (lf 1417349)) (node (lf 7315234859) (lf 17046683720) (lf 7315234859) (lf 7315234859)) (lf 14161633475) (lf 9076870067985174806694)) (node (node (lf 47832447049751) (lf 3473791) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 5436465227) (lf 16980484269)) (node (node (lf 2214846491) (lf 15436144742) (lf 2214846491) (lf 2214846491)) (lf 106115288703129) (lf 8120967255) (lf 16712007864)) (node (node (lf 125905692565667) (lf 126455112319016) (lf 125905692565667) (lf 125905692565667)) (lf 9298010295745849426076) (lf 105784551419033653416149022) (lf 3244303))) (node (node (node (lf 1695919) (lf 3195235) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 16912449622) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 136904835915945)) (node (node (lf 101715094462613) (lf 12885426181) (lf 101715094462613) (lf 101715094462613)) (lf 846776247694688404) (lf 16040714439) (lf 16040943791)) (node (node (lf 14966579355) (lf 12483436602) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 52232909905947) (lf 70927023595583)) (node (node (lf 56628540203047) (lf 136351522422836) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405495) (lf 7181492323) (lf 3440927))))) (node (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 127005875314855) (lf 12214403126) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372703) (lf 15504023779)) (node (node (lf 663569) (lf 3424613) (lf 663569) (lf 663569)) (node (lf 4228259887) (lf 128657491050586) (lf 4228259887) (lf 4228259887)) (lf 98531217785703672605851654) (lf 1117020816129425576)) (node (node (lf 828750302635278484) (lf 14228168788) (lf 828750302635278484) (lf 828750302635278484)) (lf 11437260579666835947542) (lf 14027448525) (lf 140203773485287)) (node (node (lf 1318945) (lf 14228267092) (lf 1318945) (lf 1318945)) (lf 105015911276715) (lf 12765570287405265141786) (lf 1720444884026638398))) (node (node (node (lf 565253) (lf 3506485) (lf 565253) (lf 565253)) (node (lf 6789194545579406164104) (lf 12483035194) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371806279240076607646) (lf 13134550210374361710628)) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 136354877866086) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 131407411765419)) (node (node (lf 102815008776339) (lf 17046683653) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813337) (lf 14698569875) (lf 130857454665904)) (node (node (lf 6644080675) (lf 17046839422) (lf 6644080675) (lf 6644080675)) (lf 35738221977645) (lf 68725718605853) (lf 70926889590849))) (node (node (node (lf 79791760533807327459983364) (lf 3375425) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167038635) (lf 138551351017536) (lf 129205167038635) (lf 129205167038635)) (lf 869299194036617376) (lf 56631493189671)) (node (node (lf 117110136316053) (lf 3375485) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 14027432139) (lf 15906726117)) (node (node (lf 10537361557) (lf 1105992) (lf 10537361557) (lf 10537361557)) (lf 66524816023577) (lf 120960574849172) (lf 17114783975)) (node (node (lf 55528894275619) (lf 139648178307096) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138605) (lf 1826911) (lf 3383707))) (node (node (node (lf 918828892453732484) (lf 3359067) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234853) (lf 126458065109076) (lf 7315234853) (lf 7315234853)) (lf 55530505183301) (lf 66527500755017)) (node (node (lf 100615985488019) (lf 1089553) (lf 100615985488019) (lf 100615985488019)) (lf 11363464596172608782372) (lf 6375989319) (lf 69826438324327)) (node (node (lf 6375596059) (lf 16912539772) (lf 6375596059) (lf 6375596059)) (lf 106115288604825) (lf 6510256201) (lf 1711438235534327868)) (node (node (lf 6641602578041397330052) (lf 100067638165556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956087) (lf 139652943790238) (lf 3522835)))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 12214599734) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 105015911309487) (lf 15772475619)) (node (node (lf 1712273) (lf 3408231) (lf 1712273) (lf 1712273)) (node (lf 4228243495) (lf 15301640288) (lf 4228243495) (lf 4228243495)) (lf 40136939708425) (lf 59930565173291)) (node (node (lf 1269787) (lf 14630821978) (lf 1269787) (lf 1269787)) (lf 105015777091735) (lf 6107603027) (lf 140203773452495)) (node (node (lf 53330676293661) (lf 14630920282) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844221098) (lf 121510733373595) (lf 140204243271902))) (node (node (node (lf 1613957) (lf 3424567) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123400) (lf 136351925076026) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96718788228421268288241696) (lf 130307497681093)) (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 138554169589866) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 837756402579759250) (lf 10200743943) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023607) (lf 51132995624981) (lf 679987)) (node (node (lf 11208532131) (lf 102264782405656) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 68725718556749) (lf 3187075))) (node (node (node (lf 368669) (lf 3547567) (lf 368669) (lf 368669)) (node (lf 129205167022243) (lf 14630469704) (lf 129205167022243) (lf 129205167022243)) (lf 5570601027) (lf 13208337187768711561254)) (node (node (lf 7822230220957683957892) (lf 3473789) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550840499) (lf 14027432133) (lf 139104127639781)) (node (node (lf 12684894365) (lf 14630469639) (lf 12684894365) (lf 12684894365)) (lf 136901614297269) (lf 52232641372183) (lf 70926621024313)) (node (node (lf 55528894341157) (lf 105564391079976) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472861) (lf 69825498701903) (lf 3195149))) (node (node (node (lf 1302673) (lf 3178845) (lf 1302673) (lf 1302673)) (node (lf 12684992683) (lf 139652204838996) (lf 12684992683) (lf 12684992683)) (lf 125908377182403) (lf 66527500738601)) (node (node (lf 819742003734659206) (lf 11275378728) (lf 819742003734659206) (lf 819742003734659206)) (lf 11363464596172608667668) (lf 14027448519) (lf 69826438324271)) (node (node (lf 86441664369572614550798358) (lf 10201735192) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7084382990303170461848) (lf 6510157849) (lf 139104127525053)) (node (node (lf 8412526040113757855876) (lf 116560312827956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 34638576148511) (lf 6510338081) (lf 3277077)))) (node (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 136351656640566) (lf 1384489) (lf 1384489)) (lf 140200551866527) (lf 15772442787)) (node (node (lf 5570207763) (lf 3359083) (lf 5570207763) (lf 5570207763)) (node (lf 11879702695) (lf 16912449632) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 13355938164705535475786)) (node (node (lf 50031738707987) (lf 15301910628) (lf 50031738707987) (lf 50031738707987)) (lf 9076653869361651925158) (lf 5839151123) (lf 16040927409)) (node (node (lf 88521357631641) (lf 15302008932) (lf 88521357631641) (lf 88521357631641)) (lf 855786745484361882) (lf 999920078253801626) (lf 1148553160883421374))) (node (node (node (lf 319495) (lf 3277113) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 116561118134336) (lf 58827831877675) (lf 58827831877675)) (lf 106115691389105) (lf 1062977070778040484)) (node (node (lf 46732801155093) (lf 3375481) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686313) (lf 139654889193596) (lf 11879686313) (lf 11879686313)) (lf 981897982156300482) (lf 68726792478821)) (node (node (lf 1946378261) (lf 12080701492) (lf 1946378261) (lf 1946378261)) (lf 35737953542185) (lf 121510330785989) (lf 2023603)) (node (node (lf 15235080355) (lf 10201251864) (lf 15235080355) (lf 15235080355)) (lf 106115557187757) (lf 139103053766869) (lf 3260675))) (node (node (node (lf 1417361) (lf 3162443) (lf 1417361) (lf 1417361)) (node (lf 1053944579064422562) (lf 15704342600) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235326147) (lf 9076870068535266394310)) (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (lf 12282388643) (lf 15906480325) (lf 15906676941)) (node (node (lf 14832607389) (lf 15301640199) (lf 14832607389) (lf 14832607389)) (lf 136901614297257) (lf 8120885333) (lf 136905708339384)) (node (node (lf 99517145063587) (lf 119858042454056) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697964) (lf 69825364451359) (lf 3326221))) (node (node (node (lf 1695879) (lf 3342687) (lf 1695879) (lf 1695879)) (node (lf 15906250925) (lf 15435874390) (lf 15906250925) (lf 15906250925)) (lf 1026937276495052932) (lf 136904835916005)) (node (node (lf 2214797335) (lf 12214902838) (lf 2214797335) (lf 2214797335)) (lf 846777897163571364) (lf 14966972619) (lf 16040943847)) (node (node (lf 14966595743) (lf 12214255633) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051498) (lf 52233044189211) (lf 139104060407996)) (node (node (lf 56628003282983) (lf 125356405981236) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672815) (lf 7181475939) (lf 3195163)))) (node (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 89464347826474012186542088) (lf 12482838586) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371810785588751548590) (lf 59930162520101)) (node (node (lf 10134659219) (lf 3309933) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (lf 58829979639883) (lf 131407546245291)) (node (node (lf 120407194837147) (lf 15704563818) (lf 120407194837147) (lf 120407194837147)) (lf 9076653868811560468630) (lf 14698586323) (lf 130857723298000)) (node (node (lf 864779649745649808) (lf 16644186232) (lf 864779649745649808) (lf 864779649745649808)) (lf 33539064504365) (lf 53332555817045) (lf 70927023808609))) (node (node (node (lf 1368199) (lf 3522875) (lf 1368199) (lf 1368199)) (node (lf 10994736881380318609451) (lf 125357211287616) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7121298999747529801888) (lf 1892455)) (node (node (lf 117108257235091) (lf 3473785) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 6241755211) (lf 68726792478765)) (node (node (lf 4093878293) (lf 12483354682) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 990909030104334484) (lf 135255098540210)) (node (node (lf 1351717) (lf 126454038577176) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 139103053717709) (lf 3416479))) (node (node (node (lf 1679493) (lf 3227987) (lf 1679493) (lf 1679493)) (node (lf 3288703013) (lf 14227783764) (lf 3288703013) (lf 3288703013)) (lf 15235375299) (lf 1908841)) (node (node (lf 84022336846697872777953286) (lf 3539327) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 6863008549520194945170) (lf 6376005711) (lf 139104127590605)) (node (node (lf 4228128799) (lf 15704580202) (lf 4228128799) (lf 4228128799)) (lf 136902151184565) (lf 6510272537) (lf 2072701)) (node (node (lf 125906229436579) (lf 128654135607336) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808193998979228) (lf 140202699612367) (lf 3260687))) (node (node (node (lf 927837191354318982) (lf 3228003) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 17046683734) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56629748359235) (lf 16712016101)) (node (node (lf 88520954929289) (lf 12885991488) (lf 88520954929289) (lf 88520954929289)) (lf 846777897163456660) (lf 16040845519) (lf 17114718439)) (node (node (lf 12819095703) (lf 12885426193) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 12765570287955625001034) (lf 69826438225983)) (node (node (lf 88859811120685952352403462) (lf 138550545711156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691405487) (lf 6913024067) (lf 3178785))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375401) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059360931) (lf 116560447045686) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117047) (lf 15772459235)) (node (node (lf 1187977) (lf 3457381) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (lf 113263053914246) (lf 1925227)) (node (node (lf 828746454143238280) (lf 704517) (lf 828746454143238280) (lf 828746454143238280)) (lf 11437233557518980268054) (lf 114912791199888) (lf 131407411994799)) (node (node (lf 35736342749209) (lf 704529) (lf 35736342749209) (lf 35736342749209)) (lf 105015911276699) (lf 122610379350227) (lf 140204310388927))) (node (node (node (lf 1122437) (lf 3522869) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 125356808634426) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1581121) (lf 13134568224772871192612)) (node (node (lf 14161207443) (lf 3359091) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 138553901154406) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 129207851638955)) (node (node (lf 120407194820755) (lf 17046741118) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136309) (lf 981901281160872082) (lf 129757943038128)) (node (node (lf 3422871587) (lf 92369177608216) (lf 3422871587) (lf 3422871587)) (lf 68723839311925) (lf 68725987057749) (lf 70926889394241))) (node (node (node (lf 684626317392527492) (lf 3408193) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082649251) (lf 139650862661696) (lf 102816082649251) (lf 102816082649251)) (lf 869298094524989600) (lf 61029808136231)) (node (node (lf 117110136348821) (lf 3391869) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 13758980293) (lf 16980484331)) (node (node (lf 12684861595) (lf 14228185172) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 5839052823) (lf 17114783927)) (node (node (lf 29140078370853) (lf 98967321215016) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138589) (lf 53332690034775) (lf 3178761))) (node (node (node (lf 385055) (lf 3391835) (lf 385055) (lf 385055)) (node (lf 7315365933) (lf 128657088397396) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 66527500754985)) (node (node (lf 711652314142883974) (lf 10200743941) (lf 711652314142883974) (lf 711652314142883974)) (lf 11363464596172608782356) (lf 7449731143) (lf 61030076833871)) (node (node (lf 4228112407) (lf 17046683655) (lf 4228112407) (lf 4228112407)) (lf 136902151184553) (lf 8120967253) (lf 14020102025498287898684)) (node (node (lf 8412490009117514285188) (lf 102266661453876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956079) (lf 139652943691934) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 125356540198966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 105015911309471) (lf 15504007363)) (node (node (lf 1204243) (lf 3424615) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 15435874400) (lf 7449468967) (lf 7449468967)) (lf 5436416069) (lf 61030076801099)) (node (node (lf 50029725442067) (lf 786437) (lf 50029725442067) (lf 50029725442067)) (lf 101717107859607) (lf 5704933443) (lf 9372022478413690945710)) (node (node (lf 53330676293657) (lf 786449) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844221082) (lf 122610245001371) (lf 140204243271870))) (node (node (node (lf 1105927) (lf 3473719) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034107016) (lf 138550948364346) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96718788228421268288176160) (lf 130307766132933)) (node (node (lf 29138736029715) (lf 3506547) (lf 29138736029715) (lf 29138736029715)) (node (lf 11215908654132681342992) (lf 139653681234026) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 129206509461699) (lf 1062978719843958954)) (node (node (lf 981871590655615122) (lf 10201653272) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772715033) (lf 6241820693) (lf 203416228479026)) (node (node (lf 11476967587) (lf 105563317338136) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 68725718556701) (lf 3195139))) (node (node (node (lf 630813) (lf 3227973) (lf 630813) (lf 630813)) (node (lf 837765199746654370) (lf 786504) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644392003) (lf 13208364209916567142438)) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 14832771277) (lf 139104127639757)) (node (node (lf 14832378013) (lf 14630838362) (lf 14832378013) (lf 14832378013)) (lf 106115288719529) (lf 12617996332616565440534) (lf 1693423836756508728)) (node (node (lf 88253503491431971867082756) (lf 11274879016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971885) (lf 69825498701855) (lf 3244301))) (node (node (node (lf 1695889) (lf 3277149) (lf 1695889) (lf 1695889)) (node (lf 15906218155) (lf 14630469718) (lf 15906218155) (lf 15906218155)) (lf 125908377247941) (lf 57731139051561)) (node (node (lf 1253401) (lf 12080021509) (lf 1253401) (lf 1253401)) (lf 101716973740197) (lf 14966989007) (lf 69826438291535)) (node (node (lf 10805829787) (lf 11274616849) (lf 10805829787) (lf 10805829787)) (lf 9150449853405433594024) (lf 8120967193) (lf 16980476124)) (node (node (lf 1368103) (lf 12080300084) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 106390194929471084095471648) (lf 3227927)))) (node (node (node (node (lf 1597587) (lf 3178801) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 138550679928886) (lf 26940786663461) (lf 26940786663461)) (lf 140200551833775) (lf 8634112179769926238370)) (node (node (lf 5570224147) (lf 3391851) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 17046683744) (lf 12819243183) (lf 12819243183)) (lf 50032947060803) (lf 13355938164705535475754)) (node (node (lf 10404224882845128286226) (lf 15435874309) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9076653869361651925142) (lf 6107586627) (lf 15906709713)) (node (node (lf 106113677910169) (lf 15436226662) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 990912328639266970) (lf 70927023841401))) (node (node (node (lf 581639) (lf 3359035) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 12885606464) (lf 58827831894059) (lf 58827831894059)) (lf 106115691323553) (lf 1044961022799544484)) (node (node (lf 46732801187861) (lf 3408249) (lf 46732801187861) (lf 46732801187861)) (lf 12953460909) (lf 1053955576194228418) (lf 59930565189709)) (node (node (lf 4093878299) (lf 12214255623) (lf 4093878299) (lf 4093878299)) (lf 35737953542169) (lf 121510330785941) (lf 1859795)) (node (node (lf 12013887651) (lf 119856968712216) (lf 12013887651) (lf 12013887651)) (lf 106115557187741) (lf 121510733455517) (lf 3293443))) (node (node (node (lf 1679505) (lf 3342667) (lf 1679505) (lf 1679505)) (node (lf 3288703019) (lf 16643981384) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 9076870068535266394278)) (node (node (lf 47832447000599) (lf 3408255) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 15906611405) (lf 15906676909)) (node (node (lf 8117414157133615939732) (lf 15301927012) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297241) (lf 5839167513) (lf 16712122552)) (node (node (lf 125905424130211) (lf 11275075624) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697948) (lf 69825364418639) (lf 3162383))) (node (node (node (lf 1433759) (lf 3490145) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 15704342614) (lf 12684992677) (lf 12684992677)) (lf 8412670172895966150788) (lf 16712016103)) (node (node (lf 2214797333) (lf 12482723845) (lf 2214797333) (lf 2214797333)) (lf 846777897163571348) (lf 16040714443) (lf 17114718443)) (node (node (lf 10671579287) (lf 12215001142) (lf 10671579287) (lf 10671579287)) (lf 11584834534455804051482) (lf 51133398278219) (lf 2089087)) (node (node (lf 56628540153895) (lf 126455917625396) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672799) (lf 6778806339) (lf 3244315)))) (node (node (node (node (lf 73733) (lf 3391797) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582280) (lf 116560715481146) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371810785588751548574) (lf 59930162274341)) (node (node (lf 10403094675) (lf 3342701) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 138553766936676) (lf 16040452267) (lf 16040452267)) (lf 58829979607107) (lf 130307900334251)) (node (node (lf 102814874558611) (lf 16643981317) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 14295916739) (lf 130857723297968)) (node (node (lf 1335331) (lf 16912449553) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 68725987057755) (lf 70927023808577))) (node (node (node (lf 1630343) (lf 3178813) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 126456722931776) (lf 129204361732267) (lf 129204361732267)) (lf 869299194305118384) (lf 61029942616163)) (node (node (lf 117108525670547) (lf 3539321) (lf 117108525670547) (lf 117108525670547)) (lf 3691421747) (lf 7315497035) (lf 68726792429645)) (node (node (lf 6241361941) (lf 12885426183) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 120960574963860) (lf 17114800375)) (node (node (lf 29139809902627) (lf 128653061865496) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 139103053717661) (lf 3449251))) (node (node (node (lf 1417373) (lf 3424597) (lf 1417373) (lf 1417373)) (node (lf 4094042157) (lf 119860995244116) (lf 4094042157) (lf 4094042157)) (lf 8338874188302428700867) (lf 66527500755045)) (node (node (lf 84023517438318590189256710) (lf 1105925) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482805) (lf 7449747535) (lf 139104127590573)) (node (node (lf 6375612447) (lf 16643981319) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 8120885321) (lf 70926889492573)) (node (node (lf 99517413531813) (lf 136350717116456) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 140202699612319) (lf 3293455))) (node (node (node (lf 139273) (lf 3260771) (lf 139273) (lf 139273)) (node (lf 1433647) (lf 14630518874) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 15638241449)) (node (node (lf 101715094446217) (lf 589829) (lf 101715094446217) (lf 101715094446217)) (lf 1499191) (lf 8781650092566125297862) (lf 16040911023)) (node (node (lf 14966579351) (lf 12886089792) (lf 14966579351) (lf 14966579351)) (lf 103916399648939) (lf 12765570287955625000986) (lf 1720445434923434078)) (node (node (lf 100616656707747) (lf 139650057355316) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405471) (lf 6913024035) (lf 3359011))))))
set_option maxRecDepth 524288 in
private def p1847690 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x300e5868c02980b0f7c3c74c01815a3002601c82911160c0c32583df0dc61e3a600c4610a812ffe0e58b2497632ec44144bfd8d460e525fdc08d011619dc3924bf983ee192a5fbc30317eb2364416c8bb10592fce46c888f9176223a5f8c015002e185a5f7c98517de26225c2c74317092fbe2a989828dc31b844c14bb38f422eca5f6c35312ed2ee61aa83188dc3015c02a86190dc226642fa808d01162ee439186770dc62d5c4cb4beb960e188a5f4c2090cb52f9e25b85989097237421687c38f86212a5f2c6e50c912f8e2e5877e959b2b344424be1869a0b2c17a4bdf890219325eec3df07de110c1dc897a97b71b943254bd98606085c215446588ca18825ebc5130f552f5606b83e106092f4e35a876297a307dc32647af91861eba570cae100d52f3e15f830491470e6421647cb86720b041cc82e48f5b1f2c02847ab8f5a1eaa379c06b0de61f7c43988a2893708d411c857f0afa044408a849f09362b725e6cb4b0c452156460885487af114c263847687ab0f5c02f83d4861f06b418782f8979714742c94b6197922d3c36c8b6097931dcc3b885bf16f92f1e102822c969f0f345a74bc589a213343194bc3869e0c525e0c4d308e12ee602a8057011a1b843934bad975a1b7436f8bb8977f1974015802d120219a43378919122a2ef6302863697772eb436d86d9177316e40328bb7879a1dca5d6c76f0ee20f2c2dc4b7596b6294c33789da96b7198433189ce8b7316ec2dc4b43880e1e42413c827175a1d3a593c2b9087d214e452885292071bf432b48e387de2e423e0c27700c91ef61b187568603247c3de831f1206197459387430e8223cc48389170602238c477832311d61a043e0891291c7241c5c788e311cd2c9e18f875692070c7c3ad48878ec2207e5a388c48f8323fc2f984811686210432647bd923e240c4778b8f11ce008c0108b2716b61d0c3a088f3122e0afc174881f10461ef43e08809110e1d6c32e8b4312261a0447f8b7511d52d6e5c788e7120623bc3ab8b27804600841ab836906d623cc47d88eb057e0ba440f87bd10122c9c3a987410e7e245c49281f707ca2d6a5dac6f716212c9e011801f0cba2c9a469c7c511a62e425d9c5cb175d2ec646a8880975f0f943c14b758046007c0fb86690439218e45d88629207241c5c788e706c61d5c471c8e31206154c47f4b2796ea0872471c73511c600740628b2705ee09dc17c4841965222021fcc06b07f21f74450884096af120432444df8c0e1cf226ec4dd09bd0d661ac8b56975b1f0c45f47e1859a0ecc17a47bb80d61eec3f04bab8e861d5a5d4c3a106ed2e9e39c86aa974b1bbc3bf4ba3869a1d625c7cb8f120d2e861df8774973f1b54032480d8f8620325cecb4711012e6e5cc8764968700940118b4296fb1b645be4b99959a20825cbc5f30c912e562408b938be619325b6c3fb16d92e462e58782971f158447f4b8d910620225c5c70d0f192e26150807c970f19f43a94b85869a1d5a299c5331205137e26f877e970720fc1d84b8186ba1d5a5bfc8c9103d220e464888296fb1b6c032480795b6201a5bdc82911aa211245cc7bf11711fce46087f296f31e0c274878096ef01ac08c87d90feb230c3fa4b7583ee19dc48b4b7396921e0a5b8c7c511a61e0a5b7c2b908892db6169831696d71d0c165834d062d2da61cd876490171f044054b678e5e207446a88a696cb1b7c0324b638dfa1e3a5b0c5bd0edd2d7e45b88c79192231a5aecb4710392d6e0118021057e0ba41818adb10392d663ce85c90f052d5e15c844696ab1b8c32b4b5385d22d463e18826969f0f2c0324b4d86c21d625a5caf510452d2645a8b4791aa234a5a2c59f0ec92d0e2f9862496830d4c3aa4b3f86ea20de3e28836967b008c01082e896770d4c3ab4b398d9a1dc259bc35d0ea921464598850966b17ec3974b05960a207a599c2cb0e860d3418c4b318cee1d4a409c8a110252cbe16083a105c92cb63cb874e96570afc19181f705d2193440e8b2991aa222a593c7350e6614fc2a082f702aa134c0324b258be6188a591c1550b86132426b86ae96431cfc3ab4b1f878a0192585c4c916152c7631b863509aa1b5c0324b1389f62c4a58dc24d0d612c663a0873c962f1e5c3c04b158bea1ad434a4895918a235444a4b13854a01f2588c73f0f192c3e1d3879b0ec52c3646a88069617132c3b74b098e021e32583c883160b232445b4b03937202d44f94b018606192c57fc82f112322944484ad195a2001a57ec1bd0c710296052873c95f705541c74af9871e06042c94af78256164a57ac7c1110d2bce06b830495e307dc1814aef871e1cd43c74aed8f7a207c1734aeb8c7218cc34081e48b7316e40324ae987861b3a573c6ab0d6209ec265806495cb1b3c3b84ae383de06f40dd4ae18fb21ec602887b10f991eae3d5800695bf184c25986ae95bb001c02887ab11821f2a56dc8d510511b3e36886cf00c92b6616683b3071d2b5e1f7878095ab0e9c3b14ad388ce293a568c06b0f5e230c3ec4acf8fb201aa566c7bf11952b2e22a84530d512b260ea82f8958f03142a04ac5958229c4561c56b14952b062ad8abf8abe293a55ecabd14060ce44f24abd864e0cb44f44abb94e6156c5464ab995722aec52e855b14c12aee2b3855514e12ae65348a790aa22a4a55bc029013e0514096806d00c9) (q (ReplayFast.packedGroup 6 0x21aa397c8b10e5d1ffe457872e8ff722ac39747e5914e1cba3f1c8ad0e5d180e43d86028fbf21fc30147dd90fa180a28dc85d0a3506ae3ff81aa82db1fec0b6409b8fca026a3eac7e3013501ae3ef806a8fa31f7403540518faa01423e7c7cf00a11ee63e88050800f1ee400347b78f6e001a3dac7b5000d1ece3d980069637185458d4b638be630c2187c2d5061d141e3a28b628a070b5462c44858e92317a071c35101c5037e3318bfe806700cc06f42af81060aba156c083055906460408190832702040c940bb804202ea0e7c023039d074601181d083fb00d40fe4469806e1212022c02508d1007e00f80448087007c02144d1810a140a05cc0210171122e1ae87e0811b02342684489805a2f02243c03f090d11d601f8488857700fc2454049805a11d201cc0390091066e0468506819300a406440cb8052032a045c08b0575011e01c8046811302240cd4b13807e2c4a073c03b01cd03ae01d80ea81d300ec0744211807a0842106c03d041903b601d80ec88e300b423841ed805607b20cec0890339084e01e8212841f00f41074477805a11da239c02d08e511e6016847883d700ac0f541e78056079a0f4c02b03d1079601581e498d3022463440cd80520332619c4c718650f5e01683d6993b063c19b842c9937018c1ee4b3589621642454c8c911522cd264cc36718cd325e3638770992b13f4277872499131c7c2788726914b0c94579489b914a226a410c8bb1041225e46488968287050c22047d98e7e1e3a3e6cc8b0dd601ac3ec88c30f9a322435e86bb00a1324e0bd838e99231b243658064991f09141c647d78fae01aa646c26f04a130262408c08991716ac1d7876499131d8c3b083af075a16a40284c8785220a3c1814c8587ee173c3c14c8381660ebc1734c81827e0b9a3e9c05110e61f4a63fc59f14bd31f634183670eb531ee39f87548f5f1ebc0034ba7974e0e32427c8b3109d0a0e1428283060531e61cb838c819b027c0a280cc98ef167c3b04c7581ae26ca639c26b071931c6371879498df1b943bf4c6d849a0e32635c3b3088131a60b781430335319e341875498cb1a043aa4c638a22297a630c395071a051c573454d8a9a0c1a5cfc6d7173d317e102831498bb2b5c3c08c5b87c6280a62cc2090639107e28e85b50ee62f2c20ec59104f6051c58580648637107c03b841c86270c6c39a831298af17643c14b05960a0b9262ac5bf0b7a0192629c06100c60f4a071c40501c60c5a628ca2b07362902268c4d10a0d313e3d389a0989b0ca4625c2c707c20c0a624c6831699311e454872e960307dc5804b89807a2e22622c70308261e3a621c029005a1502620c67d0c7530fe2198756987b0b0415f8a00986b072c61a8bfe9877258403e4c398e7e29e261bc5f30bea2a8a5c6cb8d04391f5e46087d6986b2d2c1724c3388a612da618c64910821882617c02902a22df2616c029005a150a3f8c1510a7d037603580dd0fba22843f84c2b85820b92614c4110639309e39f875298432624610899098471ad43b04c218ab2260a42fc8bb10bd307e169873c910b22ec4424c1d8cfa1d625fdc5fb0dca2fe2418c84d10612fb6353839497bb0b2c39e4b4996921dfa16ec2dd0e792cc6045808907be2f745f6844493331d045984997811a022c371872317f61b1c4cb86e513312f76045808917b9302e5f9877e96bf2d7c3a74c0387be0c525f7c2cd09bd26861d3876492f72d243a7488b87c61e02293c0150032149a43bc5f50c451f6e3ed806a905319cc31947c590f221da3dfc73b09662b7c1c585988ecf1acc31a46e1872e1d92036c3a10ec901565f7806d1342306c4c4859b011a022c02a80530ece25fc41489770e8e300c4ce897b0cba19dc33e8683132e26544b885f318161d9446288cb0f8a1efc44588850dc21bdc3c7872308221acc1ec8bff0c4625cc0de8be0981701b44d083a7170a25ca4bdc7470ea520a62cd8989183601b45f78c2113421cfc4bd86e30dfa1bdc60e8997133220a44b88b958d061d4a414c1f70ea6197433e864b132a222c35a882892f72684046808b0e4a1c8c32e86770cfa1a0c3598997132a25c44c181f70be61204326888b10531f1446287608ecf2684046808b0112308c4bb882912f61114223878b072e1c94391865d0d661d9c46287c51116300c4ce86770cfa1a0c4cb899512e2260c0fb8b9492f70d741ad8c1e90532684046808b01120154029897310521e2c3c484010e4625ec1ed86b30742111c3b488cb18061efc4ce888506ce302c4b84829984625dc4b982bf1342022c044844508860c7c1cb8765118a300c3e2899d10521cfc1b383690f1e25c44b686fd01ae265c612c1f7060d308e0458089080e11141a98351183f307c4ce4bef93122fbc610cc031339307e2b1896c983b1bf437b89970bf62662601c55f13052fbe60d873f0eae306c39f806d18062682036cbef00de01b42da85e298071d4c32e831f183626443d3897f06a60d9c5c083690cee19f44bb897112e625b44cb8983132a0afc0fb80410be6072c601821c961b1cbc10e8b0d114d306e037806d0bcd2f462f98bd098332ca44624c178eca072c4688b5105c93056166838e982703140854c11903e1d92607c761181b207c3bf4c0b811a022c3a9865d0cee1c8c33e89970d662ffc4ca4c098bf61922603c2bf05c9) (ReplayFast.packedGroup 6 0x33de4f98cf18ab227aa659c511058234542ac855d19e2278c686886711ae1e0c65983e31a2d33c652d82c116ba345c65988d90ff628cc2fa8d0b1a0a30843998741188633da659c3730f0632843bf8ca519e232cc3728d050e82284268bc7430eae0d4c1ab89ae9a2b0b0454b89111322275c5ae8a3b19d22a442fa886711ae1dfc3728999151d344e3a183570ead344608a8adc9a1f1b1c3b74d0d926223b44758971058214a42f985f70bf217d44ed89dd0e8233a44e683e307322e4446c88d711ba208441c87c306ee327408881150f561f9c3ab80bb063e0b9a685c9bf12da23a46744cf187de32b46788a1299ef33a461b4cf191ea25dc674ccf70b7e16f43678b4f0ee1299e67483df19e2299c67e4d09951a29cc2e38a8099e72634009800f0022140a533cab914ce33cc5314a678e7e341c4e88a6114be29744f6855d0a220b0458889b30eae299c1b487e5146a20744974d079a0e29c42b28a4a9a0f154c2a88a4e94cf17cc2fa8a650e0a299a678ccfd1572336c6788a6d14c627445308a5f14ba27b43c18b5d0a220b0446c8a350ff617cc53287410aba1d5c1b489b299e3336c6788a7314fa274c53789ef14e21e0c5ae850d0582236451b87fb0be615a453a89b50e8234161b4875699e333c42a88a8c99e3142c2a889d719e227ca674cab919d2340e39f87909a0329ac54a8cff8aa229ea674cce919fb289450f8551144133ee670811699f30d5c3aa4ce999d227b4677c9f30aa227ba674c2c119b633a45368a6313a2298452f8a5d16ba144451a855d13660da43ab87410e8629946778a0699ef1dbc3b983cd0d9d33a66748cf3951a154453944698bfe11a206ec3f101b933a66748cf313ae15444e94cf585aa083a679c50d0582336c6788a7d14e22d742b48a37136a0da43ab87410e8629d46778a0899e30b042ab855113722a5c5ae8a3b06d21d5c3a08743151e2834677c5f319db3284675c86711ad33a653f855114dd339e43385f314e933964f885c713dd338e53b870514e92d761f1892f16ba1e0a670c7f5159d337e66f83430672271a66fc9cd067a27a266eccdd06620cf44f24cdd938e0c9c4e4492f873224ba66dccdb19ba29fc2e88a7099bb17242e58a6e99b72a5c53e85c715153366163830299af08fc3564cd59526167c5434cd3849a3182668c74f157619b46634ccf818e0f1c17b4cb399662712666cccd13920d1c4d54ccd86660cc44d34ccb8e6614e422985969993284c35a8a0e998f275c2b5c56b139d33160bd812e99870d1c0208220998328146508a1c997f2a5c2cf8a8a997b05d40444cbb973e0194237863899730a7c15181ba996f32443544cb580f613d435888df049d32ce4d68ca1135532c60c785ee97b717ec5ed4caf9522167c5424ca598b63292656c3e307de280a62dc7831942316a651cca319572abc35a8aa0995305ec0964ca3955e328c5504ca7986e1ad43104ca594362ebc5004ca38bea1882650c3ef0f052f4655089e315522f4450c4c9f80ee179a62fc02b00520be22f2c615059e1cf22f0c5e500f2178262cc07500e2179a4b0c51f0c261cf24abc96112ad021e0bf80ec8073021c01c4c47988e272419589a6988f0d0419489aa986b2a342cf8a809863283c4a289e497ff26dc06b8a0a92cb167c538496192c229c42b189b8919323244b28760978325a42e1853a92d315040a9853a927b0b44290873c80ab01542d9893c92cb1d8c1d089f30b3e27c24b0c55b0ade26d24aec8ad0ab6006a4adc5030b3e22b249cc01505a224e24abca9314f215744e0495393e627bc2ad89fa929f0184096494b942a22ac0d9831491ab06bc46a494793520d5c4f2494583962cba4a0ca0f06ae26ea49ec5890b6e237c0324939818224d617c82f704ee079a499c51d096612b42c484730a7523264648760925f0b0419a892b83960b92491c4b308bd237e354826f0d61235613581e4919328942cf8a228393072459248c38cc630d2460c79917c5006e484801a9177241446448b391fa230a458c8f5118122be49188ba915b244445948ab924222c2453c927115d228648e88ac90ff2404455487d91e2229a43dc8e9114121e648c887e90e7245443e486b91da21ea421c8f910f1140e486887280ff1d24281407d91ca21aa017c8e1005d011e00e88428073009c01c4043804e011a00fc07f003d00c603f8042803f00c400f40438062010a009c01300f90046008807c801f003c03e401b9296006a464c9470035230e4a0801a918324e400d48bb92ca006a459c953003522c64b0801a915f25a400d48ad92ba006a455c9450035229e49a801a914324bc00d487f92b6006a43ec957003521ee499801a90f324f400d4873929e006a435c92b003501ce039801a80e301c400d403f807e006a01ec03d003500be017801a9087237c00d407580ea006a01dc03b003501464218050800f210c003406b90e601aa3dbc8730f6d1f7e45087de8fa322843e847b991421ee23dac8a10f69206e450881a8fbb22cc3ee451b9166146a3d9c8b30f65200645988008fdf22cc3f747eb91661faa3e4c8b30f91180e46186029023230c40847e991861fa2407c8c1101d1fee45d87fa90cf232462348659192219a41cc8c910711f9646a87e4835723540d5484d91aa219204dc84d013520f6426883c8fab21e43ea485d90f2))) (q (q (ReplayFast.packedGroup 6 0x2a845d686cd1a920f4a02bc15b0a3a16d46168b0b00ae0cf419a899d1776290a02bcb0b0b6a1dcc3b7827b072e1474616837319be35542e2841f1796164402b806f133a2adc4138543132a1b346194d55961616d43b983970ede0dcc3c183e31aaa355c41386d30a3a16d461689951775209e0e5866d104e30aa6abc51d0b6a30b44ce8bba9aab16d43b9876f04f61474616897f07a610740a381510b2e150c27a86c71865353e0e5862899bf16d43b983970a3a0b045a7cd5311b12c2e2da8773072e1dbc28e8c2d05820dcc4b889df083a355446c8d5319be0f345a78b0b09aa165c6a785429aab16d428e8c2d12e210742e2878307c62eec4e64d53904235461738d2d815a14fa029c1f11a5a0dcc02989a51a9a29b2029c05302b727440ad85cb14b926161458b76883b1dcc3b7841d0b25056e4828985058215cc6a88a63175a28d41f18399066a056c3c14d51920a26145ae8bbb1469014e160837300a635326a4c14702a2165c2a18c1b89ea30ca029c5b50ee61dbc13d839706e6014c4c48c1b07a62f2c598810d172235241bb4d4d8b6a1dcc3b7827b0a3a30b420f8d4d02a2019458585971a9f027c6544d4d8a3a16d429f485990b213426a5c6d30c69352641e88dc9a770b0469d4d478ea61d5c68b8d4506d226ec4d586751a3a26f26a2cd451a3a280a6a2ca3d0cea28fa28cc5190f65346e68d8a0a9a87072c600c88316fe189460082e89a83180469fc51710cd2d265a4874e9a7b18dc319827903c934ee1ce8d01838e0b9242ac7fb0afa15fc27d85fd0976136c08885c18946095e42a87ac83e307c412b8d011572170454b8a7d1a7315445364d3789360dd22e0ccdb1a66297453789ef0a1a0b0433e85c114ee13ec2768a749a331e0c68c8d3587c628da5ecc31f05820dcc1ab8369141628e46528cad0732236446e8821105a1f0c5ec8c2a8b83181c366876f0ee218cc26981550b8134ce6988a610aa6293a698c5510ab2292212bc1f112a6095c697ca951a5b342c53d4d2b8f86237268ecca107de0c8c0fb8d1c84af095c694ca9714fa156452d4d278c0e1b3431a876f0ee209dc62a425784ae34964f98cf113dd34765fa8cd884af336c160825713ae29fc53885111a3a28ec1f18399066a1e0c46c88210ff630ac2f881bd1a471b4c690c67d0c6934764c8891119d22a4427d8a8f0cea13b63a0875284af0b0466d825713a613b446c88dd104220b444787c31a4228dc1f18399066a10ac61582171a3934864c48909084e33a453b8d210eb61d4c5a0831f0e82282453a83ef15e1348632e867514ea292c5ed856d03ee260e68b8a0884af15642ae8a4d058214a4288898314660f8c1cc8b9111b2235c46e8821105a1fec41c87c306ea0ddc0d48111022a348433e875b063e10ac173828104ae02ec3f688130bf608ea690c399058234843ad8753063e1d043a1842b1856276c50882170605260e4c184fb1a421d6c3a983690e8226f2690c67514a5347e1b4875a9a3b0c0c33e8a090e861d4a5a0c7431681056e46c88d711ba208441c87c305ce0ddc64e842d0266024c0ad811901761fac3fb4cd187de0c1227dc5fb0dca219c46b877e890f13ec243498394aa24044c18ce895832acc55dca9714cf156c53e495392a626365628a7889db2624484878319421dfc1f18a090dc628dc6748a770dca13b453a495392822b0454949418ab6156452b45138a3e11b422f44ed8da619cc30287490c661c7432a846f09da066a0f8ccdb0bc20dcc53381f1153e276454689f5154229cc54082c10a222aec54e851311b22374410882d0ff61f0c4a98a3d07c60cd41cc8c9d185610ac10b8303141e25045d54953922a26546748a9b0bf62a643a08d05121b15744dd4513922a26543c18ca10efe0f8c5078a3d0e860d4c674875515361b9433b8a9883e317841b98a6703e2144c469ca950d6f2ac42ad8a7a8a27336c2898a79121229f44e989071312261c4a489ef067a19b466881cb16ba0b0445b88b5146e220c5bf8b4719d20b943c1877f14ee0e7c1ce83f307e217d43758623159e1adc3d8451392a6336c160851311a63474545890b129a262c48689d5131a2a1c0e58b5d067a19b46688a39116e22d4674888316fe2d1c542862305ca1e0c3bf86eb0d6e1ae41cf83f307e22b8268ec2c10a221f9445a8d1d156633444f14d1d9a3a156c4ef4d1d8582144443388d70f060f8c3f288b519a2290c4ce892116c1334619e8cd091a7144c66d88d30ab62aca469c5f51a3a25c447689df13ba33a466f89cd19a20f8c46988b49a3b2d7468e855b148534762fa855b124226746748aaa8a270b0466d8a97122226444eb8a7f15262d74288833d1476334467488b7152217d443341f18a52336c289890914fa29ec4e989071312252453789ef16ba072c1608a3719d229dc2fa8d1911b2208441687fb0a32145c68e8a0907de0c8c181830518560ba40f8839f0f561f9c07980ba9a3b2cec51b4d1999421dfc50486e519671d0c1a98d1514e9144e2948cb31516242c4a6890d13aa26344f88a8916ba072c1608a3919d22a142fa8d1911b2208441687fb0a26145468d8a0b07de0c8c181830518560ba40f880d7073e02ec3da87ec9a3728e459dc74316753466650877f14161b943a183531506345633b8754996732cc686ca951a17156452c4cb39966) (ReplayFast.packedGroup 6 0xce01980578a522ae2019c06900660c8c19a833b0a1e015c2e589890739015e034833b066a0c8c02b8d1712ed015e160806900ae0cec19a832305560f2c0b0805b11022d1c2a8821912121b3c68c8a7687971dc43b783cb18b90aae19d83350646072c155405784320cec19a8323063e015c1e685c50b96262415581cb00b622045a3878107be24243678a770bea1f94284841d0eda16e413a843e879b1dfc46c888506460cd419d805718420f3402d82ab9a2e2ada02dc6b304323384314862308ce17d46a486cf14a9015e3b8876f0796308462e403380d2015c019805b0556172c4cb839d92122eea155c2ab02c2308403482ab073a1e0c1ef8ca10d66109c69a882315ea037c6ac8bba873b1acc16088d9110a208429842ab8ee21dbc1cb83cb184230ac2dc881d168e328459d88f480b701a402b80331842016c2e285cb0efa0aac3f78849073a1dcc1cb8a3707a717b4216439d92fe1acc16085bb073a0e644618cdf16f90aae1b986e305821dc43b7839718a616ec61583d3103a09cc136883706ee04341558a730e3e1c8c33b819b09d616643568509186e1f9202dcc2100d200cc02d87ef11b21e0c1f1839d0b7620443698a3c90231dcc1cb80690fde23643c183e30d660b044618999147d1fbe4108c2b072e0e64408877280b70dcc3b88397185620745a38ca50f060f8c4b84033837a072c01981610ee21dbc1e58c210b7200b46208914806700cc0e5805b0b961fbc4bfc6d314e51fbe1b987710ede16ec1e985cb0ee209cc0e586e314e60aae33e871e80b70dcc65287830e860f8c02d875506ae15a44d7405b8cfa28f2019c1cb00b600cc1f9897e80b7016c0b0c995132e2eea02dc55100b500ce2b981610b9a172c019416191ba1f0c46b883911b2072c1558a3d0da6072c51e81bd05822c2c5018d451a3a18d43028a3e80af01a40b085c50b961fbc4ce878115ae0f7c1f18b5d16622eb416080570d6634d4411881d15ea037c6aa8d5991ea24646abc6771681355602b82190d9e355420e85090fca17d453b4d558eda16e413a843f0ad22eda69ac2c118560ba41cb80b50ee62edc21f827518bb35242dc4bb786d20d4c4d540578ee21dbc1e58056933b23644108c2b072e1dcc3b88c210b76267446c882118560e5c3b886b307321dcc610888510220b04298c53105d11fbe03481cb0fde1e0456b8b5d16622eb659d8ab696bb1e041f18c5d12e315a468b47ef80d2072c0b085cb0b9a173c019805b132a08644c48b7c843316ec5db405b8ee21dbc1e58c2100af24242dc40339a6a236441080b7039615cc0198a3711ba1f0c1cc842d0102015c36989548067236441080b711ae20e441681c7037e072c160857306e61dc43b78397184216ec173837706ea0f4c05880b50232016c3fb87f90fea1fbc4098033060a0864287cd171405086646e87c311b2223c0de842d08560204154821704322b3c11d8bdb12aa256430286751639058603482c10efe236446e888510421f0c28783f312e2058461582e9072e1dcc3b88c210d662044298855114e624245d6453199c214c20b0c3f30efe25fc0b083cd839630841e6416187e623743e1897111ae20e446c882d05821dc41cb8c2106ee05846aa497f839623743e18971147a1b4c46e87c312e2235c41c88d9105a0b043b88b0b072e280c1bb816182c20c12287c57300d21dfc46c88d7107223743e182ab10420b0428783ef12fe2cc46ab8c2b05d20e5c3b987710b762d7432e8ce116822ada6abc77f039635541e6cd570ee60f344ce4d578b7626726aac8d910421dc43b7839707960b9c2dc80b51a93345c47a497f8ae61dfc46c88d7107223743e182ab10420b044bf8cad1a9230ac1cb877310221dc26a4c1cb147a1b4c585c8d910421dc41cb82e7016a345a287c57300d21dfc46c88d7107223743e182ab104202dc1608d49072e30ac1738377016204643fb8d5507960f346108d57037e072c0de88d910420b0459e802d11c224543d9850f0ff62c2c2f886389aaf2df42dc876e9aab154451b4d498ae601a43bf88d911ae20e446e87c30556208416087730ee230842dd881116160ba405a8b5d0cba2d046708d49005600b448a88f5177a347448c4d498cba2eb468f89ba99c3198c5dd8cdf933224625aec6b311b222144ce85318a6218a2585c1cb13392ade50788f5175926765be89958da62452408c5bb073b23f45be42ab904202dc1608b3d105a0f8c1cc8b5d193a10ac61582e706ee0dd415482ab042e06fc058811919b21fdc3fc881304760e743d98937125a25543a1835718390e7628786010ff501a603482818b96274a034c281139a0f8c3c1881111ba1f0c46b883911b220841cc83e3126225bc2b98c2b12e20e7403449718732062c216439d873a23b44b882c1039a09644ec8375175a0f8c4e6481b81ae269a034c8d9104202dc46e87c311ae20e416083e30732015c215837705ce01a404981190ff2206c1564811863e0c8435bcbab139102de160839f016e0b9a140c8ed12e22eea02bc8dd0f86235c41c88d910420b041f1839906ee0dd4173842b012604641408ce080a707c402980570d6d1b36009800f0079107e173813506ed056e3fa881104760de4049811880df1814339863480af0dcc02b8927134a278c5368ab30a3a16d419e87730ede10741cb827b104e)) (q (ReplayFast.packedGroup 6 0x1b41bb83750b360434118856b13be1a444d383250d6d1a4628e87570a7e14ec39887350e821d0c66580ad017a2f2c2cb886b0d220baa3e8c01110d516e6475896f05820e8420f85b90f06236446b8821118e20e461582e700da0ddc1ba82590346024c2d487cf0fa61ee440088150ff2074408c8bd300ce08ea2dcc41f126225bc16083a10b9e17343e888cb118a208441b8b4705ce0ddc1ba878101262612000c2c10742180c000831f06460cf419a833b038e1e0c46c88d7104220e41bb8375118e08c4086851d05820e84036859b0b721d5c68b853f0a761cc439a8741199626ac05680bd1796165c17588b10d2313d40de85e7037601dc108451b802222aa0e3c5cb1306071a000c6030a3a15cc16083a1083e1f7446588c5104220dc5a38b3d185634ec173837706ea2e443c08783037e024c14585cf02321fdc3fc87eb102602ec11d86910ff6146c00089870f751f7616083a100da166c3e88b4f0f05107e16083a1083d1f462f4806c883f322c46588c5104220dc20f47bb8b9a173c16083a10efa232c4628821106e2d1c173837706ea1e0405789848efb17342e782c1074201b43b185a90a621ec43e98acf113a1df43c088d911ae208441c80e306ed1df616083a10dda0a2c1ba86c3107620844a24531858214c20adc3ef07c6056c4e489cd0ad6176e59d89de82b70f8c1f780570066056c19d85db0edb345c3b3ca090ab22812301cd3114b917b620e8a628bb700cc02b815b067a16e21e6c2b7088909fe69682ea838f172c53c415b87c60fbc13f815b12fa2cec4ba415b84fe0f8c1f883ef07e615cc16083a1038e208459e8c2b1a760b9c0df80ad079a320c2ae856d01ee02bc52e851d0a7e166c03688cd118a233c44d8837168e1f144a184990bde1dfc26e8acf0c021b940ad43cd87c60fbc2b983730bda0f342ed88c5168e345c4c185591981176e1d08821185606fc4a282c105ce34ec59e83f107e601b464587630b52038c3dc87cf0f5a1fb440787d70176001404a87fb0d120de441e88dd0efe2e943e687dc879b0fbc1f185cb1305071e2b9883b119623641e6806d104620742f4880b0bb615745c789490efe0f8c1f78573038e2e94300c6030c01176e1f183ef0bb60fbc1f185ed0efe15cc0e38ba51a2e18064cc8a1089330fc41f982c1074217343be87db159e1ecc3d8815b09321aec30086948d131a3411d463f895a066a301ccb3146d071e1f883f30fa22b3c3fc81c68bdb24fc49b85d91259176e47388fb11e617663a18d04838f01b42d483a10ec6322c1f883f305821ec43e681c704b61b0413083790232026400180050fca180c31f864304350f36465806d0b520e843b18c8b11b220ec1f883f305822cf46158d3b079a038c0df87ad06f2203c11d89490d1223022dcca570ab229e22d6ca690a1f147429f446781de255a1e6c8d9107601b42d48c8b07e20fcc16083a1185634ec07181bf0f621f4c1bc8acf102a173411d87cd0efd09fe4a0898c846730ac69d81bf15b90866236853a81c70b0469d82e70f72024c3fc811880af015c035c219152d015e160803307420f34287890f131e015c0338a710a1617642dc878280af015c4eb8991131e243c2b982c1074201ac13f8467063e0c8c19a833b141a28ec4dc874314e2142c2ed878111b2235c3fd88c7107217c4036876306ee0dd42d685af0d661a3411882330f722a4456f87f90d560464357808f09ee22b416a80e30021176e3a186f11a2a2a3a233c98f121e0b041d085bb08ce1e022ddc2c107421bb4378828b15222a3c1ba860d0cee20ec41e882111a230ac4a28763037a1d9c546406b80ae275c4c7890f0ae60b041d08a710a1601ac2dcc8d911ae1fec463883900da1d8c1ba85ad0b5e1a340d4825b0fa6205411d406b92a2243c4c785b9066a28ec1918a0d07421e045bc87d100d61f5c3fc88150b7601b43b185ad0b5e1eb4360841d151916ee16088cb118a20843fd883706ee0dd40d48691047601340e3811901620baa2dcc2c1074214ac5bc846791b2235c41088c7107202dc69d806d06ee16b423387f30f5914ae16083a10fa21f5c3fc852b00da1d8c2d685af0f5a14c669d825b167e2072295c2c111962314410883708ce0dda287c2c10742169c03688c5106e2d1c1bb83750f021e0c5c885cf00ae15a44e988cb0ae60e842878323066a260a287c28b10420b046158d3b05ce119c0df852b0ff21fec40986910475119e16080b705ce02c408c43cd80660fbc1f18057079a119c50644e991221f8a233cb3b1475107633e8b40879b0f8c1f783cd12e227221e6c41d06760f8c1f783cc883b169c03688cb10420f8c1f782c107420b9c05a83cd8aa2260a0f8cd17135500ce1b981f1006625cc4fe8cef1a9a27b2099c7410cb5014e2fc85f70f5d00ce0f8837300662a544c880531a9a2982029ca9713ae263c4a882c10ae6014c51d83e307320cd402b8133125e30ac54681bd14e2142c1e6878111b21fec2f88d22879b19f46a583cb8c0a181c1ceca8f05571b9454841938e8633e2099c33507320f8c160881d16fe20dc5a3884706ee0dd43c08783085a059414584e902661f5c3dd87fd10ea064c2ab85da80a726444888bba8067014c0198cfe81bb0fcc06e403380a607c401982198aa229f20b0ca4707c22862034c10d0b25016e143828f0435) (ReplayFast.packedGroup 6 0xa401685448edb118429d46dd88de20a235bc6d30edd1a4615b872284b3068c12c823a834b06940e8468f83960872344c6dd16c918063eb87c7003d17b62ac89ee8bb71d0468a40dd86820372147c287051e087a2ecc2650ec5173e10f821d04ba0aba2ddc1f719b107ce2ff81f30c950e7e1cf86aa8b73114c2d8c4c708e515d60868378835306a4344453190420b9a295cb9900d9128e5cc82e68933147466d44978aba28da234c59f00d9119e0568530883f0f8c3c143cb9952165a119c2330b210e8e3628632873f235431a435187323272145c2d50503185439e423382f6165a0f8c145013e03220e3c1450a850646160839f1901063e26187b082cb08c43554001800234920adc3a30ec6096c1ba40f78d820722079c2c719a103761f1803280d713140cd40338736063c216400592e6003c009801110f900060198001000a278c2d889e3074232fc03688c5106e0b0406e8a8b06ee044408a806b109a232c4168821152e30ac69d82e7128a06fc5508a671566336c07b8085143203cc18240f79346259c49280bb0fce1fb453e87ab0f72144424b857c81bb278c2d88cbf00da232c4168821152e0b041d082e7015a299c0b28ab2810b1d0c5c34005800200cc002831f010a275c4ea80b707de27246638bab13bd0216002800100660c8c19e833b010a03dc05b80dd150d0216002833b067a0c8c04280f7941a2a4c68989b8810b001419d833506461db404240dd9416344c4db4085800a0cd4191833d067600cc00081c707e20fcc1608a8719aa247c4af899b00da232c4628863109a2d1c3bf8a790a2215643fd857d0afe138c2278115159e1f6c06e87af10a211a42a740078b4e31fa002c001006600144eb89d5016e0fbc1f189c9139a331c2ed400580020b0401983a1000e29fc0028085103a2d4441b8b4711a20ddc3c1857500d902160028085074230ac69d8945037a06fc546815b14fe263c487895105820e841b988c900da1acc26185a50f9e336c53887830a22236446b87fb107217c41bb8635022a19d43d985fd151d021653f82c107422a4c4138a8d1572056c03680f7103a20dc042415b918a2d1c66d878281ef0e8416082e7015a30ac0de8373119201b4359859b01c62cb432e853f0e6e18d2071c8b7116a20e4042cb4706ee15d43c1400587de0f8c5068a3b16762a4c1408a9302b60e8461581bf037a0b041738d3b1526209c5468a7f07e20fcc4c7890f12a20dcc464806d0d66130c2d287b10fa62b3c40a889d0ba6021400282331a821b0a042c8b711ae2cb43bf865d079618d2002c8390009001e0008033010a107c05b890b129a262c0c88a87000e20745a88b4711a21df43c14007816e262c4a6890b083e001c16083a106e630ac69d81bf01ee26dc3dd878311b2235c4638839119201b43ee837706ea130c28487d301c61fec40a80670d1103de05b80f7118a2d1c5c88a6e81ef02dc4c5894d1216107c3ee877d0e662f643ab408587de0f8c145808516a22344036859f1a350216003828b07c60fc41f783f305820e8459e8c2b1a760b9c0df83510b3e172403688cb118a233c4268b470f8a07c4057855d0ada03dc4a185ef010a137456786010f5e145c42a41f180da23145a380ad128a1d741b981f11a2e351c6528733176e128a1a8c3e307de346a145c3e307de0f7c00382c107421d74145859f00da232c4628821109a2d1c17380ad0932119c5218a150b921dfc37189c106a2128c39b85090e661cec290851f0afa1fec4a584950d1e1ac455544a38a7e150426985c30072053c08544998ab62b0a145ca870323156c537400785820e8400380b7121625344c58a5f0b4e01b44628837168e0dd43c0878316f20a2c2e7852a816f167c2e4806d0097207c3c1400787de0f8c55c800714be281c51a859f00da232c41089450bd9001e1f183f107e60b041d085a700da232c46288cf104221345a387c5167a30ac05b8d3b05ce25140df80b1016a12642e4850d0efe15f43fd84e30d1e113c02584a310ae014449480068097012c25d85ef0aa206443fe89490fad126605a80b10b4e01b44628837119a226c1f183ef129a262c50584990e86351a2d8c323067a0cec50c8ab31a262712298c59b0a7d00060008d2882cb05944f18d13143200e41f08a471a0a0da43a081071552033c6124165938a15b452d40578be6198c3124005812602541bc886705121a22000c0570ae600cc00089d714c214742d8800506460cf419a833b141a2a4c2dc8a3a800b263c487895105820e840028a930a62232c4628821106e2d1c17383770f021e0c5bc8135012616ec0b28b768a630b041d0806d0ec6130c298856b027204fc1bb82e7104220ea002ca61131e243c16083a1000a17644628837168e0ddc0b287828bb30b041d0806d0ec6166c26185311aa615ac41d813906ed16c61f783e3141a28ec2d8833d06762a4c2dcc5d9137116c61f18a3b07de28341f9800516762a4a2b5c5b10f7221ba002c00502b7232c45c815a800b29841d08827131e243c160806d0ec6166c6a9883b000a04fc173828196a222fc0adcb2d0ce2293a002c4c305820e842d8886d10e221bc3f980511a76096c35e881d16a20de445f8119165a000c00280990cce1f7c3f2400180ae15cc16080330742056c00089d10b720c7c140878311b2235c41088c71072)))) (q (q (ReplayFast.packedGroup 6 0xc4488809b8b4e256a04bc2bf11c2007443388550bee1eac06880af013500c6112835b06e6261449388f5001a002c00482b910fe1e5c0168027001a002c004802b0062245433f856f177a08a435986c510f207bc3b0891d0cca30645ed40318f2e085419382bf11ca0034005801d001219ac59688b7117a22d444188c716fe214c4488b4715b61d943b08857075e1acc35f86b50f5a1f3c3d888a10f920fd4391871f0a0219e443c85f310ce06ac17481c50c3e025c24985710061025e47288e1003a11fc23e87ab012e0c14413883c835717cc4078adb057e238400e809505c6189423187ab03f206ac1818289047915be016802b0cfe18ea112c00d0016002445782250ade21ea47cc02d005216d437fc51d0a850f262e487830afe0f7c086838e844b0d941ad83b9004e002c01582b90dfe2c9c112867907fa084a1adc8f5130a23e41ad8ac3161623a4006800b001222ac45789370016002400683c910fa0c9c49383ef058e00a401388bb12221e74000836512ce249c488879d105a2364650849918852c2e006800b00122bb6455856f8ade2442561c0090016003455bc911156e157400d4ab791d200a4013800906d2042c083819701d9265e006800b0012166c297877d117526265bf894486b7261449388f911ea0fbc006800b001224443cc835b10fa02dc28185a700da23145a38b910035169e006800b0012169c4c4851d11750d6e4798029001a002c004802b132e0be4455835b0ade21ea250c44b0941299e4188306930b0024006800b130a242439f89110aba34144744a5786d22c824d2c7330f1926765de8918932f23cc014802b132d1b8637082fa879323cc014802b07920bea4cbc35d05f126461d9838c907b0fdc56743f591ca0034005801d00121b8c37a87810efe21e41fa883d0cbe2e5a4c6c24b0d552626006800b0012166c2d38c2d117526164ae88aa93071ea4488497f90f625d606b801a81eb06140678029004e03d408188e892e70f9418149718a2215f24b3c305019e041a37fc02700561bfa4a5c66d03962fac3a74941830205ec1c848e790ee239c0ce49378aaa006a37fc2b9045d195632a86590dfe0832498c5f70bf21eaa496c36b0ead24a6085810702e20672479c9090e76310c4888551120923ae27a859691cf05cc3c8487782ea0672438c1cd10ed1f061b18483818a0bda1e8c3cf07a201921cfc7410e8629f43a8831f10e20e7c47389c506d6120c47946018ee21dbc31a81550f81120e5548a1913c607dc23082bf134a249c3008a8b0a22120c5508d27155e296c2fd84810cd2219c446864c91cf239c53e48c990621cba300cd4d0b6a1dcc3b783c107861354032439f94fa23ac398892915421d441cf86b30c6a06f455a874314320afc16f874115521cd418f836b06d2278c46a8a4703ee0e9c172881d15b60c0c1ef83e114620e541c6827711910e7e4948aa1156a1d0c50c82bf05be1d045548a7d0ea21ccc398831f14b612044988a47125a0dac4f181f70cd20e7c44686010aa629b21cfc64f0c9a1b8c2fd8aaf0d8a0e7a300c3a7118e2dfc3008d50926329f41b4892d8ac22712494c31f0e861d0453e887108c2120c1b588eb938a239e2b08a5a913714443fd46018b361da2241caa90be6186450c82bf1346259c4f181f70396198c02b888111122ca456d880d17a2192c183821d0902120c64380db01ae1802438c74314320afc16f874115521d4439a8731063e21c455a88e706d60da44f18a4703ee226c1d382e510462074405889115b60c0c1ef83e1146223ac55085f31186198c359821b0c960a9c371871e91d718dc69e81db11aa0e341ca88c9828e0f72438c74314320afc3a08aa914fa1d44398831f10e2278c0fb88eb1462232435986d31542230c06f83991102291c56d8369060e035c4e248fb911a192a464c9e311362aa450c82bf0ee218cc1cb8aa105ca198c411889111922f42475ca7d134a249c47587710ede0f0462a88f39a722a5a475c87113c61d0c50c82bf0e822aa418f89a5124e1acc47583970786230c3448aa091d729f44d2892711d62f2453648718e86286453e87350e660c7c1b3836b10e2291a475c55314b5226e0de81cb11d521c615f82df134a249c4e280d710e223cc51888fb10560c141ef889b125123ee4e2887105be26944938b7f05ce0e5c3b8877311f624a62ab8a6c91f7150462a81f104de0e4a479c2bf07c20e641828aed105523ae31b8aa091cf1ccc4e2887114fa1d0c50c80d7057e0b7c3a08aa9063e2ad4473881d0aae2b6c5368307060a15044b481f707be07c44f1836711d6291c1f08a3091d71cd41c7839504da0f72473c74314320afc3a88731063e0ba417381bd074e18dc5238aa106ce072c4f148c98902296a44dc5410a7607c462a8875871e09b41ca4871815a02d42a08a6c90df30541c9829d191921b61d383350396221441086230b831cac17245839322004400788ac889f2194433857f0b06113c34585d3097e170242bc3ad0d821d8a42ac5f90586219a428c34d062920f601b87b1105313940b58ace904f0c141468306845708141aa822a902702bc16282e690230e9c19b8821110a0bb417280b3015e1cac16186230c4a1afc360846315b91ff66678b1e8fdf19b43a747df8022004c01d47dd8ba62e923e3c33d104d1eee37a86568efb) (q (ReplayFast.packedGroup 6 0x209e15f83210605206639d8733062a0c640be80e68ccf308433347fd8b760c0c18281f701ae26f22ddca750b762882004c0090ff90f4600483d08fbf00243ef468980121a22407c00915c91df60048ce88c03002430046cd80121b32383c00919751c160048cd280e7002403946e180123162367c009196d0156004805480e30024038403b801200ea03ac00900e900f6004803c807f002401f46678012315230fc009173d186e0048c608bef002464845d780122f222d3c00916f916360048b608ae3002458e456f80122baa032c00900c9159e0048ae68a7b0024367452b80122ba2281c15502920e42226c4d508e50fd626384b4877309ac127423d8296110a115c149025d089619382bf160a1d3a0e4c2f705f60d840f341c1874e1daa0d5cb25039206aa02dc1f500b6192a0d5c1c115b90076004803d00760af415f82c11162210c3a38c28801b1d0c5ca400b8a562cba004c01d001a002c0048911121225742ae89211a2623a20d3c60d0e0e26320d0c7050f1d057e0bb80e682bb05dc09740f587320b0446140b3875e02cc17640b58bae2e9204dc6e50f01025e2e88782812319ec115405d8b22016627e86a8808b05740af8782805b0a84107402b880e1e3a014c1a703420b92013c09115b9007601388f1003a23f447a800d0016002401682c7108600a445780590012002c006802711e223d401682c7108600a4457809b008900a6479802900560efc17d4045801a002c004875d03562444004800d0016011401388f111e600a4015805d119622e404b8921016a0be202ec02711e223cc014802b0dc100b601388f1003a23f447a88f3005200340058009005600b41f0884312220bec1cb83bf115e1e9c04d8765004e23c4004800d001623d400e88fd005a0f8442188f3005200ac17d83bf00ba241445789110f4e0be402288cb1172025c49080b586c615a443d40598f4e2442016c00d0012002c47980290056009c47882f9005a24841b180b4805b0114016801d130623f2022c02711e223cc18f8c5e805b009c47888f3005200340058009005603d44178831112222fc04b892105f20d844358059177e266443c802d122a17cc112864c805b00b4015867d0089089600680090016266443c8909090221fa04bc8f3005200ac01388f105f2003400580090e9e025c476835f047a21ea07ac8f5001a002c004830501ea212445c82251156009c47888f300520034005800900560be41dc88e906be21ac3a780978cda025c48a43b991ea0034005800912e9089647a8305004e23c44798029001a002c004802b05f20d8c4bf41858b421d9207ac8f5060a009c478801d11fa23cc014802b05f60e5c07a4059804e23c447a88f300520034005800900560be41b0844d10d5009e00e88fd11ea24441dc89270f420f9402c818511ba1f0c013418591ea242400e88fd0772249c5d9891080b3242448883b9124e007447e88f5105a23645d9402791ea089447482bf003a23f419080590052009c18280cf030a040a1d2c3a51a010ec61d282e504ba10aa0c2c185033a05cc0b783b087730024006800b121224441dc855b11550ee611288e9003a0164014802700121cfc47383f48763007447e88f5064223cc006800b001210b41dc83970761124e125839481eb03d4216444f854a108a10bc821105a1f0c1728303042e0fda226c1f719bd0fde1d3879b08550fd608180ed010e05f43c843b986420f8445143b1871e210a1adc61b0e9d0b8e0b880ec850719ec3ac4225801a002c004822515d908f62b1801a81372444006800b0012026a112c0090016003416f890901de00b4014855711761504399801d03f31d5c3a9868306d90076006800b0012007455b89208357017445d40d18eca0e5c1e4405d80b200b4014805d0a821df428e85c2816b21ec48485611201011631b80318e621d4a00ec35b11e600a4015801d11e20ecc17d401d86b623d44c28927001a002c004803110d6007448a8045115e00b401580b5123219cc5de40b5864e025c59688bd112200b4006800b001200ac0fb8bdb1142181c3628638812f00b4015865d0cce2672022c00d00160024435801d077226543b8401d86e600340058009008a22bc1dc8097003a20fc004800b001a22bc0e5866d064e0afc213874f116e220c5bf82e905ca04f41d8826710e2325c450401d803a025e3ce8910803b0024005800d115e072c3368327057e2394470801d0e9e22dc45a8b7f10ca2d1c56d82e902d2025c4a587290bf217dc3d580930162024445d882711f224443eb85030b921dfc2718584812f0024005800d115e1acc3b84045839619b419382bf06e6109c472801d0f2e2cb445b88bd116a22fc44188c716fe202c5a38adb10ae0ba417283af03561ec43d687cf10321fcc427816901a202d40578117012e1ca4312844d008a330c14182ae82d30fdc18281690f0506ae35f8d4f09821d82068c32703960afc3368b2d116e2dfc17283af05d20dcc3f980d10356024c08b41ab8f2e0c9c59688b7118e215c00e82bf16fe0b941d788e50ec21afc3e787eb116a2d1c45e8891001a002c00486b511420fd4359839705d22b6c479802d005224442b388bb017602540488867089e0c142f8850307be1aa428e838f0b1a14f2068c32703960afc3368b2d116e2dfc4cb82e8806300340058009044a) (ReplayFast.packedGroup 6 0x1cec39b858d146e29c466d8baf16b21dfc50483df0dc60e341ca8705078629dc09786e502ee01fc53a4c7998f2334653d8ccb8bd2175c1e0866698f3330c3f088b7118e148428f801b0a3a1cec66587010e062e5c0088763082a31e2665ca6f0e6e332c53b86ab0d922c6c25a84f51349330e3f088b7118e148428f801b0a3a29bc1268a77198629ec665c6b518ee29c2661c5210a3e006c12086670bd11f8628f87330e6e1f84470c65d0cca29d424386718cca29d4290851f003608044e986711495121e32b84870cb119963328a4a8fc31d3c3f08a09064e23844f747e1863e148428f801b0e761ccc3f089ef067a0ce44e98a3703fe32d61fd83148fc30c7c290851f00361cec39987e106320c5440c83fb018a28dc65a834313a51f8618f81ad03fe1f844e98343146d238618f832d066628dc4da83b311c11e7e3cb879f14f6163451b46f38f022de4379496784ce259a610c24107191466610851891cb308447248e79842239a475cc2111d517a661085e88013308400443d198420f42344cc210d11203e610880e8efb30843be460198421802660cc211a991c1e61087068e0b308438246cf98421b3a008cc210021003e610800e80273084009461f9842187a30dcc210c3517de61085f6985f308461745d79842175a2d3cc210b4d1636610858c8ae330842b840439842010a032cc2100c9159e61085668a7b308429e452b984214aa115c39304560e3265fc015035e0e4c115c179045532ee2f9865f0c4132de61085b70b66019265ac73b0a3e148417c81d5007532ce062814d029e120c39d853e926f17d449b4ca9866e204a649cc2107a21dc413c82fa8a373084009851a987730842ee85df18752e362e285c718721e421d2c7af0f620b0c1d242a38f1e0a8c18e4b838e6e135426b854291d32ca456d8c810e560c1a3e8ca0d03ee2a3a366cc2111d1193613d827905f9139e61080130fa110a6610874906321964366865684bf0604649413d971a015a02dc32303ee198c2f981cb0c4a22044448b2915b620345a88ac30c9a0c0c183805b04360b9417484e702ce097c214813d0fae2e0a653c5b30b2d327635786a9053e093a64bcc210022003c0098842991b1aa464686ac8f0f1cc43c386a89923308437b86cf0d5a1e3c646c61519070a74127489f913e2ac2141c741050532060fb86690c9931fe00b80e697b305dc5ec4c618ce6195a62fc6e513f1317620c8417000913ae275806a98b30fbc163830a98ab1d8440f8bae98a7222c40f8976981b30346114c4389021b945b14c3192ee30b640f841e922b1b9448a4c2989021ad45b14c2593ce0b1c4f24c19899212da603ca270396272a5f5cc3113912f96190833513912f66051812c97930cac1f080328fbf308400787de977f001c53085a114fd2ef6123838c9777080c18a4bb782a20f725d6c355072a06cc1074bab882e2e7e385878e962730840088013001e22ba366c17d16250a8e15186cc8ad315a44da46cd98421b325cbc6b50dee29da5c4c2df171102de3cc80b696fb0b7c5be4975865625d2438c687194d1ae635c8870971f30840a28064971308540004b7d8eee00024a5c33d129503763d080dc80671e9c01940f5866a03d21d2c33507491b7636a86dc96ef13f465a48298bf62f9207bc66301ed00de01b8828920b1e6c4d048ed8c2a23b21cfc73f073d06a612d81a88a271824289462d8c5a24121dcc1af07712d966108011001e004c43c48b39842004400780131165057e051815e96c3277c1028aa496bb30845c446cd80221b325a7c3ef19b12d0e1908c06967f0b6439e422180820d04110445b88b612d2598c74705a6104418a4b27802a032258fc67d166d2c7633e8c2696171e643b046418c8223022e6c5cd17492c162cd853a95ef0e843b14a6794ce224a576c1af03cd0ab63418c26850b10b4218828505592bae200878e95d30afc183428d8fae1bc458b828d1585201e18388070439229615f88a495cf34145c080c895cb005c064480598221e020fec80503f92b763a18ba2958717cc3254ab7859621424cec34d0bb5265e35a85f517a6188c1cb81bd05e91fbe1a187ee922b0f942f9866303ee245432549958f42167c44387a10b922eba4c6c3a7057e0b9a2d7c5af0ec90c4e18b8cf5062526163a38b429307148c39e497f8a4a2bda4bbc39b0ec525d61f28af292db12cc2c8496784c210aa4adc12b072524de35a8622924f1ce4398834f062d248644888db1181247622a8476923304ac2cb491597e61e02488c45508e5242619188c2920b1154226490190ce20ac57940a5814e029210cc51f043123f6062853e91f30b341658a030736280247ac2b90e3d23ce33781cb179a24ba0d0c745034116c656585b091e328045188bfb145500b618c802d062d12260a98489002e032a476c24d0d5d239e17c82f502a2239a475c2cd05ea23a61dd83bd00c9239e13d806491cb1cd41c7839502aa09b4032451989ae055403245178a2e1462470c2cd0905228e2c2857d02c604e467d45e98ee61dbc1e185a688cb1afc23243d392ee0044007801311610a1e14385e90ec90a1e46887c307a501163c08b79008a0a1c567489f90a629143cf8ab490a71e5c3d28a468c530094011862880a3014444f86c2909f18742e0483f8a3a23ac5e5483d92da0044009800f10f5))) (q (q (ReplayFast.packedGroup 6 0x147c00d851d14de261c4a489070e761cdc1ad8a37068606cc0d6834707de28240ff89d3171227bc1a582f5199e0e5c1e2816b0e0e29ca1a3c51d14de081c53e830f068e22d21adc39b07c62da44bb842d0856168c2d289670f6201121a1c30f116a2b6c5a388b7040e29f43cf80371442261c4a4873b0e66142439b83cf0dc6038c50482c707de05a41818c8710ce190c53a86f30cae17d43398a7281c70c3c45a8b47040e29f43cf851d14de00dc510873b0e660d6c1ef834280db22dc46383a10582038c03643cf94fa1e0456b83df14120d6e18a8bc30696274c5c489ee861f081c53e815d14f6147c3998737061e2384596430f850e0f7c1038a7d0a3a29bc18788c5068f2d1c1a1cb5914e10c3e14383df040e29f40ae8a7b006e288428e8a6f061e27bc05b8a70861f0f0c5048521063e081c53e879f02ba29ec28e8a6f0e760a3440c8483072e31c2146c3c314120c7c290851f00361cec0d681ff05f2274c062834713690a1e1e18a09063e148428f801b0e761ccc18a831703fe274c19e834713de26d4062830e840f057453d811b06b6232c45c83430e9e0a1c290851f00361cec399831f078628242038985062a0c5c3c7820702fe0a321e1c31f0a42147c00d873b064e0ccc19889ef136a274c0628ac886b70f0c18f828702ba29ec01b8a210a42147c00d851d14de1cec399873714e2167c5a28c7700da0e5c4f7835b09060bd420381d519990f0e143815d14f6147453780371442148428f801b0e66142439b834314e2167c5a28c7700da0e5c35989ef06b61024203840b14120044163874f0e0222dc4d2886510ce171427a857d0d521a2c53b435b8d661e443c784fd0e062e5c0088a7302ea077422187150c690a1e51b820102ba29ec3d2803714420e6c290851f0036147453787330a121cdc5388b45119622e41438a750cca1d3a143ca6f146e1e94510839b14e22d14462884d106e167c4c38949120e18f41ad87910f1a0f7c1528ce30e1a004420c8a09058e0a1c69b435b946e2884537835b0bc601ec38684f90f1e196c104841a86b7171431e89871292241c0bf81810f1e01fc6718a0909360b1c1f0837486871ccc39b865d0cca19c44818a748403148428f801b06720d0c4f789d303aa0802146c70100210926124801082bb05742c68a370f5229c2100c73b078505761e786d90b4e16fc0ae89ef07a21dca0aec15d14e60f3c3638a770bea1b6c359858d146e00dc51085210a3e006c28482c1040219c4336835b13a62d9c146420194420e6419c8a770bea1424100835b037a2f343e5435b94420e64160873b0a121cdc0dd823104a632e414e853514fa0f8c1ad883b06e914d6399878e879f163451b815d14e600dc51085210a3e006c39d85090e6e1dbc3338537079e27bc19c83990ee209b413b81bb0ce2080616087c70e9e274c45b820119cd0f3e39d81d9079e0bea1e1c31f068a0be406289b486b722e441082c106721f2c1ad87fa851b06f40ea87cb13dd0576290851f003605740ed86670d6d05760ae86d30e6e1dd429a863882bb05740aa86b682bb1cdc34486390a6a1dba01bc03719a2046e3d18a70806f147453789871292241c39b87e1116e22d44638865168e174c539811b14fa05741cb803707be0dec3c08b790f06334c37185d514f61d8c3b286b3098616943558a770d7a1bb457040378fc222dc43288b5168e174c539811b14fa05741cb88bd1122231c290851f0036261c483873b0e6e0a3409883c3028e29ec1ca87630eca09340d786b3098629dc31a806f0d7a197433f8a750f62274c3728bdb1052026c3bf81f5006d0a363f088b710ca22d45a385d314e6046c0ae83970a3a29bc46385210a3e006c1468cd319890a3639b81af04821c1a0aeca7d051a147453785210a3e006c39d838d035e17a453d815d14e117a63698cc282bb1cec284859f0791046e2e98a730fc222dc43285210a3e006c28e8a6f0e761ccc284815d0dba33bc0328ae3071a0e3c123810d0292046c2f4801114f61c043ca85c512ca15fa571c5d314e6057439d851d0a42147c00d86dd19de01943f088b716fe22d41ef8411082a10042098a09002228dc3808ae3037a077465f89ef0bd22d0c1d38a7a95c72b6c290851f00361cec39985090e6e2b8c12681b314ee33844f782bf0fca17ec6308a7499c31cec06382fa95c70e4c0dd814503de33d236ec5d314e605743f088b515b622dc5bf85210a3e006c39d8737072e1b344f786dd07be10441bd8401141228dc5a18ae3104d1b761cb85d314e605743f088bd112222dc46385210a3e1474537873b0e661cdc36e83c3198b29ec638c9650ec91b7600d861f00ca33840ed826d14ee18d403781bb072a197453a81ef198a17ec638864a82bb148428f801b0a3a1cec399873700c2018c36e870714ea06f40d681af03ba199467489ef072e08945048411063a05741ca4cf585f6209c4f74cef80be0904674c38d072610540974ce1849a1aac47687090969337e1db83b500c9330e39b863908de14d43ba8c7987860f0403245d398f229f428e8a6f19861f8445a8b47117a224445b88c70e761cdc6698a7b02d60e5c1c6828d87be12643c1416b930e25244838bd30ec61d9453b86b30d821afc2d286ab0f5a1b8c37a87810efe29d40b585d30cbe0a32669ca7d0a3a29bc290851f0036) (ReplayFast.packedGroup 6 0x2f365138a3d1542276454689bb134b269420f4ba9955a25b63728aa6886f259c29f435f86be0bda21ac4cd03350e76066849b02f2259c28740cd8ede0332188c1e904f9079e2b28a7082031d0c60f40cd827a0c444b68ab9179a0dcc1eb8ac9073a0f7c230865d0d0619dc02484790072148c00980630b2e164427e81e70b8a1c8c045843707f6122c21a85e9019a016c08088470fc223643c18799175229825e6c3d715922f0c5cbc013009125b61528297073a1c8a188c13d172e0f5c564831112da0f5c2cb85950a461494370431187ae2f0c4a78310978717742c888bb8a46149403a43118622004c00788bb003615442c1494f8026003c4a7847697531e645ceca4f0aa629c25cbc3d7027a2e5c5ce859692cf027c4b34b9d80ee25b25cbc5230a4a01ca5c5c55314f91556535855514f52d9e6518ab492db012423c8017129d0e7626684788543018403183d8827b04f41ce8b59002225b45b3860b0c620a825b3c13d073a2d640088297054a2d9a5bcca3d074e27d25b9caa113fe28644f18aa9148e32ac15f8323074e230a5b3c01911a71c8c2668472916b14fc06288d3113e2d9c45a8b7301c52d9e54e8ab315561e0c5ce893692db04f41ce8b5912da00425acc18102f22f2a55dc8850c49269669580dc917b1b7455d8783117a23624b6c96d0c2a2b8a4b6c077073a147400a896d09350e7609e8019134a0e7430586310542004409481810b2a30cc256847085430b641508247848e06ea596c413082a0042071c0e30e9d22d655a8aa1116a2c1a58cc9d915322a6c507809b17e62fea583c9e30fde291a4d2c13d13492b8e152829d0d5522de45b8ab2934b006402484710c1618c403084c7134a2b260c081790b29269600a801116ba04b414e85970e7606ea4cfc419082e00424b6c53f12cf0514096425380be094a4b2c001145d12963ce8ab3094a2ad24b1ca7d15522f7c52d48e99946194c470c799151920ee4f9879913fd04f641d813d00f2005441f812d028a143a3e3c2c1175119ce2fd864a8ce31f444eb44a58f462a5a1cec01900910c462ee8594827b01ec16c883b107e14741c4813d0c1618c433f867303761cf41888210827b20ec41f837d0eea147416c801907be118432e84a50d0619dc2398063098e133447686710b2217143e381bd036207b439e87c10e86211c1ce8a59153e278450b89c3154e07dc197804102790e761ce88bf8dba22f6442888f0c4a1a12423ca5b13c62abc55a8aa114fa2aa450c89c5090221c40fb80d7065e23a444047c78a3a164433b84fd0b8a23b4341883f06fa1dd41b983df0cba1f1c1fd848b00b634a43f0839d91b21e0c3c2879907391f86442888f0ca61a123e3c68300f61f1a329c6dd0ca51a1654d8a731532294424088288ca7189443889f903962772252c83b107e0df43ba83df08c2197442384a509ea23b4560879d0ca619e456288b68ca720ec41f837d0eea129427a88ed0cba211c560879d09de13f42e282d907be1f841fd84350f06236445c8653037a22f44ab848319ba1d3a329c51d0d0a18443294435886a1c8a3f0c07b00321f1c03184728f3b1e743f08ab08f3b1e5c3ce8a94917b2aac54e8ab114f22a4c49b8b9d1721129641d851d003212942c8489f88d2227a45bcaab153a2a94558809b173a21c245acb071945214e54d86e51531211e00c8671094b1294239483b8032206655c867d009119c62ee86708fc31e6454947c781161c8a3cfc1f702d51d161b082f480b72a7c4b1899f154e278450b89fd057e016a390cab514f6172c54a45698ad229ca386ca8f0b9629d2383c61116311bce10881ba8dbb30dc54d85fb1531194e16c873d0b2e194c1c481ba8db329e42e58a9283ff07fc0dd45698b962a322abc5690aae1ade4d9855d14c1155e2a88557137115a6538856914b91a2e3a28b8a8ce3164428e80488ccb048c0a883928cb7019425686ce8caf05f40bb83948c870a8421145e982ee028c07645d383960cd410e45378a4625b21f5c3eb07da2b3a1a2c011068914d615c86790459126e28e883f1866165a149c7230e3a0a4c134867f011511a64298a430f362aca216c461160910ae0888d1084bf05ec169839504be09b412843d18e061e3a1e7c4170832004a1a3c54112d203221a1c343068d0f161fd838e87870adc65e844287630a5c391435b892a15f21a3c18109fa0a941a2c00f0026229a1a1c4fd03020a9400842758e4a1c7413a808a866720043e7432d8c3e1c82187c6fd0f250c16009800f0022006a034cb6906ee166c034415d873600cc0ae88468607231c63b428d88161e3a130cc450f1e1c043ef418f878e0f14032413b8a3a2f2c2c88123095a0192013c79b07ca190c2fe8026808b0e9c3cd8849119623641fb842d161e268413080450276063a143c3c1191d081e1aa875881c7038c4d7832d1355038e1a28333140500a62eb80e3005108063d3846880531dc43b785bd07a1009e1d38321057e1e0446c88d711ba208441688c70f860c0c18289a115aa0ec41738029027e130c013416b8dca302c5ed415d918e2d12071c6d907a101b649785f316cd00de28e8a6f006e28840ae8a7b040e29f43cf830f02d608041e18287146e28241ef80e300da0a344f7416b861e22fc3e188b5168e22f444888b7118e081c53e879f02ba29ec01b8a210a42)) (q (ReplayFast.packedGroup 6 0x2972065c2fb05ea0d8c0654c2d985a2da269ac765108628c44f38905143531360fb8c4c9a2b1d944218a2513ce313c50d4cab908634544f34c3b98762fcc6554d3194562ab45488a4113ba03744df4d278f06314662886e51a4d028e051803a82c305845184d2d8e6608ca693ca2907c628fa5acc17f16b11b6636c8ab29a4b23045124b5982ee1652149c2930d55222e5f1888b145e2d64512405d8962017202cc4b100b1348e4ff8339148d34761bc837502c6046268dca8f16ae293a144c37906ee0a2411d4d19823a019268ac3a71435344637b879291df2cf44774143828e050a680c481190133fe5108a09146e0f842dd423d82a208f20e7c333039d027604e803a99f7147455c429f8d520a7c3574cf5944e2b5c5074cd794523284508471b8e36126c66b853e99df286c1f28a0099d712940004ce987420de2673c2690e45092630a82490d55338e30a82430d5d338661e853e97c7291c51b8be3147530f62c88cd70b2d309661e8c2499bb29dc5488c511721335e0bd89668ac729ec2b189c299a72fcc3c24cd1945e0fbc50b42e3821624e4171810696cf2a845578ab516ce2b346114cab945e2a9c5568a170dca2b5a64ec5b908e6134c2c84c83945e0f8c5224c5194560f8c520491d839627f2455c2b30e451ea6007812c8e37164448e8079186513c630b83d1002110961f08a3c827b10843b28c2318a103364a9867d027a254c655852308aa03342128101196e14e4455843708a2114c00c868309e2320c21183b50e361ea40f4878986ba0bda38dc0cd084a32dc09e89531956148c22a8101115610dc229845109e2320c21185b70032005c3c4871a89e3104c64e8cd1162213c40094cab92a603342698ae28f530b343d44ae38cfa11ca38dc5230b320e241be827d0e3632aa455c45508a6148c3578ae315960e242cc81811155334620985dd00253336507832713e9331612286ae995709f41d8871509fe004a64ec413082a004c2ee870109fd323653b85cb152110de0c08436990701ec21a83b08f530b640f444718e72185423847a58f4a2a5455887a914892f0e53d89fd142e22944e147a58f4a290c3d38a928f4b1e8c3d28a3a87af0b341eb4b97944a28742ac8a2096b323045104b358aa628824a7c15302aa0bea09ecc0b027922ae27e801290870e841cd89e888e302ac0384421944e2da451e413d819a109465b8471027a06042f3807b09de13f4348842087630a941d845b18b622a543d08a448b631e6c3cc8a3a868700045158a27145e1ad41a14471819a134c09e81810f16177421a83b1002611ca09ec4250a3a0334238801708a604f2238c0cd09a611ca09ec13d0b3110de03c817918661662212c0cd09a611e21a1c6dd0ec2232c4628885168e2d9c31088530f0104f60a481790259033609e80cd084a0d0c315863115c610dc2368b5908e232ac666447182762f2c122837d0d561c5413e4437886e060421280cd068618ac5718cab027a2f0c42184fd002616c221bc0cd084a2f0c21b43d78d9a0bea1a1c8ab07ae1094238894f019a04f432e8b591956171428e83df0b72210c2cb86e309fa0d0c1c480130d5e21fc2f8860d16ca1e1446c888f16ae0c12455c42508e203343c588aa929f109406682a5115716e4421447187ae14742dc859087af1094066813d07ae2b2448c843708e2210c27e8b9690871aa435687370712165a238c2a5159601ca21bc5910b2a1cdc1c486ae884b10dc238846d027a2d64066862b15c618c4237842516ee003c2d8c87f0cfa003c66244258a3a2b8c1ef8bcb0b2216c4086812d0962210c02f814719061dd435588af0dc61bdc2108425114e002400287c71072235c58b867d115511c606684370c562b8c09e894f03022ddc0098470929f033421b862b027a14dc23845b18a4a2cd4007447782f201c4292859288e32f0c6698470886f16c409e80cd08ee2d6428e894f001e10dc41f494f827a033423b8b590a3a16e42cb812d00c2017c4888c9c923b147421b85928b63033415285b119a111de1eb8ac919a211dc45d859116ee13f448e8063191911de1eb894f0026165c23b873719a7018c64e4cd1854a335c6464ccd90fe19f4662c0751156157c1824cc397e6026a65fc97f19461642655c00f09ea2466292891886972acc638874e80130b2c1a5800905e930ee5568a17154e2fec4f048f1945223c44e540cd819a302e33e89529787131c22984708b7728242dd89d295772fcc414495d944222fe50e88b78ac226b245ac5fb19d6026a321c00114610e7603d841a819b04f4066851d16b20e7424d812b0246328c2c8864308021e262f386e109fa13bc235869100c9190e066851d073a04f424d812b194616442e2837d0eea0e1c091838916b20f7c2308cab0f12108c2278643052e01cc228846b08aa019413e88b5026606f432e868303d21f0442388b7183e22fc3cd88d9181522f63728784916f1b743c18b191576236245ac1bd0b8a197444f88b70b8a197433c88b4916f22f445b48b5837a22d40f447898a3a16442098bc30f12004c39e861712ba19dc61d4cab882214744a987430e7a11543704ca39866114c03a4c8f85960be2643cc0713cd317e62f89f698871ad46214c7194320c9c4ff4c6189022d8a60fca7b1386158452c4c0b8f0a29043728a3e97bf2954548856d137d) (ReplayFast.packedGroup 6 0x162c066846d196e3374120887505b61b8202cc9530036134c0668ae30796006c4a9867d09a611e42da8cb70a7216dc5718019002e1a0c01c89110cee162c2c385c5019a118432e8c9f00b20f0c12a81e91876323c0438b8110ee040c45841e9915a07a400082b704fa25941cb88ae878717142cd83730202239443a82cd16ce091c66f8d050785016600d89530cfa134c23c85b5196e14e4341803912222b8c33b85870b8a166c0668acb15be01643718715048a09b413585e702fe05d4081844310da353464782fd063e34a448ec88b11b220b467f896d0ab224724b6ca1d139e294c5028c4d1465247654a8a25185a28ea436c00112b90d1643688ca84830b6412083948037006c2918453068a1642469c6dd11a524663a18ab691d30b3439e48d3910a223c310868487971cfc46943458036114c1a289530a46005c1e548d38bba177c3c78703002522c643c88f116d622b643c88ad0fc2236432943cb8cfa338423c8061079522be5158295144d0d163b783448ea316c455a8a970f4e291a1a2c1e70036114c2918597024611ac032845512a6040411988b1009219dc341867d002e0334230865d0a7e1d4445785b1068922c62ee8383002522be55a884711fa2dca1a2c77706e619dc341867d0b8a19742f38247059a1b341c6826903d9091e43d805b0fc223643bf81b9068a091a3a8c06519be0adc5738751087d22b65568a59154e29ec64186e519a63022453ca5114e615844dd487d8efe1b940dc4425884a289a43cca31156a2abc1cd8a468ca7349c3bf44f193da072c4e843818d9a0e321a2cc5f0dca2a9c1d38a3e848f0a544b641ed89de13f439141b994822ebc50940c9911e2d5a024c5230466017414f8012803724744a98c9d19ba254c3b7891d019a11841c08c1b123208cc00d85dd0ca627e200dccdd123a254c23084f1068a1dbc1c08c1b1232006c16c87070b2e048c1198373019a197433e868315c6012403184cd03da06e41c683dd019201ec27e82470e461cc40da84391a0a0c54423805b0de6210447441b986e606e4080805b11d2220459486f31552296c435ca7d09022f42379c799152219c45ed8a8e8037197445088af114e19f433b887310fe21e4621801a870303344a9887d019a3374639834512a619f42dc8919115e229c3cc88ac868b254c48e8c9d0ede337448e8345183608cc4a980cd10d60e042ee865380220e0e39f8c4487030d140668cdd09e224744a98653072e21ac60d859707060e040918233123217141b984610cba19f4341867715c601245578063099a0f740f680c900f613f44698439048e1cc40da8d05062a016c3f088cb11b21d8c3bf88530d6a2f7a123c1010de5032612387311a0a032429f486b9836246423088a1115e22c460d85c510d5194e1a28953123a337427880cd0eea194c65f8c6b05b23082329c4611836246411986530bba27e416c8bbd002127e645088af1163006c32e867d0cee21cc43f88790fb21ad424086e316c5194e60d85c506e6118432e867d0d0619dc024886b05b20e340dc810100b614fc05688b113b627dc54c86531422072c44482bf06462d4a458c8b113ea27fc4f589f913de317c61448b19a521f8445888d918de2772458c6dd0fc223643bf88530dca072c52a8a1314ee1204595486b8cee1a0c33e89190cba185c45088a710f221ac080879f11610d164a9891d068a32762c884c715c50d160668cdd18e632744a9891d19ba19f42dc859707061ab437b8344993b033466e8c6d12a60d1443ec73f0dee1e3a1a2c9530cfa33742dc891910e61a0c435867710f21184278887d0396015c444880d11022d1c03a8073007600f448e8c9d0b8a08cc571806300c2033432e88a7068a1dfc39887390dc60c7445881f70646086c15388d298e723b42c7862a97db1ce42c78bec868b354432d83450dc61dfa636c2d918d91fc63f880648c570b643154aaf95422abc14a8ab48ca72a9c3298a9891571c0c4554c6b8b22164c263812300c92e86094839496330b6c39e491d8a3a012433e8cfa903324744f04631947e0f94508462b849a0e52278ccdd019a0b3440c84f109a614e465b86cd18e60f5a278ccb90cee206428e853f0182337465c862b019a16e464e84f10dc232e42308cdd10322e8428e862b11fa033429f8c9d0b8a16e427888ed0d06031c65e847300c608cc06082cd0cba2d642f38b6b00f613f44238631037206c41c6848b072e16c443d8bdf052a2784553879f142d21ee5078a3d07ca2c62318c683059a1cf43a888d318d6022a278c51d046614fc06088fd059a1cfc2ee873d09e221fc456856d10f513c639f88ed09e118ae166862b0c6211bc39e875111d532e640c851d11fa255a14ac871159a2f4a123c011048e32e414a87229aa729d44e98a3714ee24545044247848e00426a8c6f70cb52d665ac80e699bb254c40c8c0b19b9327e03d8c9e99bb2b8c26985b919c123c62d888f11116337465286e50e1930ee39a87511a9a09dc17b48f19876236446e8885111e1f0c4788d3110e2353a105c20b0629353e50783ef1631353639a875105f1352e4e38bf913c9352628e8c3d093630cc03c896699c314746704d479532276c51f892f13ed323e165834d191e1cf40d889349a8b28fc1f08a109a73207456d8c4c9a6f10fc22183690111079e6998a4b03ce))))) (q (q (q (ReplayFast.packedGroup 6 0x35c19788e317ea0c220a0c1411442156451248f9980222320a0c9530012079c28e8bb50d0619f4000854b0b2a0504445ca7110f715b44da4141828221462b089a6828317cc2b081408fa3035c19788f8828312044dc81411355165628e8d05018a23f461d8cb68a971d0c09644e1935e0a4c4d5414191c62fcc640412d869a17941658c8f0e7a00b4309809c801300245478a530ab229d2004cd2f09c2002469440c990f62232004c65d12a619f434184e1165615cc096800914ee156454840098ae619744a9867d0d06138459586dd025a1ad43728b4b00121d444458c5311b2032451b412d949e216c3cc814080131b9432e89530cfa1a0c27081e716561ad436e8b4b10a21e644eb8a711a36318444688931122118444188971062236c49b80df162a06f441d849506ba24e423c80090fa228341f782c718b2152c3c240099a2600242d9859516b204b40bc8b6a90a31b94000835d10f6214444683c301992d2e5108b571122236c69248518e861b94165887b111a235c5ed809b03de0f7c4284b2b9542289c54687991a9e2e14000454b8a961f8a58cca7d0dca29da515cc5f13fd214e52a86e514b51ea64298aa089c3254c341867d0cba1cfc68186e10f1a1b8c38187110036079c28e89670b3616cc2db87a90832102c0bc8599092a22545158a2114f61384066489594522a645478aa3154e28fc35a8b150f4e22544bb4a2b8dba0f2c5158afd119604f257ec82d111e2bf21e5ca2f14b2278452283cb142d28ae36e8b19111a138444b8a2b162a289a58ccd1b16ae2c163d38a3289c3223444988971062138458a8ae295fb2d5c4b6411b823629ea576ca170f462832573ca8f0f462a9a455c4e919010f5e204840b07ad13865518a41142631344ee439d80f20e72260c4c109c11e1e25888de8d23159c13683d8821305cc0be81088c7f2c143b043cb89020a4e6268aff1901093e30383ca8493181c37b86c50f0e18fc355824905261a44455824e92cf2f2c37f817912cd242616383a112111d1e2fb83ca82cb0e6c463883912ee0dd4359816484c30b4c130402b8e8e00aa151c33d12890986208874704c20a8a439c011002621ca2c5c41115cd0bf62c582fc85bb005c00c845d05b91ea63d4801317cd2b9e3a3879095c7276451e8c4d141d2b361b28444958f1d1c5d5484390861d8a31fc63f0bba066a3c3c06100c62b1a31fc6f70f1a1e4c3988787079618fa024c6130966012223cc05f08f1267e3a3878f0dc2267a563cd51158e01922d7c5230b5d2b1e39884ad19212b0e061850e957730f437f484b9096026a55bc29b0366084a557c53d0ee919363268cb693f326b44d78b691385259604a80ba80d71c8c03586ac92b70b641c949238c4a2d2c5a1491d853a0e3a47cc89310620c222d3c5b50bae343c3b785a7185e051c478c49b0dfd22c60f886fe8b07004c2c148af97e22c62456c3c1048a331439c839290b7292c2e58a4e828323fc4c08a550dca1dfc0a08aba84fb215c3d641d383a6090c13e47058c2612cc46f418b90b6062a378c8750e1d134630a82d90e09062e56784d1031617ba07bc0f7159a1bc209dccb70275221e5c7853e89cf003c27346f18d820ea43b145af8c26248a0fac1f50de22b0a270c4c30c4112861d785ae84af09ac57641418efe235c44b88c711b22214606893710e22f4c58a84c104c605042708257094121ee43c873b084121e644188c7132d21de15f886690db072c49b4421912e231c611842116290386070803a908f147456347e196fe231c57b8b2f0d662bf223cc51d018e11e238ac3a105820dd21e2c2d307891c3e65b8bca8dc3177458446438ac220f22f4c40f081a00422c4cb4716e21c3404d8c8c8b0f0b6c4ad451b910e1e0223cccb70a8510d629185930b22048c25480648843166c24a8590833b23540ce81e487af003c28d43cb89621be435443818a3a14ea1a1c3ad0ec90bf643a8cb6855f1f5c40b82ae84ab09dc65b424793ae2a445fd8a0c83db30541c9829d04a1067613b83908037006c33b895280b3148c00981290b31006e00d84d300b2302c23c416f995a0582066c9d314ea29dc50481f70ce5021e4e881f7140d016602c80cd12a6340c4a980590036134c33e8ae3002e1a0c01c89110b7216d465b85390b6e14742cd80cd08c219742cc8087033a2f64096807900ee05bc21a870f02061a443a8887911e22dac1a18c5103d9067601c8373020204a42f482550ea2067408182fd048e211a17ec3d7059a09ac1c0424790f6354c02d87e1048e232c2e58c231521095615b8cdf088610fc1b48c68810f254c33e85b90a3a01642cc810d0036134c341803912222b8c2da8cb70a7216dc2cd80cd0cba2b2c56f829f198a1b8c37c8715046209b4135801317b205bc221810303da2e1417d82fd063e021c3a88a9514f62ad42e5891c810f0af40f6875104aa23e404388d911ae20b44478cff12da0f2c46383c308410f2e4ed8aa90c621ff21e1c5f316ad021e3a8888b010e2f8a12ac7510eca23145a3883711160de451841ed8ea225943218d15103e222a043c39b1461016600d84d312a6016433e847880b3254c33b801b12a6134c066805907962b8a02cc01b0b6a32dc02c858909a603343a88087193e0adc48881ed086a179c34881750e1e110c13686ae83d3337c1c840878036) (q (ReplayFast.packedGroup 6 0x23cc4fb4bc98dba2f2438f8be3143627345018a3d121227a25f1c7a7151a275c51288f313e52f2668a88cb105a324467f42f5890a1cfc6228c090e060f4414b808d0d0619f436e851d05ea1cf415e8381188e09242d386dd0796166c5e44381947e26bc51b8a33139a299c50142f58b4e1a0c33e86dd07961ce45f18bf10702166c65b85b303360ec428c827905ea0c7c5e4cbc90f9b1c7c64987cc99372a3c3d38a3e992715844564bc9827a232c468882d0f8633fc64889bd17922a3a648c96d0ab22cfa647c8cb11a2223c3e887c31a3626f45e4ca3f14522f245084bf197e214741a343cb87962a9a646c6dd10421f44641cd4714512f8e316801a890b121452b873f0dc22f8c32143138e7e101c1a9831294cf12040fb832f01ae299c64044858bbe102c6814429840a0d542148484840f1d0433d820698eb01dc03882db13893046608877e988729141f28a16938b310c1ca48a594fa27fc50c88a513892eee12286cb0d551ba60308c9a807f13dc27986e8807b00f401f865896430b64383485386c62c82201cbbb08051f7e4298a5288071f7c2014bbb86aa2eea639c5fb0d2d161e38e858705b201ca4c4cb7514a2262454c4c6b8f06207c3b14c698e6a1cc4125861a977309e40f54b5d86c21d6a321c3050c8621fa201c2d30e860d545dc8b5d062d0ace40e8b4285630afc1908c6080b301dc03c8058845b10043c840898566100c04442038562080c1164b5997ea329259fca2516b228ea48ec60b167d1c7648e839285331c9c38e82990115091e54789d70cd2091a140c2d9050121f64658c4e8c6321f431887829833166460c859297770b4c2068bba9053330c4144bcf86422f3a3cfca3f139a1e7c5204c6584f60f72044c445087e05340444bf797ee1e02630c4a30ec922ee25888bb0b2d316639f8c4898ab1d443bf4c538c72006c31a4c518e7e0e0c3708c2d060930a639f83830dc230a445985df0f21310e43a8250987b1d0c169831498771d0c1aa8c6498631cfc1c186e1185a20f258ac73f18610e8e33e83a2804f0afc1908027162930c61c186e1000a30b62ef84150f212ee63a182d3177130a62098415116501662598058984312cc3584bad8e860b4c18b8bad0639305618b831d06aa083a606c7830efe0f7c37184d0962b0afc1f283211629260e309898298170b1c67643a38c0e0e8a395c67d0eb510964468c8082cb1cfc6248b1d0be62a7c51e8a8d0f4e17cc39585f10dba2a7c50789d9147a109437b8c4d02ca20aa2eec5dd0bbe302464b46458c8a152a604c73f082e0f421e5c3cb14f530060f78918804f009c4b943b98d060ee21cfc753073e1d6a5f4ca77060a2e7e2048b9e97cf00340004be38e7e10241e84bdf9a7224ba43fc00f0026004443f4ac7907a2b1c4df4b0584e61c8a38fcb05149d023638f808d0e4922b64dc87a7135d1f3653887a7146d1c6e51a87a714c106ae33181aa849f1bb412742498a3a092212fc18104bd1b4636888ac878719841e144718c2611c2374c7490dd106ae31481aa849f1e643e642498e3614ea01ac24f0491009e01a802682bb1e9c0ae4b898eee2e22157c083055d03de3cd80f683db0b340f64bdd8f3630b212fc07704bd2f663cd8c3097af018c6494bd58f363152437c2cd10dd07d633181f497a314e46a44477830211da238c73708e12b0e2db8ac284171d241054bcd858233a2374c61117d119ce28e8ca682df0dcc0b742ef884e0bba244c53909110fd622983f48a3309ec28c41fb8dd207ec3394bbd8b9631ba127c6c5049d2eae0498288972f1c9c644819a96e315744d4435186a22dec4524b6798ea29725b1cbf501e52d665068c4d13ad145628a8bd68c8b181c5ee430b8c8a0c2a5a9cc81134d18de51b84b7935e158451943b986d61d6a195c6d70c650bbe595832b13510a7e14f83b90d5d094e681873f028a1d5458887010e062ed4624821105de1cdc39d85250a4601c40ee857104a606ea177c179086e164c2cc84c9096e182439e82ef0c6d2d2e163832b17a92cae1908325135d2c563fd80448a6314c402242958cc20a5257fc27700c92bf63318936922b2a3454b89d714762a4448a8a0c934b0d743ad49898cd227620a2c00903ce14742da853f179614ec0a2801b0a7a352249cc0cd15fe16ea486c323067626aa274c4e916ad21ce23a84fe8fa3223c57e80cc89c333d45504141813a24d206ec00f10e500264a9867d0d0600e40048bb501ba28a44ed8aa9154e050428e8a8f0e1a1e64270854b14220b8c66b83ef058e26f446c832f105a1ff2270caa9151e1e64000414181ba294c532855314e903760048953176a34a4697800912a62ed434180390cfa079c28e81410ea20374513856900022f342a582e281bb1474341867d172e1d4401c80010a960b8c06e84e1139e28cc527885b134a26c206eca7113a628dc50489b501ba2dec62644e189c216564d3855d13ad138624085f30ac21382171c0c506c60b8a0a0c9530012079c5da86830cfa05045138a8d14e61e640008595121905064a9800903ce2ed4341867d0cba05043cc89d7149e289453884810fa220ec59d8671141a2e4c191898911191f464eb851d0cba152c2ca8671141a26e45c983ef0fa105064a9800903ce14745da86830cfa05044e78a4f143a292c000854b0b2a28144d883ef03ee) (ReplayFast.packedGroup 6 0x2aa450c88cb0be60afc2eb48f38e6e1aac27b86ae89971aac35884cb096923ae26985408927103424948b38186055429f410786c6031408348b187260e340bc842285070dac14145b78b6e079a05fc0bf00e114de29b897f00e122be3a182cb069a00b403b817d041e2462450c24d12b521be2fe8d3e904b102c20480108fab129c00847bb94fa304453d46298c52244a377c3ff0021148e292852300e1077e02181de823b04742cb46df99be0ffc22142058e92081433c86898c1a1eea2aac56b1822155232cc8fd0a82134c0aa85c28c9f291c0028a3889ab32dc55d42918efe0a443c143bf86ca2dba1cec68118f50db63b7863309a61802115ca3913aa24bc54041ed905a1fec2f9836c835f0e743c784fd0f21032e03d842280eb14ec29f84d5171d01ce1df877300ea01cc2da81e680eb0efc3b8877309ae07b4166801500ea203c032886f013e2f5a03ac05f02a60722039c3bf0ee21dcc26b81ed059a08ac137866700ca032c0a981af039101c603a807300e200420f6c2cd077e1dc43b98b390d121b7c0a4894f03ba07b222cc48708b2196220fc5c9083d0cc619881f7169d13965d286ef09ca193a251c1c50a2e219a1fbc7811a560fda069c2c10a22045406980af10261f54412406d858201b2182c2bf0945004600883048a630f9419082bf0a61226e68f89a503e122662ae89c28dcf0f7c600449d893a1b9c34a4895800a282c51c8a850dee00aa444c98b000a268a43fc5cb0b8e28640028a0a90fb24845ab486b89a6170a424c05f0b85211e2ae89be907b08dc1ba47d1956a1724544478b947628344dc8b4b14491c7e5388a7b0b3e29ba383c59f15161c7c63544c18ea228ec5068a97152a0f94635416f8e0e130452e416182c205bc677475994361e6c517466b8f021e142e8866a8e3f282c1f28a388e0f130463146e192d20192335ca7b0f3628da326c9b90c8729c4317c561149d18b643a8bb7071d179e50289ab0ada28322f1c71d0845177e4f98a3b141a0f945e7459d85fe0b7c55088b90b3a2acc3358c71094a1d3a2cec2bf15422ad444788210b3a177c2ed8321074e2aa417382e50be6198405681bd0396278c3418a7d12c61d642eb81ef0e66089c29f82b5196d177e17f859d1542223c52385db18fa2aa45ba886a805f148401745d791362a2a2cec55b154220841b5836906ae278c5238a1903962d0c1cb83a70bae2ad22adcb8b14d911f623e847f15a103c615f888111122b6c4068b5115d2087407882e8806f221465d84610ab600dc29d456b977e2a2454a859d14d514c61d38530885319ec214450d82fe142a22fc7390e76117a285c5e3000a179a260c50d0a1629ba170c883126e071435c88c70bea308c5e984c105c20ebc43387cf0a2e15aa2eec35d199d13ce06383631966042a273c2cd05ee23ac063827900c9085e1d383e5120a011410b88d089470cdc1f28975090b20b402244578992019220dc1971599046e08d8a788197253c0654417825230621edcb3f151d0f4e08c81a306f10f4608c8378879f29845698a8c80d30e6c03443cb887e111466f818f04f605360a683da800b00140f34383973a298217ac2f50b310db65718a2686a3346438742f589e6115c60c42dd977604ea158c60706550a5e28e88b10b25094e53883c3151909261188d1c83bf0ad40ef822e83832a8c53b8a551a022772093c12718310596317801a807b1814236891d0e7a0b6c01e4005800a254a09eca370aba26ba06ec49b0a7500164cc8004811b1bf4588407d85aa1c1a035c335134d011e1d382b0806b0e9c0e082bf0642128a019c5f3057e32040e588f8805f02f42a0401d8a3a23f406283630c9a0d8c423801b0eb1004e5178a45152a285c4e189fd06a229ea007c5b900121ab2002c2ad0e7e00145da85df0dc2003c1c18c51002321fc2ac8582801f1cfc00286f70f1e0f7c5da85df0dc2169c34384850a3a00d44c48011082e04b4689899f0bba0f3c5638b1310fe22cc007858309ce037462e83370066011c017807d039620444244011800a2ed42ef80350e7e1bdc3c786e1090a147417a829d052e01ac3658cb70a7600262dc862d0d61001639f86e1011a121439f851d0b4e04f449687bd184e1d5c33e831f000a30b46148b15115e2d9400980111626139c06e801d074e228435a88c2800b04f4613867d0dba197439f87bd125a344c2d3808d090a0bd4004824907961b8c2ef859b191a22cc2c1887d000904f6046813d0e7e05943c885df0c85059620c8642827b023439f813d185a3144618856110fd04f62d3808d090a1cfc28e82f5027a31643418c250eaa0c7c0b287910bbe22cc41e858316260c141e98c9707c22bcc5bd803282cb106c3c581790b320b7460c413d890a023417a85a70e7e04f433e875506da094c3c885df16ca325c0b283d084a7106c3c58252827b121404682f50dc6169c39f851d0dba26241e583d10bbe340c0a283df086e05e43aa89670b32306418f859b092a117449c88950e7a323c3e882bd11320e044798cc9027a1c7c45687a714ce275a479c695027a1e9c54843d196ca20f443f830507a6325c27382c714cd0bd639f8b110f1e177c20d408d890a1cfc2d38c450e0630241e88297011a19f434186dd07960bd43de875704920c7c2cd85b303360ec43598bc913b628fc5148a531532))) (q (q (ReplayFast.packedGroup 6 0x9cc33b80310cba1a0c665858d069615542adca3714e6292c50489d314ea28846268405005227ba2aac72d0e52144452689d5136e282c5338a828a37144452684e18ac226da260c6dd10cd12361ad84478b1a079a202c82f1122202c41588830be607dc64081cb0ba6123402b435b869609cc33b86830062079c6658c2506b629445258a4d14a625b428885f311910d6e018835b14e61564546435b83ce332c13986770d060d6c51089ef146e28244e98bdf14e90d6e0f38ccb184a09cc33b834b0d0600c420289f714522a0c51f8c831a8a14441cc881d106e21343f283750be21b741188d0f0d8e1abc2cd835a880b079c665827306961a0c2028a0313ca27245008a0b0a2201b2202c03104e61a0c1a581e71996101424085f3190215644eb4405911a2dfc2028511087327c41158a22880b22442f98c250fc50f1e4ff8aa11462291c4f1806d15510dc65398a2113de28dc4e9806d14e90dbe52889eb143a273c519806d14a50d2e2d381e684e709cc1a587530ee630bc0f3836d8e6614fa055c0ab00e10d66008850b0e062c4207ac9ef13a603d451b40e583021e3a01dc0e500750d2e13986db0cce079a198c3ef11790bde1b082f684e71dbc13985bd03cd09ce3b7877102aa01941398b96853329d42e88a8283db309441081ed1905088e4f28a0f12562722018c67d0da600c419887310eaa1dbc3b8815504e610e403284d3099e3104111829886631b4c33e836c806319f401886d30cfa1c9c5e2860086371cfc57542db88160042044c077011108a64f78ce50b9600144ff42138302142a0f7c2cf05a201c20dbc67d15b9063e30386c51a4105ce2c3871d036e03fe16d807081c7181c14084df1a7a0b6c2368070807b00f469e40df8df21bec00840cb80f2032a01bc6c50d9217dc36386b307be1b8c37d869d0df21bd438887130d361bdc008817902e600dc0c780e3153e2a9c07f80df06360e4c39a8753078d037e4fe8a17154e2a7c0b983df088e0c7c06f89e103de0d9c55841ef87be2a7c5538a1713fa0c7c06f89e106ca158a06fc2bf01be2ec457840ff8be6285c55a80f1063628bc1ac89e10cc62fe4448844706ba20bc1988ab081e30b341c940e38dee1bd436385f70d8a1a6c37d86f900221b2401b818f02e605e438987110d3a1b8c35983df01c62a845548a190be603c418f80ff063628c416381ef06b2278c3318b0083df28c418d8a1915522a841ef89ff1212278c1b384a506962bda07fc6c70d8a1bec34e86f50e221c4c37b86f9002205e40b985f70d921a6c01b818f01e21acc1ff8393059a27fc1cf89ff148e286444f837115aa296c465859d0ab503c65548aa10be61acc223831b11420e4c1098735059a1d545dc89ff113e2acc113894b13c5038e37b86f50d8e17dc362869b0df61be400886c9006e063c0b9818102f21c4c388869d0dc61acc1ef81ef01e20c6c450839304261cec39a82cd0b322ee407f8755113e1e0428d88d911ae166c45c88c702ae1d8c2b58cd516f2030c32f80e281ff1cd43a9889f06de0dc428d82290b3603fc0ab40f182e606040bc87130dc61acc1ef83ff088e0c7c2028c2501e2130446588c5104220b45a388370f0a2c5c27085f30ff614242cc857b06ce27ec2aa8a868af72fac57889c713aa15562bd87c689c30c7c5078a9d15e20d9c4ec44c18d6613044fa88e115ed130618f86e30d661304270836713f61e7457b44e18dc61acc2aa866309c1155635989c715ee1e644eb44e18be613846a583a111851386446889316fe20c45788bea81e30c7c5138a0113ce1304516836706d2301c4e589ad0cc6037c0fb80f089831e5c32f84c0880b1c4c0b984470dc61acc1ef835d080a1e7428d4433858e232466c440582e605e42cd81571592031c2b541ef82e605e438986e30d660f7c54c81ef07fe111c514831f080a10cc1ac835d13b62a943368797098325ec58b443394521acc4fb8af70f322a3a202c31f119623144108b47162e2a941ae836713ee25144ed41ef87be0c6c51f83930f360b343c081ef13ed063e1ef86b30dc61c443898405081e10cc26084e11552063c55044c1881e101437186b307be286c518879b09821e044f381ef91ae231c587418f8be6103c1ef86b30dc61c44389840508661384523855515ba227c55989770cbe232c442888f11722c94325874f160e06f40f7818e8aab291c4ff80f513c6003444f8ab31086197c6918b5e89c3101437186b307be13043a88781103e210a260c40502e605e438886e30d660f7c56e889f0a36166c0ab8ac9018e2efa219ca9f154e28bc52283c715ba27f407a800d13c10f1e2f98a45156a227c55887810cbe2364442888f11722c9432587ef0e9e06f40f789e1031f0c7c11340378e221b8c35983df072e1464564818f080a103c3a883d515ba0f1c3b18ab515622a5454f8aa70f021f4446c80370aa90f1e4628b470f022b020c7c397031e0f1c26084330eb50f1e1de83c70635063e1cb83df094a1c1c0c78cdf06961d8c55a8a8915622a5454f8aa7142e27f42e483270bad0d2e46588c511722d1c3c0834b09c11c1e252839707be0c6c1de87070ec6232c46288b9168e1e04550834b95662aa432f834a8e0f129455a8a8915622a5454f8aa70b922af42ebc65f169113063a883df19b613046978707100a1dac3dd8aa113fe) (ReplayFast.packedGroup 6 0x14ea182c5d507d21e0a048c04301210ace1a682cb062a2ccc0be8c7e81ef179403840b588a614ea042c0850cee13b4042ca1d010a2cd450f4085816a021405a867d184e0acc4f380f71442287401788b6856700c451780b50cfa28a407b89cb140207dc1598a211a3e22fa159ca31140223dc4bc893b143605841ad40f7944203dc159836113ce0dac1b38a01016a1a044d68a1b11ee25e449d8031145e0c141cf42b3816a1a043ad40f7987602d607b800d01ee02d439f82b318b224b40fc42b381ee02d439f8c9881ef257467e80b501ee28a451389cb0cc617cc52b88531a26286c4f38c871402124c65583290566248c2cd85090ed903de05a8a25006228bc50e87a71436295c4d68561144102d605a8a01144200c45178a3111ee25e449d80f70d0631f41dc875b143626b41b0830513cd03de5148a271396198c67e80b5140228842f98a1d0902158464089ad111a224c0178883101a279c643835f0922189205acb3b144228c451480310eb2286c3a18a2f144e23dc4bc893b170a344c006875313ce321c4d6806b139619741a280f7143a1afc40888cb11b201144d080b5090a0f9c56787b10b5628921aac35518cd124e0188a2e891b09540f34345868a2b5221fc407069e10fa242c3e918ad0fae16387b30f5e1f6c1f5883c888f082421cc12f0e790d6e190835a88531ddc62a42958c7a0a520f7c51d09a905060f78140883f17ec24e44058f42107a1f0c12518e90f1e2918cbe85af1efc07f42d585a6124a097c51f05ad030616a812e80e30304038411f823e01c2092c12500e102f605e8070825704ac03840a9815201c2050c0a100e10b5e2908070813f027c038412f85ae01c2053c0a700e1023e0478070802f005c09740e9802e03a200ac015025d039e00a80e6878303fc26f439998862ad20fec1fd13c90b6e39f8b9f0f1a1e4438482da814b029407443718186040a0aec3e102b90c6662389af139a0cbc50142d9927a258403842d187ca28da10dccd117850486090807081ff0b6407f41718e621ce418c81b50059041e240851101db17ec4548424805f03141b1803909e6304c0838171005e03b417182d108de120c57f82f8805f041c1b18c1302e200bc07641f5857e17cc19186631a8505a633181f7101220ac44688d7043605a40fa84e5055d0d7e0fb83230cc61a3a1a0c11315c10ca6194834086b71214413434b97ea2bc21a3c347078214ac333876e868f1dcc2df880e85670afc0e587e505650d061d382bf182d0bbe5cd82e485c3031449442ab951e0aac54b4273824e1b9454781270dca09cc53a42998aba26f2139c005024e15643ef425586c2147400e80c511fa1cd41af825505f10886487898f12a229c468d89f305c2223210bc9b9064a2832048c67b06aa0242019c0331356279419b8a0283fb27a41f289fe83d7283443f8a0881a71474069859919460d1a093c67b09d902460488bc704e207aa069c525002e01e409340b7857e0cd410b408787de02da036c73b0e6e10a2035c06d135e01ac4d4406d80da0cec19b89cc80db27a41a089c680a71c24385801080670bbc59589e88063021c59d80311996079a018c087053200c45108d13116d00c614c80870696344c01884e114dd00c614c835b010e344c17f803304e619dc341865d00620dc40368917153225644ed89bd147e351c4fb804103960cec4118b5107320b04405872f01a6174c11085f900a60aa40fe406d806209cc341867700660a641ad8371010e344c2b089bb134e345c03689a886df15844dc435b970a021a14cc087006609cc33b868300622e141b74087806609cc34180390cee00c4043844703ce332c171836f088e079c1398683006200e404382e306b60d2c684844703ce09cc34180310072021c171835b0b8a19dc665829900660d2c32e855b08720f0c3718b11078e1744202443983ce09cc34180310072021c22382e319960d2c446889316fe20c421c844703ce09cc34180310072021c171835b0cee332c2e383da8533341c139867714ca163468382730cee29946658a530062021c341803905c60a642748aa88533341c139867714ca021c1a58683007200c4171829906b5021e24682730cee021c683802914c912360438029010e01cc68382730d0600c45318a4913a2281c4d98a1f0be60b1c5338a5c810f341c13986770d0619742bd848d199629244e88a65140e26cc4f684f1010e0cec02082bf16ce201a246cd07069609cc33b858714a629942468299155216342744587984a15ec683803304e61a0c32e85f30b3a29244e889b313da13c4043833b0b0d16762f382730d0616744e7885113a516762bd85f3184a00cc0fb859d149627ac4d880d706462324183459d8af617cc612859d1352299c4f7459d84e619dc2bd85f3184a00cc341865d03960c8c2ce89ad00da16341c0459d83ee161e0208b0c8af700c445345638b8a146e3c88b09082a0d62274c03304e619dc341865d00620d6c61285c516222ed437186dd0fca0dc440e84e9190510ce1f08432880b2a044ea8a0b15062a2c51c89f1057e07dc2024033869600cc0b74405865210144b9416b94ea05ac53b40338066344c1a5851b0a93222c5254033999614241a582730d0600e433b865d006216342b1855b05c614441ad8a81149a27544f88a0b1506152419180328ac7)) (q (ReplayFast.packedGroup 6 0x30d4004873f073e2dfc019831314ae326417f808f165e251419b859f13a900ce13a875d00d209fc1608b7f0e7e131438f8009195e1d7c10b8081112e0b7c37186fd0dba08ac34a8697001a24b425e8239046a00cc59e819110ce1eb4288894d0a2908ae13f821716fe0b0416f822b1a8e130628888a884eb1d74034827f0e3e002439f821716fe0b041b98b110f1e0604285807b09de06bc006822b04ea144433b84c08013166c034873f073e085c41c850f176a1bdc2fb878f07be060438a82310012142c27a86b10e6e184c30a80bf0a85143e034842f907210ba262c069042e20e44638af70d6610bc24243339262219a0d2c26506660692192c3250f1910be39f8bb50dee1e3c1ef81810e2a08c435684f506b101a60348d28873f01a4694827f042e20e446383a10eba1cfc2b587690d6612145da86f70f1e0f7c0c0871504621aac356861309ea004425a84c507610c963c783df03021c54285823109ea1ab213fc0690ca106ce11881b318060dd210bc0690cfa0e7a047c2df0a42272419289a680d301a45bf83a1011e28ec13f8a8d066e30ac21789d70d06003468f8216885f0cec19189b91a26283219bc1cb051731f44eb427f80d2023c51d867d1a3e193211dc9b90ac229c2047c1e700d2020441c88c707421d74160879919162bdc3b286b30986166c0478619047606f401182651882063c3e9880316fa085463e81d109e6068c2ba849a8477023c33e88c707421e643b2859b168a079c034877716fe0b0417580ad0a1e28e45378cdb0476107468f8bff085e26da11dca39083a282a047c8c707421e643b2859b15ee130c3598c8b168a079c034808110722dfc16084850d0e023c51e8a8112260144132815b05d60fbc0568a0f0dfe006c5a0408f918e1e6457b84850d0e0e843b284c319162d140f380690102215c047890b14721f4c3dc88150fda08ec0e58c7d13a908ee294883916fe0e841608c2b05d6161c192833b141600344ea408f918e1e6457b848507421d942cd81e716fe0b0428e827f118e1e6457b86b307421d942cd804903ce147442b86870986322c5a28069010220e416080230396071430e87d30f7220543fc8289021a164c2e283370a6a1d0c145808f0232019c1f9823b0e290cde1f78c0b0e2a026419b45358a6a280a217c32516c6328219bc2590107019c08c406983ce1e6c1f18839118e2c3c0418619090a0cdc160851d00d21f1c08689050b36165c30c8932866f231c4828b0f0d6620e41f187150462020c30c8485066e166c3e38427085e2e5439887330d561abc37c855f87ea14ea217c61916fe0b0416f83730456197c64143378c1a169a041c8c7161e0b0441c83e30f36056c48284c301021f1c09c8b7f01062cf43e98b2f0e2a200c0d181d1040308543cd8b7c81070c7c19a808317ca27643a18c1c81070cdc19083b9135630ec4dd4081918e157c4be8081111208044c740818abe25f4041808107421e6c1f1842f108a2d1c4c38b91131d157e2af899b16fe19b45978c7d12de072c4c9867d1a3e26044c3856112d519b633689a3131e1e6463e8b7c8cdb1cfc52b8c9912d60cec4b7465f8be615e4433455f9302157c4c341a58c3a06920efc68304aa077a32bc12b072519460028d288c9f148c1e38c1b0b2d176630385d918a51896119850b0b210476291815502a2047425980aa8c0302f42a045e58032185427b45d983ae078403281210e1d08fe37d86ab047e196a2ebc0011a3e174a2eac0ff0e79174e01887508ba307d444645c1817a14fa2dfc74302020b4c4b0812f049a13dc47985be8acf05e400a42d9859a0b641268567114113de35586af09ee12d22dfc6e906970e34207840d002107f63bb82ff13d227dc4f789f103fa271c3cd834b012d16f65388a0d14fe27cc4dc8511064a0afc48044f39472167c52242e186c613cc1704537869a198c04d44778e860b4c4c1851d0e860404145853702560b542cb883f002211dc5f645a78dea1aaa1fbc3f70e3a164c2cb84f500210fde0948af887cf0eb42ec85c085530cd415483e70dda0fda2cec1f10c5916362e385cb0c9d161e05d800317550d0e2cf83428a9b15344d4426f84de0e422bdc5a50f9d156e2ad89d314f61214484455b8be615543f187e5112220742ad89cf128a29622adc4810ac22d4a07aca7514ee29ec35a80f48a9b27bc2b089ea8a4324344d4832f13c910ce0fb854d0ca1069e0fb843280ff00c453d403f8c1a0b4c08081a7025e23b4126803f0bd2004432b807e849f1e6446588d9190a093a189cb3b0a4105de36e8a990f5229440bb8aa0811319dc1a980890626261401584fd0a19026e1658879111a235c5ed86e7013514d663e89c88a4b1d9c50645218bce147e6898a0f01de1214502851f06d20dac1b18a031392251c33783450f4e283228fcd131426283c2fa8a050bb62844330851f140612143ab83b90e7e00bc4e48b7313ca1e6c1a2451f94ae28645068a0909e31b9443e44ed94a2273c519834513d513a66898d1f0d0600ba272c2bf039605a4433850903e9138633182bf03960b94411881d11222b6c5fc877915e113560948ad88927010c29a44858922124c2ac8484893b00040424493951a1ad4548449194ee1ad4539448594aa1ad45284177951a21f45394017802e05dc00a4017814605dc00b435b8e66) (ReplayFast.packedGroup 6 0x2dfc16083a105d6231c3b2813f0b362bdc0568c2b0012020441c852d012a020c12d815b06f2058c2bc81190fee1fac05d833f0b5a2a1a041c0950a5a142409f859b098602b401087b90fda02ec19f853f14d101be5bf82c107420bac4638765027e0084615806f0a5a025404180f90175020e46383a10eca2bdc2618007010220e416087e70fda1fcc3dc885704b6056c550837907e615e408c406f96fe0b041d082eb118e1d9409f8af70986008461580090102219c037833f015e257c54e893104f901be1608867118e2bdc242868716fe0e841758765027e130c0108c2b000e0024040883905be01bc54e89551542014419e8ccd04b6056c663820506f22a6404985ff0bfa1ed43db87f90fda20540418115830a02ea037c8c707421d9409f8af70986008404088390582215c42a87b90fa61fe43f688150b0e0a242d0806e82231cdc399873b025e075c0d981fe8163181c629406f918e12841d0876515ee20e4160852d0162219c08c816300dd020e1f883f303520f42037c7150f8e020c0d44033918e0e843b285a515ee130c0408839058200cc03740fd84b21c52037c1a510cd01a62f98a728057257c48f8ad0800f0014004883916fe0e843ae82c1000e00ac3d2811115262a340a6811500d22a4430386f703421aac118837507be08d46884069822a2dfc1d082c10012044454980fd13ae0cf459781bf1a7600ac3ae87a5000e2a340a6890f12a200140e68081118e01bc3b486bb00d2219c288811a80df243c4a8808110720b042d185a50f9e01bc01988a9151d045608880fd13ae2dfc0048a93067a2cbc0df8d3b000e2a344878951000a00ac0e6875d0102219441c88c707420b0435986c50c3e1da465781310b4635043e7842b00660ddc5e688a910ce0f7c5738693061e17142c240fd801204445498007151a243c4a88005005607343ae87a5010220e45bf88c707420b0433f82b901fa0f7c205840708121c543e38aed0b06044c08a832709b2322459786b30d8a068c3b48caf1a820faa07ec75d001200ac3d282b9000e0444546867f16fe2a4c0a68005039a020444b8839118e0e8416082df01fa0b9c0cc86b30d8a1b543b48caf079635041b2834f13722bb440981c50f261c9464a819a838b243c4a886e30dfa1c043818a8f0b06107c639815904720faa0ccc2b90cfe23d4644822b0e06160c530841b160503f615c867f063e0c9c19f822f088a2bb44dc80fd0332249c2b8414d87421d7416f8373037a30ac19e8327067e331c57689b905720784203843f029a0efa088c009000a00ac0e6875d0f4a001c46383a105be1e8c2cf8a9d0ed21acc0e281111556181c37b86ab11aa19fc47a4111918e0e840048005005607342cf87690f461d743d282c10d761af413f8009000a00ac0e682c109b204441ef82748223002448f895f010220e438a87c7046e04441a041c5918e0e840048005005607342cf87690d66001c3d18a9d05820714555806f049109fe1eb82758a0e092655284c114f1071646383a10012001401581cd0b3e1da435980070f462a743ae87a50c0e071437b8d110d5208d627a83f50c7108ae33f82b90c763224393846f033508964548aa4842f19fc15c834f045d073654387a314fd00ae003800500122dfc46383a10eba0b0457b87650d66166c2b58c3519aa073453f8217044a2cbc17381bd00de2a0c45480ad00550896002833d064e0ce419f8cc7141613cc4db867f0572101c47a8c8908361c0c6794217918e00140e68a7f191600241d0876519aa001c61a875d0ad62a1411282170c0e242c46383a10eca2bdc26186b3010220e45bf82c1165e0b9c3f08265012a11bc23687ad09ee1fcc1244225800e001446383a10eca073453f8c8b1216002466a8af7098602045bf82c110ce085c1f38050842f0c9c19c8894839b001400488c707421d9466a875d168a2afc38f4069907235043468068806715e428b81a3179900ae284853e800f001430c88c7001200ac5438a7f0f462bdc24286f707421d94003859b0d6620e416081a100660f7c38a82310d561cc41924033800a1e3c3c9873309ea157a015c6190012219441c88c707421d7416080330f4a00ac3d1859f0ed21acc24286f7034212540e2878f171a25c461c41c585820e8441c86f70342001400483df07ae1c5425784a704620c9439884f683431ab435482310e6230141ba402b8eba002401987a5000a2dfc463888307422a4c10b87690056073461583270e9a2bb435c8b25080e32bc0d08ae68057231c1d082170ed2168c2d2890f12a20014040889705821f3c0158caf0bea219c2bb851704721a62015c90f118e0e8410b87690b46169404087cf0fd61f4c40a87ad0b42002454989510eba00cc3d2883916fe0b0434386f700562bb41938b2f05ce07142c3851710260cca10bc75d001200cc3d28b7f15260a8c4eb82b9121e254430c808110720e8416086b3090a1b0435f86f7005623d43918aed0cf213ac1938a8f0d5a2cbc4378231038a01a621583788067001430c800901022dfc46383a105822bdc3b28857168a12142618cd50b4a254448786f705461f3c4eb803300d228ea019cb7f07420b0419c80330f9501a648789510d662dfc01588f5141a197419382250067213c25140098012231c034821707421da424286b3085d002610b827f00d2)))) (q (q (q (ReplayFast.packedGroup 6 0x29ec248873f163229dc36e81a11a521d0c39a873302d631bc0fb88d7168e274c4638897084231f40338bd318e6327c1cb8cab046222c20cfc0311a16026408c873f1a52172c3a086dd03ce06843a187350e6612140d2865d1312085463e863111b2235c44288c7036212341b588430ec21d8c042859b0b5616a41cb8b790a7611842dc86270c4a06f4011826300f61eb44588ab7044e0ad4128819f039e145443b41b18ab215744d841a9911e15841e189ba834b121439f8d290b961d040f387430e66069463e863111b2235c46988c708c218fa0d2c73f0e8205dc2428d290b961b740d081a5010a06a42cd8b0b17aa303c46588c50f3e2d1c0d941a9890a1cfc69485cb0e82079c3a18733036206a431841b181320464242873f1a52172c3a086dd03421cd40d887830efe0f7c0d988cb0ec60e5c1c68257091628ac0e28881165207045de8917049d071604c8119090a188c31481cb049e27720d9cd29110a223c31181c1037a2ef424589db039628aa0d8c4850e82079c39f8d290e6606a646c876d11a5069639f874102ee121469485cb0dba068439a88e300022f6446c88d70f3e221444788c706ba265c0e041a3803211320d0c7430a49066639a87330bb207840eb850d0b1e019405f80aa832319a45ab40b78132046448389ef13a628dc53d80b71411056e04c811913d6296447f89cf146602dc502414d91da13242f2408b8e460ec4045413f9082188a014c1b1035a00a42e9873f027e05340c8815b1935053616780290ba61cfc0d8873d000a149c01485d30e7e07640a641918ba61cfc553815b8cee240a09fc0290ba606b409f815b069a2cc20adc029027e01cc16785d30e7e06c439e800503aa149c01787cd183d04fe01485d30e7e18f40ec81ad03ba07540de808502b6053401c82e101ce06bc0c28c1f06b20b1c0c8878f0dee1b7409f838111021e9c56d83da8323174c0c08637176a1e9c09f8bb107b5039e59989190832039a0adc2cf0052174c39f81b102b506165068a030f4e00c450b40298f4a00a455c415b800a149c39e414d8cce1dcc1788756827f04fc3d389d7151a2a4457e8a8e827f28fc51e89cd15fa290209cc6b109ea132a08dca5f0b8e298208cc949128615644a841158a4604840554111845227ca07ec07700f20d2c45840f9810a03e446c88d7105a002410d40f995ae07ac3bf40e1993228ea060c73708b102be1698cb4813326044c38559131d02562cf89048107050c00b408180e214fa037c3ff1741019e44088c50c461d8c0de83970e89010e1b580c5090623f412a8541116621aa019cc7d0062095456180bd07aa17dc03282b503a500ae1a38cc0800f001c0158009158100ae0158009000e00cc2348b7c8057010c46383a10012001c01984690eca2dfc10a802b0b56064419c8a3a8057231c0048007006611a457b83a10eca130c01582650046020441c82c10f7206943fc886701060fcc1f1893f00de019c00183d28107231c1d08765005620e438a87c7034615e40334043918e0024003803308d22bdc1d08765098600ac1328023010220e41608a4307c61c543e381a302721f4c44e804310ce15e410080668087099430e868d0d8500ce00380090eba1294562802b1072231c1d087650106010c38a81a30066085400380090eba0b7c6754033918e2bdc1d08765098600ac132802301021f3c004895f05820694019806710cd010e0158023118e2bdc1d08765098609940408043158a020c3dc88350fda03bc2138b7f05820fbc5c481a506920b9c433852d12c9020e00485ab1525019e01588c715ee09941d087650986020401187d3102a1f3c40087b90ff220e416081d117a60a2404c811900ce058c07e406f8056231c57b826507421d942618023010200cc2bd40438012255a015c00700121d742528b7f05820e8417580211856020441c88c715ee1d94261813f00de1864041802b0f7201443fc87ed00860cfc433868d06ea0de40b18093022a0462021c081118e0e843b28af709862dfc16082eb004201bc30c813f005601440418007001220e45598043142a219c1f7809480870b0400480830102231c1d0876515ee130c5bf82eb004201bc30c813f00560144112863d18560c7c0578a430086270419d89df16c2124a057c00700122acc4af8081118e0e843b28af709862dfc16082eb004201bc30c813f005601443d68083185620e41f183350e2a1f1c45a89df0472024c5528b610cfe1eac3a486050892121a021c0ef05fe001c0048ab3118e0e843b28af709862dfc16082eb004204fc040802b0f6220cc0218c2a812b1a3438a402b96fe0b041d082eb118e1d942978b7f05820e841758839118e2bdc12d8379012604340ad8163010601bc3b2813f0d6602b4615831f0eba00ac19e8327067e219c66380bb0be21f9c3f981190ae62d14506856b0cfe044431a863303ae11b406080ab01c226e2015cb7f05820e841758839118e2bdc12d83790126056c3b2813f1856001c0048ab314d20fbc1f1802b01761fa4419804397120d22015c8c715ee1acc03780090d7a2aac30382c11072056c0038ab307c6290c1f78a1507e22dfc1d082eb04b60de4049810d02c6020c0568c2b063e0204077833b0086277c10b867f040a04440eb863304062a9423688670bfe17f4060802b0156136401d80108107) (ReplayFast.packedGroup 6 0x32843c18c6f0efe02141ef8a770dc6015c1cb8cdf076e1d9436788c5092a131c264884d0afa14ec0b740578e6a1cc430d824518d20e3c2208143032e1b3c3ea806480a3007c2a4402b936a15b4525401f806234340d2873f034234a469981bb037a007c3cc8c7d1372275c68f8a4f0cfa1204015401f834a1cfc0098cdb0376068415f8d290366144427d81bd1a661d2c02b80510602036c06c854700ce0a445d280c70f92034463e8559003e03e433e8d1f136103e60d08733139e29441af81f5101103460d089b918fa347c4eb8a4f0cfa00ae0158a8c80cf236446b87fb118e219443785ff0ec21d942be8115075e0eb425f806680a3069439f801319b606ec0d082bf1a5206cc28884fb00ae0144191828b0a22068415f873f1a521cd4043808500d2219c3ff87fb11ae217446580d080d3144439f801319b634a4034886111ae19042a740698a221cfc0098cdb034234a439a88c710ca1d942bf8397021a0f241c788d907be20b4431806880a3069439f801319b606ec0d082bf1a5206cc28884fb00ae0b7c39a8051010e02140e288c716fe21944338c8b18ee1d941a188ef0afe15f425f839700b604341e4838f11b20f7c07c41c59056218446b83070a9e191c4604051834a1cfc0098cdb0376068415f8d290366144427d80570e861d0402885f310ce31f44158671060d0146487873f0026336c0d082bf1a52144427d8a4f0902153c43088c716fe219443387610eca0f9c2be84bf075e014202bc1bd037634cc0d281b30a22068415f80130e661cc42cd8caf0b3e14fc29d89b90186118402b8a8d0d8a086423784f7017a090c03240578be61f9463e83371102015c4eb41bd8aba18ba0ddc74103522a3a0d9c01314fe156452641ab8aa2297a0d2ccf7034a293c2b0838309d226e20d4c55914a506962ac855d136213a40f340f990c620b42ff85fd01f20364034c30b0a9d01160348a74804f0c84022882d004d042607c805a8133155424088510ac222ac2fd89be80ab1a0c5ae402b8be61ccc0fa84248037241c53d819b13dd004e00981e700aa1cfc39987310ba631f401583691a3e2b0c01c87470bee08fc00d80110a76065c08483cd196d00ae009873f1a5200ac3cc864c8057079c02a802b183d0156009874103ce1cfc69480310ba601545538a7b152a2ea455685fb11321d0455381a118fa27840fb87430e66347c32e867d005e192c54f85d113f90156009873f0e82174c63e81e7034234a43a187330f3229c454789d70ce202644468893106201543bd81a51372347c32e867d02ee13a40fa89f2834b035c197830880ab026444888db0e820154009873f1a521e6454882ab151e079c65b85d3056e16cc2db81a10f0a0cc41ef808511ca04a41da8d368133004c39f8d290f321d042e98c7d0e86091c52740558062004c39f80550ea1014604c8050823304642724169823205a20d1c11901320fe20cfc119013211f20cdc119013214c2013c1190132009a0ccc119055d062e08c80990315011604c8119008905ae04c81190749059608c8099114504fe08c85168247026408c81aa824304643d7411582321eca07cc1190f55033608c8099159d031e08c80990fb502c604c81190fad01be04c87b880cf02643e7405d81321ec202dc0990f5901560f387330a7614fc24d80550036226a02ac74103ce1ccc29d853f17a20dcc24d846100aa00c4009873f1a521d0c359807518fa09e4245805b0f3220ec02e8337151901764c486dd02ee04fc379405580261cfc33e81e70ba6347c399853b0a7e1d6c24d835d03e100ce51d858d146d004e00980330dae004c39880550cfa18ca02ac03300261cc4629827100c605945cb40338066004c0f38733196e0d6c24d846f110d00ce00981e70e6a1ccc39886c5016200cc65b804900ba1894256806500aa031c0ee811502421434387405583ce004c39986c50e6200cc65b805d0c4a12b402480b10332019439f81e5093a04ec09182130c5500ce00986c501621cfc39a81e103c609ac0ed827715be195c24e40138e82079c39f87430e6a1ccc398806700aa1be415d80cd00c61b2c0cd80130c4a33143578ce3010a0a7c1368269006600e400082e305f612242d7807080671a0c393401380ce015406f86e300621cfc69487410e6a1ccc3528013025201bc1ca839307be06041cb85930b3620145538a7b0e422a7c52c842917e60f0a009c06700aa1a942dc84b3019a018c37d86e30062079c0d0873f1a521d0c399808507de2b5c46b88c70a7615042cd80f9000231f40198d35002503e63a081e70e861cd4398807103b206ec108836103bd0336033805501be1b8c018874103ce068439f8d290e861cd465b8d2d095a16e4352836d00ca0d4423c80c30cca171404280f9194227bc4f589f70352236202ac06703ce1ccc3988055019a32dc0b586250b221aa40f781a316ed05ae3988067019a196c0f387330b7225a2066c7310d96237c35584eb19cd01560f387350e661cc416e8bbb00aa196c09183f702a20db2033c0310e82079c29481a10e7e34a439a86dd00ce067c54a8a8f149e2a341558a91090219841e18829044222341f2887906ba28ea033c0310e82068439f8d290e861ccc53a8a7714e629ec5258b190cc2019c2e28421111a235c066878118fa0b42033c74114ea29cc52586610062)) (q (ReplayFast.packedGroup 6 0x942e286770d0619f453a814503ce274c53980db14ee12446a983450a6e08a2069c09b0eba1714002807d0b8e034c04286770d0619f45da8a4b007229cc07a856514ba0b8443d40d3803e158a04dc65d003e171406986770d0619f428d8a8f151a17cc00f80250b8a336c69481e70a52036c5488915055608841a6809a81b7004c28e813b0502037c36582450e0a0b5c356865709d62c12069c5c501a6336c33b814481a7021433b8a8f01a62a3c2e285fb176a2a42069c033000a0e6c53880250b8a2ed4341867d1522293c4eb8d0909020a4c14a83cf0ac2147c06d40258eba1714012801f01a600cc3a887a7176a001428d8a711522266464d85fb02861a0c33e8a4f007212142a98be302360b8464941438f4e266464d8085003e1d5418f814313e6001c4158157032618bc456415787b60dac3c541438f4e1d743a885c5176a2a442fd800514fe144400f8b4d15ba275c0d38184825318bc4dc40d3804a034c694879914e2007c52781279a0a0dba069c0d30bd629c2076c7910f1a1c0441240d3824e171418780250b8a001403e85c7003e146c0428a8f01a6171416d800500fa171c548842701da2cec0f540ed890201f428885c7003e0b1c07080ed13ad049e01285c5003e146c042840703d60b1c002807d0b8e049c54780d305b62a44002807d003e041c64c89d6824f1714204840b0d160042012cac5004904765278253151d045639b853e820b04bc29f4103803e1d4a07ec01f1a0901f603e8a7e81f317cc0e582bf06460b9446184e116fe1b040b4406380c60adc12285e50621020e00f835316da0fec04183c48123007c5c0407d81f22932036c06d00fa024207dc4110fb213f4604826102fe05ec5d640f98ab229ba077c45f01fd01ee166899080ef01ec03b850a81bb0d9c1ce40db936e171c4dc407180e222bc63f40d7803e0b34126843881a729342e38a4e81a304bc2a140c581622162060c063109102e65b889ee80df26e45388a0d01ae177a034c749025e0824060405d996212ec26d856d00ba062a02dc01f170d015e02b8a4e80b3292c3348a7480af19a454740478186055a01ac925122e1b9448d40138a3a01dc09480470032016400982cd138a06042cc845d0e7a007c4a9401380b2011c00c81290a3a004c2da82331796193c254805b18f21b6c3ba401380b201a4023801900ae04a403b851d000a254c00980350b8a06040ba817f04be271439c82bd018a235c46380b90ea2166c0338c1f00de14e4081810506d600e2062c0051a52004c3a881b90c6210a4139820d0cee2d5201ac12900b2254c002801300d2015c023801900f214745e5859905ea166c619845d020210e415e806f000a1d4403388c5168e1214694851d0a8202b406281eb0066006c5d9803513e503160028d29002618c409386770ca901be69487510e4227f460f8399148a285c54f8783064223642a08821015a0ba4496881880b3011c28e80590966184c1198cb7048a331413d894080d3011c00c812907fe1354034806f018a065c06940c587fe1354094806f179616cc0f4870f04d201a403c851d0b3230cc1da80470032060c21e80d301f61502037c069008e0064094851d00de02e6327853a80df05d41ff8129196e16cc0f482690dbd01a61ff80470252147425982330ce632dc12281e880cf12143b0404792a604a40338bcb0b6a1c3c00280ff10ea0ffc034824501fa0eec1cb8751081e05f41ef859b0a3a004c6948281015602b405e8c1f0eca23145a3878303d600cc00d8047176627ca033c06901fe14740c0817f05fa019c11940698a3a03fc03c841703020bf409480dc80cf04a41c78875095a18ac08e806480af015c4a9405b803201dc28e8cb704a208cc2a18941095231e40a88cdf07b9015e09480770a3a004c48e8057196e1c3c119818100b6150c03384a90966019412881511281019e48e83c107c1016e28e846d0782126a02bc0130252147402b846d01fe0f0421b887480af1474009891d0252015c43a8739059a0cac340819d0c7209ec13740578a3a060433e807906560ac4304841680a3182430586568087148c0958596804f1af435d805a804b2a4c53c86d90b8e0014543401f8062007c54a8d0b00a1007e028801f0026068439f8d290e8200944878a7f151e28ec28883e500ae010c01389f280af0e0c012c01f004a01442ac8a32804b014439f81a11a522ecc46b88c7004a010c02b859f189e33c202bc0430e7e00c400f8751002606846948733121627c44d084670335010e02b80310e861cd43998043005d00960d0873f1a5201445d988d7118e00c400f87510026336c2b58bdd17aa1d9462783a9075606ac39f8031003e1d4400988d7118e15ac3b28397010a05bc43288d910be015c0778cdb0e861cd42bf857d021a12fc1c7871d0846056403381170fee1fe43f5806f017200942994067802600c42b5816f11ae014439f801f0ea206843a082c901b2219c2a8806914c9015e02b8051036226e202bc1bd00a329c4015803114f61cfc009801f146e1c7c5388cdb0ea234a40d08baf11ae231c62789ef0e6a1ccc0f387c1018a196200fc051003e079c27489ef00ae01443a0801f14ea06843998d1f18fa19f44e981f514e5015e02883690062007c53d873f1a5229c43cc80130e3e1d0453a8a6f19b60684399873111ae) (ReplayFast.packedGroup 6 0x1b2436684e68043008c00f82d312c2000c39b861501ee04b417b85e108ea1b34010803b0806037c253850509fd00861698b6b06fa02aa005c02305a6007c21c873d01ae23cc2f4809316d500263ae802305a6007c00486c50c0e16fc21c81dd031d0026001807d003e19f467c800905562a4454785fb1a5226e45278a3b121e1d742d8801f17460d5403589f313ae0e9c154805701ea009c410888f195207cc05740099a5201f42cf801f0cfa33e43ae85b11746002446b88c70172268408040098cfa007c5d18d2900fa17242cf802319f21d742d880030012029a001c03d1aae008c169801f0cee000c344860d088d000e03e8d29007e26743ae85b100d223144268b47119620844428023003e19dc67c806d00d614a417f83730066031c00189f3121e2a344eb8a3b137229c454883a70396204c28880970dd617d4376800b0c4e02cc06681650b46112c0b54003909a2d1c035859f000628dc28880dc800702e42cf83a70042002c06889d914e62a6c288800281a3072c4d3855d13a5031e3ae842880d331dc3b189f3074e28ea01ec0230cea2b741038069007900fe01186b3007e1212054c4110a0e02a2011cd0714ba344c35b4003920a0e9c19a88c518222d1c42686eb000615fc2be800b019a043c24f81bf02410086010802305d902ee636862b02f6051c00a40af833e192204ac6cd08de18e40ee82f301a1024e169834b02b20e52040c2a5030213f4008406f87fa1bba02ec8cb118a20b45a387831149014609780808093004c02480ff02560e5441f824b0021002e4d08b99074e0bbc00582ed0e5a0b0c2bf857d182204d42718092809f109c0188c9b154d013654c8d0714ca007c3ab892d0a3e0d8c4ed832913ed00d6305873911aa079402880c0801304046948905119620843ae87510efe2ebc16f800900020214037806b074e01f40268035055501363c183df00d6044415e82d301c6088a01acd29120a23443e188cf0f8a232c442877f0dc61e0c1f48291074e341c01a80950162205c001804d009e04c40c682850bde10c428080af091e0a9c02e867d065901763d484850dba072c3134003819a1fa43fa8905119e1f14462884d119620843c183e905220e9c04980030586045c17382e50b0202ec0e1805c812b17343758aa281272414462884d0f060fa414883a7019a031c3fa813f0afe024c04a41118b3a14fc088854080df0b7c0358d290eba1d4408083a70a121cec28e812f00fa0004042806f0f061dfc1828c0d07be0aac2cf8905118a21342be83c90afe138c08680cd04821fd41ee80930262025663082c5022d01be16f875d0ea20004042851d00fa1cdc694810111b2235c416888f118e2414587871f0b3e1acc547806f13ae16fc65782ab0bf6064452740099a521d743a8810105be007c1aa81190e6e1cec0f384390a3a126403e8009010a050446c88d7105a231c04a806e828330343184119803e319c1aa831f004a040469481e705be046446c88d7104220b446389050b3614fc03780ad131a1d9a08cc1011a521d743a88baf0bcd044626985c302922bea004cd290eba1d4416f801f06e60004004835511ae3292080ca331476156451b40c985a6004c28e801f0502037c23b89610b6e032465b40f98eba1d4451f8d2916fa02144e68d07146a0b7c08880e3147a03e41d6810081c7007c33e80e2822334a43ae8751004a1e7a080c3230be6046207dc24d18da1ba42f240f5830e0fa44254027874e1e6c46588d9120a1d8c07a85a5004d03d618287dd0161020e00f81f8802f007c1a983fb01060c5c18a83b7002e18ac16a820e81db125447640e5803e06bc0728358815303ec2c540a785a6007c3c1877f07be1b8c62f84d10d8a0e8c30384df0d562b2c054824b014e2eb206ecb47109a1e0c3bf82910afa15fc0b184e30345024e0498135022d034e0188d2e819b0c1414880cc819317dc122812b0d5a0b542588010818b0acc0a040af89ba0312046c737059600145f082f902a20a8434883d911ce1c24136845b0d5d00960f380db01a600cc00f85c5011a0d7462485db163e03d44c4809b062600940768d28804b00942e287770ad21b945fd80c919b5023606e80af1a120444019801f0b8a336c11680850582295c06d875d0626023464c82ff0136023c2ad40dd82220094019801f0b8a02bc66d822d010a1314446882b0582295c06d80d301ba03d4046841d013607ac04785fb03ee2bc41ef87930dc610cc02c864a815f00cc00f8c99000a34a428e811101b6034c019801f004a171407a8157010a02bc590803d0ad2341442d866f10da2bd446680670b360f1c14b403d9642007c3028675007902be0028d290b8a009406d80d30a3a03d40ab80850e1a1b9405781eb03ee04042b48111057e0c8c5fb83df003e247408d843901fe11b433e8d3c82371ce408d41018bf6108433188fa815f1474019801f0b8a0d4c1fd810105a602bc0da85db041e0a6c1ca838d02560ed465b843481b700cc2e282db1a52036c4cc80850eee336c019801f004a17140a28b371932000206dc77719b6007c2e280db03cd05660a3801682af0094000414383ce147400f8644806700cc081411b8c1204ac378409b951e026c53a40f593ae026c4e940d3952229dc04dc5cb0b8e34a4002807c8067034c694809b0b96336c32e8033003e))) (q (q (ReplayFast.packedGroup 6 0x42010c00900320e3c268812f001e09140aa806509a61504007824b0042004400f800909a2004c122866700320e3c097896101ee0274316831b004617840c14023803e10ec3ab4021803e0024268800f002609143338019071e055403284390d4e18340978961000601e401080f70c5a0c6c0194021825e00ec0554019801e007c00484d1025e2584122811f013e0194475801f0012134421c8961013e0452009c24b048a004c09d8cb7002213d441f80430716260a007c00909a2007c00780190e72308407f401992c204ac1ca400f8012134400f800f0032258404f83948033006400484d1025e1ce407f80b50d61006600780090a0600842fb84d1174e1aac3668c7919be1ce4309809f0c59003e00c800f0043135c26486ac801f002400c8503001d006600484d10209003e0328bbb0012019439c82870b860452004c00f000600241c4801f070e258400c812f0256027c08f8179004e17dc3568021096a0fd426485428043032c27a8b10801f007c004838700322584095812f09be047c04f838906fa01bc3c486f9193217dc00780630d5a115c2a14019803e00241c3896107120a0430a851d0ace018427b8037003e0a040018019080214743be8d291a5e00242b383870bba109c03e8509021a0f7c2928b1b092a336c2c2886910ca20b446b8c0d0f3220ec68280e1137229c415f808f15e500660048389003e0a0428e838712c218540bc8003004e132c09c8bb50195002600f802100460024140824d114200642f288f300de00c437440198012228400c83b70bed006600488a10a561acc1cb824d0c2a006401083df006a2cb43848139176900d669780db1a521d446354017849a14640a640098062007c0048961070a184c00b86b1006e1aba00bc009025e008425584531781002601a812f0046008400f80ff0baa002435383930062005c37484b509ea2ed2004c04b082a104c008803f003e04bc2ea80ff006a008c001878d09de00241c982450d3e00f405580eb125a022a004c04b068e105401f80ff006a04bc011800306f61ab46328519017e002407580aa809700fc00f812f0baa03fc01a80030196005c3688667009600440be8471017e14f4557837b0d59012e14e871d0a561ab200bc0350006007c09785d50be2008c01083df1a5e1d4400b807d01b616f402e859f0172313c080401781fe04bc00180bd001202ac060817d002e178a01fc01f025e175401a80230006009c0be8471007b02f40414035803e00f461f8034807b01bc00f89610c2612bc1c286f90d6100d6001840100420ffc037812f003e03fc2ea83930c1a091435386a3006a02ac07e80ea807704bc07588eb001100d605f80650067178428288728047007c166896100460ecc3c488a1014203da011c02100fa01cc697801f07be000c01187370a1204bc06b88a1077a0b643718027082a34a433588d911ae223c43285f7029a23b404a849501b615f42cf89990239008e00f82cd12c2000c14088e917de03dc055817d0046009c019824506f60722019c0f10d5a2e0c366402780a6113a011c6a701e21b3426484c70a850086001801f000a147400982810046108c010829d01e21b3425686728047147403788bb096216cc65b859919be091404083930e721e1a010c01f0a3a0a04009800507be000c211844f0042165c2598009010500860028d29068e34bc2cd8cb70ea21c140b983970eca23145a380268007008c00180c90006008c169803100420d341a983570066167401a8875196e23c201ac00300620b4c011801f0a3a1cf4010835306ae0d34019859d02be0c740da812b08aa1502019c021069a000c0188d2f006a0d5c1a980230a3a0014694801307be1034008803303e21d44012803b0a7d00ce0188d2f000a34a441f859b0ea20094019403580060b4c011801f0a3a1cf401a86090c1604ac4e28077023500d60018005006234bc01182d3003e147439e8605001a00841a686090c1604ac1a987511a52004c1ef840d061a162400880ab118a20fc29c80bf0b36187c3b28c41072e00d2013c0250f05008600f8c1d000600c4697800500460bfc01083130ea1008600180311a5e00941698023003e147439e80051a52004c01086110c1e04ac01383df081a004441f803b8b3600ce0258066804f0b4c10589c48043003400182d30046007c28e873d002605c401083df187a06d430b8d1318fd008600180311a5e0014006898902ee12141698023003e147439e85f11a52162444088c50c4210b4033401782aa0f72005cc6501f5000e0548002801304bc2e0400381a600241a9872b0012000c01182d305fe007c64c801706250026004800300460bfc005851f090a1d7469485b100fa008446c88d7111e231c63b82ab02390086019875d1a5216c43bf82ab0fbe156443d400b8012000c3ae802305a6007c4b0800b004216fc30a80270dd200f42dc84cd0bc211d401d838d071e092c051801f182900ee207840d007500f6013802300161d7401085bf0c2a1cdc00f82d312c2000c300853b0222133c264840f081a178423a803b81be13fc00840278046002c3ae80210b7e1cdc5e08023003e0b4c4b0800908e50086005875d1a5216c403e86b30bee01a44628b470046007c16989610eba34a42d88033181a1e0c21c811f07be1a7c1ca400b8012008c1a680210016) (ReplayFast.packedGroup 6 0x86694800313320c7c1b0834d02c20094005cb590015007668386028023190c008401b8596007c49a80710059006600f8b3301ce0312003c00711ad004601889b91a0e298400d8011151e006400180850cee309c2eb401b877226e2008c9b91a5e18f4008401980720b82008c003010a007c68987bd0021005e0d8802a802b007c3de400b8006021429282c70ffa03cc40d8cfe80130024002807d0006021400f8a7113a600c464c8c59077234bc51b89ef165605744da40098012009403f400985fe0024005801380062ed437b80e48017002434381f7042a000c042800500fa0bfc00f84270efa295c69789b5149629c402c832f0082002c37b828d0f1e2fa41ef84d90b7620ac4178007101622444f7821f043a2c7c12e804503320a3c325400980fe0024538401187b627cc003882a8013085417f8a7714960164004801713dd002e163818901aa0fb40898307105a05b2004c5fb03ee08540018085058e0bfc0038323101220ac4468ae915e2312c67f8c8103f6059c52b847f016226d440b80410b9d000e00f800b002a000c682802a8007002c009801f000634142ca4003802a26640d48015001600440188d2f0026000c29282bf1332002400f8d05003226fc4d885fb0cd2026400284f11a5100662ae80158016004c001852500220afc4cc8009003e29c45478a9113ae17ec6828a4f14ce26e2005c00b0201004e005801f19320402008c01101fa02442a640118016007c51b89e90f7a12da005c0110016109c2e98003006234bc68387a70e3629c44f98c59005e04a2008c00b084e174c002807d1332000c0048525003e0afc018804f1a5e1e9c5388a91149e041c4eb8561125a22b2005c1e7001618640048003002200c46978485002629c400a89d30cc60d144f78a4b002f00bc43d40158026292c00983b91115004e004800b0022000c2928013077200543308481055a34a41f28829108e2a4200ac013077206c45274013801600442138013006234bc0048619090a000c5ad8a4f09da00bc0d84013806234bc004800b0c3212140088999186e000c29286610902004c002807d0a22005400b888d0ab219c45c940178cc218642428c371106231c18188a910e2119403389d70592118c2d28122802b2a440e083031119004e0088481001619840048999186e186421380030a4a34a448a83e5176620a446c888f0381004600489991546002c0188d2f0d6a29d40018525003e026c54780111a520f944ca8c6b0aba01f41d389bd003a27da008c0311a5e266453a800b0c320024002807d0532167c026400b801629cc546855914a1002e0058b1d1a51003e14c8a7480170024001852507ca003c00588d9111e266402d8684801f1ddc4cc80090f02016c3d4400b8cba040a004c1e7068e0024008812f0c5614746368147002a01e400b801f001e002c2fb88ed00263414593401387ea1512007cd2f01b6004428e807d001204bc3158c6d028e043405d824d0a12003c371801f00f61e44694842911ae21942fb80ed0b09002e3158c6d028e002a008c00f003e0a0400c8011024a037a008c0190012007c4b086130716004435784530026140c0e340138032007c4b0838b0c260044357845309560a04009853b068e170a008c01f12c217dc00c838b0012004200cc01f001e002401080190d3a0e4413d85190a7611ac3f84019803e0024007802112c2008c00d854108d60064032401b803e0a04004800f0042004c03e802312c20b3415e86130892000c0568ae5068e34bc06d801b004e09143528065097211ac077853b0ade166c37b847b0dc6007c6828d290a4a1444697874b0852174c46c88d7181e304443187fb10ca099c5bc854f0afe17e418080d9026e0422013c61307221abc59180b48027004c56f401b868e003c37b8d290006007c4b082cd0a4a006c6828a368047007c004800f0042184c14080030046054c061814b009202940134023803e002400780210046114c35285030a85008e00f82810012003c01086130d5e004c02f853f0b36199c0a78023004f1bdc2f0818301bd008e00f8961059a003c00180cf01d21bdc69780db0dc6007c3ab8d2906d20dac214815b016e236441685590bbd008607f8bfd0ba9006639c80ff08a63312008c05f0a0601d2007c00f003203fc39c800909a2091409780110d522b2c25586e0802300c400c80ff002211440078739003e00242688013025e008a008c00f0496009c00886a10d66008400c838b06fe03fc16682bd0e72007c00484d100260914001851308be11ac03280311a5e00cc2cd8153029e036c0fc812f0a4a007c1dc820d007204cc1b8810b131205fc18f87951a522f5407c81fc8067020c0ca8046804f009c3598021003203fc00782450012134409780030a4a007c019845109f2150c3ca859b0cce34a469780db17aa0402019c00f0d4200641c5837f003e0024268801315de007c2f084ff0e2e1d4a013c00f0d42008400c82cd00061ce436780c301050086007801906fe03fc39c801f001213440098245025e1df400f802308d62b2c01080650a7e053c3a987190885008e29d8bc109ae13243544021803e11ac5658065047a1c643a94019803e0024268800f0026092c09789610872137c30686a700320e3c01080510a7614fc48884cd013a11d401886e90636008c2f084ff0306)) (q (ReplayFast.packedGroup 4 0xc4002801f1a0a32646978d290016000c04280010f3208ea004c1e7000e004c6948a570022003c00880131a52001c52b800d0a4a002c2ac8008801b001c5a0800d0111004e008807d0016000c04280130a4a00c469780870bd9004e01887770022000c0428d2f0f322f9a008c00b000e007c0938a708017292c5278007003e34140d84007802219dc6138003010a002c2e98001001a004414185d31a5200c40038d2e802300c469780131a52174c00a83b9001a001e00580110006021401280b9000e316a00ac0130ba6002c001849c802700c46978011000a01f42cf800b000632ac00f8b1d184e1d5c341831f002a004c2428769119620b40f6851119fd00560088d13002d002e008801d00160b841dc8038801701544cc8011001e00444cc8b850a4a002c2ab81b10011002e0188d2f1332009400a80031a52174c005865300420b2c46c88d711ba223c3e18d3115ba197433e88790d09005600c80150aad002e01285d30015006601880151332000c00c85d318b2004c1a681b70a96006c014808c803300544cc800300460154009834d036e152c00d8019035a0232011c01f189234bc01289991a52000c04280150022002c0a1807d0046101409e40239a5e004403e859f0006021446b88c716d2125c4fc400b9a52000c0b083190015) (ReplayFast.packedGroup 0 0x4a98007003e2e044cc80070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1847690 : (runProg 6 (evenMask 217) (s1847690,get4 s1847690 0) p1847690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h61 h100 h107 h112 h120 h122 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1847690 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z928,Z4063,Z928,Z928⟩,Z1564,(R u57 Z2505 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3775,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1113 7),Z4133,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,Z2688⟩,⟨⟨Z574,(R Z3916 u100 100),Z574,Z574⟩,Z1330,Z2011,(R u120 Z2840 120)⟩,⟨⟨(R u71 Z732 71),(R Z3991 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1460,(R Z2300 u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3566,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z977,(R Z4080 u107 107),Z977,Z977⟩,Z1584,(R Z2562 u58 58)⟩,⟨⟨(R u65 Z403 65),Z3823,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1153 71),Z4152,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1874 u5 5),Z2736⟩,⟨⟨Z613,Z3934,Z613,Z613⟩,Z1376,(R u121 Z2100 121),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z795 1),Z4012,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,Z2335,Z3274⟩⟩,⟨⟨⟨Z161,Z3610,Z161,Z161⟩,⟨Z1035,Z4097,Z1035,Z1035⟩,(R Z1636 u128 128),Z2606⟩,⟨⟨Z457,Z3866,Z457,Z457⟩,(R u57 Z1223 57),(R u6 Z1923 6),Z2771⟩,⟨⟨(R u6 Z653 6),Z3954,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1392,(R (R Z2167 u108 108) u122 122),(R u121 Z3027 121)⟩,⟨⟨Z849,Z4029,Z849,Z849⟩,Z1516,(R Z2377 u112 112),Z3335⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3718,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1073 6),(R Z4115 u112 112),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,Z2650⟩,⟨⟨Z503,Z3897,Z503,Z503⟩,Z1274,(R u7 Z1971 7),Z2804⟩,⟨⟨(R u7 Z697 7),Z3974,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R u44 Z2232 44),(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z884,Z4046,Z884,Z884⟩,Z1535,(R (R Z2429 u107 107) u112 112),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3509,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z939,(R Z4067 u107 107),Z939,Z939⟩,Z1569,(R u121 Z2522 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3783,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1124 7),Z4138,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1796 u100 100) u107 107),Z2704⟩,⟨⟨(R Z578 u108 108),(R Z3920 u107 107),(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1347 u59 59),Z2064,Z2846⟩,⟨⟨Z746,(R Z3996 u107 107),Z746,Z746⟩,Z1468,Z2304,Z3256⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3572,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1000,Z4084,Z1000,Z1000⟩,Z1589,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z412 65),Z3835,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1168,Z4157,Z1168,Z1168⟩,Z1883,(R Z2747 u125 125)⟩,⟨⟨Z622,Z3939,Z622,Z622⟩,Z1380,Z2117,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z811 1),Z4016,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1496,Z2343,Z3283⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3616,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1043,(R Z4102 u100 100),Z1043,Z1043⟩,Z1640,(R Z2615 u59 59)⟩,⟨⟨Z468,Z3875,Z468,Z468⟩,(R u57 Z1232 57),(R u70 Z1940 70),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z668 70),(R Z3959 u107 107),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1400,Z2181,(R u121 Z3040 121)⟩,⟨⟨Z858,Z4033,Z858,Z858⟩,Z1520,Z2385,Z3353⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3737,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1086 70),Z4120,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1715,Z2657⟩,⟨⟨(R Z524 u107 107),Z3904,(R Z524 u107 107),(R Z524 u107 107)⟩,(R Z1293 u58 58),(R u7 Z1978 7),Z2819⟩,⟨⟨(R u7 Z704 7),Z3978,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1420,(R u44 Z2236 44),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z895,Z4050,Z895,Z895⟩,Z1544,(R u44 Z2436 44),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,Z4071,Z949,Z949⟩,Z1573,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z370 1),Z3789,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1130 7),(R Z4142 u112 112),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u44 Z1814 44),Z2713⟩,⟨⟨Z590,(R Z3924 u112 112),Z590,Z590⟩,Z1366,(R u57 Z2076 57),(R u120 Z2886 120)⟩,⟨⟨Z760,(R Z4000 u112 112),Z760,Z760⟩,(R Z1478 u125 125),(R Z2323 u125 125),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3579,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1004,Z4089,Z1004,Z1004⟩,Z1613,Z2583⟩,⟨⟨Z431,Z3841,Z431,Z431⟩,⟨(R u120 Z1196 120),Z4165,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1892,(R Z2752 u125 125)⟩,⟨⟨Z633,Z3945,Z633,Z633⟩,Z1384,(R u44 Z2132 44),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z828 65),(R Z4020 u100 100),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1505,Z2351,Z3320⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3645,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),(R Z4106 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),(R Z2620 u59 59)⟩,⟨⟨Z477,Z3879,Z477,Z477⟩,(R u121 Z1252 121),(R u70 Z1947 70),Z2788⟩,⟨⟨(R u70 Z676 70),(R Z3963 u112 112),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1407,(R u44 Z2224 44),Z3087⟩,⟨⟨Z868,Z4037,Z868,Z868⟩,Z1526,Z2394,Z3376⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3749,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),(R (R Z4124 u107 107) u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1741 u100 100),Z2667⟩,⟨⟨Z529,Z3908,Z529,Z529⟩,Z1306,(R u71 Z1994 71),Z2824⟩,⟨⟨(R u71 Z717 71),Z3982,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1424,(R u44 Z2243 44),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z900,Z4054,Z900,Z900⟩,Z1549,Z2488,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3546,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,Z4076,Z964,Z964⟩,Z1579,Z2541⟩,⟨⟨(R u1 Z386 1),Z3805,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z4147,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1858,(R Z2725 u61 61)⟩,⟨⟨(R Z602 u5 5),Z3928,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1372,(R u57 Z2083 57),(R u120 Z2898 120)⟩,⟨⟨Z777,Z4006,Z777,Z777⟩,Z1482,(R Z2328 u125 125),Z3267⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3591,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1022,Z4093,Z1022,Z1022⟩,Z1624,(R Z2592 u122 122)⟩,⟨⟨Z442,Z3860,Z442,Z442⟩,(R u120 Z1207 120),Z1905,Z2760⟩,⟨⟨(R u6 Z642 6),Z3950,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1388,Z2161,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z837 65),(R Z4024 u112 112),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1511,Z2363,Z3327⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3689,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1063 6),(R Z4111 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1681 65),Z2644⟩,⟨⟨Z490,Z3883,Z490,Z490⟩,(R u121 Z1260 121),Z1958,(R u120 Z2793 120)⟩,⟨⟨Z686,Z3967,Z686,Z686⟩,Z1412,(R u44 Z2228 44),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z876,Z4041,Z876,Z876⟩,Z1531,Z2401,Z3384⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3763,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),(R Z4129 u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1745 u100 100),(R u120 Z2680 120)⟩,⟨⟨(R u44 Z543 44),Z3912,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1319 u122 122),(R u71 Z2002 71),(R u120 Z2835 120)⟩,⟨⟨(R u71 Z726 71),Z3987,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1453 u61 61),Z2283,Z3220⟩,⟨⟨Z913,Z4058,Z913,Z913⟩,Z1555,(R u57 Z2497 57),Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z929,Z4064,Z929,Z929⟩,Z1565,Z2511⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3776,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1116 7),Z4134,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,(R u120 Z2691 120)⟩,⟨⟨(R Z575 u108 108),Z3917,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1344 u59 59),(R Z2034 u56 56),(R u120 Z2841 120)⟩,⟨⟨Z735,(R Z3992 u100 100),Z735,Z735⟩,Z1462,(R Z2301 u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3568,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z988,Z4081,Z988,Z988⟩,Z1585,(R Z2563 u58 58)⟩,⟨⟨(R u65 Z405 65),Z3824,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1155 71),Z4153,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1875 u5 5),Z2739⟩,⟨⟨Z616,Z3936,Z616,Z616⟩,Z1377,(R u121 Z2107 121),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u1 Z798 1),Z4013,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2337,Z3276⟩⟩,⟨⟨⟨Z162,Z3613,Z162,Z162⟩,⟨Z1037,Z4099,Z1037,Z1037⟩,(R Z1637 u128 128),Z2607⟩,⟨⟨Z460,Z3868,Z460,Z460⟩,(R u57 Z1225 57),(R u6 Z1925 6),(R Z2776 u56 56)⟩,⟨⟨(R u70 Z661 70),(R Z3955 u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1393,(R Z2168 u122 122),(R u121 Z3029 121)⟩,⟨⟨Z850,Z4030,Z850,Z850⟩,Z1517,(R Z2379 u112 112),Z3339⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3719,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1074 6),Z4116,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1696,Z2651⟩,⟨⟨Z506,Z3900,Z506,Z506⟩,Z1286,(R u7 Z1974 7),Z2806⟩,⟨⟨(R u7 Z700 7),Z3975,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,(R u44 Z2233 44),(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z889,Z4047,Z889,Z889⟩,Z1538,(R (R Z2430 u107 107) u112 112),Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,Z4068,Z942,Z942⟩,Z1570,(R u121 Z2523 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3784,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1126 7),Z4139,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1797 u100 100) u107 107),Z2706⟩,⟨⟨(R Z579 u108 108),Z3921,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1348 u59 59),(R u57 Z2067 57),Z2847⟩,⟨⟨Z749,Z3997,Z749,Z749⟩,Z1471,Z2306,Z3257⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3574,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1001,Z4085,Z1001,Z1001⟩,Z1609,Z2570⟩,⟨⟨Z417,Z3837,Z417,Z417⟩,⟨Z1174,Z4159,Z1174,Z1174⟩,Z1884,(R Z2748 u125 125)⟩,⟨⟨Z625,Z3941,Z625,Z625⟩,Z1381,(R u44 Z2121 44),(R u57 Z2927 57)⟩,⟨⟨Z814,Z4017,Z814,Z814⟩,Z1497,Z2345,Z3317⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3619,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1045,(R (R Z4103 u100 100) u107 107),Z1045,Z1045⟩,(R u1 Z1647 1),(R Z2616 u59 59)⟩,⟨⟨Z469,Z3876,Z469,Z469⟩,(R u121 Z1246 121),(R u70 Z1941 70),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z670 70),(R Z3960 u107 107),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1402,Z2183,Z3052⟩,⟨⟨Z860,Z4034,Z860,Z860⟩,Z1522,Z2388,Z3372⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3739,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1089 70),Z4121,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1724,Z2661⟩,⟨⟨(R Z525 u107 107),Z3905,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1294 u58 58),(R u71 Z1988 71),Z2820⟩,⟨⟨(R u7 Z706 7),Z3979,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,(R u44 Z2240 44),(R Z3184 u58 58)⟩,⟨⟨Z896,(R Z4051 u100 100),Z896,Z896⟩,Z1545,(R u44 Z2441 44),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z4072,Z950,Z950⟩,Z1575,(R u121 Z2531 121)⟩,⟨⟨(R u1 Z373 1),Z3792,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1139 71),(R Z4144 u112 112),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1822,Z2719⟩,⟨⟨Z596,Z3925,Z596,Z596⟩,Z1369,(R u57 Z2078 57),(R u120 Z2889 120)⟩,⟨⟨Z761,Z4001,Z761,Z761⟩,(R Z1479 u125 125),(R Z2325 u125 125),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3582,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1006,(R Z4090 u100 100),Z1006,Z1006⟩,Z1614,(R Z2588 u122 122)⟩,⟨⟨Z433,Z3854,Z433,Z433⟩,⟨(R u120 Z1198 120),Z4166,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1895,Z2753⟩,⟨⟨(R u6 Z635 6),Z3946,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1385,(R Z2142 u58 58),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z830 65),Z4021,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1508,Z2360,Z3321⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3656,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1054 u69 69),(R Z4107 u100 100),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1673 65),Z2629⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,(R u121 Z1255 121),(R u70 Z1949 70),(R u120 Z2790 120)⟩,⟨⟨(R u70 Z677 70),(R Z3964 u112 112),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1408,(R u44 Z2225 44),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z872,(R Z4038 u107 107),Z872,Z872⟩,Z1528,Z2396,Z3378⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3756,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),(R Z4125 u107 107),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1742 u100 100),(R u120 Z2674 120)⟩,⟨⟨(R u44 Z531 44),Z3909,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1312,(R u71 Z1997 71),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z720 71),Z3984,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,Z2276,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z902,(R Z4055 u112 112),Z902,Z902⟩,Z1550,(R u57 Z2490 57),Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3548,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z973,Z4077,Z973,Z973⟩,Z1581,Z2545⟩,⟨⟨Z391,Z3806,Z391,Z391⟩,⟨(R u71 Z1148 71),Z4148,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1860,Z2729⟩,⟨⟨Z609,Z3929,Z609,Z609⟩,Z1373,Z2086,(R u120 Z2904 120)⟩,⟨⟨(R Z787 u112 112),Z4009,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1485,Z2329,Z3268⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3593,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1027 u5 5),(R Z4094 u112 112),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1625,(R Z2593 u122 122)⟩,⟨⟨Z443,Z3861,Z443,Z443⟩,Z1210,(R u6 Z1909 6),Z2761⟩,⟨⟨(R u6 Z648 6),Z3951,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1389,(R (R Z2164 u108 108) u122 122),(R u121 Z2944 121)⟩,⟨⟨Z840,Z4025,Z840,Z840⟩,Z1512,Z2365,Z3328⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3690,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1067 6),(R Z4112 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1684 65),Z2646⟩,⟨⟨Z493,Z3884,Z493,Z493⟩,(R u121 Z1261 121),(R u7 Z1962 7),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z688 7),Z3968,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1413,(R u44 Z2229 44),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z878,Z4042,Z878,Z878⟩,Z1532,Z2404,Z3385⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3767,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),(R Z4130 u107 107),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2682⟩,⟨⟨Z556,Z3913,Z556,Z556⟩,(R Z1320 u122 122),(R u71 Z2003 71),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z727 71),Z3988,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,Z2289,Z3221⟩,⟨⟨Z916,Z4060,Z916,Z916⟩,Z1561,(R u57 Z2499 57),Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z933,(R Z4065 u100 100),Z933,Z933⟩,Z1566,(R u121 Z2516 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3778,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1118 7),Z4135,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1769,(R Z2697 u100 100)⟩,⟨⟨(R Z576 u108 108),Z3918,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1345 u59 59),(R u120 Z2040 120),Z2843⟩,⟨⟨Z739,Z3994,Z739,Z739⟩,Z1465,(R Z2302 u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3569,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z998,(R Z4082 u112 112),Z998,Z998⟩,Z1586,(R Z2565 u58 58)⟩,⟨⟨(R u65 Z408 65),Z3830,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1156 71),Z4155,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,Z2742⟩,⟨⟨Z618,Z3937,Z618,Z618⟩,Z1378,(R u121 Z2109 121),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u1 Z802 1),Z4014,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1492,Z2339,Z3277⟩⟩,⟨⟨⟨Z163,Z3614,Z163,Z163⟩,⟨Z1039,Z4100,Z1039,Z1039⟩,(R Z1638 u128 128),Z2610⟩,⟨⟨Z463,Z3873,Z463,Z463⟩,(R u57 Z1226 57),(R u70 Z1935 70),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z664 70),(R Z3956 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1394,(R (R Z2169 u108 108) u122 122),(R u121 Z3036 121)⟩,⟨⟨Z854,Z4031,Z854,Z854⟩,Z1518,Z2382,Z3341⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3733,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1076 6),Z4117,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1705,Z2655⟩,⟨⟨Z512,Z3901,Z512,Z512⟩,(R Z1291 u58 58),(R u7 Z1976 7),Z2817⟩,⟨⟨(R u7 Z701 7),Z3976,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1418,(R u44 Z2234 44),(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z892,Z4048,Z892,Z892⟩,Z1541,(R (R Z2431 u107 107) u112 112),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,(R Z4069 u112 112),Z945,Z945⟩,Z1571,(R u121 Z2525 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3786,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1127 7),(R Z4140 u112 112),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1803,Z2707⟩,⟨⟨Z580,Z3922,Z580,Z580⟩,Z1354,(R u57 Z2070 57),Z2849⟩,⟨⟨Z755,Z3998,Z755,Z755⟩,(R Z1476 u125 125),Z2311,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3575,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1002,Z4087,Z1002,Z1002⟩,Z1610,Z2573⟩,⟨⟨Z421,Z3839,Z421,Z421⟩,⟨(R Z1186 u56 56),Z4160,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1886,(R Z2750 u125 125)⟩,⟨⟨(R Z627 u69 69),Z3943,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1382,Z2124,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z821 65),Z4018,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,Z2346,Z3318⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3620,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1048,(R Z4104 u100 100),Z1048,Z1048⟩,(R u1 Z1649 1),(R Z2618 u59 59)⟩,⟨⟨Z472,Z3877,Z472,Z472⟩,(R u121 Z1249 121),(R u70 Z1944 70),Z2784⟩,⟨⟨(R u70 Z673 70),Z3961,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1405,Z2188,Z3070⟩,⟨⟨Z863,Z4035,Z863,Z863⟩,Z1523,Z2390,Z3373⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3742,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1091 70),Z4122,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1727,Z2662⟩,⟨⟨(R Z526 u107 107),Z3906,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1295 u58 58),(R u71 Z1991 71),Z2821⟩,⟨⟨Z709,Z3980,Z709,Z709⟩,Z1422,(R u44 Z2241 44),Z3204⟩,⟨⟨Z897,Z4052,Z897,Z897⟩,Z1546,(R u44 Z2442 44),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z4074,Z951,Z951⟩,Z1576,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z377 1),Z3801,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1142 71),(R Z4145 u112 112),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,(R Z2721 u61 61)⟩,⟨⟨Z599,Z3926,Z599,Z599⟩,Z1370,(R u57 Z2080 57),(R u120 Z2892 120)⟩,⟨⟨Z766,Z4002,Z766,Z766⟩,(R Z1480 u125 125),(R Z2326 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3585,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1013,Z4091,Z1013,Z1013⟩,Z1618,(R Z2589 u122 122)⟩,⟨⟨Z437,Z3858,Z437,Z437⟩,⟨(R u120 Z1202 120),Z4167,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1900 u69 69),Z2758⟩,⟨⟨(R u6 Z638 6),Z3948,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1386,Z2148,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z834 65),(R Z4022 u107 107),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1509,Z2361,Z3323⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3661,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1056 u69 69),(R Z4108 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1676 65),Z2641⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,(R u121 Z1257 121),(R u70 Z1950 70),(R u120 Z2791 120)⟩,⟨⟨(R u70 Z679 70),Z3965,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1410,(R u44 Z2226 44),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z873,Z4039,Z873,Z873⟩,Z1529,Z2398,Z3380⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3757,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1099 70),(R Z4126 u107 107),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1743 u100 100),Z2675⟩,⟨⟨(R u44 Z534 44),Z3910,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1317 u122 122),(R u71 Z1999 71),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z721 71),Z3985,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1450 u61 61),Z2280,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z905,Z4056,Z905,Z905⟩,Z1552,(R u57 Z2493 57),Z3443⟩⟩⟩,⟨⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨Z975,(R Z4078 u100 100),Z975,Z975⟩,Z1582,Z2548⟩,⟨⟨(R u65 Z396 65),Z3816,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4150,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1866,Z2730⟩,⟨⟨Z610,Z3930,Z610,Z610⟩,Z1374,(R u121 Z2096 121),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z789 u112 112),Z4010,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1486,Z2330,Z3270⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3596,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1028 u5 5),Z4095,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1634,Z2594⟩,⟨⟨Z451,Z3862,Z451,Z451⟩,Z1216,(R u6 Z1914 6),Z2762⟩,⟨⟨(R u6 Z650 6),Z3952,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,(R Z2165 u108 108),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z845,Z4026,Z845,Z845⟩,Z1513,Z2372,Z3331⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3701,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1069 6),(R Z4113 u107 107),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1685 65),Z2647⟩,⟨⟨Z495,Z3886,Z495,Z495⟩,Z1263,(R u7 Z1967 7),Z2796⟩,⟨⟨(R u7 Z694 7),Z3970,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1414,(R u44 Z2230 44),Z3158⟩,⟨⟨Z880,Z4043,Z880,Z880⟩,Z1533,Z2422,Z3386⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3769,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1105,(R Z4131 u107 107),Z1105,Z1105⟩,Z1749,(R u120 Z2684 120)⟩,⟨⟨Z558,Z3914,Z558,Z558⟩,(R Z1321 u122 122),(R u71 Z2004 71),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z729 71),Z3989,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,(R Z2297 u61 61),Z3231⟩,⟨⟨Z924,Z4061,Z924,Z924⟩,Z1562,(R u57 Z2502 57),Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3508,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z935,Z4066,Z935,Z935⟩,Z1567,(R u121 Z2519 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3780,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1120 7),Z4137,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1794 u100 100) u107 107),Z2700⟩,⟨⟨(R Z577 u108 108),(R Z3919 u107 107),(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1346 u59 59),(R (R Z2059 u100 100) u112 112),Z2845⟩,⟨⟨Z745,(R Z3995 u107 107),Z745,Z745⟩,Z1466,Z2303,Z3255⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3570,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z999,Z4083,Z999,Z999⟩,Z1587,(R Z2566 u58 58)⟩,⟨⟨(R u65 Z409 65),Z3833,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1163,Z4156,Z1163,Z1163⟩,Z1881,Z2745⟩,⟨⟨Z619,Z3938,Z619,Z619⟩,Z1379,(R Z2112 u107 107),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u1 Z806 1),Z4015,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1494,Z2341,Z3280⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3615,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1041,Z4101,Z1041,Z1041⟩,(R Z1639 u128 128),Z2613⟩,⟨⟨Z466,Z3874,Z466,Z466⟩,(R u57 Z1229 57),(R u70 Z1938 70),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z667 70),Z3958,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,(R u44 Z2179 44),(R u121 Z3038 121)⟩,⟨⟨Z856,Z4032,Z856,Z856⟩,Z1519,Z2383,Z3351⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3735,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1077 6),Z4118,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,Z2656⟩,⟨⟨(R Z522 u107 107),Z3903,(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1292 u58 58),(R u7 Z1977 7),Z2818⟩,⟨⟨(R u7 Z703 7),Z3977,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1419,(R u44 Z2235 44),(R Z3182 u61 61)⟩,⟨⟨Z894,Z4049,Z894,Z894⟩,Z1543,(R (R Z2433 u107 107) u112 112),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z947,Z4070,Z947,Z947⟩,Z1572,(R u121 Z2528 121)⟩,⟨⟨Z368,Z3787,Z368,Z368⟩,⟨(R u7 Z1129 7),(R Z4141 u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u44 Z1810 44),Z2712⟩,⟨⟨Z587,(R Z3923 u112 112),Z587,Z587⟩,Z1356,(R u57 Z2072 57),Z2858⟩,⟨⟨Z758,(R Z3999 u112 112),Z758,Z758⟩,(R Z1477 u125 125),Z2317,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨Z88,Z3577,Z88,Z88⟩,⟨Z1003,Z4088,Z1003,Z1003⟩,Z1611,Z2579⟩,⟨⟨Z424,Z3840,Z424,Z424⟩,⟨(R Z1187 u56 56),Z4161,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1890,(R Z2751 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3944,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1383,(R u44 Z2130 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z824 65),Z4019,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2348,Z3319⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3635,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1051 u69 69),(R (R Z4105 u100 100) u112 112),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1659 1),(R Z2619 u59 59)⟩,⟨⟨Z474,Z3878,Z474,Z474⟩,(R u121 Z1251 121),(R u70 Z1946 70),Z2787⟩,⟨⟨(R u70 Z674 70),Z3962,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1406,(R Z2196 u59 59),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z866,(R Z4036 u100 100),Z866,Z866⟩,Z1525,Z2392,Z3375⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3746,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1093 70),(R Z4123 u107 107),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1736,Z2663⟩,⟨⟨Z527,Z3907,Z527,Z527⟩,Z1297,(R u71 Z1993 71),Z2823⟩,⟨⟨(R u71 Z714 71),Z3981,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1423,(R u44 Z2242 44),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z898,(R Z4053 u107 107),Z898,Z898⟩,Z1547,Z2459,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3545,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z4075,Z952,Z952⟩,Z1578,Z2537⟩,⟨⟨(R u1 Z383 1),Z3803,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1144 71),(R Z4146 u112 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1857,(R Z2722 u61 61)⟩,⟨⟨(R Z601 u5 5),Z3927,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1371,(R u57 Z2081 57),(R u120 Z2897 120)⟩,⟨⟨Z771,Z4004,Z771,Z771⟩,Z1481,(R Z2327 u125 125),Z3265⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3589,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1019,(R Z4092 u107 107),Z1019,Z1019⟩,Z1621,(R Z2591 u122 122)⟩,⟨⟨Z440,Z3859,Z440,Z440⟩,(R u120 Z1204 120),(R Z1901 u69 69),Z2759⟩,⟨⟨(R u6 Z641 6),Z3949,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1387,Z2150,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z835 65),Z4023,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1510,Z2362,Z3325⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3670,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1060 6),(R Z4110 u100 100),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),Z2642⟩,⟨⟨Z484,Z3882,Z484,Z484⟩,(R u121 Z1258 121),(R u70 Z1951 70),(R u120 Z2792 120)⟩,⟨⟨Z682,Z3966,Z682,Z682⟩,Z1411,(R u44 Z2227 44),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨Z875,(R Z4040 u112 112),Z875,Z875⟩,Z1530,Z2399,Z3382⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3762,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),(R Z4127 u107 107),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1744,(R u120 Z2678 120)⟩,⟨⟨(R u44 Z540 44),Z3911,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1318 u122 122),(R u71 Z2000 71),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z723 71),Z3986,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1451 u61 61),Z2281,Z3211⟩,⟨⟨Z907,Z4057,Z907,Z907⟩,Z1553,(R u57 Z2496 57),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3564,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z976,Z4079,Z976,Z976⟩,Z1583,Z2560⟩,⟨⟨(R u65 Z399 65),Z3817,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4151,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1869,Z2733⟩,⟨⟨Z612,Z3933,Z612,Z612⟩,Z1375,(R u121 Z2098 121),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z792,Z4011,Z792,Z792⟩,Z1487,Z2332,Z3271⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3598,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,Z4096,Z1034,Z1034⟩,(R Z1635 u128 128),Z2595⟩,⟨⟨Z454,Z3864,Z454,Z454⟩,(R u57 Z1220 57),(R u6 Z1915 6),Z2770⟩,⟨⟨(R u6 Z651 6),Z3953,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,(R (R Z2166 u108 108) u122 122),(R u121 Z3026 121)⟩,⟨⟨Z847,Z4027,Z847,Z847⟩,Z1514,Z2374,Z3333⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3710,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1071 6),Z4114,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1687,Z2649⟩,⟨⟨Z496,Z3896,Z496,Z496⟩,Z1269,(R u7 Z1968 7),Z2797⟩,⟨⟨(R u7 Z695 7),Z3973,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R u44 Z2231 44),Z3172⟩,⟨⟨Z882,Z4045,Z882,Z882⟩,Z1534,Z2424,Z3388⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3771,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1110,(R Z4132 u112 112),Z1110,Z1110⟩,Z1752,(R u120 Z2686 120)⟩,⟨⟨Z567,(R Z3915 u100 100),Z567,Z567⟩,Z1322,Z2005,(R u120 Z2839 120)⟩,⟨⟨(R u71 Z730 71),Z3990,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1459,(R Z2299 u61 61),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z926,Z4062,Z926,Z926⟩,Z1563,(R u57 Z2503 57),Z3477⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1847690 ok1847690)
