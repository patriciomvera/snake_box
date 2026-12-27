import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140203907735727) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 1490998) (lf 26940786663461) (lf 26940786663461)) (lf 1564735) (lf 53332287348809)) (node (node (lf 47832447000599) (lf 16980484285) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992677) (lf 139652607492186) (lf 12684992677) (lf 12684992677)) (lf 141300197728417) (lf 1135030266232520860)) (node (node (lf 120407194820755) (lf 3293455) (lf 120407194820755) (lf 120407194820755)) (lf 270246767524986916) (lf 128106595147973) (lf 9445746397716005191888)) (node (node (lf 123708011454623) (lf 3277139) (lf 123708011454623) (lf 123708011454623)) (lf 136901614280857) (lf 7449747535) (lf 130857723322538))) (node (node (node (lf 13423149193) (lf 62129655382064) (lf 13423149193) (lf 13423149193)) (node (lf 128104447385737) (lf 125356808634426) (lf 128104447385737) (lf 128104447385737)) (lf 69823216672799) (lf 136904298930377)) (node (node (lf 118209782210711) (lf 140754602934462) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702695) (lf 136355548954736) (lf 11879702695) (lf 11879702695)) (lf 6644359235) (lf 69825364451407)) (node (node (lf 6241361941) (lf 3277089) (lf 6241361941) (lf 6241361941)) (lf 279253966913945622) (lf 8560262138234951729288) (lf 59930162520101)) (node (node (lf 3615787041520735256611) (lf 3219847) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 279255615845777434) (lf 16040845519) (lf 68727060930637))) (node (node (node (lf 13825851550) (lf 9445818464107209818288) (lf 13825851550) (lf 13825851550)) (node (lf 10994736881380318609451) (lf 139650862661696) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200551866543) (lf 52232909905947)) (node (node (lf 101715094462613) (lf 141304224555201) (lf 101715094462613) (lf 101715094462613)) (lf 62126769446957) (lf 112163609419970) (lf 122610245099679)) (node (node (lf 4228128799) (lf 3244337) (lf 4228128799) (lf 4228128799)) (lf 35737953558569) (lf 120410416439491) (lf 7382777926)) (node (node (lf 99517145063587) (lf 98967321215016) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504349) (lf 132506252353743) (lf 132507057823949))) (node (node (node (lf 29138736029715) (lf 17249018073) (lf 29138736029715) (lf 29138736029715)) (node (lf 3020251173) (lf 2031736) (lf 3020251173) (lf 3020251173)) (lf 292768064666533920) (lf 53332555817037)) (node (node (lf 7969822186296669536392) (lf 3293443) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864788446912544936) (lf 118210990497987) (lf 436900847076114464)) (node (node (lf 14966579351) (lf 3195205) (lf 14966579351) (lf 14966579351)) (lf 94298575369917379513745432) (lf 7315628109) (lf 1117020815994978472)) (node (node (lf 2751782947) (lf 102266661453876) (lf 2751782947) (lf 2751782947)) (lf 139101174472891) (lf 52232775721031) (lf 7584211023)))) (node (node (node (node (lf 1335443) (lf 1144046262788374702) (lf 1335443) (lf 1335443)) (node (lf 252227970163589128) (lf 125356540198966) (lf 252227970163589128) (lf 252227970163589128)) (lf 69823350956091) (lf 48934106505241)) (node (node (lf 10256632915856673923090) (lf 69826438225983) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (lf 7121298999747529801888) (lf 53332690034775)) (node (node (lf 981871590655615122) (lf 3227925) (lf 981871590655615122) (lf 981871590655615122)) (lf 270246767524872212) (lf 128107668906183) (lf 9445746397715736690848)) (node (node (lf 123708011454617) (lf 3211615) (lf 123708011454617) (lf 123708011454617)) (lf 136901614182553) (lf 6375989319) (lf 1941613))) (node (node (node (lf 147339658756124) (lf 132507192074449) (lf 147339658756124) (lf 147339658756124)) (node (lf 128105521160329) (lf 138550948364346) (lf 128105521160329) (lf 128105521160329)) (lf 106115691405495) (lf 1117015867454570696)) (node (node (lf 963870386419859607) (lf 141304359002353) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819226795) (lf 139654620758136) (lf 12819226795) (lf 12819226795)) (lf 13624729795) (lf 105784551419033653416149022)) (node (node (lf 12684861595) (lf 3309861) (lf 12684861595) (lf 12684861595)) (lf 105015777091735) (lf 58829979623499) (lf 55531914428452)) (node (node (lf 93469629776035) (lf 102264782405656) (lf 93469629776035) (lf 93469629776035)) (lf 105015911211163) (lf 62127843434569) (lf 110016382146554406048989228))) (node (node (node (lf 3422724115) (lf 811059) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 125357748158536) (lf 129204227498147) (lf 129204227498147)) (lf 7084410014100092207262) (lf 414381199000682522)) (node (node (lf 119307817394327) (lf 141303419248833) (lf 119307817394327) (lf 119307817394327)) (lf 11216124835161333678124) (lf 125358017413317) (lf 140202699579551)) (node (node (lf 6375596059) (lf 3211577) (lf 6375596059) (lf 6375596059)) (lf 66524279136297) (lf 981897982156300482) (lf 136905372803301)) (node (node (lf 125906229436579) (lf 109962437656616) (lf 125906229436579) (lf 125906229436579)) (lf 35738221977645) (lf 132506252353737) (lf 9298240007368016167116))) (node (node (node (lf 86321931657363) (lf 2072701) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094042157) (lf 123159664394326) (lf 4094042157) (lf 4094042157)) (lf 106115691421873) (lf 68725718605853)) (node (node (lf 50031738724379) (lf 3211529) (lf 50031738724379) (lf 50031738724379)) (lf 3691421747) (lf 117661167575234) (lf 123710025212065)) (node (node (lf 35736342749209) (lf 3162439) (lf 35736342749209) (lf 35736342749209)) (lf 101717107974297) (lf 15906480331) (lf 61030211084331)) (node (node (lf 3691307043) (lf 117659824472116) (lf 3691307043) (lf 3691307043)) (lf 139100906021021) (lf 52232641372183) (lf 8523735147)))) (node (node (node (node (lf 1122313) (lf 1974385) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 138550679928886) (lf 92919941079177) (lf 92919941079177)) (lf 69823350956079) (lf 66526963769369)) (node (node (lf 100615582834835) (lf 69826371108926) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449485359) (lf 131956697071716) (lf 7449485359) (lf 7449485359)) (lf 9445602264933327044768) (lf 53332690001999)) (node (node (lf 2214830107) (lf 3227927) (lf 2214830107) (lf 2214830107)) (lf 846777897163456660) (lf 128107668906181) (lf 6778806339)) (node (node (lf 1008911880453079192) (lf 3195245) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 9150449853405299277976) (lf 14027448519) (lf 68726792478821))) (node (node (node (lf 13691617436) (lf 132507057856721) (lf 13691617436) (lf 13691617436)) (node (lf 8560118005452542083208) (lf 117660629778496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691372719) (lf 1794139)) (node (node (lf 18143619768329) (lf 141304358969569) (lf 18143619768329) (lf 18143619768329)) (lf 16040583343) (lf 55530505150531) (lf 123710025195679)) (node (node (lf 14832378013) (lf 3309863) (lf 14832378013) (lf 14832378013)) (lf 101167352037526) (lf 12175328513094859710530) (lf 15638241477)) (node (node (lf 55528894275619) (lf 117657945423896) (lf 55528894275619) (lf 55528894275619)) (lf 103366643761306) (lf 62128917192781) (lf 132507057873101))) (node (node (node (lf 5570224147) (lf 2040037) (lf 5570224147) (lf 5570224147)) (node (lf 129205167055019) (lf 138551887888456) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588483047582) (lf 121510733373595)) (node (node (lf 88520954912905) (lf 9482770504547611443392) (lf 88520954912905) (lf 88520954912905)) (lf 132503030849709) (lf 47834058006599) (lf 9371950412022486253726)) (node (node (lf 10805829787) (lf 3277117) (lf 10805829787) (lf 10805829787)) (lf 66524816023605) (lf 5167996997) (lf 128108474212521)) (node (node (lf 125906229502117) (lf 123156577386536) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311901) (lf 1080987069898670280) (lf 9298226494919463764140))) (node (node (node (lf 85772108734610) (lf 8389361724) (lf 85772108734610) (lf 85772108734610)) (node (lf 7315365933) (lf 136353804124246) (lf 7315365933) (lf 7315365933)) (lf 141300197744825) (lf 123709890977997)) (node (node (lf 10404224882845128286226) (lf 3244301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3959873587) (lf 44535120453701) (lf 141302345490593)) (node (node (lf 53328528777241) (lf 3162443) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184567) (lf 14832738501) (lf 495455339820105770)) (node (node (lf 100616656707747) (lf 128654940913716) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472877) (lf 423386749323493398) (lf 69826438324271)))) (node (node (node (node (lf 145140367032329) (lf 62129722499121) (lf 145140367032329) (lf 145140367032329)) (node (lf 128105521160359) (lf 1523770) (lf 128105521160359) (lf 128105521160359)) (lf 69823216705591) (lf 123709622509721)) (node (node (lf 118209782161559) (lf 141304358756543) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243495) (lf 131957099724906) (lf 4228243495) (lf 4228243495)) (lf 5033730115) (lf 69825498701855)) (node (node (lf 2214830101) (lf 3244315) (lf 2214830101) (lf 2214830101)) (lf 34638307680279) (lf 128107668906121) (lf 811043)) (node (node (lf 3422855203) (lf 3285391) (lf 3422855203) (lf 3422855203)) (lf 33539064487963) (lf 14966972619) (lf 68726792478765))) (node (node (node (lf 148439304618014) (lf 132506789224625) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831894059) (lf 128655746220096) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117023) (lf 51133398278219)) (node (node (lf 3246879176145877778440) (lf 141304358772929) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 62125695688745) (lf 112713432342723) (lf 140202833862863)) (node (node (lf 8117414157133615939732) (lf 3260715) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558581) (lf 129206509478091) (lf 15369543845)) (node (node (lf 55528894341157) (lf 131951596797976) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026797) (lf 12396716473473078771788) (lf 130307900350637))) (node (node (node (lf 10403094675) (lf 1876149) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 1835104) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 35738356228129) (lf 122060556427418)) (node (node (lf 119309428072601) (lf 3195139) (lf 119309428072601) (lf 119309428072601)) (lf 106114751766697) (lf 5839052867) (lf 53332690018385)) (node (node (lf 10671579287) (lf 3277119) (lf 10671579287) (lf 10671579287)) (lf 35737953443865) (lf 6241787981) (lf 136904835670185)) (node (node (lf 1026919682631049378) (lf 136350717116456) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 95509714830349899919622172) (lf 6107586627) (lf 69826572574827))) (node (node (node (lf 30238247673875) (lf 17249050845) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218155) (lf 125358956118106) (lf 15906218155) (lf 15906218155)) (lf 106115557171361) (lf 139103053766813)) (node (node (lf 102814874558611) (lf 3162383) (lf 102814874558611) (lf 102814874558611)) (lf 3959840787) (lf 396356904081195016) (lf 123709890896033)) (node (node (lf 10625756950164884652056) (lf 3178833) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115288703145) (lf 1695823) (lf 131407546245323)) (node (node (lf 100066833784994) (lf 139650057355316) (lf 100066833784994) (lf 100066833784994)) (lf 9298023808194401697948) (lf 118761685827734) (lf 140203907735787))))) (node (node (node (node (node (lf 548883) (lf 140203773485263) (lf 548883) (lf 548883)) (node (lf 31338833174565) (lf 117659958689846) (lf 31338833174565) (lf 31338833174565)) (lf 35738356244535) (lf 66526963769431)) (node (node (lf 47830836371475) (lf 16980353213) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906218149) (lf 125359358771296) (lf 15906218149) (lf 15906218149)) (lf 141300197695665) (lf 1135028616763637916)) (node (node (lf 120409073901723) (lf 3326223) (lf 120409073901723) (lf 120409073901723)) (lf 270246767524986900) (lf 119311039013063) (lf 8302034753247350751392)) (node (node (lf 106113677893785) (lf 3195229) (lf 106113677893785) (lf 106113677893785)) (lf 106115288604825) (lf 5302214727) (lf 1071986469458493610))) (node (node (node (lf 368669) (lf 132507192107241) (lf 368669) (lf 368669)) (node (lf 101716705222793) (lf 128655343566906) (lf 101716705222793) (lf 101716705222793)) (lf 96111964126363120197550110) (lf 123709622395033)) (node (node (lf 819742003801809042) (lf 1153061708313116862) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819243183) (lf 138554572243056) (lf 12819243183) (lf 12819243183)) (lf 3615931174303144902723) (lf 69825364451359)) (node (node (lf 6241624093) (lf 3293473) (lf 6241624093) (lf 6241624093)) (lf 252231819058266134) (lf 8560262142083443769480) (lf 59930162274341)) (node (node (lf 11208532131) (lf 92369177608216) (lf 11208532131) (lf 11208532131)) (lf 105016045559979) (lf 8781650092566125297862) (lf 68727060930605))) (node (node (node (lf 1204243) (lf 9445818464106941382832) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 1638472) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866527) (lf 423388948615282762)) (node (node (lf 119307280507029) (lf 141303956250849) (lf 119307280507029) (lf 119307280507029)) (lf 62126769446953) (lf 1026932878649893058) (lf 140202699612367)) (node (node (lf 6375612447) (lf 3309873) (lf 6375612447) (lf 6375612447)) (lf 35737953558553) (lf 129206509461699) (lf 7382777894)) (node (node (lf 125905424130211) (lf 100066832859176) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860085) (lf 123709085556937) (lf 132507057823917))) (node (node (node (lf 29139004497941) (lf 17249018041) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009387) (lf 2064508) (lf 4094009387) (lf 4094009387)) (lf 292768064398032928) (lf 68725987057755)) (node (node (lf 7969822190145161576584) (lf 3326211) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1080961229026328744) (lf 118211393167559) (lf 436900846807679008)) (node (node (lf 14966841503) (lf 3227973) (lf 14966841503) (lf 14966841503)) (lf 94300641436780481776779288) (lf 14027432139) (lf 1117024664621220008)) (node (node (lf 3154452519) (lf 105565196386356) (lf 3154452519) (lf 3154452519)) (lf 103916399665325) (lf 52232641470535) (lf 7584210991)))) (node (node (node (node (lf 1597587) (lf 1080995317913600174) (lf 1597587) (lf 1597587)) (node (lf 252227970163572744) (lf 128655075131446) (lf 252227970163572744) (lf 252227970163572744)) (lf 35738356211759) (lf 66526426882073)) (node (node (lf 10256777031044749778962) (lf 8523726942) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 3288719403) (lf 138553498501216) (lf 3288719403) (lf 3288719403)) (lf 9445602264933595545776) (lf 53332690034767)) (node (node (lf 981886983952629915) (lf 3277077) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685090997) (lf 119310502125705) (lf 9445746396616225063072)) (node (node (lf 864779649745649816) (lf 3277151) (lf 864779649745649816) (lf 864779649745649816)) (lf 7084382990303170461848) (lf 7449731143) (lf 62129722712165))) (node (node (node (lf 1417373) (lf 132507192074417) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 139650460008506) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405487) (lf 1117015867454570648)) (node (node (lf 963870386419851410) (lf 141304359002337) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16040452267) (lf 139654889193596) (lf 16040452267) (lf 16040452267)) (lf 111063963566275) (lf 123710025195735)) (node (node (lf 14832345243) (lf 3326245) (lf 14832345243) (lf 14832345243)) (lf 105015642742935) (lf 58829979639883) (lf 59380406452260)) (node (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (lf 104466222637226) (lf 62128917192783) (lf 110016824881924623630434348))) (node (node (node (lf 5570207763) (lf 679987) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 128656283091016) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751548590) (lf 423388398255423514)) (node (node (lf 101715094462601) (lf 9482770506747171700960) (lf 101715094462601) (lf 101715094462601)) (lf 11216124835161333661736) (lf 1630279) (lf 8265145767599913156766)) (node (node (lf 4228112407) (lf 3277113) (lf 4228112407) (lf 4228112407)) (lf 66524279136281) (lf 1053955576194228418) (lf 132506789388489)) (node (node (lf 99517413531813) (lf 1376296) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977629) (lf 1008921229322191048) (lf 9298240007368016167084))) (node (node (node (lf 99516071190675) (lf 68726792364093) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315267629) (lf 125358687682646) (lf 7315267629) (lf 7315267629)) (lf 106115691421857) (lf 68725987057741)) (node (node (lf 50029859659795) (lf 3227913) (lf 50029859659795) (lf 50029859659795)) (lf 3959857203) (lf 117661570236615) (lf 123710025179297)) (node (node (lf 53328528793625) (lf 3211591) (lf 53328528793625) (lf 53328528793625)) (lf 136901614297269) (lf 14027432133) (lf 59930565173291)) (node (node (lf 3691372583) (lf 119858847760436) (lf 3691372583) (lf 3691372583)) (lf 106115557138605) (lf 423386749323591750) (lf 7449960527)))) (node (node (node (node (lf 40134926082057) (lf 62129856946257) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 139650191573046) (lf 128104447402149) (lf 128104447402149)) (lf 69823350956063) (lf 66526426767385)) (node (node (lf 118207768879251) (lf 69826371108926) (lf 118207768879251) (lf 118207768879251)) (node (lf 3154468903) (lf 136354743648356) (lf 3154468903) (lf 3154468903)) (lf 9445602263833815416992) (lf 69825498701911)) (node (node (lf 1946378261) (lf 3277079) (lf 1946378261) (lf 1946378261)) (lf 1499191) (lf 128106595131529) (lf 6778806307)) (node (node (lf 1335331) (lf 3309933) (lf 1335331) (lf 1335331)) (lf 1531963) (lf 14966989007) (lf 59930565189709))) (node (node (node (lf 385055) (lf 141303419347121) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 119859653066816) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691372703) (lf 52233044189267)) (node (node (lf 18143619751945) (lf 141304358969537) (lf 18143619751945) (lf 18143619751945)) (lf 8781505959783715651750) (lf 55530505183301) (lf 123710025162959)) (node (node (lf 12684861589) (lf 3162411) (lf 12684861589) (lf 12684861589)) (lf 855785096552431766) (lf 12175328519692063703115) (lf 15638241445)) (node (node (lf 29140078370853) (lf 119856968712216) (lf 29140078370853) (lf 29140078370853)) (lf 104466155389082) (lf 62128917192777) (lf 132507057873069))) (node (node (node (lf 3422773267) (lf 2039989) (lf 3422773267) (lf 3422773267)) (node (lf 129205167022243) (lf 139651399532616) (lf 129205167022243) (lf 129205167022243)) (lf 9371806279240076607646) (lf 122610245001371)) (node (node (lf 119307817394325) (lf 9482761497348356702400) (lf 119307817394325) (lf 119307817394325)) (lf 106114751783081) (lf 5302198343) (lf 1843297)) (node (node (lf 10805829783) (lf 3162431) (lf 10805829783) (lf 10805829783)) (lf 31339638497305) (lf 6241755211) (lf 136905372803273)) (node (node (lf 810742502202319010) (lf 125355600674856) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723570810925) (lf 6107619411) (lf 9298240007367613317292))) (node (node (node (lf 98966248267922) (lf 68726725247036) (lf 98966248267922) (lf 98966248267922)) (node (lf 11879686315) (lf 138552827412566) (lf 11879686315) (lf 11879686315)) (lf 106115691323553) (lf 139103322218715)) (node (node (lf 10404368998033204142098) (lf 3260685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3691405347) (lf 44535120453641) (lf 123709890961617)) (node (node (lf 53330676293661) (lf 3195211) (lf 53330676293661) (lf 53330676293661)) (lf 101717107875993) (lf 15906480325) (lf 495455339819909162)) (node (node (lf 100617059377319) (lf 131953475846196) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472861) (lf 122609976533143) (lf 8523735119)))) (node (node (node (node (lf 110512261243017) (lf 62129789829200) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222821) (lf 117660227125306) (lf 101716705222821) (lf 101716705222821)) (lf 69823216705583) (lf 136903762043081)) (node (node (lf 100615985488019) (lf 140203773386943) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (lf 5570601027) (lf 52232909938767)) (node (node (lf 4093911069) (lf 3277083) (lf 4093911069) (lf 4093911069)) (lf 30239992635415) (lf 8560262142083443769540) (lf 7181459523)) (node (node (lf 6644080675) (lf 3309935) (lf 6644080675) (lf 6644080675)) (lf 279256166205636650) (lf 16040714443) (lf 68727060930661))) (node (node (node (lf 1433759) (lf 9445818464107210014928) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 131954281152576) (lf 58827831861283) (lf 58827831861283)) (lf 105015911309487) (lf 51133398278171)) (node (node (lf 3246879176145877762056) (lf 141304224751809) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 62126769446959) (lf 125907571876035) (lf 140202833862815)) (node (node (lf 1302559) (lf 3309867) (lf 1302559) (lf 1302559)) (lf 31339772813353) (lf 120410282221763) (lf 1062977070777794724)) (node (node (lf 10773132750418941878306) (lf 136349643374616) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738222026781) (lf 114912858317001) (lf 139104127639757))) (node (node (node (lf 10403111059) (lf 138555109966004) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 1867876) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 35738356162593) (lf 120960977551514)) (node (node (lf 6789122479188201341064) (lf 3219847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030833321) (lf 5839118407) (lf 53332555735073)) (node (node (lf 12819095707) (lf 3309887) (lf 12819095707) (lf 12819095707)) (lf 66524816023593) (lf 7315529805) (lf 1117024664621449416)) (node (node (lf 1026919682631073957) (lf 138549740404776) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115557187765) (lf 6107586579) (lf 62129856929871))) (node (node (node (lf 47830433718291) (lf 17249050813) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686309) (lf 131956025983066) (lf 11879686309) (lf 11879686309)) (lf 141300197728441) (lf 139103322218701)) (node (node (lf 120407060603027) (lf 3211535) (lf 120407060603027) (lf 120407060603027)) (lf 1482805) (lf 396360752573235208) (lf 141302345474209)) (node (node (lf 10625756967207516225564) (lf 3211601) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115288703129) (lf 5436465227) (lf 130307900137643)) (node (node (lf 100067236446375) (lf 102266795671606) (lf 100067236446375) (lf 100067236446375)) (lf 9298023808194401632412) (lf 999917878962077846) (lf 132507192090831))))) (node (node (node (node (node (lf 548899) (lf 140203773485231) (lf 548899) (lf 548899)) (node (lf 252227970163589156) (lf 119858981978166) (lf 252227970163589156) (lf 252227970163589156)) (lf 35738356244527) (lf 53332287348761)) (node (node (lf 47832446984211) (lf 1153060608667254972) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906349229) (lf 128657893703776) (lf 15906349229) (lf 15906349229)) (lf 141300197695649) (lf 1135030266232406172)) (node (node (lf 120409073868947) (lf 3178773) (lf 120409073868947) (lf 120409073868947)) (lf 252230719546621972) (lf 128107132035271) (lf 9445746397716005191840)) (node (node (lf 123705863938201) (lf 3277149) (lf 123705863938201) (lf 123705863938201)) (lf 136902151184553) (lf 6375989323) (lf 129758144315562))) (node (node (node (lf 630813) (lf 141303419363565) (lf 630813) (lf 630813)) (node (lf 128105521225897) (lf 131953878499386) (lf 128105521225897) (lf 128105521225897)) (lf 96114251527134608856825886) (lf 136904298930329)) (node (node (lf 963857191877664914) (lf 1153061708313116862) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16040468655) (lf 139654083887216) (lf 16040468655) (lf 16040468655)) (lf 13356277955) (lf 69825364418639)) (node (node (lf 10805813403) (lf 3195173) (lf 10805813403) (lf 10805813403)) (lf 279253966913847318) (lf 8560262142083443753096) (lf 59380406698052)) (node (node (lf 11476967587) (lf 98966247473176) (lf 11476967587) (lf 11476967587)) (lf 105016045559963) (lf 1712209) (lf 68726792429645))) (node (node (node (lf 1543675923) (lf 9445818463007429755056) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 117661166649416) (lf 129204361732267) (lf 129204361732267)) (lf 140200551833775) (lf 423388948615282714)) (node (node (lf 88520954929289) (lf 141303956250817) (lf 88520954929289) (lf 88520954929289)) (lf 11215908654132681343016) (lf 125357748953282) (lf 140202699612319)) (node (node (lf 2080595991) (lf 3326257) (lf 2080595991) (lf 2080595991)) (lf 66524816023607) (lf 129207314800843) (lf 6577242150)) (node (node (lf 99517413499043) (lf 102265856147496) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860077) (lf 132505178579145) (lf 139104396091597))) (node (node (node (lf 1243008891927830546) (lf 141303956185305) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 7315234859) (lf 2080894) (lf 7315234859) (lf 7315234859)) (lf 292766964886405152) (lf 53332555816989)) (node (node (lf 7969822190145161560200) (lf 3350935) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1080969475564880044) (lf 118211393151171) (lf 436899747296051232)) (node (node (lf 8191210140627843104918) (lf 3293509) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719541) (lf 13758980293) (lf 1925227)) (node (node (lf 3691323431) (lf 109963242962996) (lf 3691323431) (lf 3691323431)) (lf 103916399665309) (lf 52232641470487) (lf 69826572574799)))) (node (node (node (node (lf 1597603) (lf 1144046262788145326) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 131953610063926) (lf 97318121824421) (lf 97318121824421)) (lf 35738356211743) (lf 66526963769417)) (node (node (lf 10256777044239291965458) (lf 8523726910) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 3288719399) (lf 139653010145376) (lf 3288719399) (lf 3288719399)) (lf 9445602264933595545760) (lf 69825498701915)) (node (node (lf 981886983952621714) (lf 3162391) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996881045) (lf 128106595147913) (lf 827491)) (node (node (lf 1008894837821505688) (lf 3318163) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9150449853405433594008) (lf 7449862223) (lf 68727060930667))) (node (node (node (lf 1679517) (lf 132507191877809) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 109964048269376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405471) (lf 1117012018962432152)) (node (node (lf 1253401) (lf 141304359002305) (lf 1253401) (lf 1253401)) (lf 12819226791) (lf 1613893) (lf 123710025195727)) (node (node (lf 10805813397) (lf 3162407) (lf 10805813397) (lf 10805813397)) (lf 104465954168998) (lf 58829979607107) (lf 15906709733)) (node (node (lf 29139809902627) (lf 109961363914776) (lf 29139809902627) (lf 29139809902627)) (lf 104466222637210) (lf 53331750395977) (lf 132507057873125))) (node (node (node (lf 1812127763) (lf 6577340466) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 131954818023496) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751548574) (lf 122610379350219)) (node (node (lf 119307280507017) (lf 9482770506747171700928) (lf 119307280507017) (lf 119307280507017)) (lf 97318524526761) (lf 47833655337027) (lf 9371954918371161129118)) (node (node (lf 6375596055) (lf 3309881) (lf 6375596055) (lf 6375596055)) (lf 35737953542185) (lf 1053962173398221003) (lf 132506789388457)) (node (node (lf 125905692598437) (lf 117659019165736) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311925) (lf 1080978823360118984) (lf 8855504637150434525356))) (node (node (node (lf 99516339626131) (lf 8389492828) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009381) (lf 128657222615126) (lf 4094009381) (lf 4094009381)) (lf 141300197744829) (lf 68725987057693)) (node (node (lf 50031738740763) (lf 3178765) (lf 50031738740763) (lf 50031738740763)) (lf 3557187619) (lf 117661570228418) (lf 141302345490641)) (node (node (lf 53330676293663) (lf 3227975) (lf 53330676293663) (lf 53330676293663)) (lf 106115288719529) (lf 14832771277) (lf 61030076801067)) (node (node (lf 10846928735012546469922) (lf 123157382692916) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 106115557138589) (lf 423386749323591702) (lf 7449960495)))) (node (node (node (node (lf 145138219417609) (lf 62129856946225) (lf 145138219417609) (lf 145138219417609)) (node (lf 101716705222823) (lf 105565599039546) (lf 101716705222823) (lf 101716705222823)) (lf 34638576148527) (lf 123709622509769)) (node (node (lf 100615985504407) (lf 141304358887647) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243499) (lf 138553766936676) (lf 4228243499) (lf 4228243499)) (lf 1597507) (lf 53332690001951)) (node (node (lf 4093878299) (lf 3162395) (lf 4093878299) (lf 4093878299)) (lf 34638441930775) (lf 128107668971721) (lf 876643)) (node (node (lf 2617548835) (lf 3342701) (lf 2617548835) (lf 2617548835)) (lf 34638710399019) (lf 16040730831) (lf 59930565189677))) (node (node (node (lf 647199) (lf 141303419314385) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 123158187999296) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117047) (lf 52233044189259)) (node (node (lf 3246879176145877778452) (lf 141304358904033) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 1450033) (lf 1459208065542299714) (lf 140202833862871)) (node (node (lf 14832345237) (lf 3195179) (lf 14832345237) (lf 14832345237)) (lf 104465886920854) (lf 113813212455107) (lf 128108474179749)) (node (node (lf 55528357437477) (lf 123155503644696) (lf 55528357437477) (lf 55528357437477)) (lf 1548349) (lf 12396644407632502292552) (lf 139104127639781))) (node (node (node (lf 5570256915) (lf 2072805) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 1753174) (lf 837765199746654370) (lf 837765199746654370)) (lf 1581121) (lf 122060556427466)) (node (node (lf 101715094446217) (lf 3162371) (lf 101715094446217) (lf 101715094446217)) (lf 132503030849705) (lf 5839069255) (lf 53332690051153)) (node (node (lf 12819112095) (lf 3211583) (lf 12819112095) (lf 12819112095)) (lf 66524279119913) (lf 7315497035) (lf 136905372803241)) (node (node (lf 1026915284316102818) (lf 128654135607336) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723570810909) (lf 5839151171) (lf 1957999))) (node (node (node (lf 98966516703378) (lf 68726725247036) (lf 98966516703378) (lf 98966516703378)) (node (lf 11611234469) (lf 139652339056726) (lf 11611234469) (lf 11611234469)) (lf 141300197744817) (lf 123709890977949)) (node (node (lf 102815008792731) (lf 3293453) (lf 102815008792731) (lf 102815008792731)) (lf 3691405331) (lf 44535120437257) (lf 141302345474265)) (node (node (lf 53330676293657) (lf 3293515) (lf 53330676293657) (lf 53330676293657)) (lf 136901614297257) (lf 15906611405) (lf 486447590205374506)) (node (node (lf 100617059360931) (lf 136351522422836) (lf 100617059360931) (lf 100617059360931)) (lf 7084401006900703232156) (lf 122060287959238) (lf 8523735087)))) (node (node (node (node (lf 11275534473) (lf 62129789829168) (lf 11275534473) (lf 11275534473)) (node (lf 97318121808009) (lf 119859250413626) (lf 97318121808009) (lf 97318121808009)) (lf 69823216705567) (lf 119311441666201)) (node (node (lf 118208171532435) (lf 140754603065566) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449600047) (lf 138554169589866) (lf 7449600047) (lf 7449600047)) (lf 5033746499) (lf 69825364451415)) (node (node (lf 6241394717) (lf 3178785) (lf 6241394717) (lf 6241394717)) (lf 34638307581975) (lf 7969930299079227113608) (lf 7181459491)) (node (node (lf 2886000675) (lf 3252619) (lf 2886000675) (lf 2886000675)) (lf 279256166205636634) (lf 14966972615) (lf 62129722662989))) (node (node (node (lf 1695903) (lf 9445818464107210014896) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 136352327729216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 105015911309471) (lf 51133398212635)) (node (node (lf 88520954929301) (lf 141304224686305) (lf 88520954929301) (lf 88520954929301)) (lf 35737416605737) (lf 125907840311491) (lf 122610245099727)) (node (node (lf 2214846491) (lf 3178801) (lf 2214846491) (lf 2214846491)) (lf 31339772813337) (lf 129206375243971) (lf 7449894951)) (node (node (lf 10773348923201055662114) (lf 138548666662936) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723839311931) (lf 123709085573321) (lf 139104127639725))) (node (node (node (lf 84672462880915) (lf 2039929) (lf 84672462880915) (lf 84672462880915)) (node (lf 1417261) (lf 1917034) (lf 1417261) (lf 1417261)) (lf 35738221944865) (lf 122060489179290)) (node (node (lf 7969714099905612644488) (lf 3227907) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132504104607917) (lf 12027664488512367419458) (lf 436900847076180048)) (node (node (lf 14966579355) (lf 3350935) (lf 14966579355) (lf 14966579355)) (lf 66524816023577) (lf 6241755205) (lf 1117024664621449384)) (node (node (lf 1368103) (lf 139649252048936) (lf 1368103) (lf 1368103)) (lf 106115557187757) (lf 12470404365078690807826) (lf 62129856929839))) (node (node (node (lf 30238650343447) (lf 141304224653533) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685025453) (lf 136354072559706) (lf 12685025453) (lf 12685025453)) (lf 106115557105825) (lf 139103322218653)) (node (node (lf 120409073885339) (lf 3244303) (lf 120409073885339) (lf 120409073885339)) (lf 33538661834789) (lf 396360752573218824) (lf 123709622460577)) (node (node (lf 106113677910169) (lf 3293521) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184565) (lf 5436465223) (lf 131407411765419)) (node (node (lf 100067236438178) (lf 105565330604086) (lf 100067236438178) (lf 100067236438178)) (lf 9298010295745849426076) (lf 122060220711062) (lf 132507192090799))))) (node (node (node (node (node (lf 141841429446674) (lf 1144046262788374734) (lf 141841429446674) (lf 141841429446674)) (node (lf 252224121671548936) (lf 123157516910646) (lf 252224121671548936) (lf 252224121671548936)) (lf 35738356244511) (lf 66526426882121)) (node (node (lf 47832447049751) (lf 2089087) (lf 47832447049751) (lf 47832447049751)) (node (lf 8707709976289488486564) (lf 131956428636256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 141300197630113) (lf 1826911)) (node (node (lf 837756402579759250) (lf 3195157) (lf 837756402579759250) (lf 837756402579759250)) (lf 270245118056103956) (lf 114912455614601) (lf 9445746397716005126304)) (node (node (lf 123708011454621) (lf 3342685) (lf 123708011454621) (lf 123708011454621)) (lf 136902151184537) (lf 7449731147) (lf 130857655943338))) (node (node (node (lf 630829) (lf 141303419363561) (lf 630829) (lf 630829)) (node (lf 128104984289417) (lf 136351925076026) (lf 128104984289417) (lf 128104984289417)) (lf 96114251522628260181950494) (lf 136903761928345)) (node (node (lf 963870386017198226) (lf 140203706269886) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11745452199) (lf 138555109113976) (lf 11745452199) (lf 11745452199)) (lf 13624713411) (lf 69825364418591)) (node (node (lf 10537361557) (lf 3227941) (lf 10537361557) (lf 10537361557)) (lf 279253416822489110) (lf 1663051) (lf 59380406698020)) (node (node (lf 11476983971) (lf 100065759117336) (lf 11476983971) (lf 11476983971)) (lf 103916399583387) (lf 53331750412365) (lf 68726792429613))) (node (node (node (lf 1812111379) (lf 811091) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 123158724870216) (lf 102815948431523) (lf 102815948431523)) (lf 140200551833759) (lf 423388948615217178)) (node (node (lf 101715631349911) (lf 141303956119745) (lf 101715631349911) (lf 101715631349911)) (lf 11216124826914795126824) (lf 125358017388738) (lf 140202699579599)) (node (node (lf 4228112411) (lf 3178809) (lf 4228112411) (lf 4228112411)) (lf 31339772715033) (lf 129207314768067) (lf 7382548518)) (node (node (lf 125905692565667) (lf 105564391079976) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860061) (lf 132506252353741) (lf 139104396091565))) (node (node (node (lf 1243022086335799314) (lf 1153058409375531192) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 3288703013) (lf 119861129461846) (lf 3288703013) (lf 3288703013)) (lf 106115691421881) (lf 68725718605901)) (node (node (lf 1269787) (lf 3178761) (lf 1269787) (lf 1269787)) (lf 1080969475564880040) (lf 113263121064130) (lf 123710025212113)) (node (node (lf 1318945) (lf 3342661) (lf 1318945) (lf 1318945)) (lf 101717107974313) (lf 14832738507) (lf 61030211084387)) (node (node (lf 3154436131) (lf 1474612) (lf 3154436131) (lf 3154436131)) (lf 139100906021037) (lf 47834326425623) (lf 69826572574767)))) (node (node (node (node (lf 13020446866) (lf 1144045712696787118) (lf 13020446866) (lf 13020446866)) (node (lf 101716168335525) (lf 136351656640566) (lf 101716168335525) (lf 101716168335525)) (lf 69823350956087) (lf 53332287234073)) (node (node (lf 87421443301523) (lf 8523595838) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228259887) (lf 128658162139236) (lf 4228259887) (lf 4228259887)) (lf 9445602264933595480224) (lf 53332690034719)) (node (node (lf 1286173) (lf 3211543) (lf 1286173) (lf 1286173)) (lf 12148056213) (lf 128107132035269) (lf 7181475939)) (node (node (lf 1008911880453079196) (lf 3342687) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 9150418326558640242840) (lf 14027448523) (lf 62129722712109))) (node (node (node (lf 1679533) (lf 141303419347177) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 1572928) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117051) (lf 1117015867454455960)) (node (node (lf 13745439023113) (lf 141304358969585) (lf 13745439023113) (lf 13745439023113)) (lf 16040452263) (lf 55530236715075) (lf 140202833862875)) (node (node (lf 12684894365) (lf 3227943) (lf 12684894365) (lf 12684894365)) (lf 104465954168982) (lf 12175256455500821782594) (lf 130307766132933)) (node (node (lf 55528088969251) (lf 1245208) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844155546) (lf 62127843418185) (lf 139104396091627))) (node (node (node (lf 3422740499) (lf 2072825) (lf 3422740499) (lf 3422740499)) (node (lf 129204361715875) (lf 136352864600136) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588751483038) (lf 122610379350171)) (node (node (lf 119309428007063) (lf 9482770506747171569856) (lf 119309428007063) (lf 119309428007063)) (lf 106114751783085) (lf 4899528771) (lf 9371954918370892693662)) (node (node (lf 6375858207) (lf 3195197) (lf 6375858207) (lf 6375858207)) (lf 35737953542169) (lf 1679437) (lf 136904835899561)) (node (node (lf 125906229469349) (lf 119858042454056) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311917) (lf 1080987069898670284) (lf 9298240007368015970476))) (node (node (node (lf 99516339658901) (lf 8389492796) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234853) (lf 131955757547606) (lf 7315234853) (lf 7315234853)) (lf 106115691389089) (lf 12839366271999406604316)) (node (node (lf 50031738707987) (lf 3195149) (lf 50031738707987) (lf 50031738707987)) (lf 3557187603) (lf 1646665) (lf 123710025113761)) (node (node (lf 35736342732825) (lf 3342663) (lf 35736342732825) (lf 35736342732825)) (lf 106115288719513) (lf 15906513101) (lf 495455339820105802)) (node (node (lf 96218610196643) (lf 125356405981236) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472885) (lf 396364601467912214) (lf 69826438324303)))) (node (node (node (node (lf 145140366901257) (lf 62129856716849) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104984289447) (lf 109963645616186) (lf 128104984289447) (lf 128104984289447)) (lf 34638576148511) (lf 136904298930391)) (node (node (lf 118208171548823) (lf 141304358887615) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468971) (lf 139653278580836) (lf 7449468971) (lf 7449468971)) (lf 4765294659) (lf 69825498701903)) (node (node (lf 6241361947) (lf 3195163) (lf 6241361947) (lf 6241361947)) (lf 34638307680295) (lf 128107132035209) (lf 811075)) (node (node (lf 2885984291) (lf 3162479) (lf 2885984291) (lf 2885984291)) (lf 34638710399003) (lf 13893198023) (lf 68726792478797))) (node (node (node (lf 647215) (lf 141303419314353) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 125357211287616) (lf 1400875) (lf 1400875)) (lf 140200686117039) (lf 52233044189211)) (node (node (lf 3246879172297385738248) (lf 141304358904001) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 35737416622121) (lf 1459221259950268482) (lf 123710025162911)) (node (node (lf 14832607389) (lf 3244331) (lf 14832607389) (lf 14832607389)) (lf 1515577) (lf 120410416455883) (lf 15906676933)) (node (node (lf 55528894308389) (lf 125354526933016) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026805) (lf 12396716465226540220488) (lf 130307900350669))) (node (node (node (lf 10134659219) (lf 2072757) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 1785946) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738356260897) (lf 999920078253801626)) (node (node (lf 101715631349897) (lf 3187075) (lf 101715631349897) (lf 101715631349897)) (lf 132504104607919) (lf 5302181955) (lf 53332690051105)) (node (node (lf 14966595743) (lf 3244351) (lf 14966595743) (lf 14966595743)) (lf 66524279119897) (lf 5436448837) (lf 132506789159081)) (node (node (lf 1026919682362613922) (lf 131952670539816) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 95507501207548606221221916) (lf 5839151123) (lf 7584211051))) (node (node (node (lf 1237015) (lf 17249050861) (lf 1237015) (lf 1237015)) (node (lf 12684992683) (lf 123159932829786) (lf 12684992683) (lf 12684992683)) (lf 141300197744801) (lf 139103053766861)) (node (node (lf 120407194837147) (lf 3326221) (lf 120407194837147) (lf 120407194837147)) (lf 3959840803) (lf 396360752573235268) (lf 123709890961569)) (node (node (lf 10625612834976808796184) (lf 3342667) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 136901614297241) (lf 8707854109071898132676) (lf 495454789460115498)) (node (node (lf 95668787273890) (lf 138550545711156) (lf 95668787273890) (lf 95668787273890)) (lf 9298023808194401697964) (lf 122060287959190) (lf 110621361578709332567638062)))) (node (node (node (node (lf 13423018121) (lf 62129789599792) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160357) (lf 123157785346106) (lf 128105521160357) (lf 128105521160357)) (lf 69823216672815) (lf 136903762043033)) (node (node (lf 118209782145171) (lf 140754603065534) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702699) (lf 139653681234026) (lf 11879702699) (lf 11879702699)) (lf 5570617411) (lf 52232909938719)) (node (node (lf 4093878293) (lf 3211553) (lf 4093878293) (lf 4093878293)) (lf 279253966913945638) (lf 8560226109437932765320) (lf 1876069)) (node (node (lf 3422871587) (lf 3187075) (lf 3422871587) (lf 3422871587)) (lf 270248416591036442) (lf 16040714439) (lf 62129722662957))) (node (node (node (lf 1695919) (lf 8892402629997261095088) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 138551351017536) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866551) (lf 52232909905995)) (node (node (lf 84122774184073) (lf 141304224686273) (lf 84122774184073) (lf 84122774184073)) (lf 62125695672361) (lf 125907840344261) (lf 140202699612375)) (node (node (lf 2214846487) (lf 3211569) (lf 2214846487) (lf 2214846487)) (lf 66524279136309) (lf 129207314784459) (lf 7449665575)) (node (node (lf 95119098552483) (lf 139648178307096) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504365) (lf 132505178595529) (lf 139104396091621))) (node (node (node (lf 1220629) (lf 17249018089) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 1966192) (lf 3288703019) (lf 3288703019)) (lf 292768064666533936) (lf 1810525)) (node (node (lf 7969822190145161576596) (lf 3260675) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 132504104607913) (lf 113812943986883) (lf 436900847076180000)) (node (node (lf 12819095703) (lf 3178821) (lf 12819095703) (lf 12819095703)) (lf 66524279021593) (lf 7315497029) (lf 1080992018976014504)) (node (node (lf 30239321546787) (lf 100067638165556) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187741) (lf 1761367) (lf 8523751535))) (node (node (node (lf 47830836387863) (lf 16980484317) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906250925) (lf 138553095848026) (lf 15906250925) (lf 15906250925)) (lf 141300197728433) (lf 1135030266232520908)) (node (node (lf 102815008776339) (lf 3260687) (lf 102815008776339) (lf 102815008776339)) (lf 33538661720085) (lf 119310502125765) (lf 141302345441441)) (node (node (lf 123705863954585) (lf 3342673) (lf 123705863954585) (lf 123705863954585)) (lf 101716973658265) (lf 6376005711) (lf 130857723322570)) (node (node (lf 1384489) (lf 109963377180726) (lf 1384489) (lf 1384489)) (lf 9298023808193998979228) (lf 1777753) (lf 140203907735759))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x337633d867d006111b623d846d0659336e016802f07e933662d987d719af1e3440d4cd5886602541974cd394460ef451c4cd18ade172a667c2f108060c7a666c8010882227a665c4471141332617582e913f533160208b151989331e2238cc58d922282661c15f0bf933064cf88f8997f129c2a54cbd914e227421788d2932f267c4cb4cbb8072022447f8999122532e620088a6996f0bac1804cb5887e0cd2659c2c3104132c638a87e918a932be03b85fc986b002c02d8c34995b1f543c04cab87061222654c0a3194f016c1d64ca590f22282651c4cb0be93286386884c993f1f544464c9d8d1a222a64dc4091119326626a8b8c992f1e2c61b4c958fbe222a649c31d0e8d32461908b0f063d323e47e8038991b13542f74c8b8faa2102644c7e91115321e20c888e990b22b45ec4c838ba6311a640c65f10e131fe1e1887098fb312c2444c7b878621ca63cc1a704ad31de3868c1a98eb1e6c4364c738fae31c638a874098df204c36e4c6d8b66183436e4c6b85d20c02634c4cb187d319e18f8743080231963ea889e989b18446264c6385de176c4264c61836e2cb262fc1b70e5131763bf8c5b8faa222a62cc80d0efd315e3c4872498ab07943a14c5381320dbc0714c518132038a627c3b7073931360ba86de98970ed44384c4985860822623c0810bd93116161881c98870ed41804c418cbe1c1a61fc7d50e8130f63ec888a987705ac3714c39805214bc4b888ec986f1c3c3934c358a961972619c40916ad30c63f48740985f1f64616c693111530ae2d9882098531fa43a14c2786ca124a612c4b30e49308e25784cd09f130862ea88d4983f1a1c32a4c1d8102100c1904c1b83ca1d1260cc79110dd305e178884c982b1c3c609c78b0e4930460b780630169303e4d088d8981b05cc576caed0071302e136826708c930260408322980f16cc40d4c0585d20c82601c7770ee215542974c018fd22f025ffc16d081a118a5fec06306052fee1a882eb076e0c02563c8ed0051235e56388ee91ab235c46a4bf989aa17aa5fbc79110d92fd621a849097e70f344384bf18f1a21b25f7c6670cd200a24b8c99f12e10fe62538565098d0fde1fc802b07ed2e4e2e38b92969f0fcc5a74bed86da0cb25f5c1870cfa1c125f4c89d114210e45934be78aea00c433e87d097cb15c42604be38ae2131a5f0c5f70a0617f25efc15302be123a57cc67915f12f7627284aa97b7166c2c78842914b10dc40088a497b310d44504bd7870606240714bd58c461c225e9c6b30e012f4616f848a979f0abc1194bcd908a0a9441d4bcb83822f260f78230978f07c41984bc58d66138c2fd4bc388322e025e0c40f11192efe3fc8b1c977b1a4c5dc4bbb879a2d1a5dcc40f111d2ede01c8423176b23fc4cc8958976707743a3494f9342253a5d8c715175f13543a04b798afe2de25d6c37916c12d461bc8b5097570b4c2444ba986f20b7c244498f931e239601c88e512052e9e23188170dc52e962008b8097470f0c1ce4ba18b661b8a5cfc5d30d1219125cec2e906092e6e34386e29733129427347c18f8200c25cbc2ab07552e563f9888a8f8b1f144224b938f8221125b8c7c516e12e4621a8b54971f1f7c5c6c70d0e812e2e386874497131c345c3c7df0e852e16214832e970710fc1d64b818d26223a5bfc2ad00812df635087ef11252dee34b86e316f316044454b778d0e222a5bac6150bed2dce35585f696e31f1c0184b6f8d6a22825b6c687111d24564cf891496d7223c2c6888c96d31b1c02049179342245a5b3c79b16592d961f083ac96c71f944454b6185be12425afc3bd10e12d7635e8b5b8a8a19725acc42f15b12d5e346888e96ab0d941974b538d8217f25a8c2df09252d3e1f88030969b132c2fc4b4b8fbe22325a4c6bf0bf92d1e3318870968b134c3a04b438e1a1ca2497c99d125d2d0601c857900812cfe26d85eb0b1a1d0259ec99d12d92cee38a884c9673174c34d84db0bd52cde2658740966b22e430a86b50e1124e648d899912712cce17583c306012cc638b8b2f8baa2132596c70d0e4d2cae3d087a300512ca6145823c964f167c58f4b2584a61e1a591c70f0f161dc2590c70f0f221dba58fc2b100812c76457889c963703f408281031636003c123824d006214dc0204b1b81fa040c29d85410062090c0204b198a8e094c0074b178e1e1dda58ac44308820102589c7ff162322a444e4b0f810e02145654b0d81ea0eb2585c4430d92229a584c05f06092c1e0828658960b10b41d64b0381020c82580c1e5063d2bfe2ff85f5155d2bf644d83ac95f71b14361804095f319dc0184af78f021e1c142856900612bd60d581a895e72014578c80300812bbe47789a1123d2bb647d8aeb8052236e46d88ee95d31f5c3a148d591aa001a573c5470f092b96003802911aa267c4764ae391f2267c4bc4ae191ca25fa56fc7bd0f7600c256ec54515b71b0c32a4ad987b60eb256bc41911192b563cd8ad3879a21ba568c4df159f15042554acd87521962565c1e903d62b26003803911b2268447d4ac791b62b1647d80389587017c02e4ac1894e1dfa55fc5230a4215ac2e74abd813217e255dc35113f92ae64fe835b13852ade55b8a690c1a291255bc6030c0e291a55ac9ff0c0e280a559cab113fa0d444ef4ab1867e0d144f14aaf94c22ab652a860314b1) (q (ReplayFast.packedGroup 6 0xc427185bb0a3a12e45f18573110935363ef879b1a7d35265778a0114b634dc5308d4514ca1c3452a8d35135e0d2c6a48a5f19520c5e3ab82df15de280468684890faa0ed41ed8743111a279c0ee83171a970c040d5822c9953054c2408ca89a93299440887df171e132c6a488c114b20f845778ca7014605640b081531116122434682d914ae2be432c4d499196222c30a8d478d0e17d269aca5b0e1a295430e801b012634d452f82df0eae08d411981ab0346003c2708521095a1ca269aca5b1a8a34d2681cd030efd34d65328a550c3a34d26a2ca551a8a227c45086b50d8e1afc52c8cc514ae0a94400848b14be0f8469c8a629a8b2bbc500870d14aa13bc22a88b7115a297c531879b0e4e06ac6a187d5103a1d0c15a828d03ba33ec1164d439a76229a69fc70d0e4e20743a181ab1a7d350635f88a69a7f0ad469ec1dd045534ee4568a63116e297c45c8a590d7e295c69cc66318e934de52a87590c36219c46288b314be299469ac7df1a67222c3438d318bea34be2658b8e9a5b0544092818c9a4b12fc0184d218036062431180e29a17298452a85ff155e182c4d7801b17ad34166858740970f1c9440d84ad0b4a1472577cd25170e29541b68b8515de298419681f119ea34844288d0514be1d5416f886709160324429812f07ba06340ec8621003e08d2682c36d170a0cb40ee8aef14c207cc6828a651712296a695c3b510dd34a61da83e114c6349e3cd886e9a4b0db45c281531a432e1c52a836d170a2bbc530832d03e634145328cf50922123415a82df14be0f843ef8a6310a2296c3cd881c970f0db45c28099065a07745778a6103e6341453281f10142010404f800f170e007c69086171a4a2184428885314b61c343a187d50fbe1fa452f8a5d05be20f411a87b303b1349643282171a471244245812f031934866918867118a21446904d238e9e1d54690ca5b1712297a5c3c4e50eb2186c5c34d1d8bfe18143048a591486231c68cc75910cd34164598d1a970f348443388c5170e297a577c36d065a07c40f98b8510ba2bbc2ff8d0514aa2abc303860b148626bc048801b19aa062400780e50082137c2de8523042e1224684c3db07be01d2682c5ff0132028404f89af0082003c30884e514b21acc2fa4aef9a0a29541b6832d03e62e14050804103e2027c00784e5013226bc42e81dd00ee115468e8a43003e34645328d090faa166c2d087470e8617d438687150c5e223444584ab14b62974369814f097a21643fd89e710aa1cc439c8a5f06ae298c11a82b505b2207440f803109e6043c05c8b2b15de05ea684c36d065a07745c280a103e6010468c8a6503e2027c00784e510ba34243a1870d0e2a296c52e85430efe1cdc2554d0986da0cb40f88b85013e003c0f980a100821f7c3f48a5f14ba0b7c2a18d090efe1eb43d7885a9a3b0db419681f11a0a29540f98b850142010404f800f09ca348442e81dd1a3229943a187d51a393486386871514b6297425d8d1f8a8612aa68ec36d065a07cc5c280a1008207c43ef87e914be297416f87570b7e3424421883f117e1eb442d4d198d8e346268dc89f114216840b080409a0b3414532836d065a07745c280771a36290c26a8ceb0d0e229c3ea87469a373414532836d065a07c40f981dd170a01dc68a815902c2026c5c183b3114e003c1ef83dd0faa00c412b87470a7a12e426584aa9a2b010468a8d19914e1f5457987431a2f1c5452e4d158d0e1b0c2f68d118ba6295a682c36d065a07745c280771a0a290c26a87451a17211c2f74d0586da2e1419681f303e234143ea87df14be1fa452e82df1a12279c2ef885d00ee1d5c68589af1a26296431583571a21344e46485c91085344634985f1099634340b380b90dc60044687c5a50a4534362488489117e0ed41ef83dd14c621bc01887890b8a20fa685c75706da2e1419681f303e20b7c68480910036335400782350082137c68085bf0a3e092c25d81d89a130f6c56c848907560564092824b0082340c01887b10efd34161b6832d03e207cc6828b849a0f12ec2904d05865a077444586870d3a295c3a187470e1a1c5426a8a5b14ba290c68280410206026c1d98b190cb934162a2865d020a003c25d8ad09a0714e42a18031001e0f7c07c83ac9a030ecc1d5812915ed33fe19b833f13ce0f6c24447cb854e0abc0ee87cb14ca1f7c67f47cb854e0abc14481dd19fe1f5c3f08a5d0f96295426a874509f6211c42485ef19be0c7c0a580150072330447347cb855e0ab43e588a699ff206c3a187890e2a1e0452e47cb8d6a296430685b30faa1b243638041055a227c15382890d7e295c3438c6d0dc61994331866114c622b4517816d0f9600a4476899f11f21f8401c47cb858220843c487808bd31d0c3a388490bd20c8a3e0c7c30f811f263e4802f0f9533f61a8833f145e10a45004cfb945e22b453188b714be1f5452181e513961d4452d870d0f361c9c39287411036207424b857d04ce0b1467cc4dd127a25a64cf896899ef1c9c3958711096933d646288c71166297c679ca5919e32994677c7df185933b617884190739113656b888d081227f2225c44d0076112a675c4d50be133a64798999124223b44cf88f9111e222c14e842100722dec2c5817719cf02042f84ce58cda21c408d86de99c71084670c6a7111d337e04086090bdd) (ReplayFast.packedGroup 6 0x240e52d8d15014e2bbc50083170bbe13bc244816719ea29846858d35046634345328d2914be22fc4648a6314b230b43498b7b19c62e0414e86e30dbe00e4335890315c216da694c1dd1711343645b8d0d14bd33d667a83169a2b1d5c52f8d2915de280418b875914c2177c0538d0b0eae297c24481671a6a3454686c48902ce22b445c8a631a1a296269ac011003626bc040834b017134363cd8b2d035608ac69f87d5114e1a1c36f866314ae356c57d40a795de0c5c2ef80a708fe329c6a280aa81531f7c6be40a795de2804053885913ce0ba43a88077062e177c4288a61067e0c8c0ee82331a6e006c24481530151029e686847f062e177c5778ca7014e006c16f8a5f1a6a296a68acd7f14c9343668a8d0d14c9342602b8d089a4b006c11a823310a6349268ecd1d10a626bc00d8235046634960d181d9050209d41d54d0d94b6349457783170bbe35b452f88c91afa1f5468681530902329c0554d6d94b61c346928aef062e177c3ef8d7d1182298c3cd8d6d003634fa68acaef062e22cc2ef88b9155e296c45b8a5f115a298c3cd8d250e1a345400d8d6d814e02a46b780091ad9349618b85df0eae297c692847f044e34d66bf8d3514c935fe3ef8d7d118234fc3cd8a629a6b2bbc4568ca714c602ac3cd81611a7e1f544534d259a6a34945324d358eae297c57783170bbe1f7c6be88c114c634d43cd80a902c2054c63a8d3f0cbe145c28c87029a6b1d5c52f8aef1402115400d86231a6935f66168a589a4b1d643ab8a5f15de0c5c2ef88ad1172298c557879b1a2a006c0538d2b194d34563868727035601dc2ef8d3f04561f540ee88a702c202ac68a805b054e0eca5e7c32300ee17f45e78d0796ee29925e7c8951ad12c260ee8322862f29545778a0103fe0c5c584871f0ea2216442889e714c20ba419f8d07179e29946b5848b091a0ad416f82d914be1f7c40f85a51a4a26bc6af8d7b90aa298a6afc33f0fbe35dc174888d0842107c6af4d7783d21c643a14d258ea2187400d81831a4a14926b5c3b507c20f7c1ee83011aee298a5e7c89f1142353c363801b198a0b4c5e74d0790a22bbc50084ef1a0e0ad416f8a5f1ad629943ef881d103e156c42a8d7994ca232c369888b111a2de42da814f083e2b8a6b5c2df14be121c1698751115a35ac53187890f1a29746b4889515e617f42fb816501fe138427f800f03861cea683c75110b2279c5778a0105d22144530833f1a0e35e46bd8a5f119235341da83df07ba0c043e08031035612fc39d4d7b90a2215453287df1022232c445868716e935e63a8885114c22bbc500885913ce0cfc17488ad1172298c6a683b507be0f741808d77806206ac25f886f0f121cea6bac7e10fc62ed601c8bb50849341e30e801b01c2038c02f8487060a06ac11a4b0994aa296c6838b091a9e29946b88a5f05be1d5c2458d73876a0f841ef83dd14c600c42e2886f0f1221126b8c7df1aaa298c1f0848b091a0ad416c881d0f12221466e8d679a5a0eb26a7c89f1142168436486b5198a0b4c245849107be0632584cd0714b60c5c52a8b091a9e29946b38a5f05be297c4648a59117e298c6a683b507be12041ee8871183200c4686865f0cc629743ea8a5716ee14fc32a4ae395c600e26b3cd6714b535be52d822d03561c9c3cd8a6307c223046a64d4f94b622dc4568a5f14c61e6c6b58d4e9adb00ec0fe4d6b856a0b4c40e87d51ad32c2c5b488a69613296c3ab8a5f161229946b3c7df171e35962658b770bf9358e12983aa9aa716840204b098eae297c52d88ad1172298c52c879b1612353e4568a63117234ac6a6c3ad1a5a1222584c2271611341e52d831714aa187400d8d2101c629640be8d071a9e298c6a98a551a9a2c245324d078c3a006c0718aef090e12046838757046608d40d181fd1ab70a9c1d54d078c3a006c07184871a4229645778a0108aa297c6838d3514c9355e42b89e69a6b1f7c38684ef03fe34fc3ce879f17122e3c0ee81eb099608ac0d58729095a125c25a851d12c616944ce881f12820b12683c8ad14c62c263cd8c751a7e198c3ea8d4114ad0c5e5778a0114aa07fc03b83170e3e1d4442c89e705d234d4532885114c22c2419f83210646108420f81dd03d2341c4d78d5714c6356c15a8d5f1ac30b7c52f4d5f8fbe207440f87a316f200e447d89a11abb23bc4928b2b037a018c1824d5b891608b46acc3b51a9706ac1804d078ea2025c30e801b012608cc11882d30386010400784e31a0d2c263a88aef140221644f382e900ee2c244d7833d064607746a54b0990b2279c3a8861d00362144530833f05d20c8c0ee82330462121c0d58b0901c934d63a88d35113e228436486b50d8e331416982af0916124411983df018a063269acaef140221644f382e90ea201dc45988b9116e22b45308a63067e0c8c0ee8d351a9734dc6a4cca7014635160ac83ac9a6f0ed423f8d4a9a6b297c04b861d003634d411988a7056a1f54579881d0f1a297269ac6c70be62afa18bcaef1402296c3868d3714c235145328d491a6a26bc1a58d5714c6356452f82df0eae0c5c2458153076a0f7c437818d0f1217244224d598fbe35526abc3e1091a329c0a980a29aab1e6c40e886f056a0ed42454d5394be0b7c3ab848b046a08cc1ed83dd1aa3068c0ec4d4f803618741f0848b091a0b4c16c81830082))) (q (ReplayFast.packedGroup 6 0x35dc4ab81dd03d62f3c69d87a30f1a2974579813b19e2268447d893f00720b142d5881e99e31e8c6ae4bcf9ad2229c15986bf04a2295c52e866317e1255e6bb888707260c8c3a1831f0e8e052c03c87170996001c46e899d179e255c1448424961b31bc53287df14be1f543f48a5d0f5a1e04125883f04a217142df8031161a0102637c7d5116e22b445c88a714be298c52c86870d7e184452b866318de21b247ec455110e22dc69f8a5e8153029c19b838514c22bbc500837913ce0ba41c189af09de07fc054860b01020c8c190829911fa35145328d7d119223046788a5e9a8b115445b88ad1172297c5318a590f3634ee40e881b10de16c41ea83d319f30b1446dc02911b624fa47ec0810faa23f4532896d91121cfc2f848fd916e22b445c88a714be298c52c86870f36311c4238d34815302a40538aef14020de44f3847b09060ba42778cf914be22dc45f88c914ca298c52c8d3b111a222c20f84210d2e00e447e899d12da1c343a0884d1a87127c26e4d3b8faa13bc38687f30fea1fa44268a5d1a6a1e243d287a7107e17142df83ab04a2092c02080310276043c5764d3590de21b439283d507a619ac24d8cfb805212d44788963933a258a67cca55014e0e145778a0106f2279c23d84ef08aa07fc5a08a650fbe33c44608a5919e60c5e5c481eb062e2e3a679cc9d14ae1e2c52e83ab04962ddc57c865516361962678c81114c61e6c40d8c75170f15646bc4b41866e2bbc500837913ce0ba422a81ff115a22e45318a590f36350c3ea886f103a206c1ea83d30b6200a447789a1127e0b14114c28f051a0c7a054c0a7066e0e145778a0106f2279c1748383135e0e4c3ab822914be1c34054808106460c845a08a65171e1f7c44585e310992d064d78a610c16177c3868455110e22b445c8d3f14c618ac682879b09962e1a054c75714be029c577847b070629540548a65171e1f7c2658b771a9217f2375c25107550c5e3868b2d0e4a207440d81b9092e0b142d58cf8815329543868aef140213bc22a80a91ad21f543a181eb19f502a652a870d15de28042778455051234ec45387d519f61d0a053caef140233cc42c89e719e226bc19e82e90ea2029c18b885114c202a468d81671ad61232054c4ef03fe33c44d7831719e6029c4288a610c162bbc500885913ce0cf404082e90ea20c8c0ee823103560c041da848d02ce02e400c88e7133e23e419082991a6a0b7c52f82d3056a11543758a65015210840c08b408dd726bc4288a610c16177c4508d450dd618aa69acaef140233cc42c89e719e226bc19e83170ea2029c2458491076a059c68a8d1b10a2298268dc60b1a6934261da83aa99e3029c6848a5900362bbc5008cf310b2279c1748751062e2144530833f1a420b7c16982d914be346c6ac818302fa00c402084bf0b76147c2cf889f19e135662468903076a017c1814d218916356411a4d1d93422582684c01b1a123482685c8870faa228c3438afb14ae174c2f685eb010e1cfc6ba831e99e7296c05383171a16347415a82df05a6297c6b68cf29aff0f8466e888499e726bc530860b15de28046798d7114ca35be44f88a10d76354a6b6c2df14be0ad418b80a70eb2219c427862114c629643cd8d6d14ca227c3ea881c9adb0b7c69eccef14bd34765778a01062e342c4d78081014e122c24883b507b6059c4f382e9067a3474530860b06020c8c69a81ab1a7934765778a01135e122c1ed89e7067a12440b383b501021d6468e8d151a4b004405c4d0b94b6029c5778a01062e177c69282b505be0b4c52f8d4b1a3634846858cf29ab71e2c52e4cf394b21c34679889f11421f543438afb103e1d0c3a08a570b5613642e98b0f0bd9346e053801b062e346c53280a91a13188c0c480e51a1212326a5c7590c4e219a692c01b14b6029c5778a01062e11541c9848b076a0f6c4f382e91a4a298419f8301035608d4115875703ba297c1918b89063e1c340438d750e8534963ac8d249a6f0164093807495c706940ec49038036036a0b8c1670911029e0538aef14020c5c0ff8903056a0b7c169848708fe297c5718a5b10b2279c4288a6102e2299469b89af015223046af8a629a6f21644f38aef1402298419f8d3682e32bbc5008317014e240c5718a5b05a611fc4288a610bbe342c42c89e7067e0ba416f8a5f090e0ad422a8393110e22b445c8a6314b234dc4d7862b01020c8c19082991a8a34d40b8816b084a25544ad89a1131a23bc4808b2b007220742c088209a8b221c3a883931a7e207c68285a50996148a69fcd750e7e053c2f84d379402279c17487510036036c02f8305035608c40fe8d0d834e0eaa571c90305be297c16982b515de280418b84ef1a1a299405486d31182298c3cd8c7510422074671855916f216d43f38ae29a1b22e452c88ad14c61e6c40e87d5114e2bec52b8ae18cc621b2481caef14020c5c481875110b2279c1748ae1076a12044288d0c9a2b0ba46a5823495c32bbc500890310b2279c1748751014e0c5c2ef848902ce21445308d0b067e34d411a8233035607340ee8301060a0c8c08f8081010a26bc0328183121200c44ce854f11e200a41e98d7a92072bbc500831714b6345448183b507b60f8424089e714c60ba45708d0d94c233fc1808d370356077411a8323003633d604089ae95c3296c4628d2714bd) (q (ReplayFast.packedGroup 6 0x1f7c40d8cf319ff215452d45e98f4621c41808303037a048449485e916552cc6437881b1a2a0f541e985af11b523d601485e9931a23d2240c33d0f9629945308aef1402029c521845503fe120452a860719c61f7c446888b083e1a9401c88f9133e24f4654879b14b621644f382e9067e135459885e9161e3412654c86f103a09a41624ca78d3a174c2f54481867a1f2c53288691022232c3ef8481056a121c23f8227067a29844088aef1402029c0ff875b0e3e21644f38d5f135e18645eb80e5194e207c44580750b4a1a1c09a870289030cf43e58a6510d2204446587df14c22bbc50081ff0dfe0ed41ed848113ce33fc174886f10e20c04181879b0f46048459588f1133a35dc49381bc8dff122437886ff031232a42fb47cb867a29845778a01014e290c45688b914c62964306811914aa1f2c61fc7d509aa1d1c3a08d05108e1c5c2f58691161d1f2e5778a01067a29840538a430c1a16cc0ff88a70d0e31b4371866302ce295c57d82d3091233fc1da87cb0566094446cca5d11771e34437411995de280419e8a61014e290c52c860d0b6607fc3a788a70faa206c40f878d0f361e8c3d082b514ba296c579885913ce35dc174833f11760ed41808303037a24a44c688f5005219b408c86e4917712240be81530c5e17da3a7c6870d7e31b437ec66314ad0cf61c288d911761d3c61f8a65067a297c16f848b09220f7c1ee803105be29541c288671a6a1f544458c2d0d0e1a7452c8a570dee1bf432a8569108934ee37e88449a6b20f42b788429a6721644f34d15903a21bc1e982c4867b0e1445d884f14c630fc532874f15de280446c8a55014e21444338a5b10a61e6c4f38d33185a296431289af003e0cf469a83b5103a0ad468a4d3599e2122a699cb0d187f22ec46c8a55014e290c4288c3f14b5346e0ab84908e9f22ec46c8a55014e290c3a7875514b6297c26a8c3f171e299261fc4d50e1a30fc44f4cd78f36319a46cc385014e22ec42888d914be1d5416f88670916124430b861f10a60f74696801f07662b8c11a48d9814e290c46c88bb19ae29941c2884f14c6214452d879b1a36296430b8d2b09161234169818100821acc6984d1b8b66303a678c2b51039335e45d88d9014e290c44f88a10d6a1b2452c8af3109e16cc52e8cd714c522ee46c80a7118a22ec4638a5f14c6296452185b319e1343e335886c99e3303c633c85114b5303e3cd881a91b30e143ea88d9181e297c3aa82df107a122c42183df07ba15bc0184c0f8faa227c586c7df14c9236645988c5062f2994054c7df14bd029e5778a0108aa07fc27780a7066e0e141c1837914c226bc4f382e90152236453283170c160204190841f08422c34607888a961b1a4c352803911fe23e44cc899f1242239c00c80b70172018c0bd431794aa303c0ff8aef1402029c19b838514c20e0c1bc89e701520c5c52f82df0eae115427789af11b229946b989650c2a1724586884498c70f845b88187091d2c363c48b0d076a0f844378a62961b123c63381870e821f044abc70d14b50c5e52a8c0f03fe11545778a0109de029c19b838514c20e0c4d7837913ce02a446c8a6505d235dc6788957062e18546318c671a661d0452d8717111a0c7442a8b0d14c6059c6af82b5091d0c5e22a89af11b2299452a82e9062e35924abc3b507c2298c437879b14b61d446b5431783d611544d788d914ca296418b8a5b10aa298c6af82b512c90c5e3868b8f062e255c6798a6299e32bbc50080a7066e0e14530837913ce0ba40ff845509de0e0c4d780a911b2299460785ff1a66296c3a88d6b11161a1c6a485f698cf132c6a3888a92af1e6c437872507a6125c4ab4c6396ee34fa607c1ff08aa2bbc50084ef014e0cdc1c28a61070626bc1bc89e70152236453282e9170f1f5427787e90fbe297452f82df0eae344c41e8a590f121eb43d78a5b14c61c3469a884c91b30ba41c9888718ca2364305808106460c8414c8d771a0a136c26c8b0d02822ed2586c0b9016a006403088e912db303c00349659ace123a4abc81d10360b142ab8943096a23f64c6896491b30ba46328a55113e228435a86c90d8e1afc52c8af3198a295c52e82891002297c38a8c6703d22cec63187410bb2001c46e88d9133a26844a0896b09ba16ac241c81b103e09ac16240a995de2804053837913ce0ba41c28a61070626bc19b84ef08aa07fc241860b01020c8c190829901522994210896d111635f435288c9118200e452f8a6311f22e1c4cf87a30f4224f46bc82c5103d02a6053833715de28041c28a6106f2279c1748383135e120c04083210646182c2ef80a908aa0e4c45b88ad1172297c5318a590c5623f4174808106420c8c14c860b14b61d440ff8d771a0a132c26c84db12ae311c2eb8acb0282346c68786e292af221c34a84251a7625544d08cf08907029c1c28a61070626bc5778a0106f2279c241847b066e02a452d875114aa2c3417484ef03fe255c5328d5914be232452c86111116223434c8697083e00e46b288f9063a267c4738019016e018456587170e82127c4264d5994b613bc22a88551ab135961918d5d8e8e01dc6b24d5994ca29846bb82e914c6357c446828f170e1e8c6a2ccf1058a268449f4b8794c6204440d8b8710d934fe1918747179f01dc26585fa92af115445b88ad1172297c5318a5905d2) (ReplayFast.packedGroup 6 0x12441da83db07c20f7c1ee816713ce298c01882e9067e02bc180886f0a9e09bc5868bb5111a2dec2404b09998200e20b8caef14020cf453080a71486183408c816b0b662c244f382e9067e319440d881f056a08a4245849107c2059c53186e30d2e05c2632c7df023105c65868bb502e12c2608c816b07b6122c15a87df103d23b613c8256823329940b58aef14020cf453080a7148604641c189af0c2631944768a5916de2c22476c33d14c2029c5218a6502320e0c4d7861306f2279c5778a01066e05ac63281ff09a2297c4768b0994aa0204492c4d51a0923b64508ccd0d8e3312268c6d305d226bc22a85b31036207c15a826b04520b1449f89a111de134453183e112c913460318b2a823305ac5778a01067a29840538a4311da279c19f811914b22dbc52a860709a20ad416982d91ac22dbc52a82e908aa249440e878916122e6e6bf8a6296131e3452e8961913e2bcc35d88a0924b0e4c68544d185d2122c24883b503120c044d7801f03560204584822a82330cf4530816b014e290c30684d107c2298c49287890232297c16f849102ce258452a8b9b0faa1fe461fcbb114b92e6e45188410d0e1694371496185be12446a7817d114233345b44119814e290c19e8a6115de28040b584d107c2298c30686d30232295461f889e89a3122c24682b505be059c2688a5e924b029c521833d14c218340b5892514be0b7c695848a924b16cc615881b056a1f5424888a302ce2e6a476c33d14c205ac0538a4307b62b64245848d02a20ad416f82d302ce297c02084d114b21ae445044d18c1a16cc40f86e30faa1a1c451416b95de280419e8a61014e290c0b58a5f05be22dc45f88c914ca298c52c84d1066e0e0c1bc89af13ce1b6e36d87cb8c1a2ed41748b0d03fe23b4446888b083e1a5c01c88fb134223bc4928c6f0f9621c41e980290ab6157c37284fd016202cc1918305032a06f2476c2e90c1a2c3452f80af11da1a5c2c0858b0dba13ec43580b3060523b61748b1b0faa1e245da8a5f007223ec4d088ef18de1f2c52d88710e9a0f4c41f80290b4a157c36e84f711121cfc18f46db961a2cc4476899f11f21b6c446888b083e1a5c01c46db966223b44cf88f905d22c3458d87f3007113465778a01067a29840b58a5f117e298c0538a431192296430688b714ca0b7c22a84d114aa30b43498ce519d21b6c4f382e9067e02bc59881670f9631f236dc16b14be22dc5328aef140222fc531833d14c2029c52188c914b218342688a550d26339422a8ce907b62ea442c816714b61b8c63785ad10de00a41368b2c89a32bbc500833d14c205ac52f88b714ca232452c88bf14c6029c521860d161a0b7c36d888d1116107c34b803911f6268447784d113ce0ba419f8bb516621f2c43883d300520ed42ad848902ce1b923e5c66b10d600a4137830089a30b7c5778a0107b62ea442c87cb15b20eac52d82ab02a213443c880410ff6297236dcaef14020cf4530816b14be22dc53288c914b222fc53180a71486183458682df08aa1f543e589e705d20cfc58d8bb5015e059c24483b510de21c418183010cd61b6c137802911da23cc4cf899911f2248401c81770b1602cc27d40af8c1a2ed4174833f16361f5458681ff16f600e447d88f91342267c477896111ce2cc43c48c6f14b61d3441f85a50dc61b94444866b10d612dc1908303015e005225bc4fb09fa125c25b4c6f8f4a1e9c0144bb58cda2d061ea8870966321bc43683d507a619ac0144b1b853a0a6c18f4b0d8842235e34c888e8f97296416f8aef14020f6c5d4885902ce296c5bd84d10f121e4452e83ab1a9a092c129825102fa340c02044d187b62964436865f0cd6198c52b8d4d15b20eac0be8b1b020a08dc32a86870d7a223c020841f08420944126803914ba003c47d870f092a26843ba89730a5d05c646b8b2a82d705ac19e80a7148605c41c189af15de28041bc89e705d211ec19b845503fe13444608a630fbe1d3e446841f08422cc43d18063165623b4477899f134223e449f8039058a16a440f406380c60f5418144d1910e204452c8cf31195120620f8aec82d70cf453080a7148605c41c189af0c262bbc500837913ce0ba419b84550726299445c8a590b66120452a808106420c8c14c816b0d2a1a445da416b8dc617c40b584d1176912060538a43117229642d9817107060cf431788ad14c629844d78aef14020de44f382e9066e11540ff8b4118de1d3c40f881b04d634fc6bb81eb1a8905c65778a01067a29840538a4308aa07fc3e58a650902295458681711182298c671888d1116107c352803911f623e44d0899f11de24f4654879b1656296c42c89e705d20cfc678c3d517de21c20b8ca610c0e29944088a59119616cc34983e1103e1b8c15a8170961b1f2c5864bef82420c0a240c7cb14ca029c52184811a291bfe42c8a5a890312043e58a6510220cf443488cb0fbe1b4c2ef8a6115de28040538a4303fe33c43cd87a314b621644f382e9067e2234445841f0842352437f82b5103e16a401c88fb11fe26844cc88ef13162cac35483d517de21c26a4c6870f36296c3c483b507be0f7443885e9060200c432f819b0356213439d86330aca351e32a8a5699e31f2c5328811067a21a446587df15de33c469586fe8903029c52187cb14ca120468aca6307c2230452c8cf38b66)))) (q (q (ReplayFast.packedGroup 6 0x2662540ca811b2629dc34e8a689b271a343498a6695032a3453a868915013646178831e9b1f2a243318a7c9b1b164c2ce85229b17100c1de845e9b13094c6804d878b6216ac5764d85944628e4201839c9b07360c4e1835f134d360e1a5834913453606253865a9aff282c3c88a089afb0d7c009820a9af30aac15781a89aeb13443bf4d73807e16643c3898d04a935c62ce84ec98531c546144d6d881210644fe4d619ac235ae54f8791152d35a654f8aa51acf1f5c3b74d6582ba041a6b0ca9f1ab22a5a6afc70d0f221c926acc70f0e49352e6a58a990f222a426aaca9713ba31dc5094d5180761b3a6a7c827105e1dfa690cd211a9e183430989b49a9f291c30889ac9a432a244dd860f149d28766908a1c9a9b1f5c5424d4b8f1a1e6c5474d49950618444db4d3f9506198c53c4d219a4229a430589b49303260469f886c9a8b027c1974d3f90de0f0c4f6866313d53486301861113612d963cd89ee943b2a245388605137526860168106933f21343a285e7064526763bf898d0fa526064c0886c93330bac1a681b7060126462a384aa931b1dfc13c8786930705d41ac846486830bc420183411601260650f8663143925f60da8b2c92bb10a45b242e5853e0b92014c95d0051001e4ae8006928b25744a2492b92ba24aa01cc98d007123864c688e092eb26344be4973931a25d2491c98d124523ce4cc88f291c7266447148df9332237a46ec99d11b9249e4ce8926922326744884909933a2422475c99d11d5254e4d08990926b26844c14933934225ca496c9a11269241e4d08906921b267c4a94901933e24ca47fc99f125923de4cf890c8bbb26042ee4039920200e2479c8ff007100a647b802891e323c401448e391e600a2003c8e3000d2386470800691bf237c00348dd91ba001a68ac7df1ae933ae3038cea98230d3c6084d0b8fae2ec2682c3891a952fae1b78cd4914b22dc4524b2991822faa571c27515c5097e12f8b28997f159465f4d038c2e17d2172c27305c933f60ba834f08c133a609b8685198300bc1ff4b878036038a598c5450ca92bbe2dd851c91df1c1c38081890c59029e4778b31014e10a4500842f14ca10ac21680410af210045778a590b8233045308cfd19d20e0c1bc89af13ce223417482df0faa2e1c421884114861d343c48a5b0e1a1c94447831f064212bc0a68cf380f22b2a674c0a7085610b402085c105be10bc532840119d233cc4464cfd814e10a45008cfd0696279c4d783db03122d42679c7d50fd221042688a5c99d30f7c0c3849299830b7c1c288510eaa219c63188530c4a188400f823504660a0c6a84ca98a8a1dfa577c0a7085e29942008aef111931f60c1849295df029c2178a65085610b402087d50fd229742008b81111e29543468aee98cb16842c9884298c720f42ca88449663029c2178a65085610b4020840111de232452c888d1702223c3ea87e914aa1a3452e8aef94ae15145ae83a90f0d259600d852291f715142d148ef814e10bc5328a5f0fbe1f2e200888c8db72d2c52f449f8c2a17d2240c01b01c90cf634e8a56863b04942464171976a1fbc01c88fb134223bc59887990f2e00a20b5c4bb095504660ae83ac815f174c52a40a7823205ac5778a01067a29840538a4302e20cdc1c18379135e279c309848114be0b7c057849f14c60f84247816712ca318c0c381810f962234210831c893f02bc2408a5f05be0cf453080a7148605c41c189af06f2279c5778a01066e04640b5888b0d0e1b6c52c849f076a0f7c23c83dd10e200c432f874f8b8e1c1a24fcaef1402029c521833d14c204640b88337070626bc1bc89e70902297c16f80af0db62964309888d0842222c174816b091e059c0c38181063a1f2c3c4886d0e9e319452e431d85d22cac52e871516761d0c3a0849f063a134c5658c6f80c202d2632c65f0d0e1c5459d876f0c662e6e2938d4696571ff447cc7fb00811f2e420883d0b8e170410f80310082090c14340af8902297c16f8171070605ac3ea80af14c60f84247896518c6210437c8884815f1f542408a5f05be0cf453080a7148605c41c189af06f2279c5778a01066e04640b580af076a0f7c1ee886f00621e243e588410b8e2962057c7d50902297c16f817106f2279c08c816b067a29840538a4315de28042478167015e29640c387e914ba1d3e26888410756171c33ec24b006113463d887b3006112060538a4302e20e0c4d7837913ce2bbc5008337023205ac22a81ff18ca120453183e109a2296447c8a5d0e9e061c33e848f110a0ad43c4881c91f330f4446814f11f21e2c67f48f985d2207440d82290b5200e447c899f127a0b14134826706011d3e56f888519ba17a612583aa89030ba43a7417182d62bbc500833d14c2029c0b88a590902297c16f848b09220ed41ed83e107be0f740c489e714c600c400f82e9067e171c43783011a421e240d5874d108208ac52d87d503ba1c843a1448182e2296419e8a61023205ac5778a01014e290c24089e718ca17a415a82d9103e20742d4878917360cfc174888d083e108401c88fb134223bc6788b2a8bd331945778a01067a298424089e7067e0ba40b581ff09160ed41f08a631aaa21bc6bb85e8890305c452c811902d60f6c42c848d14b606246b84171867a298408c816b15de28040538a430c1a05c452f82df0916) (q (ReplayFast.packedGroup 6 0x8fa739c0991ce539d6254859709cd38de71b89cb14c228041aa84191bdd38de6dd8e751cf2272c4478409083610741a98a6314c228bc3088de7117e297c5fe8e369cf3272c34b869906a6298c5308de7022228bc45f8a5f17fa2d2c34b8699083622245848e7897fb0bac1e08bfc9cf32b1c7068cfe9ceb272c6dd8e751cef223c445840914c628bc45f80a89ceb36ec34386990d2e1a4c5318a61135e29541aa80990bee04442ff861d145e0084521836f117e297c2d986e502ce036c69b88790cb139ce2fb85fd0952165c30e84e69b7736ec4f34e71878a21bc132839a9b7f1f9c6df4e6f883a106c5624e6d96f2162c27d4e6b8f4e25f26e2c2f11b8939a6447841b083a21c443686dd1c360f142ad8aec9ccb158c2e54ddf877a05d42304dc79c362c24729891d0ab6377a6ddca591b8e39946dd49cf9cc6273a4c0c98114ee399e1e182eb18fe31be1ce8637111d26061e18cb7035a0bac1818dd11c0a29dc20d841d0726260463f85610cd22bac47a8ac51276264c3508c6f1c9a378c5b187a89c9f398c7274e6594ae398e3318c7e9b8f371c5324145828a01340794e61851e082272fc14f0d222b12723c1471c8d31be023804b073e213414a8c6e9b8f371c52c4e5d85d60f0c63f886f0ac237440318e5b8cde238c4c24e2f87860bac63f886f17de261e2b0866f130e37440144dc79b76371c71789ca9c470f0c63f886f0cd60bac65b839b111a09bc7114e51808e0192717ce511cb20cec1a68353140228bc4d78e2f1702295272cc88f1cab2ed434b869918fe19ac6e88aeb158a223417583c3052e0e6a6d9cdb300c939463188e4594c20d5417583c318fe2ed41ce888f0cd61a647234dc79b8e272a044c5f10bd60144044408d8832270c204841b083a100417583c31c8a184463f8bb510de32dc181866b04de01840468aeb11c62b1c47a888b158a246c480899302e21f9407987a9073e06c411f4e45938e268c1b78e450c06374c4e64e45878631fc5da886f196e19ac1378e529b8f36ec72a8e5106a60cdc2048419140228bc4d78e2f14aa39142ff8dc710ce319c3a981b716ce297a72bc0450bae17b2729caeb1ca62b12722c6930812106c20e83c318fe2ed4437866b1cae2bac7224e578f4e319a72acdbb1ca20d545304e538d2e386c5bc8da78cd6369c3714c6f8ed608fa046c41b0832107417586970d261b5c4798ac51236244c5758265073e03cc0468c6e9c8328044d78e4114a939463188e4f98fe19ac5da841b083a0bac1e18cb71ba2391c0d68aeb11ea0e7c562893b0d2e08fc0b8888a9c9b32dc6e88e4b835a2b92724c5d7009a17b2723c2eb1ba20c0c4718047123603ca722c91f158a2de40bb86e29c872454563476d8eda08fa720c61f1bc938fe3a988669c7b162c2f54e3b8d4a2e5271cc23f073d386e34b8e1a9b7736ec4f34e379b0e1b7271ac7df13e538ce389871112d936ee6dd8a58811b01340464e31834e0952717c3870c3e2fac04c85f7065e1af4716c431008138ae5208403142538a62658b8c9c4f039c32c4e2585220a6c1024e23852e2bb2710c8850cb2387e1da80e7073938761908b1b1222022a70dcb790db924e60798939047d386654887d9151d385e30d85248573207440d82b91b0d385612487809c270edc6f6c16d08c136ee6dd8da91bda298a708c157091d383e00982089c171dc42aa87769c13004c27e4ded94ca272c530835510aa296c0db8e05076a0edc1e083bf145e37b434c86971c0e223456b840108360e545008ac516122bac49e8e0914ba383452f87af110a19e47058af89c1b1e742d8881a9c17204416e82c9091e122c102836f03ba06345ef83349c131c3c3c987709c0f272c42a8a5b1bd706dc3868c610fea37aa6f6c35510aa296c70283bf0782223c20e841b1bd904461758409076e0442702c1b7196d380e0db872a9c031f7c551411186060e7422f8cfd08c2011c08882b700ca24246474dff986e29726fec599197d36ee4f38dbb14b137e63ef8a869b7729946fc8dbb1bf71a3452b4de786aa37461758dd09b77272c1aa8a5714c6223c445841d08361f5442a8a5b036e32dc6dd83b507820efc1cb8a5d1bce1e243d7872714be211c3f28645158a19845754de78efe379c4424df99bea298a6fbc7df15ad37d64278a609be7176c46e4df18812223a6f7c1e51b21379e2938de69bdb06dc3868c61172a37ae3948ac50abe2baa6f4c7ab005226526ddc1b70e1e0d543938dbb196d379e32f86469bcb02642fb4de38e3637862ec884c9bbf05dc3724ddd83c607845644ddb8cc216b436e4dd982ce123a6ebc2c308bd37561b78dd381320cba6e8c3bf1b9f06cc1804dcd8bb617640768ac89b970b0c40f4dc9953216cc5254dc78c02290a6e2c4190641370e2e9884c9b831c545474dbf8572207a6dec7e9151d36ee447888b0fde1e4c3ca83c11b73107420d8aec9b6f019446f890a9b6b1e2439340ef81de2b926d9c90911e136c61a98cb69b5f0bac4264dad911e29926cfcd9f01e136ae09f804d022203c26d4c84f14c524464888c8e9b4f05dc6d2c8e3124127ae4f5868913d1368e52c8da194ae1a2452a4d9f922e2b126cec5d30bd9366e6cd835b06a227026cdc9c706aa278a6ccc88f1b2f10245174d959b2a0d241aa89de9b2b270419f89c29b27321c5004999876e) (ReplayFast.packedGroup 6 0x393c2508e051cba29841a989869cbb0e4c43483f71192298472e898786aa31fc0ef83c310de379c3698e7b135e186452a8a43130e3ae47594e7b8c4626ba72ec3c310de1e246f386d31d5617243a5883b0faa3ae44454e05877e0f0c7028b2f14c1381652d8e051d7a393c1c983bf10d212841fb88c90832100472e80211cf53a6e0c480e49cf70fdc50089af06de062424880e504fa04cc1fe4e5d9d7a393c1c9886907ee23242e48a01135e0dbc0c484910e1609f409b83fc9c0b381453046a18d422e52702ce4f07260efc43484a107ee1b4c75580ad003a3af47548e4e89430efc75e8e4f09423a6a597c3551c090d4e1e183531cf512862048a2f083210044648e5d07860bac369835314c2379c75c8b2f0c2a31fc4378bfd1666222c52a8987035a128275fc5d512d93a6e2048a2f077e21a475e8e4f10b6232420c84010da629845008e5d1d3600747548eab9bce2cba754c8c90b921d2c2928737097e211416e8031030e3adc3854e7b9c0a296a72eceab14012f4e2e08bd29bf7184c3048a70965f0d4c5308a430c263ae44458c7f1cba37ec75a43bf9b5202d675e8e4f016a2cbc5318a61076a0d541df4dff8d42222a597ca63117a10242008855145e296c0db8dff110a1bdc5974dff8f121ebc6ff4b2f891e0b7466e4b298b8e1c2a1cbc2dd091d02d653084091d7a393c1aa80b50d0e298c5178b2916e20e5c1dfce0519fd0e5e53188bd06aa102420c840105d60ed41e083bf072e215452d81b7060a0184442867314ae1a847378db91c661c9c2af8728816b0d5475e8e4f016a3814760492185ba2102250c60b0ba617b42f584a10b1639ba05ac401083210241da80b5072f298c4d78a01145e22f474d40b5872a0e5c1df83c1083a0bac05a8b951cde36e473d88470bb617644b681ad1bba068205ac409072602d45318a2f14ae295445e82ff8d563aa205ac88b077e0f041da83550812106c20e881105d61b4c3058ebf1cde23cc01c8921128605ec16480b51cae0bfc5974ec19af6296a597c2050e7a2cbc6ee40b5860a02d40d684a09d7f222c3f78a6314ae297445e86730f5e221275ec6371395335e1cd88cd832e098411f419b833606f231bc8cd19ae18da75dc297158938e61a989ae9b771234150827d05c518de4668e9d14be29841e182eb06aa31fc4378e8d06023ab43d0878d035a2d2c0ef82eb07862b1c6dd89010c6e38e23b4c39b0ed2223275ccc7f078621bc2b0835503be36e435089869d6f197c63f4eb58cce19a46dc4eb38ba63ac63038bf89c0f140425284c2931f263c35448cd9b5223326ebc1b7192d374626a8a42919b23344e54d978d6e34c63598040919b365c69888cd14be298c7278c9514c200846e888550fbe223456b8dd70d420d5456b888d14b6375c52b8e0516f219cc1da8e0710353abe0db82069d5b106c701c7e71119374642a86a50d4e380c1aa888d08022b5c52d8a011c0a37441da8eab935e3a6e0c4836f0919381e3c488849c07379c1aa8a5b1c0a0f047034dd794aa296c5008dd1135e314e0c4861918a5365e74d8d971546375c51f4d31919a3a7452f8a6114c6393c7018d309d532ca43398e990cb20604083805b16e534c63438cff14aa18546984e038d4e1a9434e8e029d4f1f644464ea591ce005a701c3551bce215452b8a5b0ce638141da83c1110a381c3c4888d1c06206c2ab8db89d47082c103828d05913a7664a8a5e9d3319cc35587049d2f16d4014897e9ba30d4c5fe82eb1ba239bc74b8db8919b393c74c8e9d11993a8630c8de48113181c0444dd78812375a74fcb790b1213ea74dc355069a28f26cbce9b1b2e2d2a6ebc3b71bad3a7642a8a2f1332296a74dcaa106aa28ec1db8e0510aa2a4274cc8c114c53a5e0db879d060a1c9c0308e329d2b1d0442385ea9d273a347478ac71d2319ac3d0886c9d1f19b41e388709d1b0f14745c7a310dd3a26137886e9d0f1e644374e4f9c9e279a5d9c4cb17653a1630e8de49cc71c640f087429cb3129c2b284c299ef347457581b519ed395647588f09c9f02345324e478dba050c3724e418b62157c40d44cd899a3a12046c08d14b136ee47a893b07860bac723408d9396393c0468dbb1cc6395444786930d0e390419d8e589cab223c1a98e549cc7102451788c519af0f0c4378cd714bd391e5998e471cc53a162ea85ea9d070afc3d1881c9cef1e8440d4e63873e06b411f4e4f9b520232722c5b3103d38be3bf887d0ca9388e2cb854a930339dc32a408d811a2982088c90900c90236088808d13a20d544c083550c6238ba046c08d139f0d544e5408d822239144e78631011a223c5b58699176a388a722c1111c9e398c7224e81920208fa73ec6651cf9369636f86dd027e05dc2d88da49cff0edc67e4e7d81d2191273dc6450aa6192a73cc5310c9539de0ae865a9cdb05dc47989209c6f1b8c2ac86de9bf7004c73644a180f625b42ea884d094217aa5f7c5270efd1b560fa832c890716cc24141df85d6077a088ca591b7604446fd8e76822336ec71b81111ced077e1e08bee8223272c36a86970d32077c1a98a6314c2379c0888a2f17fa22fc52f8b4b111239bc40d8e738ac22baa0efc6930d2e1a64343865f05d6298c53089af14aa0d546f381110caa196451780e7117e297c7398a0108322b5c6c88b1b07421f640ef8ac5125a))) (q (ReplayFast.packedGroup 6 0x18418250299c0640a283bc79715d941d621f832ca0e702641b48330a0e31f5c40d506f8016041a836c697172908161368269040941ae03b90698c063dea833c1a503a94196473801704112cde59b851ca0c7242c032506184a61e0282fc077169141760f8832ca0b7002403a50598f36318282bc65307590a3e2308465051e0b1a82ac7f9116e414e217889ea0a30034263504f898e1492826c2e90645412e4568448a0930f3c43750478e2606543935045886a2fb2821c7f5111a0a6481850418b561f9440d4ec5878a3b1247ec8fd128540fe3868724a07b02947d54edb9dc23b6c291503b84d609c423250398ac2156c372503784d20b1a81ac6992067104c44750318e1a1d0a817c79f158d40b63868c54a0571a345dc50298fce207a813c11d08c140961e682e90605408e2e9869d17f14086334866715d5407e0048106a03b223c80dc14b0bd940661a283249f7f0aec7df50178f460b0440e50078c8621b42939006a02b100464f5013834e0eca808c7e7083e2232807c07f0d4e17b271ec58d1c79403642c875ca0171044804c7f51119401e3c4877ea00b0ef443750038afe163440d50018a8e195240cc8190dc53ffe135845e84330cd410c832e9ffb04141d84ffb8f221c9a7fcc7a510d93fde333886c9feb25ec2db4ff3820a196a7f8c0e501c6015c0554fef8a463b6c29247b7807224c40f644bd8f6e12f43bf859f09553fb62148fed024e2b627f6c859005610a41b28311065a0eac1d681a7024a075410684889fd70ef44fd4fe985be20f27f3c78b0edd3f964fd8a2b1962288a7d5cfab06613f8e12987849fc30f8c1f280309fbf110440288a69c070a3c7014fdd90da21c43d083c7158d3bae74a85eb0be21fcc42385d50bae3baa7edc6c1020219627ecc575026e00c26f9c5d91be53f5e09281089b3f192c3218147022e367a7eac7a518493f4e1e183d3084624345634fd1887222827e7c437113d3f3645f82df10893f2e43886d708c10a464468b6b1ede0a445624fc98b9223243854fc7805226543d44fc58e423b427e1c2e906720c7a7e0cdef14353efe1608aec9f7b04a40834fbb8d1a321a7dcc69d11153ede096848e9f6b04c40c64fb3867e31aa702c57f1c0938963538413112121d61e6887492fb1c347d8897d1c4a3eca7d7c5ef0b1217b24becb2d12fa3eba7d9cddd158a08141358aea9c4b078c71287429f6306d47d7c1af15c93eb60d882ed06093eae7b3832e9f530dd47d3c75510cd3e96454889e9f4705640524fa18d3a30f27cfc3c903720c227cec4d50ba61a242f54f9b83ba3e6603b83349e6f1abc79b4f9787a23e5633488709f271a8c4474f9181420cd27c7c7f9113d3d067a081f69f1b06042484f8b886a3aaa7a0c2af1e813e262468489106e232a7c2c5d31f093e1e3f4888c8e2312bc38887289f0b1a742f64f8391ce00527c0c43f113d3dfe34e888e9efb22a44504f7b8ba61a242f64f798a8a1fec3bf4f778d0e22827bac6551ee716843bf4f7190061b0c4534f6f8282050c4474f6d914e209c4504f6b86de02645c24f69813218645b94f67855a07da7b2c36f031212227b1c32d066a02641c84f5f916e3d7a7b0c65f10d93d7e21a889e9eb70a647ad4f5d833e06541804f5b851a117a7acc57d0b713d5e372857f0b6d206640c84649eab194c3c14dcf8792373a7a9c44107553d461e483011e9f099c22f4f4d879605cc2304f4b8ff2234a7a4c25107653d1e72a80149e8b249c0de4f438b121d027a0c2a70f013cfe15884509e7b094422083b29e770f3422f4f3985d20ce420680870641392e0d98e4a9e6f22d444e4f35911e2dac4c74e3f918a38fa799c7ef16113cc62108321029a223a797c55d10d93cb602380f09d170f4c7454f2b88423ca603e83209e4f0abc0fe49518d1a223c322840101ce0eb21ecc3d911c625425e8c8bf17a13c960ef85611cb53a6e3128e9a8b0f161c791c4990a5d349e1e18d269e431c3c4264f1f810e17b278ec8e312a20f5a78dc1030cba1df41d94f198e4e0c043c483b511093c5e1f083aa9e2b10bc4504f1385e22cea788c3db07553c3e15282e29c27101c70948d7883a235a786c8ad17d13c2e231811b08bd3c26455889c9e0f18742fb4f058fca1a5c4454f038d5e2282780c3c310dd3bfe0f9843106653bf60dc83c906013bee20f8b1b11193be60db87269def1ae45894ef58e221c4c46a4ef385860812778c7df10393bbe3d7877e9ddb10bc45988a09dd71d1403f8ddc9dd3056432c4ee782b6112261bc1b9186d1ee63dc87b700613b960f287170646021446e4ee3805a00ac3e84ee18ea6149276fc4d909b62b2276ec5c90a453b6e25284ec9db3172438546058c0a1a446734ed7875a09dc1d942938526067411e4cf78b6a33dc4bd4ed590de21b41e883cf0ab23a5a769c7271da321241804ecf82ae062a766c43f07553b2e2a884b49d93196432e81370ace00c2763c3d31d8b1e9c4374ec38e260bb442644f18e1a1f7c27887409d67347425a44f18fbe222c2c484f1111a3acc0a7870d0f36206c58488e512f225bc3928589092e155c26e86930b693ae65758e5c89e31f7c386879b103613c43924eb385322e22755c8b916dd3aa60ac80a29cbb1624702c14f15892ba619082990645261e03082ef0605128654f83bf8e2a2ba21a9c3bf1d7a) (q (ReplayFast.packedGroup 6 0x158c25551d9807600f44054bd58b922f528ebc5d30d12180c2f551d583960c427a3c17302ea3d1a213c95b084d03be07480eea3a70fe428f4b698d922da28e8c8b7113d473e0488390a39b111c35d88a6a39705741d9811904ee095a8e4c91501e1471e04c836f066547164008fa4a3870f0c45d51c183e60cd28dfc447008146f635c8f08a3770b4c11551b7a3521b248db51b9888e026c19a51b796d246a27c8c4471f2146d61e68460a3670dcc01080dca36302842198334a35f10a41d651ad854621028d5c5a102c62c7a8d4c09f0bf938b62198e2ca34f210c41d827f05c1469649388f0a347151c89151a1825e062a8cfc7ff1d7946761f6818ca337234c450519996be0e748cbc65f1c4d3d6627c8f5909f946560d583b50621464e40188a6a3230d9c85340b786be004c05b518f86be004c103518d84f60b8a8c5c8d31139462621f88a6a22f1ac488b51878ffa0b5441f518585420b8a799c7f11e65460e1b78b84a30310e444f517f999a227c8bec7ff008145ee41b882f050d0fae1f683eb006145e632c865501fa3cee29f80309ce7103c39e888c85230f3479d846115a62fcc1358291023a39ca8bbc37706ea00728bac3e70bd145ce4558b6ea2e345c44d58345134d45c61ae834b13f93b3e3858ecf0e0140860bf8447012a05927e0ca031f82273275acead20423ad47eec7e51bfd3ad620e8e8d1d6a2c247ee50219d5a3a344478b6b0d462c2456290211fb945be00e851ca2db100c89e516b849e01028b4c1f10ec5459e41a8704a2cb0f7c1ee8030a2c70fa41f38030a2c310a41964fff84e23ffa7a7c26d1e9d457e12383aaa2bb1ff4020515b8efe1e1415588f8a2b309c478e515787560eb48aac24b22a703f4018515183722cb4138830098a30dcc6284c8d8c0e32327fdc70f1ff5453e14081d8a29b0dcc6e9514b869e261a8a4c6c50081451e4b68aeb05da373a8a2c89f1d7a0cd28a1caa5081e28ea8a0cc1b10920c8a89fc1e5140d44f61a28e80a2771c14384856d0b990fee09b83faa2730a141418310a26f241c48f513595be1e02899c5f50bfa187405151318b3644be32e8b490caa44b609590c0a257015c051411982c60462894c70d18bd449e3008bf8a24b103c44851238f0a1dfc1558254a243100c1a28c90a23f0aa412a4fa7870a23147d3511d8b2e12a42a4511b8cea196288cc00d0a86095a88bc53f006219d488ac0f70cb1444e04f8334a1830564860510f82be056c88785fca223058c880510f9cea1972886c40116d9442e07e83b0a213092c3c05107969627ca882c6b321293f4e3ab8fd2a2070d2c4ef510182b6196287fc1e503d206ea87ec3cf0582117a87dc5af096613da87cc1890e113a061de82f116be40147468d91073a0e6c2b081170f1a2b1c7ad819d1d013cb6324864302923cb287bc7ff113943d63ab8844a1e708dc14342d185a22102878c1dd206143be21c90ed886e0102875c2dd092543a643f892119b9439e5a78884a1cb057c02e4edb9db6088c00e50e38b1e3992870c37121b9437e27889f2a1bb05840b1832e8ddf1bbc0c384d11081436e0f98bec80a7014c07850d98996421286bcac7120208f286ad0d113f1434e3f48b8ca1a31fa44f850cf90a6279a866c7e92059432e3a985c90c4238fc3808387070a0074864cee10a4612945f150c78ea6188428d50bf93c20bc44ef50bd8ace152a85aca25144241644e250b3944206dc4e24b658cba1954095810690c7214442788530bea17dc846885f217a42a485790b30b2e39d4254852516ca229c0af8b7f2116010415482a310c6024c00d800f0352076c0178283217e152a431c5f50952165c2fb908d10c6217c428884f10a642d400e8ea9001208b432c81d90ace430e015868496cb213c42885f50bee423485e90b30952165c4598da910a6225c861803b02b2202c32c877d0cbe0ecc43690c716ca27ca863c85118fe4316512879b1441430e02088050556152c016802f0ace0ffc32c83ab2183016c083508d9142423444e50bd9b52214442988b3216e42f285fc8a70f02057c1548040a17b21b485e879b13de2fcc51b50bd93e62fcc51d50bb8f36297a85cc8a705521e1a85bc6fd14b142d6020800f0146422c36a50b38caa197c4598da910a6319c52f879b13ce21d451750b1849a0eaa857d0ab0cba195409590ad8ada1a12855c58f0ac6173a854c3f90cba195409585710d09429e0f9832c825b063c0c8812d00360382680c2511a0142960b08ebca147111484d50a18872110c51f83b71451427e363909d9006227284dc805113d4266158880aa12f1b1c84ac4e30be9424e27690918a42148c2b584c6a11f22c45b786170d6a17dc44e85f5211b057c593508b888e42262228040a10f006c11a4fd3803608ca75ec2af008130de05085f6816b0bec05a4809879a3af21a9c2fb06a518de0ff86368a6b221c29a408d85f60232403c795186d1a06403803f101119fe33f802d0d0102d644380b49d7b0f547e9435383fe0d4a31bc8870c6d14d617d8ebc811b221c04644bd8a6a12f27f3c70f1fcd373e1a68dce9ae716846b950858e2a30c277fc36d1dfd3b2e24c8eca9c630a9c7184ea980b63aa27d1c05b1f45420e1b284350659420620c8d90a0ff0f34635c33918d530360b68c0ca0fb3a3c6dc507b86020c241778064a0f3) (ReplayFast.packedGroup 6 0x2c02953c00b0a8e4a9a960c67500614a3695f928d10d94afe63f92bd93e62fc44f852bb94ca3e1c52e52a1807a4a8295cca1b010226a295bc2b111394ad67278a1888df11bc2388708a56706a400752a99432299429a89e6a1f322e487c44c18982112c954864d253e058c5f1800d1ae60102958c3c3077a278a957ca29142237bc4ed52ad94422d7c51b51ad856246b2859ce4f1446288451490b31ff54a8601f8452a4b728a45088a3f0682276a920c03d02b632fc32e44c1889612b41fc924317c6002c26092410cba496c0b18af92542010422785a1241a4aae16e9276a5430ac4151920d10f2210292dc16315f21b0c02082a90546370444182870356496a920c44b17c6490c1fc8401095a4a8492092a8a4b3370492c52a988960fe45f1800b254f130432e52a58e6a21b2950c00b0982197c32e81631132226c36180410546370442092598e6a21b460944c18256056c083444b8e624a8422584c107f249647f98655254a354c3bf52a585622b0400752a18e624a82598cb3100814a8622584c125414a8e504834b136d4a861fc9259253e01046b98654a53f0ac43bf444b8e62112a93ecb0724fa195294ec0410b323fca94dca9d142232c44ed529994ba22ec52f52978bfa17d430f8ea89fcb3f944e252959486181c52a5293a182195a948c88d14562a7c55291c313f14a3e50d853513d14a36511878d14494a2e54f878d15494a2652e8a551486342c52f5287946228b46858a3a989f0bac627528581ba0ca407252839c9e28aa940cf87147149fe01f8448a4fb129c00750b3a166278293dc6bd0081483e4f090b3241d49d602d80a4a423143c2b585ca88cf10046d6444b889610042339211241149be32d9245820a003a225c44b07f2100422092110ca92aee55d8a0f067228f255dcab1157548463438dac88d328bc1a28a0088970fe492c9243095a112c9088467089e010432a85a1241a22fc93b84691109119e1fc925908cd48461fc9259080212b490892410ca948461fc846795b60102225d24324220fe4260803f00760ac415682a30cb619544d085110a2649bc93a844b086249dc92286cf109e119a922c8c1110a11ac38544678eba491442b8885229e119c115524588e211dc9225277917e2102225c03b07f2130432d926f0caa49d422589a10a220a8c158803f248648442569277241949e609490c0a4ef495c4208757117a370436785f906524304015812903aa0c444f38e4f144242cc3945275807610dc44c906f910a215c66d812920de131a937c3f90caa49bc939c4ad2419495e02c9256a4e337046a5526f85460ac492184ad24de2102922c5f900b64914754526f880222649205245a4ae03926a5cc131a964912934cd4b10dd268626284c900162682921c50f0ad61322908c501094a13126b5ca37079a27ba57aca9713f227746b58c608e6b352c9348a9489834844006924315ea1cd458a926f0082040c0b18657197e14fc12984c10f021d2c406526f855a49b612681a8a4d7110c0204af5a486484425683f915ea1952934ca9d0f162a8a57ac163008209345bf8fe315ea4972933d08514b9490e3989242a4cb223c44687df2445498e15882a90f0149864ee8aa913f20d544ee8b011425490e00684c707f200b4921525f9192210291ad235155149766e0925b8e52296a921d24324b3058c0ad8656a48700249215257824e041a92aca171436288c6858a24a4a7393c5145251956e293c53886011511493e1758ba2a4231cc4908524d8e2a1d0a925caa3153a276c50887d724931c5462a513fa27e27428c5c4352315491e6148a5ca48b1c9452d5211a42200f41fc8009001a131c0169243820e196a920c687247f223c6b0523d951e29ac52484d5210948ee3948d5f13e206dc4ea510da21a358291cc401111d48de91a8d9b246e3e1c54e5237911a36f46af8a39052227c291acf87153535866b08aaaa46736f4446522d911a1ca46de5211a422003491692318ea61d24262522d8e62484400684ad098e0fe4262802f0ad61d5c9165229a4522aaa916cfe31b8200fc200865b0caa0ea434386ad0d86168491681a90356223c3948a96a45b370420081dd03f610a4915885713ce48b49188c29151d48c6448922f8fd2317c4ea522d93ba317c54b522b85c2233c420522993ba2a5c6b58ef913f1488652892211545434e5268c951ac129365528a99152229bc52690d2a44f2aac5398693151548962789213a42629aa911caa514de1a4c543522194e6342c54e521f954a30a454c4a4d89aa2932609caa3153a304c54a4dc18e1a370290ecaab243730a454e52118e62484290ccfe30d02168a90bca710d262a2290ac70f1df1484625683f92421484e3498a82a4233f8c906520f8e1e1ca2906ca5b14ba305452f520b9bae272a904c3f90ca92b3656681a8a40f27a44f989f11a16279266cc9ff141a282c66c8a06a40b0d44901c2e9160148065698a2ea3ff0fa401851fd8aea1dfa8fdc03123f314fc6ba51f78f021ec426891f59fc2442a8f9c15f02b20eca8f8c2ad08a147be0ac805b01550d36016802f07f9081e0db834d040d47b646490f8a3d7105420b8ac4829b053405c51e983c61fb43a14b2991922ca28f3c56b0ae21c2a8f2c79b0e4d478e16991e1886212428efc84110760a7c139874d05c1477625c851f23b7))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc423c885721a63fcc256800f1fc649c29c5c1dd248d4e268218aeca19b272c52e90cd140149b69368040a70f1fe48fd52258efe4c4c40650d38e620fe26a8c03f1aa129366b09221149a4894869538389e2288262cd3131eea3162949d2930bed11e69c1884f08f142d685a89e0a70b274c51b834114114e0e23c8731098a1d4c3ac88532703296c531937f94be272c82c89e69e0722c478144798e6211e29bec7e316114dee4e5834114014de61ad89caa6ef291c5348bb115094dd696b8d410b3e139a9b9c87126e34ac4998d33113c14dbe438886d19a61e345128b5f14754db63558654a6d7326c4f15369953e27745298a1314ea1c5499352f19446275493d8a0a931720e424849598fd21c548428c2911160a642c4814f11e6262c4ac86a908462ebc4e4835313c9030619680c1066937ee9788dfb0c1629129b3c11d08c94d9644593638fd229729b0c8bb14194d7e3c6881ca6bb30a4511535b944a14d44f9535980b6003a715ce2b14554d560b09354a6af103c50a5217a42e2aa29aac1590cad4c2e985888a9f13477c3c042259f120894247535387862b5c4ef4f758a8a3dd29a8c2cf050d49ee178834924f54d3e8b59340a69b45ac0d44f738a8a3dca9a5ca1f0d26286a9a4c27d07f949e6355865924f217ea9a3c03d260e1b0432c5345a6861ac49838658a68715143568654a6831e0475e92b2a67f196432d86c3197d4cf61cd814701e50e361c6822a84d7207c135881aa677298499cca550c1626ba99bc39f073a0a5411f533589aa1d1a999c6c508963db2986c04101f64c32998c3cd14294cbe4ff8a0d1416342c501532d8ff2228a995cd9b256221bc438839b0ac2100c4f189c7145a1334726431d82520c72994c2170911361698b92b111763612993c4d518354c965fc89fe9d03286452f8a01145e4c54740532383ea0cd2893ca5514b2449c5215321a49a2a727dbc1331f6d4c7e07d800ea63b0d04507531b8916123c1c18d2ca63346940dd53179476100c5065315a62a28026b2c2f1141d11e66b2847880af015c0074d6597c60fe46b28654a62b100c517447988f249ca97cd2f914c54c4e3bf82ab0f094c4619f8357134d4c3e5108ad714114c369828030a6171f7c5068c87144935965f184c707f200b40178d64a61306fc0d453078076203485f5305900a4c0e1228780a603040400752ff80824bf60f9832d066a0dcc93a52fb914e4bdc32a52f989e2297a97bc59b197d4bd63ab84c4a5e7285420789fa9f4b1fe47d252eb87860e7a93dc4191601483e8b5878088f32f8c23c51c184921e126b2c65b1aca0024891447988f247041fc8980a17f03dc08090bf0061470659591c0a39f0cd419691cf001d482632a90b30cb547061fc877ea17f3854007506f94e62fe45284cc9999242fa261c32d001e07d40204479a4f6112c25684c317c6482426285110a1e1d5c26383f9005a196c86080e702ba470445e870b110a41bc42b83b508f20cbc53289e714c2365490752e188322802907d20f196e33b450481b71385470626184c524f61d5c25688571c9e483a859c15d24ad35fe42b8e4e898749ec97590b30986143c25686b10d5a358434380411afe232416b8c5b108135fe91f8c8925c1130e93d92eb21662f8c343844b095a130c01691c11afd4bc64d88607135947063568cbf0d621d8432d90c123820102859d2eb24f6112c26285110a02143c3ab90b3095a1a1c6bf50b397c6131c1fc865b005a00bc6b290c102ba00242fc86cf007e16840fb922b06660d948594d7f9afe3582558cab11576277a6bfd2ef1afe223a976ca170c1a287a6bfcd7f08324bb2977ca29153a28443f48ad6a5db4bb45104d7f9afe2822976cd5f144535fe5058d7f1ab14bae5f19208a41f28849078a22a5d328842048a36a5cf396426192e58ae21952971ca29081228fa970ca23081228e296fc1b713ed4b7616b8840a5ab28a455389db142228fc1a48403255d4a164008040a4f7112c7b686c50d86496492ed1c5008149662568a6314ba357c52d48f9880628da289d2ad10e22fdc669444b8e62112a260c7df0fd22a62225c4c125aa23e4289844b0ae2197c25684c90ea6213c92c52418d5a168a289c7310a2548b615482a3050d443651c8d538f1a28ea289c4c125aa144c47cc4a70f0a498c56083a90cba058c6a94513a4e64b5425384c1089623e457c8513207b092c3c2451391f213042258af907ce19e4339857109921d5c289851124864b5425284a7001a12b4920903d08564aac02088570b42075c32e83a9221940f61f392dd245a49ec228800d001610f40c7885700ea4a141c8903ca45b100415482a3050e06ac6e0922d14c923e6225857109824b5425384a5248612b447c90a90cba19d408183a9074a00c4573910d03564972886d17b050e46b441585a3008123e626092d5094e129492192dd095a058c886926311f22b0296ec4410886010436187ff0b4549060b19240a5b7365444690d11f0e27549018a0aa4c3284c4fc82e924c149ee93d845102be058c2fd527b887a49ec2fa52d98d7e4b5c593889c91f71b0c40188faa5af1afc2fa52d588964b4e3988be2a5a3498c12587810f0a151440652cf871e124a966ca0b0f1a2832965c78d25931f5c62244c18e621302947d28f14e94b1e63f89e6a58b2d7c51752c38692) (q (ReplayFast.packedGroup 6 0x1e5c4388f870fd2222c35389cb1a2e279c8f48808994b4bd49b487e92735144642c874b0ce219d4018865f194a39d497a8d0908021442684cd4b1a1221c26a5c65d020a091c121800f09ca11e2652c6710cea00c43a682d10bea17f437a86f30c3232940af91ad08a2010404f832b0e664e94567800e994b0e4432f8ed7020a1944754832d0956003c6258d0c8a233e1c4fc8bf3148111e602081030cb9112e56b8a0085a31444427847905a214442258ca50e620fe423c8571098e0b44288865d0cf2002c2568d4b020e00f46a792252419353e39884790ae214446a5867309921d5c9174d4b8e620fe423c857105a2144432e8af92486381c22583e7207a040c6a5875d0d02168c02082cd1fe5352e39883f908f215c42888af9207a1324256875710ae370452d923b0e51144639884790ae2131c00584c90a22490c1fc82d10cbe42a432e86751a96496408381510e1222e49cf4d4b88f215c439884c705a242a433a83f90cba002c26485112486197c2569259020e00f40a887091a96353c9124d4b9b82352c464939ea4b311e42b8873107f20b448548675006240f492c5233a19a48ca9d6ca3d079a27d28afd15f03ed35b66b68e2a872f19d437b86f5072e00c29d1c9cd14da492450153a190e2298a9cfca63258b4b1450c535194b216cc521533f96de1bd496b53338df2123a6a9c87110da4af497a83cd1aa54ca64e581e514014bd64f88bf314714b4e46482dd22ca123c2458189071d487e4f48bf314614846926874709aa292a560c7f9158131b616e9165050d22564e58a01094f079492343afa2ca0eba168c2d1109e487a168c89524221afc23c921f094e0b4433986870cbe12b490684bb14c2297c72c8a8d18da294a908c2d1112a12b490682d1112a129c25d9288a2bf0a9c8af42d185a211e490f867315f2193c2b8844b25a50b4623c921f0ce62be436186c511524844020880105a14b4e39884c90eae3b5c917c8572569371e5318a5f17e22972586ca8514162c346e3521f912a487a683ca8b147e31344de4895894e11e43268ac11ee64c4c3ea80410d8a341a253d2d308f311e42538895109e48ba973c6bd0d82010296fc6ad0d620102943d287147148c61d5829f0915459e16b848e912b11e425388950ca936f61b6932917d926868b38702912b11e4253800b112a48c432d8981098a3ef4442873110ae12b44c0865b1342483434388a91b7949f61a48a00a4df290c3068a589813280460489ae91f323e45104c1385ae010244ac479094e196c07e92310e6226042258c130d8601048e2875b0eba12e401883e7059a221444a8ff2a477279c0db89ca9b7b1d5c6de523188f2129c917c4c5243f1cc492c515f85420a1a869c8cb263542c61ee824326a1415e0f982b29fe7090c9d0828695732ae41a28349138d37f613983aa982711e425384c5243d293612183aa90bf164c2d088408a1f222c3f48a391772282a262c9811eea4c4c020447988f2434c32a44798a1e213c23c8a4d20ae37f44c0850f2666112c9cf8c130d8601046b0873110be4e8c14084c50eb2076a6b0c8af1999304e82b8687095a48bc3988e591ac1293682b850f08f24ccc225884f149a49f48af9152949b37f47f98981149a1b0c00790b1008129366fe8981095a48c49cf83ab049a010435e86ad0e6229346e08759182648ec52d505788f2415c9378b070caa19648bc8103050215149a7800ea4df112c23c92f521a649ba917d2310a1d415e23c844b20ae4b7c32a5057889611e46b1905724dd143e2878479089648bc973925d0aca48da97acfe30ca64e52973c50f08f2112c6b1850f08f2112c93792df8aca455a91bd25d0ca64e541d9824b04a200c4099800f246e4a72939d0572449497632d83a70f0948de0b0805ca45f143c23c91790496196408186550a8a112c1d58b070502003c6c48d790081143e939873125ea143a914c173051d143e91486870a1e1cc499984ad1b7b29946e0888b1b7a48bc8685229a4e6143c23c93ad0e623704999844b095a4b9c8a98757048e0eac1f3828107ba48a492e923703ba4e9292ecdc11b7a48ec96f8728a46f3704914923711121d0a72cc4c11115143e9d6873108f2112c99f810324e6143c3ab8e5915b60104400824d03de0b54159450fa4e611e499f8103275a1cc4999844b0ec2143c9d786c324ba4cfc07e8afb049a0eac96e83ff005e131a96ec801116e4b729d7c44b25f549ce3989272a75b11e493e939f9bfa49ba90fc68722d34d9453251538caa19642b291528943091c9d283ab03ba45a41da83dd27524e7c90f8c9509414e7e558939f0982223492693ab9416103c51c539f93f22a7c555939f24994ea654d8aa111762a9a75fcac50bae3afa9d3c33b18114e9612381a8a747228444f86c31af2202a9d0c21305654b7e96f89daa73f4e7c552939714814e7e3ec8889273b0a4451d5143a2862832477c8c911dd4e6e5d89399945a30044ff471b91762fc43c68123103a1dc43b982690e3630e29cbc3cd11754e5612983b2a467282451b840f24654cce969873108f2434c99993949b7b36f4445539590ae12b47f9800f1fc6358432a93938d0e4d929c8ca85271b30b453641f5808207d493653338e62112c23c90d310ae3fcc9c6800f1fc62b6c9998041049a0eac52d83b514ba4e3e60c8a62a71b) (ReplayFast.packedGroup 6 0x336439988592406110421f844303f645f402090d30d862b32901c2d11eda1b0c3629273240601049368ccd049a343445b83b301fa0ffa901c6c30d7e13ac362928b240622dc6668040a4071abc35f868707fe03f41d98257054e491c19a807714aa494490185f0a48f4ca4923528b875a041432984ab001d49ce35f86c309d63b5c08286530956003c12381a903ba491e52e92378e2a1d14901cdd114a945f694e8b06a1a7353c0204d6990020b5c1594d4f9a9e2b6a66cc74d018e197c42c8cd924c2434c45b8ce91ad2100421f89e7194a2aec5f989c7240627f2869d261199a3d948698ce9085e45247b650d39eca2c546b44f658d8643da6b4c3ad0c9e3db266ccff30d5e22d47b6889d199a110c8be4c6d8ffe2102063c855018d089621e843b0081031e16880c7044a35a45ee800f19b231b26b4cfe304a62c3429f85450f02071c018880d01fa498c9ca4cd99ee633649318d5382c6010266ccf73244a151c326853f246e49ca636c10526d22c1c32e92d124c614fc2a28031248e01025eec54709561dfc2cf9224961b3f8c12981a90a8a1e04157880c95a3151c0074225818e0e4c1128aab15a221644fc4ad1953e2a943eb871525162fc445d8e8b1ad21dc4091855311ea24ec14983be844b2164112453b820a31b458344a189c212aa112c0c709824b4c3e5822514c10e9e32c865501fa14ec01842258e6612845688751018e130434082d124ba03f4081803117ba08940d481dd03de010429b86550ada168c2658746844b03f401881030d0209341d381a7008214dc32a865f24c215b493789e70b46132c112908515390896260888d1196354c438886d17e62fb411283d507a63364696841f015a42145864bdd81fa4da45ee83ab014e0ffa5eec0fd0062095c1d3800f053e14ec32a84ab0cbe498426590d31aa62a746398aa289432b443a880c705a207342508ed7020a040c7b283b5074e0f7413e8bdd001e298c260937703e601042a08c810ca92f76260868105664e4c9bb8219065a010400783730a822f740525377911a450c45d93aa9ecb3b5c0818105075608dc121827327264ddc10c8041001e150432a84ab0cbe3fcc6a592751eca354a9c9ca9d15462944020800f1a1615045ee8a72a6ef029c9bb47738f1a2fc43b993918cbe4e2e2938654a6ef1304446914327561c543c68770a6d304145838ed7075a197493081370ace1a12568c0c715a24b4e3438e5895a3031c9698ad125eb040c92eced724b94b4e26087ca95a31ccc568522ba4c21452568c0c715a148661ee8d0d27492b463b184c105a21f2c568925d01fa00c4915921924da07d4686924b076a4a6290cc4c10b7614dc2bb921924c2132c2719085272148ae26087cb2456497676483aca457041407e800f006214ec90fc6552437197c6e34ad189821f2c3b1868105a22b4412183ab076a09f415981dd2435145638385150e092b4626087cb1dae0414568824703520eac0ee83b524374a6490d4ad180822b4400740c794ca487c063874b0e9a1a1c969824b25ea1ac408c8a63076a48447bc88711116197c3ea925d23f614fc1ef85cb24554bd67bc92dba4220102969c7810faa2dda923c15f248d4b3e09b83b0a43f216490f5247826a017290fc0c724223de492380410206196432e853f14c6197c0818871076a455c1d8840113ce10b4125888f17e6487c930869314694b069309178a503139c2fa5267a4c61baa930c6712581491e3a59246a4b318648f65247a3be3de490880410206197473a85f5245f17f404b862ea423498c8b351df9ef2477c2009263111a01043ea815f0efe481673a85fca3bf459c02081031e36446c76b91faa2cf1ff468040c7818e2992861c42b22cd031e9c980c69d0f0f4c7434e7387a621c244acb09127a0b22063c74b018e39cc44a8a64919f06b417681e103412256063874b0e9a22544674f638a82010244ac895085237543178f630be93fce01790c29ec7132c93348cf8e96031c4678e7394ca29549b18c2d26ed233e063874b0e9a233c32a8e7510b217f42fa862f013229947398a9b147a30045074e739fe6381c9d548cf818e1d3442c8a65119e39cc7b1840114c23fce6cd8ff29ec733a41d683ab02561a14017856d23be0aac12b8d0d1ec539ce32f929b25ea381e9948c2898db19742b38fe1072f0eb41d882a904ad031e1cb874b0e9a031c70388ef0b8e196407e8c6d0061381e06383970e961d34703885926da39d432c84550da618c42fe8ea914ca0c4c52e895992b23e1a703c61903122682525c9210061031e1cb874b0e9a381c42c92bb080229945308a4b27160cb419a8391019e031c4d04a4b9b363fcc2878889274648449cd8a4b141628e47398bae9fe74a0444690d11f0e0a4454e4e0790b20e5c32c81030e964db473a8b070e9a17f42fa86190722028c3998d0903ba0cb41d4843b035201046a7c541001d34269238a64994b276c5538a3f142248144fb451185020ffa1cbc6710cea00c43a68511072e31b642c8c6d080210a491a92db24c131b616e88c922ca4b4c2478f6503023b5c1d59275048e09d48af8334872f2164338867500621d2c3a683970bea39d46a5873318d90e5e338867500620b744649165072e1bdc30c8429259d20261a492028a23298c3a6874b0cbe144442c921f25ea32941898a6510da))) (q (ReplayFast.packedGroup 6 0x48ac3d98920a45700c40c3922a9cf71ec429f86710aed080e79790431cd61724369870d0d0e13bc3188203246a0d6c1af8a2f135e39ec8f65235911a1f545b585c9246a29543538ac515d6043c2689027145e2324490926126c1409e1e8902710e148d644687d516d61b4c34386310bbe185491a898f249228bc09d8f6f140211842fa83b5077a2dcc27184e11432027c00780410876358a101c70d1112053c8188c551cc61d042c48e5d131e00e468e84d91dbe178c4ad84b5109a2d0c17c82032726108a797c7a51e5e40fa9c9ce6b1d7212d41e88b43274208049b3537795f245e29b5c7af0ce622f42e488850a2a1c0409786230cb219540a8853f169e062a9b0c03126bb14fc2bb52359192172430a92350e021ecc9304ff98cd63fe29a9c02915d625fc56285b71ede1b8a62bc4ad18ae0b429a7caeb0b6e19b40b986e0a0cf09d4833510da21a2972924c1e50e8a2f3c19245858b0a3c8a886d10d00f61d843f492ef2492222c42b934e92631fa481890851f0e30042c48411029e00e46478931167a07b46a1819f10994d3e4ed93079ff6357c5fb8c19210a410c7c3826d0aba048c75c52499b8213bc42b87e92062078c9244d438b12178c6a152f186ca0cb2924c7e914c6357c5fb855d24914bbe03d8a5aa5a7232495fc18917a944368868a5ca55f0f84442529d8c464a6e0a89291824a062a945c5c90c2a1c02886c07b1b82279c52d8631221a272a941c2e9109944363f4888b206242147c38807053216241a98ef9036e4432929c967096949264458741111a397424b8eb2a443488452e52359192172430a86ab124249843804deb8fe637aa910ca5b24763fea8d4c4290755443672e87290f2624b44998497052614bc58b50d197ee4e445904f7389c2003a792c9af0c26290a772ce2d065d3ade2e380309cc30d6c1ae89a280f7215403d4e279432326c5174dc99b921c543b74dc995322a146e4881a9c034dac4f04d5d9c4e493a03dc07b14c9130e6a284c29393197409587b88ee70244007407b90b201ea1cac7170e81031e4e28a23249227ea03dc0c700f60e543a892a88e373804284c5fd0a1217da1cac39500f6031c397871b14321cb43998bdd0ec61dcc20082191c0202a40ff83131aba1dcc200888b13921a1c63f865f0caa3dd432c853f260e4bfa700c09f0142003c9a785451ee62d926aeca51154629cc3ef8e3b1ab91dce446877305d638d24e4c9e5139227a2649c12b0cb91c6e03d8395018e1c6c66492e10ee527263528d5c8ee7223471a8e0107863c043c480b48e37031c50c45af8c0e13546498924872b031c03d92a90ea227242d787510982222c343888d1936100410c8395240e48849438c7f0cbe1964860805b02b23ef40928dbc872b100410c841d08361a1c26086310bbe453404f80a116ca39d42fa862f0da60e5454e8a51131e134c842439588020864050809f257e0e5432f865921823ef40928dbd22190e56780886f13e627c41ca87728b5f13043188a29142e28945118d0b0f1a222c40d92910b6616bc2d4814f0e360a544c749c98c62272426092ef26a62b5c9b08a0a995b279c19f8a00939313045148a17144a288c4fd8d0b0f1a206c44592910b6616a42108913883e263a03dca6510b201ea27cc0fb0cb101ee03d8a60816f23944bf84f8816b0e6c4468237195901ee06380b70f5a3de43a5874d016a286448983130c6201ec4ed89c9138227341e18c7f05d638ec6ae87d50f0208dc554839f111239bc08b8ceb122e05126aec4d5111a2ebc3a3841b083a256638c87b680f701ec3ea8781046e25644f38aa914c52c060d38f4095530f0c175839a92b30d4c4f3407b911a100420e840906a627944f189e909aa181c5d78e3b124a1d1c38b807703ba3774199807b06de2692489caa90faa1e0411b89cb1b2a33244898b010736277c1e192ae922710644ac414d8e323b9205ac6310bbe244c51489db14a227dc92980b506aa1b4c9578f69137a184c009888d111e2dac3fa898f1ede0532489c9130bbe18c450c8e4f0da61aac7b489cb1aba1f543bf85471cea46a42fe80a1241e003a6aec88d06a635744f24de786aa0d7c4d24d5d883610741a989a50c26004c445898f16f2134c27d4bb183c63982489c9131b2a393c3558aa90faa1dfc73a85f50bfa186403b8ea91b8a196475b89de9553223456b89c312b30d4c4ef4913999236542ef89c513f607945808f310646107c03b8d5d0faa1fcc3bf88f30a8e39d448985f916a617f490786ab001e18bc02180ad011513e627c84fb0aae16e205bc859016d05be0b78aec8e5f1cbc16840b7818e1d343a58631016e2aa45159283155627744fc86d306aa31fc7808de71e4902de31880b714522a74929929b0fd21b4c1898958816f02dc4ec89f5144e0d4c91a40b78c624a2c18980b713c227c48688e4f0da6256205bd28b062618c405b8e4f18fe3c043698561176227543f48959993625625d8cde706aa077c72d40b7942e2714511935d0fd23e1c842888b1762132c2c484cf0d0e053c50d85f51bba17fc17785fd167601dc04c804b016e26a2945cfe5251627c44ef8cb113814a2e97887e91f0e2b5c1a989c2818f1cb40635273a2ca46ba3bdc77b0761480e447888b0fbe450a869c4c1111909e61ee82790755336626a93290e892b363a5874d018e) (q (ReplayFast.packedGroup 6 0x1ebc42b92cf111219640738a1913ce0bac6278e21117e28ba2eeca430d0e1c3496786770cf231a42ee88f3911a100450c93b315ae1eae51793031401177657c87af0eca1f542c687f51c2a296434c8af904ba1c3443488110c6223cc47289951432003c021885713ce0bac42685dd095e133c39284f70b5a1eaa981cb4f06da2f42967c7af278e4ddc1f382db04964f347fe800ea3bf1ebc33988bd26862214800865909ce04a42fe91df21814a062ff926f0ce64d0c8009280a58b175c4264e5d823a0a3a5a1ce5d16864d92824c7a70e4e09b44374e5d80f6216c531807b14b639745a18b9520923cbc4478a59143241f6762907ca09339745a182031cf6223c2008f3b1b33366450c4f3b85be0de446483eb091539ee2e390489cbb080c5d48b431116223c3ea8401278a49225d4c7b3276d098661490851f0e0a642c48e5d099e053c647892d126624bc601819d03da1064149879504c21c9a5a1c07b14b62d0c531930714b92d0e03d8a5b168613443d98831105e1e24967810f0d0e2ea45318a1910de21b41e28a590d2e1a6433593889753498438381250cb12d0e03d8a5b14c64b3c96291a30d0e2d0c73d8f3b0cbe28645d4800f27a204ec52c86971d1e19ac4f39043161244567638ac69e7721c44368271260539ee8d182d10d0e39ec930803109f21a1c88a800e96874b14967868704064eec9e78b431753196432a80fb1e752d0e8d1868714b2003c9e88b430cb21954517815b02a214fc1f58ba8a22b44549e8cf792771468e00691a2a79f4b3c32f887104064b149dd886d14320f1c3d2827114b21a5c34c9388a7770b443438e7b24c200c427c868724c240041688e7b00621d5c9dd800f279e209c41487010e0e061431653cf9ef240041688e7b241e42fc88d53bba4c240049b69343222e003c9dcc0410ffa483a977c8c916a14b1696292ee98d3151c2558c691ae94c0e438886d0f4a4ee434b869926060f1c9c453b9943e31fc4f65303a7722782962d2cf0d0e4b141018ff320024eec007865902022cac9818b30a777092470a87d514322b5c50081f126114b1696293bb04054f360df8249050d4eee3439001279a003c12493baa79b19649a1810100822cac98152c580f6197c962885a89fb005427e53cb8706062424953c98a8e2632962c203259e298c0e582db18960a1c1228f7900824b14464818116a14efe50b8b5f14594e4e0808f7900814b3e34392cf0f66298c3c49392a59f01ec9678a5aa77b14fc7f153b9976a4e22967c2030d0e4ee49de91790d0e4f1c967825304a24efc342853f248a19729dfc13501fa19742a2800f21cb4da48728040a59f4b3c9df8684a59f03f496753c78a8e3de49088478a78b00b48fd53c3826a0c429e0c0fd0cb94efe29f8784a3eb47d401853bd9fe64004583824b001e4eee70a93bb26114ee6343807b04064ee442d53bb8faa43c29dcd3b7258139ee2e38e7aa76f0f8c16d824b03960a1a9a9c97b26a54ed6082936916ba0ecc360936b84a201022dbc02915d625fc2db4c3b8fe6136c3a045b7958a16dc61d4203840629829a9cac50b6e05b4370515d8a8e1282886c9e11df227126bfd16522ad260e4c1806496873cbc47390432735080e101807b221a1d845a18d7f0f5e0b448ae51ff8afa1d028aed15d0f5e47fc51788bf169e215c4428e4f15f22864125903d0ca20ec28ffcdf11432223c2008deaa2bb1ebc29f85c50cee15da873c8bf21cd3d5629f85c50aed37ae8ab917523fd35fe3d78673117a17249b5888520921ac43568b4f22ba21043c0829f04fa0b825a1c07b14b6272c7aa8b43040601ec886876114c628bc277881111161f548aa8a5911161fcc7978e6b111e41f450c84010fea35fc4f38bb51bd64d4c2108aaf0c2228046ea89aea69f1b8c915c9790b6d47e68b286eaa2ab00b48fc4f559686080c03d876109de20449b08a6314b2239c7978b95111e104c5628b0912f24d3a5a1d10d00f61d842e4904904064d845a186ab1eaa222c5ca888f0faa298c5178f2f1cd62324525810f1b722bac50c8ac501fa10849398a00949713445254d7f87d635fc56c4f559be24d845318a5514323cbc7358e3b1116223c3ea840108262b14575810f09a200c41258f551dad2d0e03d910d0ec217248248203168628bc62d922a9aff45541d54b439be24d842e4904914c628647978e6b11162e5444787d50802104c5628aeb021e13440188e151dae092c0828ae7001d080e03d910d0ec24bbc101868726d62d0c9da8d7f13894ed63d7937704960f9c7bc92670762040c0204b43a6c21c34343936b10d21d944088a590d2e1a64562895310ae393c4f3923b14323be45a193770abe09743d553b38802102450c917526ed4ec60ba861120721b942ab903ea75f45d457c50498f620b4473d42038406272a473c7a72091080e10192ef00f61d84473834906be4e963438a59140226bc3498e8514a9239e40893a514c639ac79793610d0e13bc52c86930d2e1a6452a8ac516122bac473893d12f219b416485b710e2046c37285ff0c22005c4d782091bca4ca2261c36509c6138471684c2a74b298c9d1ce6b1e5e4d8452c939b8d2e1a645628aeb0cda0f44438539390da197c8bc420380f61d84977870d221a315c1018a62a6c3078c3fa9030a4933f848ab52358ac21c92915c5c91192) (ReplayFast.packedGroup 6 0x7fc05380dd81ba28ba05ac61114b1020e168807b04061d6c12780b500f6080c3ad93cf27c20b4412782ff01062d3c44288c10599020e04180b58a7e0b949ae4083810623444428a5f22c60e32041c08322c602d41c6c7df1c4d02d649f89f281071c341c680830fbe2e3c700888b143236bc05a85e31461020e51d808313e50e365ee93451eea499c02042ff849e01a49e7807b04061d6c3ae838d05fe14fc62c42ff85a20bfc8ae9347169e297c3ef8b771eea19642848d2d1d5201049318dbc85ff23049f18615110a458c17f438d80f6080c3ad82d122ba4f3c1278069071a23444428a5f18b21f7c29f934722c62ddc32c850900b63ef21c6c2d122ba4f8c3558615268a196494891ba849f4f3c1018673049e0b364988a5e849f4f3c57c807b04061d6c3ae85df059a0b64127851914be1f7c053888b171207743ef838d035608ac1b6844b14310e365c785890e1a13bc59687290f3a125c26e8eb312d50b3603493e100f6080c3ad93eb14be1f7c1278519171207745bb8203279e37ac03d875b05a2457433c8af90eba1c6c166838c849f080c12786bd0c9a4892127c20300f61d6c127850d0be9093e03d82030eb64f3c52f86730cee0fd2109cfe7187a149c60f4069840601ec3ae875b279e01a488d824f042602b43ef80a714ba28646448ad72749093e88d807b04061d743ad93cf00d2084c127861d12631f7c28aca59089b30b452a424fa23601ec101875d0eb6006c1278789166d093e127911b00f6080c3ae875b279e01a4109801b05a231648558d2f0a39093e88d807b04061d743ad93cf00d2084c1c1801b27c219dc57c87bd05b22e2412781dd2156173c115859515c61e0a1facb8f049e132c2e785930be90b962dd922484270e0c00d86731182062431185151d321ab43588ff123c60102034c07b04061d743ad80691b8207fc51784ef01bb24c452e406994c24f3c03488810406037488d806905ca01ec3ad875d00364f849e78f7518b242ac29f9163042634a422683f5025e04a40998ec90902240c0b0861d0d9d1136140827d0455084e3ef801b06e6093c226861d142a287c4fd8a1b0d26449206ec069279e220403d82030eb6188c88d806905ca1d7400d93e1279e0b449f191630fbe2c3c1fa81850266039406e837300ee113450a89e1042627ea587c7df0e1a09f41408b89171e0774265822b24f20dcc2268a1513c2286c4fd8c3b09b2103c58793daa237080c52f493f94764f8c8b18083816a2892034c2e5279e080c03488d1110a1e2456f810f14be01ec101875b09de1d740ff870d0fbe1c9c81f881d10362e245c78267051a155c823857d092e2b1c4788aeb11fe25a446a8b09124e24fc0f684dd010606ec1628213881e4f6a034c2e5279e01ec101875b0eba297c10980690f1201ec101875b0c461d7400d8b378fbe206c2d2824f8e1a1f7c62b8b3680d3446c0c2802d0c46006c1688bdd26864d14968806906e61f7c9f3406981c60394020806900ae093c9a052d1a216010288dcadf05a22f749a18c590a7e00c49a282cd050e20361228040842701ec101875d279e4f84172875b0c46006c0d58ae30426087c968802b03b220343c48b2c901b0614072812700561e043c2911b0b36203488b86ab23561b547f852d195be3dd489a87d5101a499c9f442e5a7d6080c9e78af90cf201ec3ad875d003637ac52f87df059a43c4115837327cd0b363de82e5059a44d43c2859b101937ae57c87bd0cee4b446f540b588120edc17580b4a7d7080c9e78af90f7a19e49f0807b0eba2b8c109821f050244d43c287d50b36194440683b127d3498c19693e7889a28629c5d38b1fcd4f96311837f00de061424053e38b864d729f0c857279d4f7e2e7851c926324c464453dd90de21b49eac26d0246157472d53cfa79e29928ddd3d50e0507be0f791baa7b70cfc60253d984a606a29ebd2f914b54f5628285f4a7a726a44d58b5f13794f3e03d8a5b04064be29e2c6710b861c029ddca6f09e229ca98dc3e108564c6c1d653b7909a4ece181930780960192732c8411cca1e0a981c8bf110a124c0c18b70a59f1ec49de4247848e07148bd52ab87360e7c20380f28407080c532515584960ec2708c1631c21442e88580fd21cf0aa41d646ef85ae1ff43774b438f8e0fc44424995a2ca10ac24747ab862207f42eec00900e109861bc81cb0455080e03d8a5b0bba01ec1018dc103fe1eac4ca86310fd2098464449958bba29723d5c2030eae290a2eec5dd16861eac955899511161f548aa87af143237c48738a2ea557222c44787d5080237ac8ba93c49b33458c442499595f2193444587d513191eae2ee8b4304061d5c4ca888f08024b3c32a853f14324ecc64387aa932b4b3c44587d5132a36622eec5dd14c126563398af90cee1ebc4ca45dd80f62d0c10185dd14b54a061b68c69a0ba35140074995a5563de42e54829876e0d4422f45dd8d0e1ebc1688757132a31a42ee88289cf7286c17589e8948b287c17589ec91e729143498a4690531a1c96788f28bbb1a1c41487af05a21d5c2ee869314b120a63d78673117a39ec4428f790cb204a4018827715ee20a43fe91df8e0e38860a8804098d317fc6fd92510ce622f473d89a10e0206140bf88290b8200c402082452269265634392cf2502177c8ef85dd11e7195429f88f30d0e)))) (q (q (ReplayFast.packedGroup 6 0x279c89388070362175c5724cdb880222144f38cdb0b9628bc42082b51051084e57c87c7042539be0348b5b0ec237440eb8e0115f20b6c723ce471431399652a8c991485391e7008af910ae1f1c7b2889d1eda200433b8af90082056c32e854b001a096c441828713ce06ac5fd8a2e9c033d9444e8f6d10462004442885719b619548888f630a9537be35f8a4b1eca3db44008bdd008137ae7b2889d1eda20040ad80409ba3075c59b4dbd900235a6222889e9a5317fc55792d70d7e42342fb4c5985d60d441db8e13109a3d7475f4c1f946e40145104bdd8d7e057c0ad82210cb92d6e0eb806911522cde5318af79432296c52e879112890886284920483af01a43fc81d7105e2bdc1104b318d5e19d457dc1870e0d2bde034849b113a1b0c498422180d2075c417822109a203f479e87f915f6227247dc4411b12003a110c8fb03ae134408780690ff220bc52587af0f12088456e889d0d0e1b143578af70eae2cc44bf88d125a92cc6510870d22192bde92888ff152a28fc5148a5113ee41bc539870d0e4e40fc1a882eb22a217542eb81b109662b9247fc8ff12ff4ac443748ff93c22b4c50a48fb83ae1ebc11088318cbe20c2468d0a3008120c69b98a628eb70f0c5974653a63e041a17fc4e90d86172a13bc02d005e4e1a109caf90cee0b6c2e5884083af01a43fc82ff03ae1d5c10984e90d861b1402082d5108239942e5824504ed13a63fc889c842701a43fc82ff042513162a384c485ff01a411088a910b5093e22082fe84271abc44e41d780d2075c3fc88b7049d075e11080690ff2075c10984e915f23e943c0911127a2447a274c22110b5084e11081d700d24e1c07e806904261b1436187f926d61e02168cf65162a227a13bc02d270d084e0348f6d16b62c520ebc0690ff200ac0eb88a91eca227444f86c504261934442827715ed084e94f804083af01a416887f91c2a075c1fb82131eca227444f86c5245a0102109c06904263fcc16883f70ff238540eb917b048a2bec7b6910116610b4603487f92211088603482d1105e08843fc824e889710dc6b4424f8936227c7b290ec844301a442b824f0ff20b444178a4b0f621ecc26888310f12112c3ab86290eb623445218a6310de0ed4110800d038213a447d889f113a1b145bf934c844323fc5258a55113e227488f86870d8a33ac03b8221032204e4329878684430dfc11080e091ff01b4568920891a31ecc41787f9113e22747b286c50c9a1e1c8b5911e84430884188444b80d2215c12787f905a220bc52587b10f66134441887890ec2234447f897f001a131c5ee92d510de0ed4225801d0c562cda225c06f161e112a5eec89f16ef3d94845444b86220cdc1b492d5113e2864200900508952c3e0d58b2d14b525fe525897f003a18ac58784c7166f147456e84ec92ff25fc587c5470f0e447c44f4a4b8d7e22724bfc06f001e03ec02e809125aa25a650c8945a00a28ba47fc8570ff2197c47f90a3113e3d948df48ff90da4b52468c7b109a21d6e07e92491e7a0bfe2218f6500810b4612780690ff20bfc3ad88b709364f44168875705be2104468802d15ba172a24dc4390d8a228a168c069049e1d6c16882ff0ec23d541f5894511fe007482a802b23461fe424d878091ff00ac1bd806f030623fa4a2c75b05a20bfc3b08f5500d222dc3fc8a4b0b7e22dc8c08931a1da227a3adc2ff049e01a43fc875b126200b401591a3128a1d5c937896912e7003c036931f001e196402e86870d7e01dc52a8dd10be1251603487f90f021d6c498802b234600b417f82d1049e25144b4801d0ec200ac24dd11f09352516498802b00d21fe43ad91a3005a0bfc4a28969a7a21b1485f8658928b01bc98f800f00ba024449fca2f26f6286224dc0691eda227c6a08d71106a126a498c2ff00d223469c387f91c2a3de43bf93050a8e003c9c980410d8a19623adc2ff00d21fe43ad802d005603f492491f51e7a110c3bf825322fa2b423adc0690ff24e1c12591f685ff093c03488570ff20bfc7f988b70eb61e043bf864d1146234488f48ff916e2d44188848d03aa234621c93d08eb710bc451864f15b10bfe5178a63049e197c0348b5f14320bfc016812b026e455c79e8f7924d51c6e9df8a508a33024c007449b8c561472225c9fd142a37bc4e343f5946a0e365af8a1e85ff3fcc9c3424f80d2084e3fc8f3684071f8c818828d103903763f188131c8e2b1203dc8ff16123ce40f6406994ca01ec0348a5a81073c8c4b9894280d3298403d82030eba1d6c27793e100d2020c3c482ff13ce084c52f870d049e008c06e4213840601ec3ad93e10eba13bc04182ff0982279c3c481ff0da6297c1098023004a2cb481f881d10362e3c5c481b1051a15f42da849712f225fc47f896911aa2c244a281ed09ba0bbc1628345081a324217fc07b04061d6c27793cf27c2020c3c48adf021e279c88d824f8fbe084c596903f1c822e3c0dc8029092e494a109c7df165a40fc40d8b8f0372155c2be8e9681bb13040ff89e714be037452c89af14ba029c1ab8a19182a41045a58e6f1c822ff457540838406020c127821285cb02d44d7421394be13041098a5c859b1aac24f424f8406020c03d8dc127c24f3c3ad84ef0eba19cc260824f14be279c52c8a5d14321e2c1758c1516762d2c40d9041093639bc2ab8eb2849f) (q (ReplayFast.packedGroup 6 0x1f54399865f1952228445c86fb07ee19441438165042e01dc984800f011e4cec38d8871124a4ac450d4dc98cba47049804ca988724dca561cbdd16de2b0c73a865d0caa056437a8b72958717f499f8ee8956301a4109872d186a216404e889d114e1dfc45c926313ce14fc2a38ca9145201047ba82eb217e1d9c0af90a1156238541818ac3001d32a6034889d1172075c02091cd15623a0261ac80319511d9e93091170ca902761098859013a075c5318767251927262cf91308ecf197c52f8a5d0caa1e346e4422180b630d432e85670cb102763b382130e5e075c0348803100a08843a8873310b242bc04e89c909da3db45318805100601047cc81fb1e72197c32a86590efa04049594f99888e2fac8cd4f6d8c5645ba04ed15d0a1201040ac809d0142003c32e81fb0efa06a24e4d0010ba33fcc4e4422194c6084c397876700d2200c40281d70ec60884275899110b21cb42e887d50082295479c865f1486195432c935d09aa1df407b81010e8e00c400781dd26113ce69638a1884433ce40208ff30caa19640ac82209e7301a40208bdd1392139c91793749393151c80089c9234537262938d668ecf298c03481d7159a084c6e487510ece031c42c89e707864a6265cc4e325ad031e0638a250fae288a3b3c06903ae2b3465c8767113932e62a287870efe08dc3c48cb910da197c50c8a010cae0bc407383a09bd7342c52e4dc983ae37ac1098dc910b24a326e4c65f14be297432a878d0fae149c6e44deb8426075c0348deb0e5a227445392631ba2234a6f5c5450e5a1dfa6b3c7151acd315e5378a99141a37ac4eb498d8a8a2632566d18b114d26761588dd08427084c5314897912e2282109c21303ae01a4450889d08021f541588f39100646fc6e88a5f1432280489e8a2e912f0ac45ee8b2722620102109c21314c5087e1789120842701a44ce88b903ae084c39a8dc10c9a4e449b7421380d2267445c821303ae1d747b68897043d092602080950431087e3698631159a296c40287d50e1a40c462b874103ba132c4c88041065a08648dc821f001e06a43be824924c24d52566cacd1522288451b916d14113db6034899d1172084c0eb8f6c9f1305540af80e29edb229c3698f6d1522288451b916d14123dd68e690889edb18c4566cacd128b297c3cd8944959b2b3451290c516ce21bc9ea903e9eab4ab4566c86d10e243143cd83bd1475267653181d7159a084c4ce87d51e731cd4436865f14be296c9c58a5c959b298c0eb821300d22b3440287d50c62010409d8a191cde297c52d8e8d0f362d9c437903f0406206c9ee81231b0d39be4368d5da176296a66cc37903820c4261fc53f23f92b360eb8213133b01a43b3c767114d25ce00783f7037f06fc0d48217279924860ad88a691ff0b64244482382a60cba3b3d0ef11a519364378cd30ede1f5c51290051475084e0eb821314ba298c52f8a5b0fae434217fcaa3152a325c54e421383ae01a440185450426267412ac5750ca9084e2a2806910061dfa0ebca6103ae1d343a5806904aa215417f86c30d8a1afc3b3864d0426491a3b3ce6f0081193642a864c85ff075c12a806905fe19345668823113919364178acc85ff1fe43d68fdf278e1e047bc8253008209de2219369001d09560eb885500d2357435781d70e961afc36286c30e9a193453182550ece29749428f5f148623fc52a42558ff21eb413b82ff0f02483c7c4892125ba0952326c0691aba1abc0eb874b0d7e1a1c3a6882f116e209c44c864d12e61d9e42c876691ff1c5466c47679486295450c8a5d11fe30fc3b392370fda1fac5178a5918b2279a4b9cab7153a276c5288a730e2a13543a28c1b0be207747cc8a108c9b1abc35f8ab70d8a1b0c34387810efe483c11b8b010a8e193400780430082091452a8a19270e298c0878973239e33249958a009abb075c42a80691aba3db279bd1df0cb135766ae8a629bd71c544cf4d5d80d235740eb88591bd53afe50c93291b2228026f5cf65113a20043fc8deb0cb2197432f85670a964dcc21c8f6298134ca46044d5d9aba298a759c85913ed35760eb840110b2279c759865f1aba2862759c069116e4dca74cc4412389193e3278ed69cdf484426880fd1e79324e2a28def19262b72123c3e3048d391e3d792629c0322a42744def89a23de20ebc1d714c124c6400889e83af01a449881d69ba310e40204931916e3d946e886c5250a24c26e8c8b71eda227421c9284933f0d240f282f1133d34a620088a285a31f5462a429790023f3a109c43f22fd075e03481d7052e1b143618213250a0b4214bc06903ae084c7b684431eca4a1444e41d78426075c6e080690c6222a414b889914ba2d6e5318a5b0b0f2fdc6af8c190f223fec2ae83b5024609b41d58ac7046e25c43b885870ee90a5e10981d71b82297452d80691152298c6af8bf70aba2fdc32f8c191ff609b409187910726434432a85270eea065c14b90d6899b1d1418d884c8427075c0348b5b1ba2084c35786731c01084e0348dd104261d5c26686c30d8a215c50c8def1a52296a6f7c9c113c601041a091c5088a277a694c9cb19b7266451744cd80d22d6c6e881d7113a20ac723421380d22d6c6e88d2903ae37043b08def1cde1a1c36186c514ba4a14109885714b6227c5218a1914aa133466d878916e21c9c392810f0966) (ReplayFast.packedGroup 6 0x185c3bcca2f135e4c545008a5505e20d0c58141279b52286409387791166433c4508401113a493c073865d0b3626723bccda910a61de47cc8a5a9063186c88780408ef3049c58e8801177e22bc7b288a11b52010421c8af6824f29949eb8a6314ca214c0938831143228bc4f382eb081219640738ba2824f214c5808a591062049c04188c510ce186c32c86551eda39d42fe80a1218200b4015831d086201042a2859b0b1e1f4441d412781062314433883110a6196432a8a55024e189c6968a65256a0b7c5d28490824f4ad465482df0a7e15142e588450ef2210a038c4010739016602c812700e120c641888c517b920c6432885310612f7632f939e90cb214c041886516030e1495a48658e920b7c6c247498e92219434247498aea1d22432c1370262124a3a4c56d1089020e041884f01062144580874901063dd470a8bdd10ca1d64284861b0bea4234459925b1e6e42d452f879b12fd2196432808297bb2c043a48bdd14c6296c7e78082a083279c63089ca97bb298c52d8b010e922f747ccca5f13ce390e56a8a2e97bb1d247ba808314be390c5ee4e159eea020c3a48e151f313f7e3ea8e649f9f1d649bf4f9994c6251652d894514313a067408a5e9eeb1d2479c4f6d8cb2195473a92969ed32a8c3ef8aaa8fa715d43e94f39a7ae299279bd38514413ba69878a9697bb29745218d0b14a9219649f886511421cbc44e8bdd213e2c7a740c4f114c9236646c8a2a9c8722cc450889d086e10e45784e1591662f6246cd38314491d2653180830e92236452d4dd19ba2262a46cc08311b238545808a190eaa336e4e58cdb13cd385650c80830ea625cc4298e151992262c52a87551c5f272c500932913ce4e9c4d7498b91861d4c3aa8021070e062431280e30e123fc40af898a9c2b37443aa8db19396279c91d89af078636c26e8c3710ea61d5401081890c4a038c07289a1012219d403a4dc98346003a49fc93f0bed236604188d9177e1d546c2c85325692c06429808291b32c0446c80830eaa36146e48a289b0b020c3a488d91b0937264298e4e9b0b297452d892b21a132a652c8a5514ca315e4958c2c96e7002c0514b0191b2020c3a4875312e62b0e52a8a431b8224ac5d74ab194ca4b8450c49738c2e2dcc49fc5f51cea160a49cc2eb219d24ae52e87e914c9249633885370ca9236604188af113a20047b288a11ba246fc44bc755127d1cbe44e872f11411d8e2e383ea8e670cec4fa472f939242622c1c655225a19720ddc8ad114102763cd9004811f24ac0dd408394c2075c034808f013a096c42a8082850f27c45fd8a3884b73c2433988ab04b5020e0eb875d013a023c03487330b0622b4041825b8caa166c84c88a0810722b422a81ff15f248341f882d904ba47643ea86311432020c3c488a121320ac42cd8b650012096c14381ab14ba297c64b8a5a8107370452e8a5f0ede1dc440e881b0aa215ec11c80830589160e0eb809d0b061954293872e8b071ccc3ea81d7013a023c034876310ae286452e8a5f13ce37045178351076e296c52c8a55024a40c4639858311073d6c62c476390f2225a399c069011e227443c86550a4e075c04e872f94ba297c092c12514b51cb601e927e8df71114453465389b631ca092c7d71fcd027604781d7013a21543ae409d811e01a40928803100a0274456828b9ba222820dfce43028902760348125100a200c047809d0cb2400432a853f0ef21df40209111037e21ec45041bf81ee040401881bf001d0276047885700d22be443c887f11062284200809d143104f622f8461051604f449c4213915a2272092c08f00d22274453887910ee38bc32c900115ba444429f930d241e194a063c55d2469027651789e705d62fec1db882903560e6c15a90f2811f075c034809d0da6023c37d876309de031c5518a2913b62a7492587d70e2a0b9c51f835b0586372c40e8c7323d2156c3c7857d0b6a25e44bd8b0915d6101c78540c7842602740eb86fb0ec6023c0348859018e1cb43ea91d911b24a344bf865f0caa19642cd80e72132202c75e8733066a1cbc8609275024a188c38185a5124a1e3452f4925953227546e58a3891b3031c45c82e7112e315c4f383c311b11cce4bf92b119924b346c2839c8e5f18542848f6925ae027c1c884e10daa003a396c89d114e22e420092b10e3627c445d89f2818f031c51289c514460b9c3eb878d188a285237dca63042621643a8808f013a075c034872f0df61cb445c88a108021c6c4f3472d80d2075c04e808f04261d44396873310b21cbc49286fb07ee481c4b9932f0e36100c9434973a3b225cc2cd909910164bfc15582a50cb20a1c93049738caa197c94649258df6272484c8eab25624a6237dc9e124aa1bec4e490991d551cbe44e88a7117210044f386fb0e370bac946919717451bee5128a23272e2852275c78d1acd0b9e45c8bd8842f1864051408f813a084c0eb8069011e085c396873310b22ac4531880500821d9c2e682e707ee0a1c3be8b010caa372432e92a702b20cd427545cd91723f42275cd951d01085e4018545131a498432a408f94c601a4558880504261cb461a88590ea2075c04e872f00821d9c01785cd158613ac4c88dc90efa023c32c8f37020222e44b9408f956201a4109872d013a1d4442c8c35100a01043b3872f158613ac4c88dc90efa))) (q (ReplayFast.packedGroup 6 0x1d2652a912510ba391c8768749163221747238c09014e381a604c74916322174723842906e20cb40ee8d088e93214458c912510ba391c89390cf1812213c46282df0eaa0e1463287491aa245e432c87b302064b6a604ca5b1396280419d82e9225a2c04604512d94021c349938a42a24f2c6442e8e4708520dc41968d7f005a00bc3d893bd23f63d04595875518ca3c6a892c85310a22c6442e8e47109e029c9c04e0794ba381c5325121909e214479c4b1990a62c6288dc253223647dc3fd804102060ec49678fe0a2371ff412891f68f9f00b401587ce872f3f8401880fd072d3b5e76b8256872b13641ca51198d8a445e22188a09633214458c4d2582ea349258cc84f1631443e15d881c96332c644f3510d888609da47dc8fb020a3cf213bc103272a00ec362827708f3151c23c48fb900a094447d85470f0d442e3618f710a8a200c56d865d1fe61f4c884c3a90f0501ee38687410e86390c26d807b12bd390e3868baf0e82383426c84b49633298c58c8a5b1c86297a877c441100a34027bcc4cb0a3537be447888b08021f546c44c57881e0ce41484b1994aa213c86790ef1632299462b8f790f1248045314d518a8a4f046f74b19a1de213c42e8e4722121b3c6a8811902ba05840b18ce907663b5c32d83ff005a04cc02e8b18a213213c877885d1c8e43cc53280412202295462bcc5714b1440690887b309a245e4674910a95eb2a5c4ee8af518c21e2490850f38076040c32c865d0ace33a47f98685076204d48508b199632152c0068256a1df217472390ed9ac222bc7b29149115e3584874d26b1141439624982a3091943869dd8a6aa1af134492f50bb8c4a3fc2723ce4714c13b6611a8231054207f2723ce47219d311e4db8c471411391e2378a609a33391c8e24cd1870a3462237ca19109e11ba468c6211db111be85d846f0d5e1ab4358868705f633444684fb79b621d4c31085c91f4e38fe00e8fee9b63231c4328189070e1894580875500423fc407280e30122010403a82d708623eda668c04114c62994668885127ad334663382d7118e1c7c6688db110ca06241c386250eaa124401084311fe136c638f801f1b621d540ecc38503b23e9a668c2d70ea618846898fa70ffa48825e6c8c30ea617245e6489785aa225a632c8c5070a0b7c63286cf02c6346a498c84319a220f2237d0bb08de38fc498868714be32545324e3f8d8a1b0c4988e3ea13710dc84d4e3f916628640208437113e20144278a5d14be470c531493192622862580c3870c4e38fa498c2fb1262231452a8b011c9e0b7c3aa8c6521c21b3a498c6c30d8a010421b88af1261432e7d1832ea1930ce46358303036236da820c7d714b934163d6926288df42ec6d4846f14be28bc56a8c6688df2864237868711a328bc6f88a6488df432436186c505f611ba44bc755107911be45787f9113e234423784490546214452d8897107a210c3c48cd11a0a4102864c85115ed073616c81cd1b09431e311817f0e09259631185c912c942fe2038c4ea177049c53047c58b8a1f1285ac79f03722cb20b8c7f102e142be443926484934644124506f8da602327f6c16320dd0f961f28fec83b323240ec50a1820a439284cc2d326352d8e3528b6286a7221c1a9498b93162192844c42b2461421e01d92fca0df00ec8e55021919243a27efc8c52195218e84788628de307948a0463785f618da0f3c71903cd1bbe37886ee99271b0c6494fd98e2a47a27ebd1b301bd3f3e35f912e9f3b0d447a64b3191722cc247dc80511f5173635d85cc84c30b6413048cf8e32233a7ccc2eb25d53dd695390009e6f1aec8104f2386da478a300c6011f393c262e490c69adb0e4c6b64b43917e2d0a76dc6af1e1116162a8858495770bec55d4dfb90ba37ea740c03f223138562a88f2282a305447eb4ded850a3f626c2c383210d34ee2038dec91070d441db8a5d1a2e31cc1df84db110533d634a816d0dbd079e3f181e70e85336e3f18f5b0e8532a63f08ac48fdb1fb40f5924c9843175c5fd83b705d60d44597915103622c0c482893d2452019260ec7ad1ef12f760239336824f213c0934ba59b8221325d1ccf514a9049e428812696ef22744508f65100220c258ecebd04652c0e2eb8c20960329944b9ca59178628021c4c62507110e06312838110cd0e261c4886688df4c545008a2f135e0d0c1beca59145e377c4d74127824e298a0c5c8c30b92062c433436b91861884433897306f9049e52d846f024e0dac84792f914c911be2378a5a90cb231c312838710cd11be093886506d611bc4638a5f09e229947ef889c88df049c432836b01063a04463862110ce3c0c2e6843708de16f4020499d85e20d0c60e4865928a0dae093836b10c9062e4b987090e0204c40a9818a92e7230c2e48bd50e02035c864437d918617243848701026249840c5803d00763b6c42288430f66203a1b5c8c306d60dc4865837d070a0e1c6648e2f12e629521b5ca19066e28bc1b590cf211e2c04532436b9432296c1b58a190ef2296c50c83810712336a1b5c36b06ea336a432ca19024e020c461886710ca1894310801f10a6076452d88531b61076616f8233046a068c8a781d909260a0c69d4865824e219404188c310ce1894867899d145e26bc532834f16031024148499d91862ddc7814865824e020c46188670c4a) (q (ReplayFast.packedGroup 6 0x1442327caf919d1144601d838a899315c4264446f84e6095a1ffca3f081e28421c5ced707650dae43288c70c42148c668801c849f092c3d9878083b3386454b418b805a3302093c277031622c43578f03024e093c0c58da910a2433c42782770d5e22c444e81271e063bb458a88030b361cd432a8a2f0cbe21d20c5c27710ba433c0c5846f0d56049a0c5c85110a6213c13b81d90d56185c68185f706d6062c46383ff212a3f7c9e2804108560e2a1ffc6ab0bee0dac6048e750ce249848b28d4b075610a4215912500820624113c5910e11062e13b81d90d56185c2fb8851044e44843a9818a86d7040c0af925c844f09dc0ec86ab0c2e302432f90cf109e088e6a88a6283b32144429884f04ee088c113836b0d5a1ac40ec8fb71e7107664288853109e3ce40ec8db113150dae111827710a2213c1b58fdf1e710e2e8b2925d26d20e2c1d5810301fa1a043e4886086d7088c113885304ee0dac01091211262262a1c5cc011afd0dae0538222844f09dc463842906e22e14196836b25be0dc42148277118e327c11381890c464f148b2848c86d70a9c15083b3092206247d1422786e210a413b88c710a2214c92e8c9f1a6e21940c486251ba2089c072422390a2214c42782772242230c1b586ad0d621d9c1ff86210ea617244338fef08a2088c1c580d711a2193c93042238ea611446a2822287ff09dc1b586b10d5a1a1c890885110a6433c42783ff25be2bd4561923922cd0ffe3b3827706d61ac435686872242230c428884f0eaa0e2400f804105aa34d41ff845123e23cfc2e3822f112e0a0c3e843ff85aa1d544288853109e14441ff8ee3112d34d623391668ecf09dc1b586ad2242230c3b386210ea6172443391771fdd1d9e13b836b22424b7c8b78c67125639921b5d12110a209dc3b3836b15850ffe16a8511107a34d41ff87d09c0f433c6a8cbf3145d0dae3a9836a993f432c92e4767a242213c13b92c10f6648443b3438991861d541c447679aa201041c287670802092c3d98781193e2992600c02f0ce245e2571c8c70c4233444328e3e90c32b8c01892192162003c600804084471d4c1118041108621141558ee3178d114679f886108a135163a9822300821ff44214d238e2a1dc2600c5bd09be3d8c9204b778b821ab442182dd08e649843834b1d846e0aca4c5ca0113ce0ba47178a549263262c358883083b3230c3aa81d90712007a431cfa307650ffe1ff8a4c8a2300ec01f82ab1d7a0ecc1d5822f01fa1442430c2a310850e9e583824d04860e9c007475f944228ac51284f11451089e3af8227092120c61c3818921751d2612587b90f09186e4dc84f1136d11e67b78460870b0e140819369272a003a1c2c03b007a11e213bc74904f21afc0938eed109e214c13b861b115e2ddc96c88a084ef1afc427886304ee218452588a1088210fc59383851061187e5f989e684ef00f4585844304ee476230dc03d21e50e162cd90d084f31d24600827910a60e1430d91211f4e4ad21c2c8530e9209e409386c10d7a300489092b5118a0e147d382df0eaa187c498801f163934264fc89f721be27ba586c2d70862348a568c2af0f0d09e613c91271a8a381a13cc84f1a8a30043a48ad10c3609e45808f6d0bee42546848ea91fc64974004842d014509e63a48ad1109e449c60082790d7a1b04764885310a2010421582511a0235fc75e802f0a7e076c3c2926d0ae6457400742798c3617d42fb84e309c23f8c12991f310a62144020842b161a340413c81db1af13f8e0078057276a10ac8504ad1909e449c6a28c010e9221448908ad11edb1af436080410856459a764c6c10d7a4ed4215804095a31d247b68ff31fc62b440068253223635440ed84e703524a5c0fd8ec921992b4656887b1278e003a568c74915a23db2893c0a718013f8e9da8105085a10ac5ae804095a31a1407e8ad10cb935166008429109e1d241b88b8501420cb46e988511a8a1af402082a1054e0ecc6968491118a3ce26a2cd45180210a4427885106e21d246e98a63065a3f8c92e8d2d1e72231424683b522793f8e6bf802f0a7e45e42ba8fe31e8135163a48c0106e22e1405084291a8a449c853905d0082003c2a084e50cba195407e884f0d0a15b42b885750b46264434088c505be1d544224c018e923004093884f225a214486786c122422cdc53192010f1228646b68aa9046e2cac3c0512d90a6300495a884f10a2433c3a48c01024e1b0435e8375008207cc1968b370082298c8969262a2030b54873c1f304652bd657a8aaaa19b439c1d84c01980244843a4884f219e214c880912f14ca43346334af595ea0102880d121220228bc428884f14c6433c1e6913ca203214c427874922024b9c8b7c43b22cd453e422883b054a0b828a4c6870a1d45060508040980329944298c00a27b21bc898ca5d0f22296a868d2970cb930068689121226228bc52e8c01140144c64278749219e44be88086bd0d82298c0209211225b1e249005101a20244b2868c74922420dd4853884f10a6449c896885114b6297449590d114c544b66a890f30081449e1ba90a725cd44962fa85f71cea3192876c3211b8a4d5a85ec65d217a1962853c43b214d301619c8c049a1317d42fb84a918cb3aa432e4b0d961a499c140c28103b530262fa8e750ca92f1e1d583ff850a0ffa58cc099178d) (ReplayFast.packedGroup 6 0x11040d788a110f6023a2f8c4e12265005653085df002a2abc0d786310be2177c52c8a6314321afc40088a50df628bc98a8a01077a0d147e58dd90e2a3c0a35fc28914be09a440286fb14023a4c8b684170d22351234ac3451f9517c600a81af088223ec3188a5914c609a42dbc801114d161e34a8f1e84d3297452f878d0fae2fc494c8d67103a206c1ca866b0cda09a42bd8c388abb0bc45d24495835e229a00ac28914b20054517843712fa471442a8a5d0402297a00ac1af002a099e4008b10802b215400a4221866a0cb41b482210149087e1ca821e802b29842c38a19035e020c22a8a5904ce1a441448695191e23ac2ef8aaf007e296c03d88050df628043bc9315068a0d044ce821f1d7e005424a8c2309da290c00d90b9077f42ac8e9408f874e218457c407b94ba297c3eb845514b2296c0478c970f16375c0d8807b207d099e2ef8aaf0512099c517843712fa47141df426784ce29842ef8aaf051206bc22a855d14be23f437d88051ea621642db455d835e215c700855c8b6f115450c8a590bbe0a2452f88fd0df62014441808e84cf177c5578289035e23ec22085b704ce161e0d784410b6e23ec144845510aa161a2dbc8011152228a2c3c5df14be3bb404744f9a26a21f427c41e189522d920d7c6c50d860104093858711f61afc2db897d086e115455782890d0e18c452c8a5514c628646108a5f082e28046728e93122a078426d8b090be217b44238b03119e279c8c888591396296c0d791e4919f23ec50c8a63100a3c043c48781046e386446789ca8be301dc0a2814b1722493c4f341e18bd617c44238b0300ee1d1477f81e1139530862c385b712fa298c52c86bf086e2abc4028687116e0b5c0eb883d10861e242d28c20882f0bc46728e8d1d26316426d8b09010e105c2f68ce9064d31662f88ce7010e36946c38da692fb22b484d45b78d7e2abc2c388fb0d0e391c62c8d190c621a1c35f858711f6391c709844510220a243628a5914aa28bc5318a19077a33fc26d84d909aa33945af90050cbe19ac3c484c527a2003c02185b713ce464442c89cb14b60d6c69d897c8b6f0ef4175835106062ccc13785b699ff1afc52a84450d0e17ac4238cfe9c271d946ecca55145e298c50c8a01077a4c541a282f1204e39c41cd839d1b220674724813c9a332abc14488d3214623f652a8a5f11fa286262cc5871a32161c47d86bf1c8e2abc52c8c5914bd33fe2f88f9b0e89316634382890d7e295447d8a19145e215c62c89e706a20edc1758bfb0606384c72b8edf036233fa62cca550d0e3a542f587e1108e1d1462c8d5691fb28bc5009315068a0bc46c8832103d202140438edf1d2a17ac3f085d5043d161e09386bf14aa1afc5578587086e1a1c47e91c5100222dc16b81d7107a210c3c485a51bb104be245849122ca0fac142812f07f9376652c8a63184321bc37183b51bb123f635f8aaf0b0e0a2434383bf88aa099e3188a5914ba345c52f87d71d2a136c26c820110aa298c3c68ce517e222ec3b7935f0cd609a461c42018fae296c3c58c97182a20741df8e4304ce080447e82c48b0f049c35f8a550d7e161c55786870c62308452c8a5d1a2e28bc50c8a631e070ef467290050f321e5c5638e99109a17ac17c82f71fc53a6648a884b0bae2c0c11d92aa98431afc2c38e471e06215c2aec81114b2297468b8a2f1432279c175884d19fe0bac1a883b706062fec4cc88070aba308449e8fb68b0f298435f8a551e063a6422086310b0e415a5adca5d1a2e2d6a82bcf031d321afc55788110d0e06b652c8a5d1a2e28bc4f38a63079a0d4443787990f2e339447188f5158e242c4a181ad109a17ac17782ed1fc7136446a41ad9096175c5818301060606b40328fb782ea0a3a2c3ca5d1a2e298c2c386fe9edb29749c78a5a9ec729845178a1914b6279c4e58b2f876e2cba781cf0310b21afc52a8f0305f6023e52c8a5d145e297c52d878b192e30543eb83bf1c86311440e904712ce0b040474f039e06297a7a9ca5914aa28bc4f3888314313c0e4f38a5d0d7e3c0c51793971af52c7615a8b1c9e070a2452f89e71ddb297476bca5914aa28bc52d878b18c2325c60a87d7036201ea764ca85150627b46eb89d09cbf4d4452f4d3595d6101472f4833906634d23b3cfb5091d144e9e985130ecd2e1e5c3865c9c7f110c4534e2f888a4c8a604c373003644022dbc1211cb6238c2db906285ab0b5482b4abb807a15145b24ab39812229a4facabb156627d270cc1f32146411446949a5a622440c4d24b878b2e12a485e4a4d87062e1a430c44114990e9e1d38f528abb1c3c4308dae8aaf15742ab86dc9ba3007428f4db1886e20144514d7f8dae46d26a5d0010cb2139c0ac8b48993329a464c8a829a8b1a545844d3796123a4a69ac29f0f01340e1b4832e924347644904ce983d22c0a669cbf313e9294639a886d1516294454e8aa30b6641c216dc2db039608d2561cac313ed33062368ecc995712349a48490993f4f4c9b98767951628a43b38a3e983f2a544fb8ef913b5302644e843711a5300639a8c0124d2334c5908c1e98032a8c54e8fe715292bd63c5881a958728a46278a3e931705f465549318b9620fa44bca91153227cc90a89d68a97160c2a590bd005a430243acfa3066921860d88b028ecf39fc4fb46818a8e2d92288c1030886)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3504450880b116e087c0d684178c6206fa0adc15f02b62e1c5a44415a6ee1ef412583e71ffa2b9c9358d63001d087e00a81af0a2201020d6c05f002a06bc3c78d4080bf06b402f8e4680f715144018abb0cba03ec6ba405f835e01ec0d6805f10063dc42a2803d131a1e1c88f800916c9017e02f81ad00f600540d78417043e105421a849b114e1f5452c8a5514c628640208a5f1d1e3a4c1ca8d33122a04ec31882eb07862fac4d78357130e2ccc46a85e781e6065c1cf4415835e005403d85e7043f01ec02f81ad155e00540d7821f045f296452a8a6314322804020813b0872126c52f8e93045e1f849be422f85e235dc1ca8b03045e23540f58415010a0c9a10fc07b00be06b43b28aaf0c62087a20bc05f035a01ec00a81af082e181421a849b114e0ae63ea8a5914c628640208a5b14be3a3c09d90311c1a3a343cd8b67208e3c0415c93188c0b06bc00a807b082e179e02f91bf0b6f229c7a588a0882f017c03d86310eca06b42db8aaf082d126e45b932c882f115400a8a5914aa298c50c8a010082296c178813b0e1a213474786050e8a1d0c2f385e30faa0c9c24d8415116e105c52f46058bae17540f581e915962c0c76f86910c0a24743a081770b021b8a2dbcaaf043d12561788ca0843f29645318dd9143228045179315077a1a5202fc07b043e017c3da8c3480bf06bc03d81ad043e215c4018213114e1cb40418a2f143210044f38f63092a136c1a882eb076e20a40d583730606118415a822d046a017c0b3832b003618a47eb44db94b228bc4f38e7f135d087e52a8855043d125650c8a2f17f6279a10fcaaf00f606bc00a821f035a12543ea8083190a29640208a5b145e111c818870d1cca07743a084cb09b60cd41968077012a0cdc31589af1a4a424226dc8a110f2400224ac1af002a16da10fc855092a06bc0d680150faa2864500804114b61c343a084db043e28bc21c81ba892b12540d681af0426005422481af0eeb227443c9110870b10fc7b88385008106b60d6807b035e1dd44018c9319791dd658a877490fb30fc3424775835a06bc03d8385002a3dc4020454b9006152c44e41ad835a01ea2a5c54515b64ddc43e824b0f0506b600a81af035a200c58a8f1b008106b60d780151c7e229c44e80410a8a2b6c32e887d221101ee53081ad00f606bc318854b17b222dc441454b94aa152c03d81ad0c621dd410048cf9b0a068c0fe4775835e020c5318a5d1a2e280450c877514b6216450088b713ce32b41e18f01133e1e244e58fe910e22ccc32f81ab0caa4bdc39d4775943222dc00a81af0f22267c4e5886d10de3c0416f865f076a279c32a865916a22f6c710454b8c6206bc03d81ad085e295468b8a01014e08044e588b705a2228a0d6ca6100f606b4557863114b229545318a5d145e286468b8b5f0cd619b459b854b06a234ca2a5c3bd10de3c0c3cc8d351f9506b60d6807b002a06bc8c4843f1142234c3ff88ce835b01ec31881ad037f286498a81be835b2954557807b0a9606b452f45118a22040c00690bc835b06bc52c8a2f14021dd40d788fd0ffe229c47e857914ba28bc5318a010fda0d1452c8401204e25f442c89e71afe06b24bec87110da33d41e7907691fb00540d78b15119f4bd4020477594c629743188a5b16b63db45fb8b15024615e452e8a630c62296c7b6879117ee1c3c6ac83cf0cbe19ac5838d4f15d600a4563819312ee2c0c70a858716423aec3ba48838402295243dca3922da282a2a5ca5500f62044318820084d33b5440d420194b209a4531407b802a06bc03d88ad0402297c450843916260102100ca55035e01ec642885508aa297452c8a010fda080203dc54b00f606bc00a85f08f1f3df440545f194be3df458991be8b6f46fc453454b94ba215c4f388551dae296c3c582028a1709d412b407b94c2297452a807b035e18c452c8d17145e297c500834510ae279c174850b1432100c6c883411b5e0edc7ce8f51105207ac1638e991279142e7be8b13162901ee52e807b14a9140e160878f103901ee42a8811145e280452d807b0fae07ac81844f9812a340a117cb0911aa02147d7412594ba4d4457a8a5a802b049c00a8a60811f002c2f84015811e286427c854b100a005409281af0df6229452a8d411a0a10042db88051a82020c7ba82a3055a100445286fb007e284454a8a3f25aa0bc43868345064201dc5a485f709ce142c281822f230e06ac6da468194c628642dbca2f140215ee178857a8a9706bc27c8805024a2aca27cc08f024a06bc00a8a5509f2229440086fb1a8210042a5457b877a46622a5c631037f298c50c8a5d145e28041de82f1068a409c43787970f320e740df83208a5f00fc2a58e2f001d13e652f808f024a06bc50c8ab30faa18c452c8a6314ba1e34749886d1ace206c63989710cd612742bd852e824b06bc0478267024a201444e84f9007600fc43b920e89f316dc40288a7113a0aa427c92628b6f00ec340800e824b297c52e803f007606bc04785b710f6111437d8ebd22262d942938855024921ee52f8a5d011e16dc0d7872f115a2864517931514020bc4361c34518e60c84265905e8b6f005452a408f835e11042db808f0882005401d803f035e29546a088a11d7a0aac4698cc1011e06bc220801511f6295445088d31a821f5468b8a01014e1afe62a89ca811f) (q (ReplayFast.packedGroup 6 0x2282066c015116a22e445580cf15362a9c5508a3d0f1a03348028a26819b005445580cf154e22d455080cd1535041e00a86af0cb22e1c37a85f4819f033c00a88ab117222d401d803f0d5e041c22286fb0faa0abc88981250a5e2d940f08527197e4cfc5a4865921821f3c52f8a63002a1abc0418c0110b21cec0d584eb0375049600a88b514be00544558a63019a2972083c0cf002a22ac45c88b5020e04940ad81af10f6288a0adca25262e056a0d7c78d0e2a0054326936f0a4e197c9b6418f943245b4500415b802a1abc5128a3b0af62832092ca9d1452284451f8aa305e2100c361410794ba005445586af0076033c22093690202132c6a087d518e1040600a86af1692085c2fa40cf802a22ac45c88b5019e04040838a6314be29743c6897f266222ea083c0150d5e1bec1578445007600fc1104101802a1abc06786fb0556111445588b9116a0ecc8438a6314ba28bc52f92cb1395033e5308015115622e445a86d3019e03ee0518a1b14de28c4539916d1405033e00a88ab116a033c5378a6d019a29ca067c015115622e445a86d30145033600a86af17e222ec32f83b5074d028e5318a5d145e297c3c68d0b0fae206c3298ed480f708ec1cd405f8d8a332a00ac12714c2017c00a81af0202049405189c91a820334566807b0106033c07d8b491f9e46dc04c832b0b1e1504007821f020e06a412c82730f8620fa083c7390386374207dc1af1392350421a8083007a0054271859709ca16445b286550cba160c7f98be501f61f0441f873b05c2086c1068330819f028c0d7805f020227246a080cd086a0494566807b0106100401e80152152033c5a48fcf236e026419485370b1e087c28f801d020e196432f8ff307f61a143e88135107e08741888512820f007407392571f7a041c771883f043a0c4457b8ac2819f27246a08435007a138c2cb821f16ca195432e858300123fcc1fd925701f6216c0c7907306d20c4406d82111ecd03360d7810100be028c4e48125019a2d7456e8abb01f621f2066c1af00be040405189c9113a056c45b812505722d242fa80cd0c3a3aa490d8658819b04940d7805f0202028c4e4889d02b622dc50c808305723f3c2a085f51692033c6a0847508e2100410f80cd0126003c42c89e7082a070c11a44158e36492a15cc0a3024a06bc02f8101139222740ad88b70b2e487a067c1af00be040405189c9113a056c45b8125019e151456e8ff30fa61dfa067c1af00be040405189c9113a056c45b81250e6a033c7e7852714ba359c52f42139cde298a067c1250202017c0d784e30b2e195432f8a50814704940808015035e028c1c282132311028e0928101035e028c0678803183a32f2067c1250202017c0d780cf085e3504109c7ff0b36487a067c05f035e028c0678b4900ee049408082131a8222843ff88d28427100442c89e727b62802067c1250202017c00a81af09c6167c2cb84e50b22350465e86550cba10bc0eb8ff317ca03f410987c10e7620fc0e182e081470494080805f0146200c2a28b5d1ee2442c59280fd020a0ea400784d115cd028e0928631014610bc5ad40a380be06bc15c85f5169204948548101007a216c56782130012028c06780c31b82298c52e8a5b0f223db48ca872685730494080805f002a06bc265859f0b2e13942c88d41197a195432e842f03ae3fcc07e83a904261a142ba883f05c2216c0e081a9050f077412ecb8b14b5084e00a81af001e2c1c7f982570a76193c7fe412590aa04920ddc2871445056e4e4872d1a810496080805f035e2c4c00a8125100615145ae8add1ee2152c1098fcf0cbe2be477388570996138c12e926f14b217c45178a5b1cbe290c7b186e509f643ec0ff8f46824b040402f81af1626049464281bb13921cbc6a0840102b6165c5a4809910ae136c50c41bb835e0494080843f03764622092c10100be06bc589803d002a04944e4872f20963502092c101007a017c0d781250572138c5a491331d522c1c32e88790b36292a15cc62f22490496080805f024a187465c4125835e04045898124837722842cd815b90f21952092ca5d14be1f5c092410180be00540d780410202056c88680830376111c05088a10b6e2e445a485f710b6105410f84ff065e0cd41b6848503ee05940d180f70f721cea0ddc1af00be040400a804102b6443415c8415037610e46a087d5093606bc52c8a631432280452f89af06963a4c6bb851116a6056432c88590cbe4b1a288c4cb10b21d044f387170786261c46a4415a21a025c0d68b491a96174427342b980be04040ad81af002a010488681bb0872126c15c8d40843f18bc49f41bb82b606bc00a8041020216dc88684010d01056e42a805f002a01040dd815f1692132c10f87d502b5087e0d7801500821dd40ddc85500be35043ea8015008206ec05081d3169106ee08081af00be06ec00a84150082087c5a9809710ae286498a84da843f017c6a087d503a7132c0ad41ad812e3c1a0adcb8d14b504060d7801500be010410f815b1a8222840d680831016209428880a1169217dc30286291fe6074c27084ff217a1cec0808dc90669074e5cc84e70c5e216439d800d229a074a314c0a11692056c7ed92fb13021cec2548dc91f21181602f81af002a010428880a11692132c0ad8d410faa37043a0451180be06bc00a804102b6) (ReplayFast.packedGroup 6 0x1d4404b8757039e0e0c00d848100de096c25c8057042f07040f780410203425c79c40838706020c04a810100de02f442b8217044216f42e180410862096a110c1cf0122020c42b82170eae1d4479c90f9086a1ae4124421781221d6403487570ea201dc10b410181221d6403487570ea2073c03b838302021202041c0910eb201a43ab8751039e01dc1c1801b01063fc4080c189047501a600a8068810702443ac87510eae073c03b8383003600f40af817d02c21204037825b005e0404280850509da12a4117808319ba43e479c4083955e29540538a5901060882117c15f04b6058401d803d23de1c0c2bb8aaf10ae3ce43e48ad9045d04060af825b0eb21d5c3a880770202015c25c851d0b8615b42b193550477215c10bcaaf047504060af825b02c21d643a8875700ee003442b8101155e085c28e90ab0ada4d5411dc1af14aa08867bd8a56842f215c557800d02c2057c8f7807707f22f8c9aa8217076a08ea10bc8571e722abc01d803d114e0eb411791d8835f2a1c5458a83216e31d2080c5c30a3a2f8c3814091839e006c048803d012e2164080800d212504060e78383012205f42408095003602ae1878ed88123073c1c1801b0156120410b8859020201042718d8d09be167c0d780090122215c0fe823305be121c23988a31e7104060e782170706006c1698d85046607040f9810101263dca055c1cf0706006c035806f017a099c02b82210a42137c270804101560b4c8734267801a070442c8bc9008206bc27190908443015c25c83eb00620b64110425b87d623fc018425994f62a1c7bd8a6e839f073c1c1862301861874064885904b2099c456825b002a09a653190b70425099e12d8311039606ac66c801509261234169842f087210d402091ef10ae19fc09c80310b76099c17f90b72549099e6b988030a7242342d1425b916e2d4212cc3ef076a073c00a861d0c4617fc03b823b83c229cc5458f7b14fd078685b8870839f0e0c061885903c2073c18883ef1e71073e0f081cf10ae3ce20f0c0c90706006c16f87571fa636140d1822107d607040e7823b001e215c25c8f3900361d5c2e281e10a3d08ee0e783830036024442b8f390eae17140f081c1039e147c2b988571e720b7c41f8f270465088610f823309120cac0fe421f807e00ec169823316fe122210bc383003612042918521030615ac108c3eb23aa00c20f0c3830036078404984e309c2025c0078bcb008107861c1801b03c208cc6c281a302022fac04881f30082137c0d7410183fa00fc01d810083c30b7c0e1c857037f216479c41bba1c229d20d7c00f0156056e0e081f10461049625683f90ae6448c4229270820313b400580aa81f70d5c1779078819f16542d08708819b17dc04b80408147050409f8320802b049c00a8a6080bf0d0c4dd4015814600543578101213a028c080805f002a1abc2748a5e80bf028c0808015019a033c092805f01f6426c0e14125819e033422a80fb00bf428c02f40cd819a033e00a86af019e228402081bb0029040600a88b9145e028c080812502b606bc802415b814604040ad8a18835f1e2461a415b8a8a200c00a86af164a4b0432e93c92489040600a88b514be005445c8a2f002a028c08088ab02b6286409280150d5e063c0208447035e0d441ae89e709f226ba0d7c0150da618c45af90051d1a15843cd8e5b14b6077c699418f900a1bea0adc0150d5e23ec1c24101802a22d40518a5f002a22e445580cd01f7298c0c78a2e819b23ec88680408147298400a86af01f6028c0d780cd13922272066ca5d14aa028c00a86af01f606bc0418101019a1ffc5bb88a2819b040407d81af037e028c0668715002a1abc1738083124a280452f878d0fae342c0ad8c5514860fac4e585bd06f22cc401882d903964f2c3d5822c8203028c00a86af01f606bc0df889d1eca040432f936e835f03340d78015038701042e68a2e835f06fc05180fb019a06bc02fc05f008106be4348455082d028e07d80cd002a1abc88c810501462dbc44e8041164e4b642cd8b490c323192051c0cd037e03ec051911900823d9452f41078f2e1e6447840a3802a1abc3698f150145041621f88a08147204443480a28203005435781c28147028c52a40fb94ba078400a88b9116a06fc06680fb020206bc51d4101820e039c00a88b50d5e248402089c91a82100410b8a25077a313c108926881f7078400a80cd020e040c020810501f606fc45a810114bd03ee00a86af01f5040600a81010b2e4db432f8bf083c3297400a88b903c228ba10ec9c706be26aa0f0c015116a078452f421b90b2413a0f0c1bf03c2085e3c690051431078652e81bf002a22d40f081af14dd07860df81e10af2005445c88b50da6297c517878d0fae342c134421190b227ca106ced51965078600a88b5019a1abc4058e3f008106fe0928a63037e033400a86af04b63bdc02041c38b3619520dfc0150d5e22840ddc6732221049600a88ab14c503ee21f91890b36167c99f936c819f00543578edb05622282066c0150d5e033409280fb019e2982092c445114103ee95b8b6e819f049406780150d5e21a431880fb14be22940df40fb819a005435786d3024a21a4067881101f610dc45041af8f1a00543578bf12722359a0adca191e02279a092ca63002a1abc133825a819f033400a86af0882))) (q (ReplayFast.packedGroup 6 0x3a396c6b90e591ce62d080908e5f123424982a305c51cb635d804080cf02e405d804500cd1c6e3f091ff10351bee4b684b115d51b3e3c0859b0f091b2e1b68b848d8b10ec7a446c38fbe3ee2357c6991a6d1a568008b07001d1a4612983b08d031fd420d888c8ca7281c6438a1e8c9f232457d464d8e2e378231ec78d1ace18f443946099bf629c44dd8609149d0b961728a608c5b3c94530462b8d1a2962314c42d0081189e4df834b142518160b18cc28be329cc53a8a1b14de3ad453345d1a2ca10b424745bb8312188c52645af8e0e1c142e4862c8b13365c2fe45838d3a29fa2bdc8c1169e12322b5c5591965152e00a8a668a771234248831d269114be13982e28a57182c641451f94360bc4501451386d2374a288c2f1103620742d4822923d63ca456243438c46006c1a14157836200047d68301023e36ca096c01b1bca0264628815702591416445829d111d14061c18b6089db180c36f44eb80821ae484e44e994263ee450144df902a119226dc25d109912868208a5e8937311c53544859b1a2afa23acd5b14b50f661828301023e09c41ec4471802602da222cb950fe616243a3441790920bb417788dd1bba323c3fa8742882b07941a4874310920c8c18f814b0e2e1d1c73185af0102021476f88d51d4a2ec21fdc6490aaa21b21f7c5d30d3a367c2f5849d0a610efe1a88290874f386c73686de870b21c432f8b28868717243ab852286530b7c3ab8d12861b1a1c64342ff8c421d4c76e42e78b921472169c02b049644d215cc5e511250ade09b8682850f14ac3f5876e84f3231c3108cd084d31a4c3448a13002a2812133c239073509865348a730cc6299a12eca65002a095212dc9fd1fd6284212acd1114a909267158d6d25e508ee6c892b9064908ce2e3914e84431ad4380421783e64112100ca25171e28820fec79d205d073e50981e52099072e26784d3159106be24b84dc82df3794198832f0d6e1acc5bf41258e3a2132080c45f08c20adc0b740d39c622b42055c1610121020e42b88590106006c1c180d302ce036c0358125099602ac79c824907060b7c3ab8fd3020236140068dc88157034c0b380ab0c46020c00a8b9104d20b7c3ab81ca824b034c0b380ab0c4e18743118083024a00545c881cf03960b7c0d741cf8eae06be0d78a6114aa475c52b41cb842e073a092c38304ba077479c82df1fa5034e055861d0c4617fc1c180d3099621640fe82df050e3f4a069c85901560494069806b049208ec0e5803f0c3a188c31385ff01060e0c00d8201044208cc0e78d8503462e4418681011196309a092c2490476072c01f80ab0c3a188c31385ff01060e0c00d88590422240c1008221005e16ec11981cf1b0a147c5aa9183034611dc092424981060e0c0378183120508ee42c808300360e0c0be80db007602ac30e86230c4e17fc10082211b0a073c18684331315088616f81fd83fa005479c41cf8706006c4678232839702ac30e86230c4e17fc1c1801b039601ac020885904220b4c0e782018eae01a40fe41cf808202441198ebd054e073c2e2883f0ae6147a0e7c1fd077e18c400a81bb040209543c141cb8156189c0e581cf00d2010410bc08300360e0c06d82d3043e0c346c241cf8156187431185ff039e1d443ab81fc839f006c1c181cf0156187431185ff020221640fe41018706006c16d81010061072e00d8383039e02ac30e86230bfe034c42c8211039607f43ab810083fb06bc6d081fc8397188c30e80910c4e006c0348101077e003c25c86550ada147a080c01b0b8a147c25c800e8157020c1c1801b01c22f5c11d8a4d00d605f442b81010396073c11080ab042e005413c80690491085e10b82499fde148455f856b05b600c2055c08300360e0c070806b020229340be81cb039e088442b823b17ae003c2548249042e020c526801b070603840e5817d039e010477f80aa8493005413c80690caa42b47f742219ee617ea0e5c1010036020c11d8bd70442005413c806903960b6401885bb0a6e4b9429241cb8106006c5eb838301c2005413c806900d608ec1198d850346003c0e584df23ba00c2110c8570106006c1c180e100d62f5c10b822110b209a2110c38300360b7c2df82331b0a148c0d184df001d085e3a8875704d1040642b8083149a059c00d8bd70d0e04046c687510eae1d640348f390d8e2abc0d781fd8dbe07be85b8a628203020c526817d00360e0c070806b17ae02440e78f730036020c526817d17ae04020e7c1c103de0102080c5f90121024e27084df01231b2c00a86ce8107215c08081fd0106025c04980910eb201a40e7823b021202641c1801b042e088416982ad045609840e08031001e12e429e84a08443010422984e307b60ec412582530062003c25c8aee842f10dc84b804083fb04040e7809101061d4404b80930eae0e0c00d87c903fa085c00741fd839e08ec041809901221d6403487510036003427082210a3a12e41f580310396098491681fc84770e0c03781830901088692184ab0ac6163c2a641018106025c04981cf0706006c080822109c214748ed81cf070608ec2408183042108ee1c1806f017a096a110c00f038207bc02084e30a3a164c84a41018106025c04980910eae1d440e783830036088405e81830202010410884b9001e07040f7422f84c200c2110c0830122) (q (ReplayFast.packedGroup 6 0x297c56a8a2f1e2a31ec50c4873807a27aa35dc4db05620dd445887ff177e1aec020913102aa110c38293710cbe21ca275c4db09d61cb440282ab1002226c42790cf1b521cd449cc86f076a0f0c1d58a1889d7136c27588b106ea334400a884f114217345f482b1008216f4067870121f2061c00e86830ae21472275d08f09b6319c44384eb0562214c867825d12722b3c21f84431b5201043ff8a5f15aa28ec4fe49399272433c50c82eb110e423c4b0c25d174924e642984db09d60ac41ba88b116c211246d4815526e2320438244eb9162228226dc85318ce13ac847870d110e136a275c8b111fa13ac66448fd913e2274220872c89d713ac49c8a1891f722746b4872c8eab46f447e8d6900811aee21b843900821cb445890f689d722c421f8a51020a227c5b783770d761cb435c82ab09d50dd630b8a550eaa22c45b083750c2e221c12e8851143224e45d2475590a2185c443825d0c4218943aa8a49141226dc26a8cde90c7305c4ff47558c2e221c12e837514321c3460b8a0086eb188430b83750886110402088b10e5a22743ff8acf25110dd630b862112c20dd4636928889d7218c8a2437598e2258431083751bd6290a1baca5f12c2297463887151162185c312862109d60dd450c88870c2e214c42890cf164a28bc4cc88fa86eb1884312801f11620dd44e58755220235ba1bac375139513ae443825d0bfe3ddc2754c718c2e2952636c8b11ac235ba03fc5d30d3e01fc2f64965856a21020adc01b02b6172431189650a4a1294035877301c130de35b8c3698cb1d1414d874088f3104c23c4abba11a17d2301c02d0b8e15c4767404f8d12198c43882710c06174c2f68abb09da2134322813f009e2b1c1cc91c898b3232416f85c921e92d063348b409873170461c4c51916a3334623c72d113920b60c088c9105a171c2e846558b3a165c32a4c3f80ee304261cc8b718d9203e41e8c63101d04961798124986b15b42e54c278c463f22610c6a7203930768988a62980338b42894bf791920fac246848b030e2fd616e803097cf1cb44514be587ca0d942148b8515b22f6e5ed815900112f6e9ac815902112f5e45c8bf497971b7436f855b18192e565ca87f31e8505be30c816e97933dbc0bd4bc5867e0ba47984bad8fe62d125d0c40f077d2e1e35190328f7f22043df47b59172085c3da450183122324280416f86de05ba5bbc14b111d1dd62cc877496cb057c0524b61888e2582300ca170c02286a5aec18906de12425adc9030ff21ebc7d2926311fa11225a9d0731d4207cc6cb415385be22dc21a8b91163e2eb40a9919c963f10d41b6848a8f7f0b7c2e48757065221143d787bf0f8e2dc45f3864f030e16847088b1f091d2d267979388966f1e7c1e481b91da52cc62098ce0964f1f9c208888c964b22c41b887b5086a35a4157832c963734e45124b0d82ea2dea583c6991ede1b7a57dcf5f17d6467c822412d86e618740964af991562bbe22390a31add1bee71987270e4a06c437d4ae791721f0a419c1810e0d099e17888dd12da323c8f5826682030d64080480b802a202a0a6c84902991c6e386871a854b21741a942878e2a0a1a07fc60d174103e61528832801f03e4007409f81fe003a039c09f001d01ae035800e8087010c007400b801601ca03ac00b00e904260058108821b002c086400980120422052c00901492b76271861d0bf5063e01f803b0122063a56dc8b921461ed21ffc3ff1555278e4f189de95a3011482649ad951628fc0ba89bc89d74c942f68bf9010226b2223d0a3088e13aa567c8b112c2110c22084ea92c322c44b0437d94c60df450c42a389260a8c2464acd88021232357cc950d2e3ab43574ac98afa1d1a561c5f70bfa18542734abf802a36b23ddc1890c461c0a0a8c6151789016e2148f1712ba0f84844848b091a0c74297827300622e1482e805b001e095c0a887bb275e1312150c32d05421ed2098c575091a122c098827f00612ace2ef86d30d122acc91142a385464632378c349082a1bc460d8087108e21240a68e3d1636323a55dc11b024613b20b7c09902dd2ace00a8a7a94ff079419d8eae94cf03b45764a51a0ea10fc45888a1113e1aec35c8ebc92cf10bc246425f92be259c4808b0911aa00a412f868f0bb639f2527c1730dc5278e4f1840f13f109a650382691405292e249848b02aa3ed2405c43f020a227c2d091d9101645141558ecd07660fa402d81089477278c1748a0483f70ab40fd4a05967628e24f7c6b5113927ae0aa913a93931e8c77849c78d8e43da4cfc535143d267659d8a5c931b348c52e46f78dee0fc24c5c67b169d0cce16b927681930324199498199aa01024bfc62b14ad25f650185d3140924fe4fc8a97145629044cc89dc924b00f401d880e92073bdc4818dbd237d24864e282eb1381017602e800e920747143968f7c91fb227c0b1889c91f727bc51088cf85d6136a463c12b0759224e51582eb13f1026e04d800e910722cc829487d83122324249487b80762c3243ccdbd0f6920a616b8437092111fe41f847f1075209639c889e8fd712246fe87d3a30a0cb23e8c7ff23110fc666e83f121d51f3e16b91e08f6b2f642e687b48f870624311870a8f73230444247b58d7201023d5d09f2146331c020478f93d227ac349801513f11dd60b180908eb30b8441f406d80da) (ReplayFast.packedGroup 6 0x158409080610e3e0d3402388e31f8e242c5028357109a1dac728839e867f3c040ed82eb109a0d4c3b58aa884cb0d544e5833f1465011e17583c3060e3c04132839f008e39c40a3840110e204842e68cb710d228141aa8bfb067e0d5c4e58065120a24540798631168e2334519ca0713fa140498848cd935e28bc0f782df117723245ae409b813601021a6c2eb07860c1c43881211e0232dc0ed804b069a0994738839f028e18ec0798919121222ea1a6c04b02421584471890b1175018617583c3060e21c40908cb703b60184025834d117701941ab8a60869b0f0c4388f010ac201c41758905121624544718ec704ca39c454b839f083a18ec079406185d60f0c183887102423c042b08cb703b621341a6835700c22a4c77a9114869b0bac4268f0122621d941e1830710e204842b08277069a3f1c132839f008e1c6438b8db6869b0f0c43881211e0215841758ec70699173613b8a5e880f1b4c72d427783b6298413b807110223c043cd8e8b078622ec438840714ca18dc46681171f3217340cb8f45126d2336780879b078621c42b08e8b11760bac47188f51546246c494893b109a06f42e68055032e4cf2203c3c310e23c042b08e8b11760bac65b830706ae04841a6c8e311ea242c49d887284ef0f0c0ed8071102221c478085611d1622ec175866914c2299447188f511e2242c49d8637033632dc183835710e5066e1e188710cd23c042b082eb164a09da038c3c305d60d340388f0110e2158450283fd16660c0c0ef826f11c623d448d8929127628bc52f88bb0b9a011c20380f30c7621340cd87171c99101e01984070c7b233455445cd87860bac1ce8f99052a23321fec351145d09de551884c80e30d3413b801503b60f0c17583fd14fa2a842ca8a9b15ba18f40388eaa8b2b22e484d85cc8a771ad445c8db10b290ff613b853b07fa173645c8b6f0b9a2bc22cac8b9213e173402043fd87fa297229dc3fd14ba09dc45c909a87fb09dc45c834d078621a417d8393117628cc19b8355067e0d5c4eb8a0d137210d40c48b5d0a76123479182d91e6e0ff4396804117ce04dc2ca8706946700541a683c3117629ec599871d87863c0443886690e3a041a1a6c277002a0f0c78088710f120d345338765226228145198b3303be041c38e8a56946722d419b835513960b7c3a68c39107a200402084391f191c762b083c305d61c74592884c940b076c53048b190521cb21a6c1db14c228141a683c310e23c042b0881105d60d4442681df11623f1459d8fc6940b0d341e188711e0215843c48277116a00541758a33109a281438e8a390f0208dc5828d2907352c161758277116a3c041a68a05109a1cb45ee889e8e3b1c743cc8b0497bb1e242008aa924c61dac51c4a058ff228121a6ca2f078621c4780856104ee1b4c0ed8a6106a22fec0ef826f1cb62c94478412f89160d340974bbf8e1a29aa5b7c89f113a10dc3964add95ba29f249fc8b5127d2d863fc878094cf09dc45a893f14b908e6554924f047203a45334add95ba29c2582cde30ed62c12592c63b1be6065c7cc4277802a21a413b4b0581de0e7a56ec5d316752a8e13791a50335076e0ed8a65024e21a41ba827683b7049c0ed427783de31fa0edcc6715460bac278870d109a28bc52b8a5f18fe231412a83c310d20bac17d839303de18ec13b839d1f4e100491d89cb03b638e465b4aa385d610245f9924f18ce049c3868aa314ad2b565f98409249e045c569856105d6023442686d30c7619ba551c63b109924fe2e68b2b2136311a0cdc7210335234616b88c9031221f42488ded23592246017802b0d05219e8398f671ba51f6e188878590b2075232aca1306922772301c1031609166e2d5868b0db9145e1e09336897f1874034852485ef1c4c17b884c88a316ac3ed8af48177046c08f80ba87030db477f832f25ce38b432a85fc86ef170c25f8524867b0cf452a42ff82ea0d6405c42b7830217420edc865070e0624248848d069a09f4018813702661c2c74d85170041035e3c087850b36152206ac2250755034e31085250a46129455140cb8ea6230c2e480d3019600bc2b9914e8197034c30186210ea6230c43385c90196234438080d702fe06146c682ff008212945e687c1098d032e06986210ea6230c433860306ee0e042e4884f06ea21445f184a5024e0bfc15b80cb01ae17e43848891007e033c8d340d38ea6230c2e4862110ce180c77080d70e162b544288f090e12167406580d506ee0e044278375024e447415b8683005604ac8a781db1dc6224427086b700ba0104228939501a64d32448c6870da200ec08c91a7127e1f544484ad5805e15d48a7489184922242567c03f00761b42301c5c911861d4c310801d05fe14942528603154721442634a51882605a48da4a3b857e1e8c61549eb95461f5c54e49998132374c7d58253044a2b748d585990f0d09de30b8277216d24e63ec8fe691630f4c7448ed08fa710d41b7818916ba123413e87d291372e1c5848f331bfd21ce032800117b9200e3318e728b4f1a2c33085a70db9110644e889f08822da235dc72d21d113ae33488f086eb21441ba42278d6a17d4113913a89b71f8c654437590a6136c8678da906ea1cb444d8805055644c449c43759b52433c27584db18ce0dd445888a105621aec43980411006165489887010cbe)))) (q (q (ReplayFast.packedGroup 6 0x197c171ca5514b2298c6718693038508e60678a0114ca02b422a885710ba2abc54081ef111e10845318a590387141467283a6819f020c0c481c310ae18dc01785c3019e232411c87bb0d0e2b3c171837b0be20f6c23384888473033c46488570c6e153c0e182fb0cbe17c41c9845514ca11fc11c8f69111511fe12a887110da0cf452b9159022a1912067c8570c6e00bc0e1818901060dec067872f07b617c2067c37b0386215c31b85c30bae16ec3e185670aea188c0c491e70e1200bc35d847f0a36033c36889251ae2003489146bb86f6215c31b85c30f86062431187090d0e159c2ba91690efe2cac41581630921175e1bd85d710ae18dc2e181890c461c2434387c30ace15d41ed848d085a01042d0877f22d118de31183eb03860624041837b037e17247e485bb0d06216403786ba8be317c45328ab11efe295a0e1c63725a6070a35dc31101be419c8f783b0828b0e6c1d08115028918f642b8a628c6f0dec35686b1008206243438a0114ca321c31b83db143118de50c85e788560eac14f84888baf188c0c485c911a23f222eac5c30ce21c0a240d27d0901173645c818911624afa13fc49304fe1cba2ddc623031223247e491ed11a21234262872d2542058c368458391221cba183c18906f61c1418387c30d66170c02083eb21c913ae45c86b50e0913162e491ed11a2365a240c0831395101e0c48c26873f22940204381917221e43e94377913e22749318b6886c70dbc21a8dd286a71acc750434d86e62c6219fcc3700810c1e35b90c6858b1e3c4f642a584a6092c04f80f50a7a00c2132c7571fd108e62c18a72846b1e6c54142279caa006210fc8b9044d077e45a8c51199a1ffc35d41cd8f7e3162007c00f006102560c4836d0c461d442dd801b0902073404a8377006204cc09a821f008216f46c687ba83b72db4383419b8aea322c44641478e9a2e4a097c31d17b503ce70182c4811b3d5c36f407183021be4595925e80c70dec43e406180c219a433388f480c321c443683d10f4a23d202ac2d90061011e0388a65008e01541e1806110e20bec8378d9b011a04bc19f404780aa0f0c030887103fe011c1fe81de808f3c041e188710ac2011c13782eb11c62a8c48d80f280ab076c0308f01078621c42b0804704de09dc1758a3d08122aa49278197022e23d44718993130a018c426863b00aa07fc56a406384de1c843b587a880c309dc0318061008e0f0c780887104de15840a382351552065c0cd81ff036e3f1c0238f01078621c42b0826f00e20bec38e84071c9d066e78083c310e21584023826f11e20bac551819b00aa213211ac0471e020f0c438856104de0184031814711c6252c48581db015a1154175841906a62a8c1b193b6828f076c13b8aa1078621a417582fb0726043c336811703be2a241ce8337119206242008caa80c7018422a8047035609dc0ed83c305d63c04438878904de15842e681470cda19a408b81df025e0e747cc8337139610040cb82df04ca22ec53b80691ba608d46c28a690022291c55b8063150606f439d8929095a25d47ac41479e020f0c4388561008e09bc17588e3123608e404681ff154603ce426834d00aa00040cb839b073e10740794055808e3c0413783c310e2158447a893b11e2249c471891b05d606f460c933700aa03cc01981470c7908e6369812f0549018e1378c190e424cdc426893b0bae17544704061808e09dc0ed83c305d6018455089b90c6e3c04438834d06ae018c4c3826f0ac2238c47882391cb501860308a05011a07fc183834d078621c404681ff1e021584023826f05d626cc53b835700c6261c47188f1047308e448d892718321312183c061140a18c4183871f011a07fc78083c310e21584023826f05d629644d78381176a0d5c4c3810711c6249c48d84c5837a235c2f34381878626bc1ab898704710c1e0308f0122621d943188a05011a07fc1e188710ac2011c13782eb060e4c4418181df11c623d4551890b12762134439804b04710c1e0ed80611e021e241e188710cbe44c42628765140a0234034863105be1584023826f03560bac1b6822d03e2010c11c89b5136e2ed40d8872111e2237442685d5136201cc1c042399e020f0c4388561008e09bc13b82eb06ae018c47188f51cb63f1c48d893b03624cdc46b80f280c3281418382390da60f0c434839310e204bc030833f83be0a92030c8c905f60cdc988806113950a9602383c310e23c042b0826f0da60d3472d412f808e3c0413783c310e2158413b875b054a0d5492781df1f8e04bc19f43078da6011c13b83c305d6281478088710ac209bc183875b054a0d540ef87691f8d0c1e0ed8307069a01a44d9434d808e3c0413783c310e215840cd84ea860f011c780826f078621c42b082eb06ae018c72d819b11e108e646485c1060e1b4c1a681db0af200f4023827707863c0443887890ac209bc0348a7d0cd236e411c8a9b1f8e2cac0db884105be27621a6c579008e09dc0ed83c31e0221c42b0826f00d20d344d9871d0cd23f1c47881b703350d360238f0104de0f0c438856105d60d5c0318e5b1b7231ba183c8c90da62814780878918c60b7c0238f0104de0f0c438856105d626bc4e58357054a018c7338e5a825f18ec72d406185be38b4248812f03023164020801f2201011e17583c3060e32dc13b8f0110e2) (q (ReplayFast.packedGroup 6 0xaa45b4923e818b17143ae40938972476c28e4011811e00bc0418785035607240d281a302160c3c047802d00d2215c046861d0bbe2804240808306f602b40c1800901260ec45b484370896286417880df0be6217430e875d018a12142448011056a082c4eb89db16ce274a06fc4370c3a037c2fc84cb035a2e94402909b090e0aca0d6c8471836272a0c1c17d012e037a085c1a50392023c0168069011a18742ef8a010902020c05685f5035a4254265800900820ec418684cb086e042c453884705a2272a085c437114e0744402855c817b22dc4e3839e8127064c00483b10d9a16642d0878708fd023e034808d0c3a024c04780bd0216060c0be86cd0a4236320c1c0bd011a18742fc810b017a02340348093011e1874041837b012e1b346c68593017e146c18881f906f60c44034802b04f609d45ed848907624a82085c0bd0632023205ec08d00d2024c04788570c3a2804240808306f6217426584e109c6042c10d8183006217dc05e8519038a0c4210dc85d0bbe0dec0568859061a17dc04b80410856123424482d71195042e1bd86cd0be605f40b180df091a12240378bf51195023e30e837b011e1b1c5b486c9086e091c0c18031059e122c45b85cf018a13842f9886102160a0c068821a85070c440e2805c818b18742fc80c50909091e5b484370d8e1874041837b091a122445b82cf0b9e00c403780df062217cc28d81f990b2075682881d4811f1874041837b0bea06b404785f709c6010442c88a5086e131c2e78525018a12241678f0f114d024e046861d01062174049818302fa00c40fc82470bea4034271839e848f060c018808306f621745b482cf086e122c45b900c83f3020c42e900d02fa01a404685df14021204041837b015a1d2c16e81f90916091c3668041063210ac265830c848f1874271831904860a0c42f41f985ba1204046806902fa1874500808306f602b44178477104e07e418c86870d9a166412182750f06091c1d58fe4848f321c5324243872e0c420fcc8270e96177c26584e3061a0104123824303f20aca049c857011a18741bd885d01261384271850d0742038c072809700de010401882cf038a1224249922d086e20bc465409390ae023430e80830bea0dec42e868701262da421b81d72019024e049846703af123441b84888127217453288cb159a223a034c37b00d2075c1f5808d0c3a0b8c25f8507008217d4343809305ae12242008abe8a0f187435e85f4897f025c36085fa88ff3f940708a6485c7005404685df1402120404180ad09962164186860305c5075e034885710ba0054046861d0bbe2804240808306f602b401781d71196024c39783db097e17d21d0c06b0a32037a0ebc02f011a18741bd885d03ae17141d083db0c06179c17192e70a3615c48a943a18b8a21740eb8015011a18742ef8a010902020c1bd80ad0742037c23f851b097f132c42c830c88ff00b486085650ae2196a1d0c5c510ba075c00a861d0bbe02b442c830d0996148c05f85f8861b35540e882f115ae321c20c80e11e621634151c0011c3907465108c77138903861788ad7190e10646e28efb1e62163470e803900a2013449d884d19da0e84131876c80d3215c42e8015011a187450080830546075c034847f0996038405e88591aaa17dc1868a1881c305f404684e300820b5c27084cb10ba075c0348183002a1874500808306f612fc1f58031062244e40e281d1143214640708507107e1f5456b8d54897f0234265885d03ae01a40c1861d1402020c2e2852f0d0e17dc06284bf0aca15c4949452f802a216450c8c871aa911fe0eb80690c3a11fc2e285230a4303142fc447f830618741bd83eb0d0a00c423f8311038a17e406290c10a323604290447f8c3a0e5e05e85f8863318742fa406982fa0b8c18c92e7008216fc034431987b6020c1bd842b219a0eac1218251049a0e5c3ed924501a24772171c3db09c2138c020842b219a0eac126924480d318742fd8069018a148a151c857002a06fa049c08d25ce1a1c00a885710ba232c1bd8093002a08e69858a6481270f6c844408d90ae12045008093002a020c1bd80ad08aa08e40f782a3019e09fc18c8401086e10e40208a190af2204442e8aaf04aa13bc6c8913f1f82161c0f58b0912f20b8c012811b01190b8e73682e30dbd0c6600a827f076a22dc0f7885d155e1234245816702fa0b5c02087ff11461a1c23f40cf916e00541bd83db16b210bc067831d091605f416e8109001201ac3ed42a390ba2abc00a81ef08aa297c151831914320f6c21783ab074e12240b3847f8dbe29621d3c29f0a5d0c6652a801505c50a8e6d182a285c7295c3448a58854709fc0f7885d155e09545318e8d078e29542f68da514b109fe0f793a08473020c1bd81890c4622e42e68239076a0fac2e18ae70cbe4e8211cc0150e5e0a8c13f848d112248b43968704819f0f6c4b340938472033c5008481015a1154277885d155e299442b809305c6295452e8ce306323bec52c8a63185e1a4c616866d0cd61fbc7998e6d269d0c6652a885d155e2964425869317020c642f642e390ba2abc22a82e281272174557845501260ed41f583db0a7e0b8c32f8a1905e21064643839d0d0e039c32b409388aa0e9c52a8a590d262f0c4478a190802180c6f79157075a1a549228093097226421d3c85d155e) (ReplayFast.packedGroup 6 0x14be5838e1b176d070e58381c2884f00e421342878e1a2e2c63287b684bf359c143852d04bd148667286dd10da21c4734855b22b11476423900686b720945ec429d898e0a72192cfed20260cd214ec7af0ff20b8c44e421d9cc208720f5c1eb08160c7a117c40d014611820a0c81509b6117c0a08464832b405c3a188f1032a3d120aac5c10b8e232479d83eb16a205540c38b7f045d0a6e0f29018827f0d6c37e886903de0b0c19282d1053a117c87e8463027e0ed443583cd077a2bac5008c451966247c4bd87d50b0216d414d8f6f02d229944d789e714320da48c48ecd087e0cb4153872c853b0d6c16182d1064a1bf414e8e831b963114575886b123e11940a081790a3a25ec702857f053213b42da451d86b60b0c168829d188a21ac2328141064a3a0c575891f0dfa05e40568167158e372c434888b14ca147412a8a55267217ac2f6857d01622c2414c8c488a3b16940f7865f0d6a1c0c30a8a430b52004c5d88b0885a30f449b3429d88020d6c19282c30dfa0a7401a814b0282104c0a7846514ca21ac10687d510d207bc67582d114a90c963d0856a853b0a7428e8cb30f462bac26d413f86b60b0c37e845f21fa3c2c231886b188a32cc2ac8581041a2bac48f829b027e0794192429b858605e428e829b09d91476409858110de2c241e78ac68a3705e423244eb8c32062427544ed86be383a264c18906d20f6c214848d11921faa088c34505d20c0c7a893db19fa23c40228110887308cc6d44437900a2da21c3c68909d90dc621b8439008222d43ff8b6e86d70ba4574433d8072250a190c38318f90b061b285c70b8238b45fb42b39a2e36ba154c2df27950a067ff8f4f165909e617780f084672144119424794024ca42078fc284670dd45328127145e21a479c8233048e315c500424791860dd45328fa90bfe188430b8a4314aa095419e8bf884670dd452d812714ae3544333866914ca28bc4e593611cd62b1c099cb870d422c22072c69d0e1a3bac9b08c3b201e190c26c824680eb18940938021070e3a6c432818901c603940b0813300ea34c20fdc2c1139106a60228320826b00bc11940e581ca26843848891026a3ada099c8c30c4a21940c4838701c604cc0d48f8902c2124441c91ec83530e1c0c488c3056620c2099c62503120e1c0718e9b118600f42e0883123da1c2c2cc859d099204d4255905b0ee5034e02085c10d66496203ac18901320b5c43e8491050204cc0fd82a9035201d428c40bf8ea6172405f82791fbe0dac00e86b30d6e034c70b412f825e146a1b5c7530b923f7c1b5859d15c5034e06980410ae62f32097c371085204bc197832d07be2f6c9ca86c503ed146e1b88429025e0cbc19683dd07be2f6c1d982a718f11436487868b0d1e2b140458ae88a0f22bc263cccd138e3312262c8a121ba209225fc88311660dc40829161170a1684852448790b227b204fc09f075912165c38505158912065bc8b09245511fe2ce833102c62dfa113c2270171032e065884c8347068c0fb42ff80260bfa23bc92d1589098e1318a8688cf04a45ed444b8c9a3242223cc99148d0e861da81b106010e7e2728d1e800f212417682ef0e52001c929438986aa0e221cbc047143d06ee5398a6b14de06ec69c854a871306dc182425f8fae359c6918e0d103a097c765433b84c22fca18cc3cf207621ba0adc75702b50c3e0db82e906760c0215bd25f0b82171c15b8040825f0dc45c28429025e46ba186c7e515890c1e5818ac685c7227c3ba877e85a31ad445342cf807e00ec04842cd969e1ee2159c7cf00810a0e0398faa84ff10ec36a4247848e14c213dc03f0ffe1d6213ac43f10ea2e0a131cab314dd091e4998ac4848705b47df423984721f7c801888a847330f411c8b4b029e2b143ef8d671a4621bc436812304c6154c57542398fbe20741468c2884371f7c701881c83f300fc1b68e2d1755075e0d983d31f6507467f090cc8393048c72d41c58f260f620dfd13110d906b63f1910e80d301a442641838f321e5c563410b951229c490b8689002a29f206fc64b0c8e37cc33288f081a336544ec8733141d032e17482f113ee2d6451440c5899a17ba040c081068e0c9205fc3891602032a049c33116ca0cb2047c7f92146111c5f3408d8c0e135437840699aca289a008c08d0022062430e80690d5617541f582e3059901a60088857011a0dec047806907b602fc45c81be811f062430e84c51f9101a6046801110ae18742ef8a010902020c056806907d6023c0498859017e22e4532875f061a2f3c6e240bf90ae062430e808306f6160c18340938c3a1b9c3768306811f2804046801103122cd452f8a191bee2992034c011011a062430e85c3166a01a43818687047101a62408a01011a00440c485c3166a217430e85df010602b42b888590eba3de4186401190ae01a400883b504fd00460348857011a18742ef8a010902020c1bd80ad011e0044188809309961384271806b10b2037c06880bf0bee031408581190d920c32085c0410d9a22dc41440c5805e217439788cb0d92031206fc4cb018a05f404b80e2818b00b40048041219a35e450c82f1035a2e948b587870ad2483a049c37b00220c44047808d10ae1874041885d048617d42fc8687017e024c1d088592122031428e84ad0ae615943ae81d7080207ec8d581a90efe))) (q (ReplayFast.packedGroup 6 0x2da43e88040825301d4052885a820b10fc19a81dd014a005408281a7076604a40ae91890faa062a082c219014a10fc197833503ba07dc365810506ce0b543ea847724d240c46b5421980ea029421f832f066a0a9c1d5830b10b508565f281bf1a0d078601d803f087e00547c091450556175a0d2cdc10ee227545478ef913e1064e1c581930ad5041621f80a5065e0d9c365833503e2078410a821903be06947f68b69064a041404841e19dc623b45e341a58d96077c21f832f06ce029400a8a57231206948988232834b10e454a418b9b821d0a082c593107d029603a82591d9a10fc0528335054e069468688ed1706039c531801514ae221c42c810503be07dc85b82190d961cec0c581e104ba4eb41fd8a5d14b208cc38a804f14a9041612c8ecd087e029419a8d0d054e095c0d288ed046e298c8af86cb020a0b5212cc259076a4a64531425994c6077c1da81e1802a07820c5cb690bee46242fe84ff0ffe2e62052c43f002a029423383aa814b01d4052843f002a064c01f82ab054e0a7c8c48f8120ea09641d6846d04c23144167807310b217cc04c818b072215343a684ab09761cdc498426180ea005421f80a503260aac7c082a704b20eb423683b520ea4624343807714c6221c46986b504c20dcc12e933b0bda2952130c075002a4ea409f887084b3005421f80a503260aac8c4829f007e298c9ac8bdb005a153412c82cf0be612ac85b84bb0e6e1cc42e5883f1b8d0966052801501ce10fc0c982ab1f0246243438a6314ae221c0ef86b51172421c12e824d0c8a04fe52f89cb027e28ba126c07514c1064e1c5825700562f6a052c43f002a064c12680a4832747cc09440a5846e02940ef872d2312298c082c7d50209041e2ff85f4820b297452f878d1319029603a8015087e12fc83a819314c602948c4810504b2028402087ff11a62f9423d8b8301ce2f6c0878015216e295c52e92bd10e20f4c43681071be62cec262864884b3298c052918902c2005419d8a6d04c2096219dc7d500ee005452b8d9d1ef62a1412c86350e2a1dda12cc077002a21c45f883b504b22e0c3ff81590081058603a8aae814b01d400a843f097e41d403b868702c22da4052836f06d20cec6c78cd314790cee00a8a57155a3674518833b13d104a61d5812907651316177852888ef10fc19a81dd153a1f5492644398faa0dd68788334861f15ec3c042d580ea227c2b988a684ab01d45538a73155a3dea121c25108760b52120ca4b110904be21a84c5114204bc19682af16d101d603a8a19109e433c0238a62825f22746b48b68824f05cc12140df81be19843234075a19e04bc50082e9048201d40938255133906960d2850a852711dc11e424180ea2144149812f0a0e09046e08a0112561afa149c07509420904428812f1402272c8168a5a8483029c21c80a7145e21440938a5714b2090403a8a5f08ea29640938a5715c236a2120c12f1402141c8158a64834324ec14940bf85d2432203ac851034236a403a80a70de101d60d08da90de20684427837514ca4f5c4618a5b139604bc5008853017e279c03a8a43135e004c53f41a1824e295c3b2812f14020e4c4278a6314b2187c05389cb2652214452d88530e1a279c91d82e920b2297c82a8a6512fe0c3c1ea83d30c9a21347fc85db158e240446a81a10a0a090230fc84f14c628bc09381ef10a6187a2bac5750ace1e0a307caf31e7d12fe0d384671a190bfe30782fe84672b8443789ed079a28d2097c84f14c6049c867812f145e08cc0f78bf2825f213c42886d7024e12fc79c88c5025d1bc6429823313cd1b5e42786d68ddb1a8424246d7824e298c053843903de381a21cc8530872279a294c52d0a522b92325c64b0dae1922368c3511df91b363ee910e8d7738dc36f8ac702420f2c18146b3836e3be41c48301023e07f234ac6dd149e031c563464f95d63fd20b8c3cd06a22fcc437866d0cd61e641488aeb206a10440b842a39dbe0bbc962419d8e1a0d448a8828103720bbc444872912da125c5c6400583da06740028c02835340e46874049809206a2070cb6b05e20a8c070455789c6010225ac55709690a76454829c8c6f0bbc46e417182e21a5c562417182e2222a314ccaf27b5188645f83e1085e18847be462587c222b42178f150c43227c39c815d15f9185e3a187470e2e1372301c299176d14be282852e81bb1f8406e45fb8b6239da14bc41f201102f645b80bd052e2da205ec8b71fa202f22f8cecd231209445b445ef9d8a2d22094c1290011072e3ef884905da0bbc59381cb0e8112de3ef8b6309aa2ebc4ac8746816f13545848f83016d02ce05984b68bcf100c17883bd199e362c1cd81dd1639175e06a846788ce0eca06bc67d01ad1756464874f0599051e16f81468b9f37147958cf28b9b17243a5883a8b8b3f6438a8b9519623e1c644814f176d15ee007877e854b232481088850c9e2dc2007c25104960a9402085391d02003a02ac8c1169e15ec245818700a916ee21586288b6b0b7c1bc848a8b5309b40638e5a8237046c372459d8e1a2e545a445879b2e3a822c1c2990e8d160616f887c8afb103456245738e5a234a179d04705e60c7a2b5c467075515964558af9101514ce7be8b1321150c9621f87ff0e7202ac0ae8324894714cc251455d8e3223722a9c01514ad152e53c8015152d) (q (ReplayFast.packedGroup 6 0x49ba0d2c1ef16be28620c2c0d70ff246241218b68820f312c08540d78ff2035c0838d01011e032c02f81a5030a0e34545418580ea041c408801514ae1fe4005805f0196023c06b88a70d0e06140d281e10a26298462689bd16be26a20f0c1e113ee2d7c4f041e188aa4dcc03a8aa714522a5459789da834b017c065801503dd061603a828908aa4b540c28d8f0cc62ae450f85e7140d06160d28b5f10da061450f8a21138a27ec3d381e5171640c42c58bca834b01d4513931d13b106165af886d25da287c51089c513f621c43d387a509de07941e88aeb171640c42c59352820f035c086926281af01d400587f916d2229c06b81070082057c0c285090ec106163fc80d7021a023c22a8015030a447401785630eb106163fc810d0efd041e03a810d011e115400587f909c6165c2c887610f0620fc139827a81af1fe45b488a701ae041c58a810d011e11543fc877f049e0612083c7f916d2229c0478455034a1fe445380cb00be023c00580151022422c2bc85fd03de041a0c2c58f04f5041e20080770132061408381e1042a21c451441e188aa4f4c50c845516be0ee41dd8a8b152a276c4d693b105fe193c37240d780ea1fe45b488a70802227408680cb00be023c22a800b106a1d8406b906103c2142404c81851cc20df20c2c07513b226ec1ac8184842b11547308b5f135a11820f0cb69114e0696302844881af01d43b08b69114e100422a80150a1217d430280770c3a064402081ef0cfe168c2a1807326b2015c22481a501ae276c14d8a1081af150c29c80d6834b01d42a18539154e035e43883b501ad064e03a885a830b01d45448aa7144e377c4dd410d8f12032c02f8015021a032c531415d868a40fc386872705d23be40d881b9109a19340f585db1be625b448c894111e20b1c33093b10aa22ffc28680f10c8d04360f7886c82172da444c86ea811f01d4065805f002a023c553810b0f1201d46c7886c821701d4065808f147a02f43fc805f17de042a065c7af1152017c3fc8b1106ee0b8a047ca2f20aa002c02f87f9002a295c5178f5f017a023c5038a691506062c50f408f945e017c05e8aad0ff23d7c005801514ae023c5148a1b13f628842e986890e1a21345708ce505d22d1c3d29158811f02f43fc8f5f0016005452b88870eca2044047884b0ba6176c2ec897d14e629ac5708e8f168e1e941388ac715d623dc4cb88d503d235dc5c5858b23d61fdc1938d9100660d2c045408f80be02f43fc8f5f0016005452b80cb011e09a434482f1177e2132065ca11092a2a52047c7f91ebe002c00a8a570cc6005452b864501ce023c5088a950e1a032a047c6450a3a2d1c1cc884c80bf1fe445a889f021a2c5450c87f9116a27bc52a87f90016023c45a893f0802043458a8b5b00be27bc00a8a570ba6057432f87790b9222d4311870b0e02061439684d1235905760ae82f10326328451b419385e22d7c6508a9482bb284412d8870818b1d5c00d86231fdd017e4f78075002a295c443819300be03145388a2703162a4a062c05f02ba0974062415d90922efc3868a490c0e050e59c844a818b050c0628863142d050e28f884c818b181c26a80c480bf01d402f80ad1412283c4fe825b12fa2ad44fd89ff14061c3423084d51b8605746468b8b02860be434d8f5b1975064e500801514ae09341a28a15146e28c40c5c2f100d31c346e1405f80d201d48b88a0f00be28f2034c07503261824034818b1412283c4fe825b13f6269c4ff870d08c213540ae8dc3191a050c0588b8b05ee1a6c17c828718463772034ca0300d229aa0c9c84b0ba629cc50d8a31077a21c431d839c831701d4304806909362884535869b05e2112a034c70d00ea2134034823b0a3e0bc418d8c8d142d0576426886317f2147a086c7f9116a1ae444e400b801622d43fc810d1a0a311a086c00b116a3e3a005c00b20aa0432094c25515150436005829d0219035e09c80d6821b216400a81ef0446279a005c00b0ff2005442c8855113a07bc4f388b70445002e00587f90f5a1dfc2cc809102c621548e8810c80171fe43d6877f025202f41bb88a9001603e4086c01503de4e7a07ccb0b20c209440208b6902b9002e3d687f906ee22a405e877f0252005400588a71a0a03e421f844307520e8c02081910a86165c29c85fd0cfe035c895813881f31fe400588a708021eb41bb88a9017a005442c81ef193d002e3d687f906ee22a405e824d0efe04a400a8a570eca1a1c3648b690d8e064412880f9048a062c3a5883f0cfe158c42c854900620fdc005810d0271062e03a8527102234840d2818b137a26a44d5819316bd069650c81ef18fe298a0c5ceb30e3e064c438886d0c8e0fd40c58271022a1b7451685ad1f8d064e3318486831731341fa410b80ea005452b8a710ba6042c5538d8f0c8505762a18597027f14642fe41298f5a2d82047c8b5011d041603a80a510b601d400a843f020a04a40c984bf20ea02940ae873517ca0d9c5318a61027e21b2094c105087e005401f85d7054e41d40c5812906d20c2c13a418b80ea0054082843f007e175c15382ab231208dc0f080a502ba1cd452b86b51b82234c8228be5183e225c0d2886d0cc635320aec075020a029400a81df025207bc0ae880123121a1c1678099042a29820aec43f002a064c25f907506d20c2c5c1827502b2) (ReplayFast.packedGroup 6 0x1a243468a7483e32aec2fb409383e2024a2f9c70d0fc22d122f6c14f203515f6024806488171a3c5624351881615f2088c3511e9a04422f3c3771a8d175e0c3847321ad17461be853f07d60b743d98071092508b6115822d0eae007a2e5c35b0efd15ee2bd850088d722fc23592a108a6221461a91ac8b2305f42c843af8d9e0ea216cc8c105b2262c3e185c3169d0ea6125903d0b760ea41d745b7808e2862066c619019916be808888b1c0a223219ec37708720cf22d6c0370d510c363f3830c8b2f165c3bf42d991824f2c44282d919b916663bf824f0b2f0d6401840cd9b2e03322c7c10316560c3a2b7c8c1071622122b6c2df16e222fc2c7428583121f2446082850f9a15bc2b64591812e1874526428585b20a149e5458f87e60c8219ec53f04d70ddc1c88d4681e71a6434b8889103e09ac701833d01e5070e34686630385162e1ac8d468af723245a783f307c22dc44c585c7254246b46a985d48ae7325c81f81b10372080c12f456d91823374385456b81fa0fea2b2c2c5192915460308357137e26e467789b484ef2a6413b8a2280c301841ab89b08a9b16ec1d645498716351a2a3d08b22e50b861fa83f684fb228447d87ff211505662e48841107609f43ab82e081b3056419a40c98e0e1c048d080d90191151675081908a8300bc01584308a7f0df41c680308a6f23244428cdd0dd21b9c81082dd0b4238b4247452986ce351a0a3c8c9028d0aae16b82ab1081149e1be838d17ea149a1a3c013068e0822293c8c918c621142dd93328a3f040c1cc83f68a3b17041c887068a331d3446482df03022e4c2e8450d87d6171c92c44a98952388a285ce1f07ed14261ce83f6852b1d34407883d05622e5a149c2950525141e2a785071c1513f61dc84fc8a0f08dc8b183aa864b22a429983251f0113fe346852088df10a41d591612112122c686846e89fb0e8c01844fb8212002403544f7a06a2dac56244d38bfe37940b044c5958a24cc3878b171806127484244bf9e66223225dc8bf255d12ae02f85f4873b0e741b980408937351c85983fa892b37743a14487a26218f223dc47b13ce215c6ae8a6288f7002c898826114c5119e23a8a5e857726d483489b081ff16cc30680ff08ce293c0b682ba88ef1f8c3f084db1612347425a903f0f3e204c34a446d89ba25ac4b7896d03ce239215dcb0903fa30aa130c8a904c214ca093c5b30c1a372c40d881f057611b426984670d1e323c4758477024e05d472084fc88ef1b9481c86651f7d11b62d9881f057609ac6e5860d09f613dc7208f4701fe1b94347868b0cca2bb2233c5b30dc6376c093421f8c32087a225c3571432011c4de4449903a156c40f444384a60102156d073055a144a165c6a716ee33aa079c0f305950a861b282a082af0bb40ab406d8cda01b2187d061061d08e63c6823885c702f4171443980561d22218c6310d0500263188008821318c408443fd8c6215221fdc65b14ad0fde32c8a5687eb491452b43f1a63e295a1ddc54114ad0ee633c8a568753194452b40f781ee295a07ec0fd14ad040e0818a56874719dc52b439d8d82295a1ccc6b114ad0e463568a56871f1aac52b438d8cea295a1c5c67314ad0df63388a5686ef151452b43738d7a295a1b3c53714ad0d6e2a38a5686b314fc52b419b8ada066a1a7c86925490cee7fc907c867310d41ad4331869e2942193c351166d0c6e1b78980826f04dc46341e183c20582185c36910cd056e1b4815a85ff1bd437b41538536054a17bc8c107e10b9621890da85c7077c31042c783be159214fc33920490a761b28ee4826337b409841cd9182073214dc8b710f108461bc821084f71d5c60442538c2a4412007c253001d09d6455875484e722a44814269995a0932029cd4900a509866de8b6884b7195c52b425987fa279a12acc9513e5091632e8a568113135474a80890fe61fd44884243887a0cba10cd2c114ad07ce7508d9703e60862119c5fd0b222f84273421981320dcc1984215865a0d941b68e4e80eb01d44fa40d180ea03420f7c0750b5d069603a8afe832301d4316418580ea0b920aec0750b6d052603a8ca4827301d4477410d80ea4cea083c075143903e603a839081af01d41c740cb80ea232a047c07511a5018603a8a7080bf01d4317405380ea2a4a00ac0750ec1002e3fc800b00be032c047810d00c2005452b888714c6296c0f78871079e0f445af886d04ba1e943868ac7109a24545f786430c920524029404f809e2b82036c1730dbd01863fc810d034a131c065805f00da0184560839e80db00540f78b15114e041c53140618ff2017c0478455021a069403080d717520054065867f0d8e229c58590610f021dfc18783a30a7203e4018819100da04e2030c1a5030a0e4c12680d703fe177c065805f011e002c00a8a570eca20440ae807508aa27d400a8a5700c2277c5dd8a0680c3115400a8a570466221c3b2821910e2198c33486671a7e27b43d38fc505d20184478899b042908661e689e6842b21340f58df303d235dc5c5858b0fed057603a845513ea2a2c54a8a1113ee1c34174884d0c9a45442ed81eb042a0f2c0ae8de90cc24ec42aa855f0e5206c46f9896d1232250428682c701be2ffc07842158bb60ba47d981b11be62504147817302ea43220d2c05f0196023c00a81a514c5078603a82e5025a))))) (q (q (q (ReplayFast.packedGroup 6 0x163c14083a30c8d0a063629163075a0ec421e824b008200c41bb83b90ad5068609e83f7077200c2028ca6500d2204402581a1145e056403487af0b1e012c42b825914b240d452d8a0112ae279c2078bbd1772402c140906d05d230147a6884d111a1a1c27b805107ee2bac70e865f276109ee7988f34834329645178a01081e0d1450c8e27190e0d045e1868111ae16340708b090341093e1d883b9074619f20daca59125632720d2ca59145e40ac50041a182ea24f42f1415990aa0564532419d8e1e1e540ce415982b24d920cfcc89150906760da872682ff12043714159809618ac51781590d321a5c42b8a5d14b624ac1d289e720620e4c4468411100e00e40d084c482b3012c52c406980d237d209ec3a30b1504d63bd856a80d32154517804b14ca215c52c831714be096452d89e7089a2f047068327171e2804265888b0d0e1a5c34c85fd034a01dc04c89af02ea30447df8aed0822118a025c24d14ca067c025806882270bac1db8cd717f5000e6478ac51d861b440ce82870006065a025c85510ae1d9451789e704b2296c4ab804b145e215c12c8855022617fc3d788bd2422093c200917519ba22148b183e90b8e3b3c385870102fe365c59581592529044e42b89e704b228bc3b28a5b12ae04d4025ca1908120bac1db8bfb1be236bc1408c4f07360c0c0d8804b0c82044c09e413594b6215c4f38259145e255c3d78765117a0e4c25a9211170e1a84805824f16122b146478401127a24cc8ba8cdd110a0ed48b18135109a193c18041358b8e153c52d8a2f10220bbc0cb83ef14aa365c9458707148604d40b3871103fe302c147406994ca215403483a4819309ec2c34069945e142c42b80690192370452e8a5b13ce24ac44586871d4226bc40390852576402c26584011136127c2fe8507158e064461f450b819224ac7dc8a54899b4a5452a90231485032606483a59256389a064c38b033e01a445e82490a2e22148b185c7019104d600a81348193296c49590311116077434383f7074a03221fac52d0c41092628b838b16e2220407e90cd0cb20fda034ca65145e067c034845f0a16215c13483f50492332450093e716d62e1c80590ed063e323c0f4873f0e7a37cc26643f59402215c134840f049f1ebc45e888d0faa093c66e83f48a1729945178a01081e4aea22fc8bd07160e3c22883f7251639d40e585fd0c323aa2034c85508be01a4532819f10ae3324124888f0d0e143c3d788bd071622142858a1880d301a453244b58f5e22f41c586471b3101a60cf845f0f5e22f442b84b50802278c8ba8cdd110a458c3238a01081e0ba451b8069146112d60cf845f111e223434387d5049e12d4287cf7f14a9117e42a8a650a1e0e2c0cf845f0b9222f48a485f28a1f143c34e8a548be71c04383929d07ed145e1c5851e88bf2994517850f257637049d5840f11124e645d78a0287eb22141da916308be171c4b2419f90aa067a1f3c38f1d4108068a18a0d1012275a0fed14d0876161a0cfcdf5033e215c12c41f3938a07cc4d4419f833e28ba0f6c39307ce3f74446888b029e180a0cfc19f14c9072e1c785f4835f0e3c2fb419f833e072c0f686150152326c4458687194608020cfca6507ea07b41f381cb14be145c52d8313164e3f745c385df09de02a442b8c8f167a24bc4ab89e70e862e3c0fe81af18be067a28bc0a9111a103c50043e78a2e1ef41f345e388c640dc23041ed83da2992224c6870bcd0a8e22485f283db0a8c517419f833e07b2151c0a914be296c52a885713ce38944ab82a30e8107f658486b30f6e411c0fe8f5c8547222c59385e3054519661c8804087eb0fd453284c11c4d100e1ae89ae87eb215c1c98a6507ea297a133cec3100e099a1fac40314b9072e0e5824c87cf0e2c2288517071e0fdc2f3835b07ce092c081804107ea0eac158920e8397299451788550db6297c054840f0822104c42b89e704b2296c1938a4312ae2eb481881cb0cb22b1458486b315d61edc1e58f5c8c6f1b14020461f873201022f9ce97103d17ae3698f348b2f272c0f989ae8a932b7c2cb4517871e12d61c5854906b20d6c8b1803105c203f434844759c662132228c38f0a91100e23a8a5b13ce1c3c39381b90362099a149c14f131d099e61e8ea70fb2400c0a7829280f7100c074404588060edc022822f0222176c2ec85a700f6099a0cbc2ed0c6d03b607690be824f1bec56240e9876e0bac326884d17f60c0c627839b0bb61904074863b032e313446f890b260d03be1758df301de24dc28b88f0824b1c3430681270fc616cc32c85f30bd501161db822f022204946f185a706063014022826681ff17642ed8c9708a230543c581b10d9a37cc46a8c8f12be1a3c07f84b48bd7303437286e30cca2bac205446d8d1e1a2c23642fd8e521c9417e88188b630c9c17481eb109a19342d886610cca18e431d88f101be258c0d884b50e5116c636f86dd0b3616c460644778bd6136423b85ed02da2e9a236c2e90c9a21342ed846d0c3d07f61e581fc8cb31e74612465782e619941c34651815a03e2151cec30545000e001849d1b3d193e0d88df28a7b14f43bf464786b2163c1fd463593ca27a4318c5d30d3a3ac20f8c6b503e10a4e1498b228c5f039c5cf462d9f72222c3468a688c43212c3244543965635d489a85431019187e5658b8a8c13) (q (ReplayFast.packedGroup 6 0x2e603d936a808b000c05c8045017e0c4c42b845514be02a45a59031080207740f68bed255102fe0018a5f12ae28040548c551bee02fa05cca6514b601142ef80030da6297c42b8a5d098202e40458af512723a9c61e8a190afe18fc0a7841b131d022e52e89e7014e482a022ca65008a022c00188c101be2864074885701dd03a60018857015e279c1c5805101d214d4172804081df279c4ab8dae81d30e2c13540df80060f84214895d00b63c5c6b1836f06da09440fb88748117000c52f808b14d61f7c361930f071603a2045c00310ae297c13486d301be212c50080af01160e2c50c80e987c215bc56f80fd0269037e001885713ce255c50080a91b5e315405fca19014e272a022ca65008a215c52f89e71b82296c2608003118202fc07480af14da0e2c06f40e99f7203a205fc0031b5e02fc5118b890852257402d81dd06de21d2076c28505b1011642b8a5f14b6280402280e98716297406fcc3d12721a1c5cd40bf8f16099a05cca5d08ce279c3878daf04cd01160228a91151e3e845354045815e01144f981f1153101460288002816b1e2439180a398862212022c0af1fba40444f382e9178a21345628e33008a2952045cead1e6210646438ad71b8a3cd418680850bca11d203dc00307c210b444283ad01ea2b7a028c399027a0fdc16680f715bd01160428f848067174c790400390aa000a00cc96d0031009634780a30dbd00664878ac501160daa001c24d0286000c42b89e704b2009400c818502c228bc0f082610132296c91d89cb14be2fec7798a1903ba32d200cc14310ae096401283130006279c2a9888714b228bc52d89570066212c12e85db0bb21b441308a5f01fe049452e8045003205cc3328f4d07961b7c2cd8cdb060219040ac8427036224b499b40458aa604ec347816d01da2bcc35d8a190be20e8446a40198006154c517885713ce221c12e826114be03fc52e884b0da2176400c8a1917f603a420281b11be603bc2d38c8e8033000c1308a5f10ae011457580188067255c0a18857004a000c4f380330016098419281d28067255c0a18a2f14b2215c12c80250626000c4f38553110e297c01981730cca3d341e586df0b36336c3478daf084d00ce001885713ce050c12c802514b200cc51740458a9e38348b187d50be1006621f8a2f11d2136c81881dd20ea0cd403b8099135e03e40ba80b903fe0062019ca5f14b6154c1938125008a295402189571d860c5c4268daf05de014409d8033006a1a3c0b68af305fa38dc2f88ac7076a235423084991b3d014676180510f3a169c0d6812680a32b1c575891511aa136c0789031171a135c24e8fbf1612192c14c8462808b296c19389570aa61a248eb865708ee136470688f1032e0a3a021ca5f14b629742338572804b215c0a18003008a01ec50089e705d202d451781610bfe002c12c855314b2296c52f832712ae07ac10385db0bb2037c0288043004a05cc0ab8df312da323c0ac81b8808702d49378161030a17fc0218279017d037e319863b0c72031c0ab80de840f279c174828e837316ac37040518aa61a3c0b6840d17fe1b84602881700ee2d343a0404385d207ac52f832714b213bc2ef80510a9e1e7470687270e3640fc26d81ab2476323c25684b10df6006c59e84dd0e8a07749ec804309c20e7c9ef40519b0e2bac0ac84db0dc2014440f407b801609644f3807b0aa50446326855d109901ee52c8a2f1402296c4ab8a5f05d206e4092884d0b62174c236405188b61174088404590ae050c12c800313ce154c6e0804514ba0584517926f140213bc52c8051040e01ec50c40458006221c42b89e7008a097413a4279876e2862022c8570286096400189e70aa6297452c8a2f1402296c13a82e9008a286410380ff14bd09d652e8a0114b607c638792828287050c12641b983720f2463541438006215c4f3814315f20b1c50c82eb1b8209d43ea82730aa6221c426825d22e6151c52e8a2f14b6119c52f84010af2080c92690471b9a313a0a1c0031156215c4f38887028617fc13c828703e2097418bc95703a736bc50c414390ae000c12c88ab0aa6221c13c82871992050c8b989ef0c1e1f540e98604828709744268bbf0e1a282447c8142851f255c4264287915643bc47e872d222e2bca13cc8570006279c45582790d6a45cc4f784010faa296c71482818c52280213cc8570006279c12fc88704ba297450082e91675081e45484c682b31a2c20541138d721cb484591908123272c6228a5e80d3272c68b84a118a9014652c8a5b08ce297c81f8203094235dc281825e809704640484003849a215c03480510096000c5328855030a058404c926f09de078451780b5170e29643468b57193a141420089e714b6272c3f98c8f066a23ac0ee8017040d000e532804b00a201a442b885504b22964517868d16ae2e1c61989e714b6000c70d8c4d0dbe12140b98457122e241c386811310964eca089c64504f22132001ca5b13ce1a3433286610006212c31d86390da2037c5758157161a1212001c6610cca30cc52d89e7170e1a342828b570626255c35086ed109a241c57582ef1f3e0f2400182bd130501a6028804b034a2992028c855049a28bc532806902b20144089828108122862089c06902b20144140804b14b228643b2888f0d2e1a6480580391276044c6ab42818f5e) (ReplayFast.packedGroup 6 0x14600187af071615bc5a1805107e62cac2a4402b8006215c07b804b005602bc0538cc9194203b2015c04b01ee00ac50c897314a903de6fa80030086012c07b81cd099a04d600188bf05be0db409381cd00960e2c17280410b820e4409c40f781ee0466443892b0096145207bc04300060db416f88bf01ee2cac2198823092103de09787af00060b7c45f884104ca438c77740ef80060db41f0842917a1016e0c4857b0551012e42b8855008603c453280030086012c07780f126c6029c52d8a5d143240c47c381dd08020854558404b808603c4532804301de012c02d8003070615b407882df117e2964053868d193a223c3ea8401156231a4245853d169d016e08c8003070615b407882df117e00ac07b839d027a2d3c981832109262f4427e817d08d6150c5958099046649da025c04301e2299402180f101de012c08c813516e21f1c00182df0eae22fc3e28b4f00b613f40ac815706da0b94249839d1a5a0fda0acc00301fa4264284413580060b7c3ab88bf0f8a2d3c132880f110a2494158876680b7010c025811901de016a08cc00305be1d5c45f87c5169e1ebc1328fcd16562f7c7088be08097010c0788a6501de017c02180f10006012c09a8119014e055e52e8ab11f0d046600188bf06da046443d839d0bee17d473a8d47048a0ee48604135809603bc021805b81e206d2025c0ef00be010c02d80f7073a17dc2fa804b014239d45958eee81ef1ebc00187fd2626438c199405b8086000c3d780ef01e20b7c45f805b06da09045a78a590d1a327444787d5080214f463440ef808603bc00181890ada0e0c30c82f716520b32077c04301e203bc53240f1817a000a077c13501ee000c1b68043039a03c46fa8dc1003e0b7c45f89e7014e296c52e80ef14320bac8428c29099607742fa822b05fe06ac78c414380060f8423741358086000c078845f04d2221c0538a5d156228044d78a191992378c18f8b7d0b9d03c60218003039a0b7c49f812f08be03c4532412f80061ebc16f88bf06da0b940938b2b0082170493b4127830210cc24840f180061ebc4ab80f1165649dc3bf85c70b820ff473a82cd16e61bcc2fc40f1800609a43d788bf007a060435b80b90baa332450c898b109a123c2ec8401148628044d78d91175a173a076ca8314123eec51040ab8b76123a045c61501d9010e6fa8857000b2154002800313ce22b4443808b0156370440580431f16233c50c40438156001407889e70aa6297c0218ec88157000c002808b190a22b421a889f0b421f5456d87ab01560dd452d40f18006001404587b5000622b41b6812e8117297c00280f1024e000c443813504ba022c07f41358006279c75586b508023c3414041278b2a000a078c00514b203c44f385530087119c02184a1180d03c600188ad110e03c412e862501ff332414740f1a13e426c5b4828a800b299442a800481d3267c4f6406980d2280205fc3a906ee10e2002ca5f10ae0012022c00308523c5a002c0bf008a000c07480f101fe00140ec8a8f026a2884727812701323bfc64e839d21b217f209acf6b024d001607f80f101d202fc18980450006050c72781ff0982370409a8c9d1d5a235c7828e59191e2394349892f12ee29b40028b88826b026477f8c9d073a04d20a1c0ff01e202fc07480450982050c511878b180e285c44586871d0a4d2a0a1c0f1098203fc07480bf000610a47b58f17046e2c8c9c640f181e2296a093d213192903c6022800301fe03c40938e4e824b026409285911dfe155a093c1ff08aa049c4f34135813234bc2fe41279e0a3ab446b8c8f167a2c2449e80a912ae222c5c784831a8636ba078c0bf01fe03c450c41258c3a2af2078c0f10fbe327207fc04514b103a60748a5a81e3000c214895d22ea3c5c128800f01e103a600180ff01d2022c954411980060db41f0842912ba34b478b81f911fe417412b40ff808a02fc00180e914b24aa4214895d22ea3c5c128800f01e202a464e40f1820603f40208adf00621dfc2d0813c81d303a4077c9af06ae279a074c0bf01d207fc1898a19135e279c5fe8ead216a1c345a58b89172a36e420e87b70f3a411a06fc5b301e500ae00183e1005501ee03f8bb68057037c03d926701de0e7408c873900560b4c2a440ef8bce0fdc0818040809717d42fb8e751d520912015c00307c200ac07e856b03420ddc025407b81be000c43b8adf213201ec2b583770081037e00183b907462b7c018824b075d016e52c80a715622d5a02ac9b90c222a1a022ca6510aa02fc022800300aa215c06f805b02de064412980b92551037e00185ff05ca037c0c4816f252a0b6443f80f081bf17fc08680ed0321015605f80031182015402d80df03120dbc6298099004205447168b5d1b76471a076cc370885037e0228a5f032217fc05f805500b603b4189800308aa130442b92a921a63f744458393029e2edc1298289067d016e0228003118204341b7885700b64aa202ac0450bfe037c07b854501ee000c1b688c101de1c0433d8055212a38b207bc00305ca365a077c00306da16f42e180ee81eb379c4e540f180060db446087050e16170c2c980ef9c5a0152045c08b14b502e600188c10b7645d478b8cdd017103b600188c1071611441c781cb0e02158c25440e9814e000a06fc5ff00064a54076810c808b2154532804514b5))) (q (ReplayFast.packedGroup 6 0x24cc49a8953123a1ea4011903b04de19bc0bc80fb0c160fba097c8c9025d055e3438244828b00ac1d690cd0b760e740a1c377048904f63068016826f10fc8438f3c826b410c797870d209200e47b78413204e236c2f140398e1a2e54821859d00720f444a18e5d10e104be92f82b70b8e47e208fc10302330f1c7ca41039d8a1c345ca8f2f169236e47c940ff91922cac41d883d0b82304a07ec1331f2e2b1a03dc07b1efd03de42582f918423b7c4728ac5194e25dc251896c81e3052c21240ef8f423fda076c69d0a55039e51a8a07081e0a42066c35b0f0d027e04f804080cb008c0d982bd1b9e0c2423282ef02f244dc03240b990d63cb205ac1870009009e091879b0146212438787131e62016c48b892d129e24d43378027047e0f5c20c81451b8901c6309801300e102ae63a879b10de048c7ee8eb51a72199c0558f1d158e2c9c5c38b08815709b415f872b1042082c27a8cf68147048c2d4872680e32bac478891f12122f24033405b958a0c345bc8c0e80a3391430b404b806e380c1514049936a3dac50f4045a10a30a47c382991dbd010e00181928067026477f8586805703f4268858e801f0e3c30a85c925161c0c1fb88c92535001e30a85c925161c2c3778d96800b0f7c055400390aa215c021802b139637d40198a5b000e000c0028045143201443d7893f118200ac6ab81b70096262c66e82dd00e2124c247840124c6003c50092a101ae033405680af05d632dc18283c1009201944828ef51b5d003e0018cdd05ba262c46087af00e2123c007853708661bcc59582a48097000c0228a1905d606dc3d788c10145011600187af0171003e00188c10a6e1c242e08e2c800f37d40038033001e296a019c02b139e355a007ca5d000a016c50c838b00062304015870f13ce48ec1758f18800f001c4f3800f05d22994078825d051d003e002800314ca0a6c50040078056272c253802b1396296c0028003000e230400783e114020dbc237400f94ba00140018007031200ac007833704d2273c17b84070042314c31a400f800a1c3c00181891182279c0db87290e4e280450c836f05d60bdc05a40078056272c52e89af000a001c52d802b01ea204400784ef13ce067438781b70e521c9c50c879305d62ff46f18cfa801f00ac07a89e7033a1c3c0018455036e003c3948a4317fa12cc07f400794ba26bc5008a5b005603d440880330b9213bc3878045046e000c4ae80e7110e230400390d50ee23ee43c489e90556022a003c70f00060f841c9845510d206dc39387890f2622141ec865f07ea001a019c393005603d44f3800f833a1c3c001845510d206dc3948a430e4e463c6be84b3095e0a3416483d9032e2502002c857000900260c2801124dd00161268855000a00ac007855300124ad43d7800307c2163c12784ba801300ac004800f0aa609a4001845510d2393c4f38a5b139600cc52e400f800a0024001800f015e012c171800b01ed012e5328a59001e02bc0028009000603b41c983e100961ebc25d865f12a1012e52e82690056000c22a886913ce296c4e5803394023704174923b038a3be2007c00501e220440048269005621a400787651402279c52d89cb12ae0ba477c923b03ca44a41c48fb30abe081408f8de8801f06d4532400990ae21540018043117e00ac0198261001e03bc1f0842912ba01147b5804b1a5a430c24782dd04ae34348d88009026e12ec3c48103036a27e2081c1b5152e31844ee40ff91ea004c4a18ea2801f00cc021802b000603bc1f0842912ba01146b1800f04a23bbc59581f7236103be021803304c203b206cc5ff030a134c55e809906de11fc6ea40338006010c45f80d900660f84214895d008a050c1b78fa31a5a0cd4861848f034e0b7412b403381de03646fa8aad0006010c45f8313005600cc7af89e7067202bc3ea813b1b82296c4268e7b12420bbc1ca9031167e3772019c10301fe2a5c53a8a9f112600ca081ca83150a29a4522803281ff2ab4015800308aa18247278a231436174c316888f0fe21fbc2f68bb681df0364021802b0aa6012c95a40d98006010c015800b0f5e03b41f0842912ba01146b1800f1dde2cac7a080d881db00ac95a404b800622fc1f0842912ba050c07e810306de2dc40c684bb091e0b7427e402b90aa010c0258003005603b4077885701fe29d450189e9127e0ba44b040ff81de010c00180ed005603fc2e98119027a0b8c07b4119800624fc53240ff808603b4015804b0aa6152c028805b13f2097408c40ef808603b40158273025e04d442b804b14ea174c0218a9f01de224c59d40ed8096215c0768a5481ef33245d240ed808600ac07f80ed01ee000c0ab82e31992174c5d2415781fe010c01580ed01ee04f62e98a9714262a7c0f889f882332a7c3878daf145503fe015800300860b7c025836d01fe29d4015804b0086000c16f836d01fe03b407b8dc110ae010c07785d31126213207fc003117e14cc21a8d1b067103de0058a6481db00ac2a98a648057000c053802a80b7000c1f082490add00ae07b804301da221c02d885704d2012c0158a0314362e8c6e2402b805603dc42b8269199203fc50c405b800622fc02d40ff910e37044268a011b8a106449582b881db0464015c0f70006010c42b87af009600ac02880ed017302e425d85c10ff64082076c0af01fd) (q (ReplayFast.packedGroup 6 0xcba0b2c0471449012612080051c9e299402489cf13e627847b585648093001453282411c9e0c4c056845502ca27b46fc8a87009227444458b4b14d21a9c3528bb71b7e078c5d88e8b072a1d1c279841719e2012a0b2c00514ca05947b5816703070b1412a41679ed62ab412080ad08aa2ed40b58e8b02cd05ae0028a5e82cf3c143ef8c95185a17ec34c89cd1ca600a46df81e312de16cc30b4165800a2994120935b0fbe2d2c61684011baa4a3a0b0c6891b4a41a20a8caeb19f216bc40f414994422c6c50f413383423a7206bd0af1116053c13188f301be29a425b80c989aa160a044c6070111001612689e7000a09640bc89cf014e16da05acaad14364d2c50b808985960222059c4e109c638b4940403f9d1e235c2ce4005800a00fc0ef822280cb198c52c403f808635ec01f800513ce154c5178bbb14b100fe01f8065000a279c005825e81630dc42804065800a00fc4f38553015e002c08282b3143100fe05e8004807713840b540238c02287a002c24d007600fc00280b10086279c532817910221b4c38f8a2f14aa3ee43f48022807729944f380c9016600fc1118005016205e4369803b016a0194328812e807700ec01e80430e9a02d451780a1087a2b4c19783350f12083c2c48b990e7503260bc89e70162010c059803f0446001451780d7019203e40a8812f8142090a064c6b70191035e30a874b0b9204ba064c09716e902ce53289e70166032401f80050162010c6bd86d31022035c5a086a10322272c0328a2f148607641e6900b170e11c4333914b158a133c8a340b3819200fc11180050162010c6bd86d300861c7c408813303221a844d78a2f1486076419883cd15a6402c3338b0901fa257c4bc831904de16e40598308826707f405a40c993ce02c430a80430e96172401f8223000a032409980f9003a148c27184e1008205240a8c247145d052613f8282826705e42e4874b0c2a28bc097cb4117e62b4c80581330cbe199c3c48183158e297481d918702ce365c38140c9816200fc0648223025e052404c8151008210ec19a81dd055e34040da412f8162001401f80c901af02b43698065945e272c1e688710cce402c5c3806501f903260648179016b28bc5d08a00807f29944f3800502c213340b08223000a02c401f842d0d6e02d40bc80430a320604464845507261c7c4088b41017e1d943d6812f01ae3102097c1911486272c4d7887110da0f4c7e3855f0ab6382206bc42d030223242e3882d22ca0c3c246927301ad02d635b81811192186404b92590e0a05942e3812b03f100fe0218d7b02c2088c05881c70086029c46481af165602d43d6877f061e00fc29c9273056a290c4e58a0126520d1c4d740b59656232402085bb05ae02d43e0812e838f232430c818901a60b5c8618995076a0e120b0c0b10086088c00281610162051c02185190726232422a8a55017e1a743d68c5b0b9905863a58161035f11541c980a7017d051e0c088c90b921adc30a8708824331fc50c409f943618c450b4005800a0932022c86d0ede197c5cd400594ca279c0588005013e051c0bc86d3145e295452e83cd15a62fcc7438b310ac2396c090830305da0bbc022414782f202c404f80050446010c2ef86d3145e24ac68b83cd028e290c4458bad201611e44c74147871e1854446840f14023a1461b81cb035e003c12984e10a7e01cc0e381f4813f02c40218223000a027c0bc87650e3e1b4c4088a2f00462952062c5c90189027e3d6833d00560e3c1fb8245071a14fc1ad859904962cac8f98ac2800b010c0588223013e001422a8393017f272c2e28a5c813f1eb419e85bb013e2cac28f837d017e14fa002c1470e9a00148b2838d0f82149a0bac38f04d6351c73a835b0bfa02849dc8072800b0b7c0a388c922ca0a543e081870a3a00120b8c8c90a3a38b424841618f5a03fa058c24d14ca02c4021871f102205820a4c1c5029105860b88a58816329940ba8e4f08aa010c40889e702f2296450c89cb176a17148368a5d02c208fc5009329052e2f140eb904d16122b1c44a891d0cd608244369039016205da11fc4550626084c11f416194b241b44e5817908aa05840c286110c1a3dac5009329052e2f140eb8b09112a41920bac24d14ca2964408804304821c7c0b8c9e702f228bc0ec9201176a41b41e68171201640d43358b091f8e241418c826f02ea41ea120c0a7044508fe3d684290056027c1d987d50efa055c44542378d0e08aa04fc02b272a1e043bf85990b9609441bb83df013d08ce1b68429040a49cc25e8c68845700ac12283770a99088e4f38a19008e05e2109c68d0cc614bc5ab420b8a3e00ac1358636807f00fc3fd82b682bb427c2208b15086e0572103c4291ed646bc1d58d2d074e123a102c6cb05ca4502001c0030a8107e6001843083e3000c225410580060412052c003014907b600182d48253000c09441d98006088a0ddc0030375074e0018c1c839b000c4f541c580060ffa0dcc003264106de001821282bb000c0ae41b5800648720d9c0031a1106c60018f388293000c0a441ad80063fca0d0c003244d067600192e28327000c77140cb8006032a0c6c003147d023e001808e82f3000c531417380062aaa0b6c0030d0905660018a9480a323c47018299167a0142011cbf315a6158402383bf1c762cc48058ac51612) (ReplayFast.packedGroup 6 0x2554562891512e224a4808821b03ce0a6403c8df30e8606f4424871706020c1429880b88077154c532804d02d600dc03e80170fbe2d2c01d89cb082a295201dc3930da611544e587df1116053c01d8cf114aa21241778e3b072a125201dc7df1116053c745803b15d629543d08e3b04362eda01dc7df1116053c4aa80a508460a6499a804a806f005c03e80d1011600ec2ef839302d61b4c22a80ef1d162d0405380d513ba073c50981e515d60ba418f895512d6052c2128d15006e08a45d8874701e2185a06acb411d1603bc3ef8fdd11161a8c06a829715d903564e18aeb12aa01e2068c42f1d55022e00b8553007605ac0268a650bbe1b4c3ef8b4b1116053c9948a01088a244a026c0a700f900ee03e8f6b002e010c014831307261c7c0b586d308aa3a2c053803b168203bc53287df16961a8444586a3176e079c14c87430e2e2b1c48680790032268a01dc01702d601f40538043005229941c78f6b085211543ef8b4b1116272c01d8f6b06260e4c22a80bf009a022a052c14f12aa26242d684228117053c4d78a4300262ec474f8bb680770e3c1c98191007602fa03ec5b713cd01e63ef8b4b11161a8c211902903c6012c5d884f30e8d018628f826b00810136214803b96ea127c129808b09961384680825100e61f546bc80d50e8206ac1da8ed080532b6c05240258d4e1074447401991ea23c44948060802f05e400c800508aa00ec4d28241002e27b45438a0713a244fc4da82e9008e075c9618cf1064601f403c8d1518aa35dc38b88dd11e21e8443685591035005e4f38455003200ec12080d10aa6198c0b589a501de21b443887a30f1a0f541e180170b3600a44788aeb12ee037450082e91aee19340128df3009a237200bc4550c22005a068c16b134a299472780510fbe32545a582e90d321a5c20f8cf1158a3a2c2fd8aea80c306f407d88dc80ab07a46bb832300fa136a024c7df169603442fd841f02a100ee00c803b13ce10d402a8a590aa600143318049020e011c4018bb515c221c41da80610f422b1c48a8a5501af2e7c7bd8dab070d01862a9866302ca29bc3178b828093154c331886d10e21e241da8049020a358c2f88f411f222bca02ac03b13ce154c00c800508aa01541ab89b9136a198c06b810700c21a246728ae10f46369415d40d793ce006406b81f080ab07fc01d89e70aa6006422a816b00aa26d407780471d162d0450f8aeb0d96247c03b80d7020e29a42e9807f191a05ec11340d786da429c0828435040a2da48c940558076279c2a980190cc601540238871076a28643658fa31705015601d84350aa6198c43883b500aa041410287ab0216464a02ac9e70093154c3318120807700640028a65019600ec0d98e3513da27cc64e8239192a1abc4f886870f1e27840248207076a4594438865f0b1500ee0028a650626006422a803b01ea393c0b580551d1642bc06f8df913a226d4534888b0d4a0e543538417176e33c406b40df88aa0c4c028c7df185a014202ac03b02d6393c00c800501962994189845500aa37e407489d1136a222c11c8b4b0d0e053c5428e8b040e0ed48b288710cbe162c7ee8b41176e035e701829909da012a02ac5df007605ac7278a6506261154028c7df1696222c34c86971d162ed42fd8051176d00ee0028a65003200ec2a883571372186c4da87df00aa1abc50c4055936a3274024403b83fe0014532831308aa015401d80471d1642bc06f8df914d2222c06b86a50d4e13bc5db829900961d0c4248cf081bf00148578e8b08aa011c1898bb501a33c143ef8c950bf630b434c80df15d62edc4b582990c2d00ee0028a6500aa010c1b680cb003200ec11c8b4b150a10040239281143e0124119812f063a042201dc0550032010c0ff800508aa08e43ef8b4b193a222c20080470092037c9408277142e0d6c01d405580860c4c00c800508aa2a1c02a80470426289402482631d390126214820525020dcc1dd84e5007612aa00cc179048202b400284550092034407988870aa6279c00c8a87140e274489f80ef03ae0ba4961804719e2193447a80290646256c4b7814b1a2a109420a8747006e08a45d884dd01e313cc40f401988aa090402480ad01e6279c0b585530cc6221c068886d10e203bc3d183d50786006455688f500522bac4ad896f01ba05842cd8a03139a0ba40f292c3004a185c21282291c890066120804901a2115405680f313ce154c331816b10e20f0c1ea886d0f461e3407785df002e166c01488f115d625dc06e8a0105d235dc32680251be60064026c531158a19240268ae8802f221c3068a0105d223d4478895b11d6005c4e581e525862ec4078832281e703440028e4f14ca03cc4f68df9150e281c4e8913f11162d2c17481d7082a053c20f8cf10e8e111475c80ef131d03ce002813d1c6a277c4f989c1185a222c5a581e50d321a5c20f8c8f158a2cf474185fb01e6185c57585b30cda046c438413d827a1f7c61687df1696222c34c8697176a3a2c2fd80f300a2394a079c6970d321f7c30686d9205203cc6478bb703ca2cf430b413d81a2001450689d705d2079496181d719e2108420f8445191e39b4562889511d62bac104813d03510126120804913ce063c0b38396831f10d41b781051ed641d40c78beb03ee2bcc6c441678092279c21a855306de0d8c0238a1b20d6)))) (q (q (ReplayFast.packedGroup 6 0x6da06ec8b5022609f205ec179007600940058af7004a002c06e829b1b82154c05e80af109a037c50c40bd817a009206fc2f114010376012800b01a344c4064c0370aa5029687f823a811700145108079a0923c72012c00110b20092024c00103120dec30c80e2807b00f41c8901f04b500b600088c906ca00b40c3838d17ee14747164043800a010a01dc859000100960bc8a650092009451b8a2125d22d2c5af808b200a3e1c7ff85611f8d0096024803b0e1a41248218a19023e00fc03c80250b3a28bc045c409204d01e65188a69077a102423c85ea809305e452d8a650092047c50c4049811600ec3869049172a01e43698a19014a00945a483c710e20124500407580ea2862052c0a51405022e52d8a65143200ec0d880010e1a412401f8a591e5e047c045913106ca02e446482c105be0b742e8811f1e5e1c34824803f01161e443c48b95208629544e5802516922b1408783c7125a00c44388359022e15dc3bf84ad0faa2e344458e630bc203dc99b407d880238b4224888e807705e403e85df01921b4c0688a971442282401d80a588320bc40528c8681a3034453240a59df62dac05240d181921b4c03e85df2086286408f80d081ab0004464913106f20b7c0aa85d1106602a2068ca0115620bc413d40c994b6299403e85df0e1a410c8248b951432047c01f8a070ca60bc4052cf31131d01f60bc8a5b14ca029403e8a19023e0f9c3868b9520923cbc2788a2f135e0ef4204813508f20402052ca5b014a299205cc001058223241b2812701531e248988b2b1081029603e86d31e5e286408f808b010e06c204ac0010c2a30dc26181ca810f000489883651192021c2e8800681171c34824886d039221ba043c00111920d943c491310ba205d203ec07d02f1021600083650b960a0c3bf878106ee069c716821480fb299452d807994323b1403ac03f14b1014e1bb85a2807700ec08f86a114123ba417884192102038432685ce80a33b1401f89d124f6281a024c11719d9011e0028a971506014c021c66309fd005e762803e800b0bec000c179002e279c02383cd0002001403a80430e3e154c0b580ef10e219a45008e8b15a641fc14f82e9010e01243268e4b03ca2b42024caa3032900d63eb878d1a461fb46bb823c800b001412640339a0207b2002c179008e00cc00280170aa6279c52f888704ba0f34000825901de21c4331866914aa3a2c569939715d62b1c4788087123e25c41ca8197109a0c040888aa3229600d4161851a806705ac00b89e7008e0f3400082590aa603bc4388663044629647458ad3087e041435a8087114e2bcc7c880a10109005e12680050002012403a80430e3e005c0b989f9154a290450983cd05d208bc4388fb319e23a2c56981eb0f42021c4788aeb1aee249c56281bd03ca2b246e54017800228bc028804900fa01e400b86d3079a000403a81fb169621c4207803280a30124000807500fa014403c404980922992043c4df02820474575404982f2000412c831313ce05ac00b86d31d16011c5f9803395a615840194047800228ba019c3cd08f22c9c3ef80fd0066396c16182d0806703f472d8cf110920bb43a18b950f6d005e1268a6500020964024807900fa039c532800104b2012403c807d002e07fc023803300a101f60008005038a1b6a00bc00514ca000412c804900f20804745920301ce2ed434c801720222c9c4fe4079800200144f1910680a3000400291432739012603c8a65009205e40ff82230726279c00080f904b20c4c0b592011d161f7c5a58c950f42100419681dd0e861d1c4248cf11d722c9c0288a34809329940bc82230726279c0b58a5900672d2c64a814f1d162ed40248b27006501e6532807d00f200140998a6480fb299404c807d111a222c2008687066a02165d985fc80fb00140544079800a060c00280791a7a296203cc00514de00047458a6914622ed45939035002d0006000824c809b0f742f4404b871e086201dc41d1f2500de5708a5880673a2c5da80179e0a2b147488aea800300046bd80428003279c000804b000209a400b8037006600ec4e78269002e001402381f11456025456d92548077005c0b5800104d200dc4e787b51456349c54b4033939e00cc1ab8f8b137d00de01b800106ae0d541348017007601344e7804703e2025404f404d808e07ca01dc887000a00ea01bc001006e012e05389ce806f154c01b8047145500de2a9800102d609a400b80050fbe00dc01d804b192a1a9c35289cf0626115402381f1012a223450b80c9176d012e0238a1a8077011c46c403784d2005c1c78ea103e1000600089e68053018400cc24b0a7d000601b807d0726010c38f816b002e1b4c22a8e8b007603bc5a0804b00522b1c478804d12e201e42e98395032e044459d884d006a029c000814d09d216545054001800223c40cb88e3121623d44948aeb12aa270c0de8019010a021c5ce40799d1603bc5a088f108aa1b4c1c9804b14060ba46bb8df3167601e2043c57d15d21092026c03b002e01f401b84550da605ac021871f0726012c3ea87d700f200a45a080ef1d162bac26d804d0116284c4ee8087039d022e45c88fc80f329d42ca8a6c8053115436980430e3e0e4c025802914c900d62e980350d3e03ac73c404b968203bc74582390fbe2d2c7ee888b029e2bac56388f511e2) (q (ReplayFast.packedGroup 6 0x5c41be83ea8007000400488c9004a0cdc00680031b061954008861903120084071809701a60b5c249849107d610040cd8b288007000400680091192009419b82c102de014c028803b0006005400b878903a602e441d82d70ff602ca001c00102de007430a814709860b9c02b80030ae20fac0fc81d52785015e0008615028e130c0b7801d05ce23249458bd31b2e38b436a8bf709720a0a029c9dd06be26fa028c0010076021c04a8015071e00b416088c9004a0cdc436886f0cbe0ed4383804f05ae0b7423980b300624bc41b3803d03ed013e4219015091500fe4ab80a2801b00240128337001a00fc023ca01069626ba01fc0010c3206242808581007e058c22983eb0b8e2344594403f800214342c0400d801a2992017c02d0a520004108805907ed0036000800905be216405c800d002f21b43348a190206296a006c00105ca02cc42c82df01722324436886f0cbe0ed413585b508024aea004c81100120034017803b004a19546c18a19002e0d240288a08805f00040068009102207fc42c802f0022005c5298a2b151a284c53a8a9709aa3a3c178870d0e8a21348248fd503d20c1a00bc001155a004405680171506281c3298a69148e111c8218ce30b1a02da017c025014226a41a589fa802f0004002906d155a115401280ad0022005c747868111ae2c24736894703520d8472982f1083239c200bc0252696286c05a8a17111e0c54675400d80121154006803b155a005c304866315c2010c36e8a75152e156c386804e802f2a0c50f811900ad0036532800110b20034012802f00be2864066835f002e274a017ca59001a00245568025066e2864029802f06b21ec45f5915a805f00bc1ad8377000238b418d829d0daa1dca017c00107d61154023849b00fa351c18892f1059e068a006ca5914ca000442c8009155a009419b800d1432014c01f802f0f620d64035403f807e0d6c1bb805c80d7024c891405d80020b94049809b0539014e83680d8807f115401f8047800a197c0b6812b02ae148201fc00100fa0fec7d18b54801b00140ff8313155a115401280ad06c2251c4a689231432235c747817716f61a04584400988aa0094004803f00ba360c0568655008e070c006404793a20d24503400d8076017401f8a19001a2a0c0288a8c801b000402e803f004a360c0088337143229946c986870d2e036402387d50019011e774804711190036000806b00e6003427380530bea17f41ac809701860fac90783110f122c3a039c07300a50176000803f1432009442c80a1010a2994558805c8143189c0508a07069626d2050ce8f11ae03341a580a11411033646b8e8f136e028683685ee810b29640008859007e28645328d930d2e0364532800110b200fc0088a191b261a1c34b808501421f54774833b11190286000800d00d6014c27383590bea17f41f580c319b1021603982451a8e06b409584d1224501ce1ad8e75027d014e12280531a8d01ae1b98377048a179c029c12b1ae9011e34b833a807f00040048a1908aa009401f805310b2000402385130802299402ecb5714b1011e023805f01d6010c1af89dc80a7000401f8a19004a0cdc029805f10b2000402e857906e603643fd8377010a179c122812b09a1017e4e8835f1369017671680b325e20a9c36a81dd055e0a0c06680d9088a2992029c001007e0ab4839809918020c2c070839d03ba069c2fe84cb1cea167c3c38859014100fe0008a1910b200fc029405782062a3201fc03714b6299452c87a7007d014e0008859004a286402982e501660b7c19b839d00ae017c2fa85f709ca31a4039832b038208b202bc00105ca0e74059907301320d340ee85fd099613942cf806b00ba0fc4108802f1c62015c050cdc10e89015e2ba858a80a7000417280b310b20b7c3ab805300ca29640df8057014102ce0009141053902862df87fb107d015e3c48ae080a7000409280b30eae2164172839d0bfa028402085790b7e014c02b87d50bbe03645418a8d033e410c149888c80af000402982df107e168c0c98569077608442ee805681b344c474781bf10de299452e866b078a235c07440538ff6014a004c0d900120002075c9bf136a3a3c08140e9958e36e425f40db800223241bd806303120b5c16e851d091a01040af839901b604e40378eb681c30dcc74240bd919206041cc81ee811700048418adb01d100960bc800110b2009203fc189043d009605e8945017a0384012888708aa03ac078808b00fe14ec07b407f81e6009405e80e101d603c422a808b00fe3a342a980ef08ce49a41e38a01135e2bac52184a10a2103ce22a80bd01c2009444380a514be022c07980f784ba03d650082f1051d03ce29d84eb0cbe06fa052c00103120dec45c843505422f5a03fc455017a03840128553014a03ac07880ef011603cc746810d14b601fc4d740f39172185429d8467037e197c1108a5d0b4a41c2078c0bd14bd0296000801101060e0203fc0050f3631d45b3871b040619a45638aeb11e22c24493807f140647ac052408b817a00942a980ef144243143868c7510de19a404540eb800222e41b2843515de0a8424583b524d103a60ee81cd0371037e01b80df01cd03860bc800110b202f4012855301c200da04ecf550292198c5438a35013a2a0a070c0e101cf08d454340e1817a00942a980df8cc6) (ReplayFast.packedGroup 6 0x296a00dc01b0022009651789cb14b6296481a93611cd63fe4013859c803700041b48003155a374c0708224802f000431e801b002e00bc532802500022d4c266402f802e006c532800102b607fc4088011145e296c5008b8711ce0d1401c401b82f2005c00d802f14c900c652d8dc1014500be001803122621b4c6e0802f071e29743f48044806300045d4802b0a7e00b61fd806106b2074200dc0010006005c1bf801b0eae188c2e4834305b6149426584a50a7e0fe4016803f1ae20b840e0823103ba00c45c58a96807f0e3c6a340319b820d0c2658c3114b900b6000875706fe006c16d93e50062012c015802d018900be898886f037e00fc91e4017802e0086008802f14c90076001802b0d8a0074010402fa4de28bc52d8a4314b2255c4738ff9175a40d48218b49004f4e6c036401794ca005c012c811002207fc5178a5b14020d1409a4017802213bc0ff8811025a078400b4021800600ac1d68401087a223c0208687028500760008003076a3f84438913d0f62197c3234017945e299452d8a5914aa1a4c09a888f1e5e1164209841102fd004600088590006005c011801d002205e200ec00106f60f6c2a98b59085e3c4483383a706221224037817d09f5004600080170046000c00884c9003a297c00289cb14ca296c01780aa803b0004011800300221324369801708aa299452d802f14be280463a879b10de001480880268023000400b802300061154065801d0022001400183931396296c5218a59036e297c51d879b1ff219b478e886e803b00041bd83db0852122c1d391a8802f05e400080030046033c1bd83db004a0084021801d0312232403190c3091a100421680d3002e143c532401d88aa000c1c98049003a007e00f8a64809300140df913d14b6290c0918a5d0e1e41247ea8f1c8087000400183db24de4a540c488c90092430c04b80d2804b0004001802306f60f6c22a801108520f94012804d1ac613443ed8f41018100960028003072644c40df8dc110de296c063812300f1008e0538002803b000400183db00562b645328401046e223a006c00107b60512001c00110b20094011800d0006008c00e40038006013c0bc40038002010c06e8002809f008c4a240438046000c2a98043013a05e2021c04302f1011e00584870191008e01280230012000442c81790046000c0128047070200ba023c0510087000c0058042804700940118047000221640bc80010106013c01180030aa62864028807f015e03d2028c00301be154a027c0010006002c058885902f2010e0688002807b44c401b40238002216400080030046054c01e804300022e4403b8553011604a2021c0010046000c0a984350aa6037c45c8adb054249a41da8b1e807b0004001802302a6420c0ee8435042e2da40599193007a05640e69030807b00140008003042e10d40598b69232611ec01181530aa6010c45c82a10079010e032834e807b34ac58f4023800200140018025172201dc18981ff08aa154c056808301320d844a48afb014a008c0948a5f00ca00dc74688710f420f1c575402fa4fa272a016c37d07220d9c12d40038002216400181b0803f010c52c400993960d7c4d740038006002400ec469004900260018009004a00369bc8a2e8013000c00e8001001a07fc0048003102202b40ad803b14ca28bc52d900b252a1c345ca8a4314aa1b4c59880b6801b000c0068008803b00942018a2e801b00940ff8a2f06ba165a004c003001205cc0ce800d0342223a006c00100120094001818d06ba26bc15690730a260774227860509962e2c76040098002000c53286ff12d21e9c03a400382f200040128003001a00740048d830caa00442664009804a00340048053003a00ec4d7835f13a6047c4e240098626007400180ad0012299452a8a430d3a0222004c01d0012003453284070cbe00ec0c488c917aa1a1c012886d066e1e240e9801f0ace317200fc00107d62fdc0fc8e2d00de1b3c8338310803b00040068003001223240128337003a360c32a80110312008400b887d09220fac200819b0b8e076a00bc00105ae0b7400b853f01b61d8c09c401d804a003419b8009003a000c01d802d003e274c1af89b6805b000400e802d11920b5c16e80170a7e00c40f780bd08fa01041b3825b007a01643ed401f8da602e4436803f10dd007600082c1119206243e780170e0e0df429f83eb05ba018a00bc3910c3d003600080030012009442c800d003a007c31392a3005e31643c48016805f047c04f401f8002007400688590006002428084010a1e28ac5098a7503162a5a00ec001001a216416f80091192009419b801d0c4e00bc00f85c90eae013a00fc0010012216400e802f004a003431382df0006232419b801f02aa21bc1da92ef0b6a0604950845316fe0ac411685d703563704393923c805f000416f88c90f12316400f815501aa0e64054401d8002003400180091192009419b80110a02160420083ed07d60df42e381390d0e0e6422991ad09a2223c5158a1304ba3c4c54f400d8002003442c800905be02e400b8a64801b00240018a650002009419b885905be02e416088c9001a21b4437865f076a04e400e85b4801b23241948c590faa00343e58130801b000400688c91a5616d47168391005d013e43783b5009d00761c88e2c801b000416f81890b02))) (q (q (ReplayFast.packedGroup 5 0x4c0034015802e004e006887110da09c451783d114b6008c532400d80422992003c0030056001c0258009805e4552003c001000b299400b801d004d0006001801708aa00340038005000221b4438878904e200240a384428013005c22a80070022064400a89af01fe00245328a5b1396290c09d86a1002602ec5a440078022061400f40058006003422a80110cbe019433186670cd226bc0048a6514b6272c4648007000a290a011cb870b3900167358004802f000c1c980170aa6008c0199131020a00dc934886d024628bc3338a5f14ba28041e788f5127600d201bc017000600cc2a981df007900ce00b80230016154c0ff8011000628bc4d78a5f1aba296c4ab835d01de31d43938669040621bc824871b076a2b1c57580451612066409d884d00aa2bcc05785f11401005e0d88811004607fc00889af145e299400b8a5a800310ac128800080532a4454b8239151d005e1ae8134802305e401d8051007e00a401b86d30022005c001804900b20134019886d009e199c3348a2f0586024452a8a5b140220843f0808d19ed00ce082843f00862bcc0194051807e07fc01d805300a2015a029c029002e00440018053020a10fc09b804315e607b202cc01714bd00fe01d803e805300ec0148049006e1b4c0088017007e016455c886d145e013c52f8a5b12ae0b0c659872526521c6c10484f51da9016601f8029009207fc028c86d009f005c00886670cd228bc52f8a0114b6255c1a2872720921c6c575804506a20bca01fc0171ab900a601b8003005200fc6e9812f06a62dfa01bc03b00ae013c5568017006e014407340578aa6014e01d804c80a3005c00183930cc606ec5708b9f01ae21c434485d3022a246c13886430aaa238a027c03b0022005c0478003009201340ae803c809b005c0d84049802e154c0d84005800a01c2000cf110001011e0028066808b001498c404389f20002020c0051e3900fe839800080732b64000402f87c60002016c3db000100a61b48000802f000442c8016803344c46e0886d0cce19a442689cb14b6280452e93291ff6357c17a8b8b092e3ec200bc0170006077c0bc8001008e005e01d81790032005c5328011004228bc436887107a209c45c3859d14b5008651786671396296c735936101f9006e01080008033006c00b801914ca0044001802d10e206fc1da802b219a00a41d8402d8002197c9198021805600b200cc01b0006008443881bf076a00ac10580190761008636980030cbe082c898803110dd006e0108a65002e006c0178011034900be0328011004a00041b48003155a26640df401b8022005c00d8027945e28045dc89cb2746) (ReplayFast.packedGroup 3 0x21b409190490e4a031c5758041158e25c400384c11cb2434c011858508261044590805b1531001e4ee8aa525922a7a002c0050002005c0038014800b000489880050012003c0068a64801f0004898886d10de1b4c018400d802e0092004c0170002001e22a8003072602fc5324005802206140c8810d1ec2003a000c1b10eca005c0088001021a00140578a65000e26bc52d89cb14aa1154797800d01c9001e008810d00060e4c4d78a6514b6255c52a8c3b208603b403d4005800600ac002801b001214fa002c005000600ac0088001002e00b411591af00721a1c200888f140227744df8a7503ca0202000c0170002)) (q (ReplayFast.packedGroup 2 0x4140028068800f00140008553002e0044003821d1aba21b44378ae10cce19a45178a5f135e296c4e583cf0e3640fc659820315d623c410684f5158a24243098169008d001e2a9859501bd00160008553002e000c0059131020a21b40328019116a131c0574001802e000c1c9800122623704002802924d2) (ReplayFast.packedGroup 0 0x126803b02f2005c00380030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h52 h58 h59 h61 h64 h106 h115 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u51 := (R (R (R Z4117 u42 42) u106 106) u115 115)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2841,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,(R (R Z4066 u42 42) u106 106),Z952,Z952⟩,Z1534,Z2228⟩,⟨⟨Z484,(R u122 Z3202 122),Z484,Z484⟩,⟨(R u70 Z1100 70),Z4139,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1629,(R Z2378 u106 106)⟩,⟨⟨Z619,Z3388,Z619,Z619⟩,(R (R Z1291 u58 58) u154 154),Z1828,Z2482⟩,⟨⟨Z775,Z3703,Z775,Z775⟩,Z1417,(R u7 Z1968 7),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z993,Z4083,Z993,Z993⟩,Z1553,Z2266⟩,⟨⟨Z519,(R (R Z3260 u123 123) u125 125),Z519,Z519⟩,⟨(R u71 Z1142 71),Z4162,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u1 Z1656 1),Z2396⟩,⟨⟨(R u6 Z651 6),Z3472,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1345 u59 59) u155 155),Z1849,Z2548⟩,⟨⟨(R Z814 u145 145),Z3868,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z2004 71),Z2767⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2909,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1028 u5 5),Z4101,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1575,Z2289⟩,⟨⟨Z556,Z3306,Z556,Z556⟩,Z1178,(R (R Z1741 u66 66) u106 106),Z2421⟩,⟨⟨(R u7 Z694 7),Z3547,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1380,Z1889,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z873,Z4032,Z873,Z873⟩,Z1487,Z2045,Z2791⟩⟩,⟨⟨⟨Z424,(R u122 Z3090 122),Z424,Z424⟩,⟨(R u6 Z1063 6),(R (R Z4120 u42 42) u106 106),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1610 u64 64) u160 160),Z2331⟩,⟨⟨Z577,Z3325,Z577,Z577⟩,(R Z1210 u72 72),Z1774,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z730 71),Z3633,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1396,(R u6 Z1925 6),(R Z2697 u115 115)⟩,⟨⟨(R u51 Z902 51),Z4049,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1511,Z2175,(R u51 Z2812 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2854 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z976 u52 52) u148 148),Z4070,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1538,Z2232⟩,⟨⟨(R Z495 u3 3),Z3231,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨Z1110,Z4144,Z1110,Z1110⟩,Z1634,Z2383⟩,⟨⟨(R Z628 u69 69),Z3415,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1295 u58 58) u154 154),Z1833,Z2486⟩,⟨⟨Z784,Z3752,Z784,Z784⟩,Z1421,(R u7 Z1976 7),Z2753⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2891,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z997,Z4088,Z997,Z997⟩,Z1561,(R Z2270 u106 106)⟩,⟨⟨(R Z525 u67 67),Z3292,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u71 Z1150 71),Z4166,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1679 65),Z2404⟩,⟨⟨(R u70 Z667 70),Z3495,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1354,Z1860,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4018,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1468,Z2017,Z2776⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u57 Z2927 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z4106,Z1037,Z1037⟩,Z1581,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z560,Z3310,Z560,Z560⟩,(R Z1187 u8 8),(R (R Z1745 u66 66) u106 106),Z2427⟩,⟨⟨(R u7 Z701 7),Z3582,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1384,(R Z1900 u69 69),Z2684⟩,⟨⟨Z880,Z4036,Z880,Z880⟩,Z1492,Z2054,Z2800⟩⟩,⟨⟨⟨Z448,Z3158,Z448,Z448⟩,⟨(R u6 Z1071 6),Z4124,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1615,Z2339⟩,⟨⟨Z590,Z3352,Z590,Z590⟩,(R u57 Z1220 57),(R (R Z1796 u67 67) u115 115),Z2465⟩,⟨⟨Z745,Z3642,Z745,Z745⟩,Z1404,(R u70 Z1941 70),Z2704⟩,⟨⟨(R u51 Z913 51),Z4053,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1517,Z2188,(R u51 Z2817 51)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2859,Z141,Z141⟩,⟨Z980,Z4075,Z980,Z980⟩,Z1543,Z2242⟩,⟨⟨Z503,(R (R (R Z3236 u59 59) u64 64) u191 191),Z503,Z503⟩,⟨(R u7 Z1120 7),Z4149,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1638,Z2387⟩,⟨⟨(R u6 Z635 6),Z3425,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1316 u89 89),Z1839,(R u57 Z2496 57)⟩,⟨⟨(R Z790 u72 72),Z3811,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1427,(R u71 Z1991 71),Z2758⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2897,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1001,Z4092,Z1001,Z1001⟩,Z1565,Z2276⟩,⟨⟨Z532,Z3296,Z532,Z532⟩,(R u71 Z1156 71),Z1699,Z2412⟩,⟨⟨(R u70 Z674 70),Z3505,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1372 u89 89) u123 123),(R Z1875 u5 5),(R u122 Z2581 122)⟩,⟨⟨Z854,Z4022,Z854,Z854⟩,(R (R Z1479 u89 89) u125 125),Z2025,Z2782⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u122 (R u121 Z2974 121) 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1045,Z4111,Z1045,Z1045⟩,Z1585,Z2311⟩,⟨⟨Z564,Z3315,Z564,Z564⟩,Z1193,Z1751,Z2434⟩,⟨⟨(R u71 Z714 71),Z3602,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1388,(R u6 Z1912 6),Z2689⟩,⟨⟨Z889,Z4040,Z889,Z889⟩,Z1497,(R Z2062 u72 72),Z2804⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,⟨(R u6 Z1077 6),Z4129,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1620,Z2357⟩,⟨⟨(R Z601 u5 5),Z3375,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1229 57),Z1800,Z2471⟩,⟨⟨Z752,Z3661,Z752,Z752⟩,Z1408,(R u70 Z1949 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z926,Z4058,Z926,Z926⟩,Z1522,(R (R Z2195 u59 59) u171 171),Z2821⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2875,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z986,(R (R Z4079 u42 42) u106 106),Z986,Z986⟩,Z1547,Z2256⟩,⟨⟨Z510,Z3247,Z510,Z510⟩,⟨(R u7 Z1127 7),Z4158,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1647 1),Z2392⟩,⟨⟨(R u6 Z644 6),Z3445,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1334,Z1845,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u1 Z800 1),Z3823,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1434,(R u71 Z1999 71),Z2762⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2904,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1019,Z4097,Z1019,Z1019⟩,Z1570,Z2281⟩,⟨⟨(R Z552 u140 140),Z3300,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1170,Z1720,Z2416⟩,⟨⟨Z682,Z3522,Z682,Z682⟩,Z1376,Z1881,(R u122 Z2587 122)⟩,⟨⟨Z863,Z4028,Z863,Z863⟩,Z1483,(R Z2035 u8 8),Z2786⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u122 (R u121 Z2981 121) 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),(R (R Z4115 u42 42) u106 106),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1593,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z572,Z3319,Z572,Z572⟩,Z1200,(R u51 Z1760 51),Z2440⟩,⟨⟨(R u71 Z723 71),Z3610,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1392,(R u6 Z1920 6),Z2693⟩,⟨⟨(R Z896 u66 66),Z4045,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1505,(R u57 Z2081 57),Z2808⟩⟩,⟨⟨⟨Z477,(R u122 Z3196 122),Z477,Z477⟩,⟨(R u70 Z1093 70),Z4133,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1625,Z2365⟩,⟨⟨Z612,Z3382,Z612,Z612⟩,(R u57 Z1235 57),(R (R Z1823 u52 52) u164 164),Z2476⟩,⟨⟨(R Z761 u8 8),Z3689,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1412,Z1958,Z2729⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4062,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1530,(R (R Z2220 u105 105) u123 123),Z2834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2846,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z953,Z4067,Z953,Z953⟩,Z1535,Z2229⟩,⟨⟨Z487,(R u122 Z3203 122),Z487,Z487⟩,⟨(R u70 Z1102 70),Z4140,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1631,(R Z2380 u106 106)⟩,⟨⟨Z622,Z3390,Z622,Z622⟩,(R (R Z1292 u58 58) u154 154),Z1830,Z2483⟩,⟨⟨Z777,Z3743,Z777,Z777⟩,Z1418,(R u7 Z1971 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2886,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z994,Z4085,Z994,Z994⟩,Z1555,Z2267⟩,⟨⟨(R Z521 u67 67),(R Z3261 u125 125),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1144 71),Z4163,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1661 u161 161),Z2398⟩,⟨⟨(R u6 Z653 6),Z3473,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1346 u59 59) u155 155),Z1850,Z2560⟩,⟨⟨(R u65 Z821 65),Z4015,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1456,Z2005,Z2768⟩⟩,⟨⟨⟨Z368,Z2910,Z368,Z368⟩,⟨Z1032,(R (R Z4102 u42 42) u106 106),Z1032,Z1032⟩,Z1576,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z557,Z3307,Z557,Z557⟩,Z1181,(R Z1742 u66 66),Z2422⟩,⟨⟨(R u7 Z695 7),Z3550,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1381,Z1890,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z875,Z4033,Z875,Z875⟩,Z1488,Z2048,Z2792⟩⟩,⟨⟨⟨Z433,(R u122 Z3091 122),Z433,Z433⟩,⟨(R u6 Z1065 6),(R (R Z4121 u42 42) u106 106),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1612 u64 64) u160 160),Z2332⟩,⟨⟨Z578,Z3327,Z578,Z578⟩,(R Z1212 u72 72),Z1777,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u71 Z732 71),Z3635,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1400,(R u70 Z1935 70),(R Z2698 u115 115)⟩,⟨⟨(R u51 Z905 51),Z4050,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1512,Z2181,(R u51 Z2813 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2855 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z977 u52 52) u148 148),Z4072,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1539,Z2233⟩,⟨⟨(R Z496 u3 3),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1113 7),Z4145,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1635,Z2384⟩,⟨⟨(R Z630 u69 69),Z3417,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u122 Z1308 122),Z1834,Z2487⟩,⟨⟨(R Z786 u72 72),Z3754,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1422,(R u7 Z1977 7),Z2754⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2892,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4089,Z998,Z998⟩,Z1562,(R Z2272 u106 106)⟩,⟨⟨(R Z526 u67 67),Z3293,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1152 71),Z4167,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1687 u105 105) u113 113),Z2409⟩,⟨⟨(R u70 Z668 70),Z3496,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1365,Z1866,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z845,Z4019,Z845,Z845⟩,(R (R Z1476 u89 89) u125 125),Z2019,Z2777⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u57 Z2928 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,Z4108,Z1039,Z1039⟩,Z1582,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z561,Z3311,Z561,Z561⟩,(R Z1189 u8 8),Z1746,Z2430⟩,⟨⟨(R u7 Z703 7),Z3585,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1385,(R Z1901 u69 69),Z2685⟩,⟨⟨Z882,(R (R Z4037 u42 42) u106 106),Z882,Z882⟩,Z1493,(R Z2059 u72 72),Z2801⟩⟩,⟨⟨⟨Z450,Z3178,Z450,Z450⟩,⟨(R u6 Z1073 6),Z4125,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1616,Z2343⟩,⟨⟨Z593,Z3353,Z593,Z593⟩,(R u57 Z1223 57),(R (R Z1797 u67 67) u115 115),Z2468⟩,⟨⟨Z746,Z3644,Z746,Z746⟩,Z1405,(R u70 Z1944 70),Z2707⟩,⟨⟨(R u51 Z916 51),Z4054,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1518,(R (R Z2191 u59 59) u171 171),(R u51 Z2818 51)⟩⟩⟩,⟨⟨⟨⟨Z161,Z2862,Z161,Z161⟩,⟨Z981,Z4076,Z981,Z981⟩,Z1544,Z2243⟩,⟨⟨Z504,(R (R (R Z3237 u59 59) u61 61) u191 191),Z504,Z504⟩,⟨(R u7 Z1122 7),Z4150,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1639,Z2388⟩,⟨⟨(R u6 Z638 6),Z3427,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1322,Z1841,(R u57 Z2497 57)⟩,⟨⟨Z792,Z3816,Z792,Z792⟩,Z1428,(R u71 Z1993 71),Z2759⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2900,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z4093,Z1002,Z1002⟩,Z1566,Z2277⟩,⟨⟨Z538,Z3297,Z538,Z538⟩,Z1158,Z1705,Z2413⟩,⟨⟨(R u70 Z676 70),Z3517,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1373 u123 123),(R Z1876 u5 5),(R u122 Z2582 122)⟩,⟨⟨Z856,Z4023,Z856,Z856⟩,(R (R Z1480 u89 89) u125 125),Z2028,Z2783⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u122 (R u121 Z2976 121) 122),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1048,Z4112,Z1048,Z1048⟩,Z1586,Z2317⟩,⟨⟨Z566,Z3316,Z566,Z566⟩,Z1194,(R u51 Z1752 51),Z2435⟩,⟨⟨(R u71 Z717 71),Z3606,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1389,(R u6 Z1914 6),Z2690⟩,⟨⟨(R Z892 u66 66),Z4041,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1499,(R u57 Z2076 57),Z2805⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),(R (R (R Z3183 u58 58) u61 61) u190 190),(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,⟨(R u70 Z1086 70),Z4130,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1621,Z2358⟩,⟨⟨(R Z602 u5 5),Z3376,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1231 57),Z1806,Z2472⟩,⟨⟨Z755,Z3663,Z755,Z755⟩,Z1409,(R u70 Z1950 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z929,Z4059,Z929,Z929⟩,Z1523,Z2214,(R u51 Z2823 51)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R Z2880 u52 52) u64 64) u184 184),Z187,Z187⟩,⟨Z988,Z4080,Z988,Z988⟩,Z1549,Z2257⟩,⟨⟨Z512,Z3257,Z512,Z512⟩,⟨(R u7 Z1129 7),Z4159,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1649 1),Z2393⟩,⟨⟨(R u6 Z647 6),Z3446,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1336,Z1846,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z802 1),Z3824,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z2000 71),Z2764⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2906,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4098,Z1022,Z1022⟩,Z1571,Z2283⟩,⟨⟨(R Z553 u140 140),Z3303,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1172,Z1722,Z2418⟩,⟨⟨Z686,Z3524,Z686,Z686⟩,Z1377,Z1883,(R Z2590 u113 113)⟩,⟨⟨(R Z866 u2 2),Z4029,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1484,Z2038,Z2787⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u122 (R Z2998 u106 106) 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),(R (R Z4116 u42 42) u106 106),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1595,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z574,Z3320,Z574,Z574⟩,Z1202,(R u51 Z1763 51),Z2450⟩,⟨⟨(R u71 Z726 71),Z3611,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1393,(R u6 Z1921 6),(R Z2694 u115 115)⟩,⟨⟨(R Z897 u66 66),Z4046,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1508,(R u57 Z2083 57),Z2809⟩⟩,⟨⟨⟨Z478,(R u122 Z3197 122),Z478,Z478⟩,⟨(R u70 Z1095 70),Z4136,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1626,Z2369⟩,⟨⟨Z613,Z3384,Z613,Z613⟩,Z1269,(R (R Z1824 u52 52) u164 164),Z2477⟩,⟨⟨(R Z763 u8 8),Z3690,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1413,(R u7 Z1962 7),Z2736⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4063,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1531,(R Z2221 u123 123),Z2835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2847,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z973 u52 52) u148 148),Z4068,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1536,Z2230⟩,⟨⟨Z490,(R Z3208 u125 125),Z490,Z490⟩,⟨(R u70 Z1103 70),Z4142,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1632,(R Z2381 u106 106)⟩,⟨⟨Z625,Z3412,Z625,Z625⟩,(R (R Z1293 u58 58) u154 154),Z1831,Z2484⟩,⟨⟨Z778,Z3746,Z778,Z778⟩,Z1419,(R u7 Z1973 7),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2887,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z995,Z4086,Z995,Z995⟩,Z1558,Z2268⟩,⟨⟨(R Z522 u67 67),(R Z3262 u123 123),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1146 71),Z4164,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1670 65),Z2399⟩,⟨⟨(R u70 Z661 70),Z3489,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1347 u59 59) u155 155),Z1851,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z824 65),Z4016,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1457,Z2011,Z2770⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2911,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z4103,Z1034,Z1034⟩,Z1578,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z558,Z3308,Z558,Z558⟩,(R Z1184 u8 8),(R (R Z1743 u66 66) u106 106),Z2424⟩,⟨⟨(R u7 Z697 7),Z3551,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1382,Z1892,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z876,Z4034,Z876,Z876⟩,Z1490,Z2049,Z2793⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3095,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,⟨(R u6 Z1067 6),(R (R Z4122 u42 42) u106 106),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1613 u64 64) u160 160),Z2333⟩,⟨⟨Z579,Z3328,Z579,Z579⟩,(R Z1213 u72 72),Z1783,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z735,Z3639,Z735,Z735⟩,Z1402,(R u70 Z1938 70),Z2700⟩,⟨⟨(R u51 Z907 51),Z4051,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1513,Z2183,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2857 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z978,Z4073,Z978,Z978⟩,Z1540,Z2240⟩,⟨⟨(R Z500 u3 3),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u7 Z1116 7),Z4146,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1636,Z2385⟩,⟨⟨(R Z632 u69 69),Z3422,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1312,Z1835,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z787 u72 72),Z3756,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1424,(R u7 Z1978 7),Z2755⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2895,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4090,Z999,Z999⟩,Z1563,(R Z2273 u106 106)⟩,⟨⟨Z527,Z3294,Z527,Z527⟩,(R u71 Z1153 71),Z1693,Z2410⟩,⟨⟨(R u70 Z670 70),Z3498,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1370 u89 89) u123 123),Z1869,(R u122 Z2578 122)⟩,⟨⟨Z847,Z4020,Z847,Z847⟩,(R (R Z1477 u89 89) u125 125),Z2022,Z2780⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z4109,Z1041,Z1041⟩,Z1583,Z2304⟩,⟨⟨Z562,Z3312,Z562,Z562⟩,Z1190,Z1748,Z2432⟩,⟨⟨(R u7 Z704 7),Z3586,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1386,(R Z1902 u69 69),Z2686⟩,⟨⟨Z884,Z4038,Z884,Z884⟩,Z1494,(R Z2060 u72 72),Z2802⟩⟩,⟨⟨⟨Z453,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z453,Z453⟩,⟨(R u6 Z1074 6),Z4127,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1617,Z2345⟩,⟨⟨Z596,Z3372,Z596,Z596⟩,(R u57 Z1225 57),(R (R Z1798 u67 67) u115 115),Z2469⟩,⟨⟨Z749,Z3645,Z749,Z749⟩,Z1406,(R u70 Z1946 70),Z2713⟩,⟨⟨(R Z919 u3 3),Z4055,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1519,(R (R Z2193 u59 59) u171 171),(R u51 Z2819 51)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2863,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z982,Z4077,Z982,Z982⟩,Z1545,Z2254⟩,⟨⟨Z506,Z3245,Z506,Z506⟩,⟨(R u7 Z1124 7),Z4151,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1640,Z2389⟩,⟨⟨(R u6 Z641 6),Z3441,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1328,Z1842,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u1 Z795 1),Z3817,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1430,(R u71 Z1994 71),Z2760⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2902,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z4094,Z1003,Z1003⟩,Z1567,Z2278⟩,⟨⟨(R Z550 u140 140),Z3298,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1163,(R (R Z1715 u2 2) u42 42),Z2414⟩,⟨⟨(R u70 Z677 70),Z3519,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1374 u89 89) u123 123),Z1879,Z2583⟩,⟨⟨Z858,Z4024,Z858,Z858⟩,Z1481,(R Z2033 u8 8),Z2784⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u122 (R u121 Z2977 121) 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),(R (R Z4113 u42 42) u106 106),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1587,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z567,Z3317,Z567,Z567⟩,Z1196,(R u51 Z1754 51),Z2437⟩,⟨⟨(R u71 Z720 71),Z3608,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1390,(R u6 Z1915 6),Z2691⟩,⟨⟨(R Z894 u66 66),Z4043,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1500,(R u57 Z2078 57),Z2806⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,⟨(R u70 Z1089 70),Z4131,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1622,Z2359⟩,⟨⟨Z609,Z3378,Z609,Z609⟩,(R u57 Z1232 57),Z1812,Z2473⟩,⟨⟨Z758,Z3668,Z758,Z758⟩,Z1410,(R u70 Z1951 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z935,Z4060,Z935,Z935⟩,Z1528,(R (R Z2217 u105 105) u123 123),(R u51 Z2824 51)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z989,Z4081,Z989,Z989⟩,Z1550,Z2258⟩,⟨⟨Z513,(R (R Z3258 u123 123) u125 125),Z513,Z513⟩,⟨(R u7 Z1130 7),Z4160,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u1 Z1653 1),Z2394⟩,⟨⟨(R u6 Z648 6),Z3469,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1339,Z1847,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z804 1),Z3854,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z2002 71),Z2765⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2907,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4099,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1572,Z2285⟩,⟨⟨Z554,Z3304,Z554,Z554⟩,Z1174,Z1725,Z2419⟩,⟨⟨(R u7 Z688 7),Z3545,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1378,Z1884,(R u51 Z2607 51)⟩,⟨⟨(R Z868 u2 2),Z4030,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1485,Z2042,Z2788⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3052,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1057,(R (R Z4118 u42 42) u106 106),Z1057,Z1057⟩,Z1601,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z575,Z3321,Z575,Z575⟩,Z1204,(R Z1768 u3 3),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u71 Z727 71),Z3613,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1394,(R u6 Z1923 6),(R Z2695 u115 115)⟩,⟨⟨Z898,Z4047,Z898,Z898⟩,Z1509,(R Z2086 u42 42),Z2810⟩⟩,⟨⟨⟨Z480,Z3198,Z480,Z480⟩,⟨(R u70 Z1097 70),Z4137,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1627,Z2371⟩,⟨⟨Z616,Z3385,Z616,Z616⟩,Z1274,(R (R Z1825 u52 52) u164 164),Z2479⟩,⟨⟨Z771,Z3694,Z771,Z771⟩,Z1414,(R u7 Z1965 7),Z2742⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4064,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1532,(R (R Z2222 u105 105) u123 123),Z2836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2853 u115 115),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R (R Z975 u52 52) u148 148),Z4069,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1537,Z2231⟩,⟨⟨Z493,Z3211,Z493,Z493⟩,⟨Z1105,Z4143,Z1105,Z1105⟩,Z1633,Z2382⟩,⟨⟨(R Z627 u69 69),Z3413,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1294 u58 58) u154 154),Z1832,Z2485⟩,⟨⟨Z781,Z3749,Z781,Z781⟩,Z1420,(R u7 Z1974 7),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2890,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z996,Z4087,Z996,Z996⟩,Z1560,Z2269⟩,⟨⟨(R Z524 u67 67),(R (R Z3263 u123 123) u125 125),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1148 71),Z4165,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1673 65),Z2401⟩,⟨⟨(R u70 Z664 70),Z3491,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1348 u59 59) u155 155),Z1852,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z830 65),Z4017,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1462,Z2013,Z2771⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u57 Z2926 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4105,Z1035,Z1035⟩,Z1579,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z559,Z3309,Z559,Z559⟩,(R Z1186 u8 8),(R (R Z1744 u66 66) u106 106),Z2425⟩,⟨⟨(R u7 Z700 7),Z3581,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1383,Z1895,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z878,Z4035,Z878,Z878⟩,Z1491,Z2051,Z2794⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u42 42),(R Z3103 u123 123),(R (R Z446 u2 2) u42 42),(R (R Z446 u2 2) u42 42)⟩,⟨(R u6 Z1069 6),Z4123,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1614,Z2337⟩,⟨⟨Z580,Z3351,Z580,Z580⟩,(R Z1214 u72 72),(R (R Z1795 u67 67) u115 115),Z2463⟩,⟨⟨Z739,Z3641,Z739,Z739⟩,Z1403,(R u70 Z1940 70),Z2701⟩,⟨⟨(R u51 Z911 51),(R (R Z4052 u42 42) u106 106),(R u51 Z911 51),(R u51 Z911 51)⟩,Z1516,Z2185,Z2815⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2858 u115 115),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z979,Z4074,Z979,Z979⟩,Z1541,Z2241⟩,⟨⟨Z501,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z501,Z501⟩,⟨(R u7 Z1118 7),Z4148,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1637,Z2386⟩,⟨⟨Z633,Z3424,Z633,Z633⟩,(R u122 Z1315 122),Z1837,(R u57 Z2493 57)⟩,⟨⟨(R Z789 u72 72),Z3757,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1425,(R u71 Z1988 71),Z2757⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2896,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,(R (R Z4091 u42 42) u106 106),Z1000,Z1000⟩,Z1564,(R Z2275 u106 106)⟩,⟨⟨Z529,Z3295,Z529,Z529⟩,(R u71 Z1155 71),Z1696,Z2411⟩,⟨⟨(R u70 Z673 70),Z3501,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1371 u89 89) u123 123),(R Z1874 u5 5),Z2579⟩,⟨⟨Z849,(R (R Z4021 u42 42) u106 106),Z849,Z849⟩,(R Z1478 u125 125),Z2023,Z2781⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u122 (R u121 Z2973 121) 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1043,Z4110,Z1043,Z1043⟩,Z1584,Z2306⟩,⟨⟨Z563,Z3313,Z563,Z563⟩,Z1191,(R u51 Z1749 51),Z2433⟩,⟨⟨(R u7 Z706 7),Z3599,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1387,Z1905,Z2688⟩,⟨⟨Z886,Z4039,Z886,Z886⟩,Z1496,(R Z2061 u72 72),Z2803⟩⟩,⟨⟨⟨Z459,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z459,Z459⟩,⟨(R u6 Z1076 6),Z4128,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1619,(R Z2351 u42 42)⟩,⟨⟨Z599,Z3373,Z599,Z599⟩,(R u57 Z1226 57),Z1799,Z2470⟩,⟨⟨Z751,Z3651,Z751,Z751⟩,Z1407,(R u70 Z1947 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z925,Z4056,Z925,Z925⟩,Z1520,(R (R Z2194 u59 59) u171 171),Z2820⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2869,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z984,Z4078,Z984,Z984⟩,Z1546,Z2255⟩,⟨⟨Z507,Z3246,Z507,Z507⟩,⟨(R u7 Z1126 7),Z4152,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1644 1),Z2390⟩,⟨⟨(R u6 Z642 6),Z3443,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1333,Z1844,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u1 Z798 1),Z3818,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1431,(R u71 Z1997 71),Z2761⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2903,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z4095,Z1004,Z1004⟩,Z1569,Z2280⟩,⟨⟨(R Z551 u140 140),Z3299,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1168,(R (R Z1718 u2 2) u42 42),Z2415⟩,⟨⟨(R u70 Z679 70),Z3521,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1375,Z1880,(R u122 Z2584 122)⟩,⟨⟨Z860,Z4025,Z860,Z860⟩,Z1482,(R Z2034 u8 8),Z2785⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u122 (R u121 Z2979 121) 122),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),(R (R Z4114 u42 42) u106 106),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1590,(R Z2324 u105 105)⟩,⟨⟨Z570,Z3318,Z570,Z570⟩,Z1198,(R u51 Z1758 51),Z2439⟩,⟨⟨(R u71 Z721 71),Z3609,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1391,(R u6 Z1918 6),Z2692⟩,⟨⟨(R Z895 u66 66),Z4044,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1502,(R u57 Z2080 57),(R u51 Z2807 51)⟩⟩,⟨⟨⟨Z474,(R u122 Z3195 122),Z474,Z474⟩,⟨(R u70 Z1091 70),Z4132,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1623,Z2363⟩,⟨⟨Z610,Z3380,Z610,Z610⟩,(R u57 Z1234 57),(R (R Z1820 u52 52) u164 164),Z2474⟩,⟨⟨(R Z760 u8 8),Z3670,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1411,Z1952,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4061,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1529,(R (R Z2219 u105 105) u123 123),Z2830⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z992,Z4082,Z992,Z992⟩,Z1552,Z2259⟩,⟨⟨Z516,(R (R Z3259 u123 123) u125 125),Z516,Z516⟩,⟨(R u71 Z1139 71),Z4161,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u1 Z1655 1),Z2395⟩,⟨⟨(R u6 Z650 6),Z3470,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1344 u59 59) u155 155),Z1848,Z2541⟩,⟨⟨(R u1 Z806 1),Z3866,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z2003 71),Z2766⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2908,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4100,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1573,Z2287⟩,⟨⟨Z555,Z3305,Z555,Z555⟩,Z1176,Z1731,Z2420⟩,⟨⟨(R u7 Z691 7),Z3546,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1379,Z1886,(R u51 Z2613 51)⟩,⟨⟨Z872,Z4031,Z872,Z872⟩,Z1486,Z2043,Z2790⟩⟩,⟨⟨⟨Z421,(R u122 Z3089 122),Z421,Z421⟩,⟨(R u6 Z1060 6),(R (R Z4119 u42 42) u106 106),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1609 u64 64) u160 160),Z2329⟩,⟨⟨Z576,Z3323,Z576,Z576⟩,Z1207,Z1773,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u71 Z729 71),Z3632,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1395,(R u6 Z1924 6),(R Z2696 u115 115)⟩,⟨⟨Z900,Z4048,Z900,Z900⟩,Z1510,Z2170,(R u51 Z2811 51)⟩⟩,⟨⟨⟨Z481,(R u122 Z3201 122),Z481,Z481⟩,⟨(R u70 Z1099 70),Z4138,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1628,(R Z2376 u106 106)⟩,⟨⟨Z618,Z3386,Z618,Z618⟩,Z1286,Z1827,Z2480⟩,⟨⟨Z772,Z3696,Z772,Z772⟩,Z1415,(R u7 Z1967 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z951,Z4065,Z951,Z951⟩,Z1533,Z2223,Z2840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
